import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  MILLIGRAM, GRAM, HOUR, MINUTE, JULIAN_YEAR, MONTH, LITRE, MILLIGRAM_PER_LITRE, MILLIGRAM_PER_DECILITRE,
  MILLIGRAM_PER_KILOGRAM, GRAM_PER_LITRE, interval, divideIntervals,
} from "../science/units.js";
import {
  rateConstantFromHalfLife, oneCompartmentOralConcentration, oneCompartmentOralTimeOfMaximum,
  oneCompartmentBolusConcentration, exponentialLine, widmarkBloodConcentration, ethanolMassFromDrink,
} from "../science/toxicokinetics.js";
import {
  estimateBodyMassFromAge, bandOfDose, assessIngestion, paracetamolNomogram, massToMolarConcentration,
  osmolalGap, concentrationFromOsmolalGap, anionGap, poisoningSeverityScore,
} from "../science/dose_assessment.js";
import {
  BACKGROUND_CLASS, buildLikelihoodTable, classifyToxidrome, posteriorEntropy, expectedInformationGain,
} from "../science/toxidromes.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const reference = JSON.parse(fs.readFileSync(path.join(here, "../data/toxicology_reference.json"), "utf8"));
const substances = reference.substances;

function close(actual, expected, relativeTolerance = 1e-9, message = "") {
  const scale = Math.max(Math.abs(expected), Number.MIN_VALUE);
  assert.ok(Math.abs(actual - expected) <= relativeTolerance * scale, `${message} actual ${actual}, expected ${expected}`);
}

// ---- reference data integrity -------------------------------------------

function* constants(node, trail = []) {
  if (node === null || typeof node !== "object") return;
  if ("value" in node && "source" in node) {
    yield [trail.join("."), node];
    return;
  }
  for (const [key, child] of Object.entries(node)) yield* constants(child, [...trail, key]);
}

test("every constant is finite, non-negative, cited and flagged", () => {
  let count = 0;
  for (const [where, constant] of constants(reference)) {
    count += 1;
    assert.ok(Number.isFinite(constant.value) && constant.value >= 0, where);
    assert.ok(constant.source.length > 5, `${where}: source`);
    assert.ok(constant.as_published.length > 0, `${where}: as_published`);
    assert.equal(typeof constant.verified, "boolean", `${where}: verified`);
  }
  assert.ok(count >= 33, `found ${count} constants`);
});

test("a verified constant names the page it was read on", () => {
  const visit = (node, trail) => {
    if (node === null || typeof node !== "object") return;
    if (node.verified === true) {
      assert.match(node.verified_source ?? "", /^https:\/\//, trail);
      assert.ok(["primary", "secondary", "derived"].includes(node.verified_kind), trail);
    }
    for (const [key, child] of Object.entries(node)) visit(child, `${trail}.${key}`);
  };
  visit(reference, "reference");
});

// as_published starts with the value in the unit of the source for most
// constants; those are compared with the SI value. The rest are ranges, prose
// or derived values and are listed by count, so that a new unparsed entry is
// noticed.
const PUBLISHED_UNITS = {
  "g/mol": 1e-3, "mg/L": 1e-3, "mg/dL": 1e-2, "mg/kg": 1e-6, "L/kg": 1e-3, "g/mL": 1e3, "h": 3600, "g": 1e-3, "%": 1e-2,
};

test("SI values agree with the leading quantity of as_published", () => {
  const pattern = /^(\d+(?:\.\d+)?) ?(g\/mol|mg\/L|mg\/dL|mg\/kg|L\/kg|g\/mL|h|g|%)(?![\w/])/;
  let parsed = 0;
  const unparsed = [];
  for (const [where, constant] of constants(reference)) {
    const found = pattern.exec(constant.as_published);
    if (!found) {
      unparsed.push(where);
      continue;
    }
    parsed += 1;
    close(constant.value, Number(found[1]) * PUBLISHED_UNITS[found[2]], 1e-9, where);
  }
  assert.ok(parsed >= 22, `parsed ${parsed}; unparsed: ${unparsed.join(", ")}`);
  assert.ok(unparsed.length <= 14, `unparsed: ${unparsed.join(", ")}`);
});

test("body mass formulas in the data reproduce their published wording", () => {
  const byId = Object.fromEntries(reference.body_mass_estimation.formulas.map((formula) => [formula.id, formula]));
  for (const formula of Object.values(byId)) {
    const stated = /= (\d+(?:\.\d+)?) x age in (month|year)s \+ (\d+)/.exec(formula.as_published);
    assert.ok(stated, formula.id);
    assert.equal(formula.slope, Number(stated[1]), formula.id);
    assert.equal(formula.age_unit.name, stated[2], formula.id);
    assert.equal(formula.intercept, Number(stated[3]), formula.id);
  }
  close(byId.infant.age_unit.seconds, MONTH);
  close(byId.young_child.age_unit.seconds, JULIAN_YEAR);
});

test("dose bands ascend and end unbounded", () => {
  for (const [id, substance] of Object.entries(substances)) {
    if (!substance.dose_bands) continue;
    const { bands } = substance.dose_bands;
    assert.equal(bands.at(-1).upper, null, id);
    for (let i = 1; i < bands.length - 1; i += 1) assert.ok(bands[i].upper.value > bands[i - 1].upper.value, id);
  }
});

test("SI values agree with the published units", () => {
  close(substances.paracetamol.nomogram.lines.treatment_150.value, 150 * MILLIGRAM_PER_LITRE);
  close(substances.paracetamol.nomogram.half_life.value, 4 * HOUR);
  close(substances.paracetamol.dose_bands.bands[1].upper.value, 140 * MILLIGRAM_PER_KILOGRAM);
  close(substances.methanol.treatment_concentration.value, 20 * MILLIGRAM_PER_DECILITRE);
  close(substances.ethanol.kinetics.elimination_rate.value, 0.15 * GRAM_PER_LITRE / HOUR);
  close(substances.iron.dose_bands.bands[2].upper.value, 60 * MILLIGRAM_PER_KILOGRAM);
});

// ---- toxicokinetics -------------------------------------------------------

const paracetamolKinetics = (bodyMass, dose) => ({
  dose,
  bioavailability: substances.paracetamol.kinetics.bioavailability.value,
  volumeOfDistribution: substances.paracetamol.kinetics.specific_volume_of_distribution.value * bodyMass,
  absorptionRateConstant: rateConstantFromHalfLife(substances.paracetamol.kinetics.absorption_half_life.value),
  eliminationRateConstant: rateConstantFromHalfLife(substances.paracetamol.kinetics.elimination_half_life.value),
});

test("Bateman function: zero at t = 0, maximum at the analytic t_max", () => {
  const model = paracetamolKinetics(70, 1 * GRAM);
  assert.equal(oneCompartmentOralConcentration({ ...model, time: 0 }), 0);
  const timeOfMaximum = oneCompartmentOralTimeOfMaximum(model);
  const peak = oneCompartmentOralConcentration({ ...model, time: timeOfMaximum });
  for (const offset of [-5 * MINUTE, 5 * MINUTE]) {
    assert.ok(oneCompartmentOralConcentration({ ...model, time: timeOfMaximum + offset }) < peak);
  }
  // 1 g in a 70 kg adult peaks at about 10 to 20 mg/L (therapeutic range).
  assert.ok(peak > 8 * MILLIGRAM_PER_LITRE && peak < 20 * MILLIGRAM_PER_LITRE, `peak ${peak}`);
});

test("Bateman function conserves mass: AUC = F D / (V ke)", () => {
  const model = paracetamolKinetics(70, 1 * GRAM);
  const step = 10;
  let area = 0;
  let previous = 0;
  for (let time = step; time <= 60 * HOUR; time += step) {
    const value = oneCompartmentOralConcentration({ ...model, time });
    area += 0.5 * (previous + value) * step;
    previous = value;
  }
  close(area, model.bioavailability * model.dose / (model.volumeOfDistribution * model.eliminationRateConstant), 1e-5);
});

test("Bateman function is continuous through ka = ke", () => {
  const base = { dose: 1e-3, bioavailability: 1, volumeOfDistribution: 0.05, eliminationRateConstant: 1e-4, time: 2 * HOUR };
  const limit = oneCompartmentOralConcentration({ ...base, absorptionRateConstant: 1e-4 });
  const near = oneCompartmentOralConcentration({ ...base, absorptionRateConstant: 1e-4 * (1 + 1e-4) });
  close(near, limit, 1e-4);
  close(oneCompartmentOralTimeOfMaximum({ absorptionRateConstant: 1e-4, eliminationRateConstant: 1e-4 }), 1e4);
});

test("bolus model bounds the oral model from above after absorption", () => {
  const model = paracetamolKinetics(70, 1 * GRAM);
  const bolusAtStart = oneCompartmentBolusConcentration({ ...model, time: 0 });
  close(bolusAtStart, model.bioavailability * model.dose / model.volumeOfDistribution);
  assert.ok(oneCompartmentOralConcentration({ ...model, time: oneCompartmentOralTimeOfMaximum(model) }) < bolusAtStart);
});

test("Widmark: 40 g ethanol in an 80 kg man", () => {
  const { widmark_factor_male: factor, elimination_rate: rate, blood_density: density } = substances.ethanol.kinetics;
  const model = { ethanolMass: 40 * GRAM, bodyMass: 80, widmarkFactor: factor.value, bloodDensity: density.value, eliminationRate: rate.value };
  // 0.040 / (0.68 x 80) = 0.7353 per mille by mass, x 1055 kg/m^3 = 0.7757 g/L.
  close(widmarkBloodConcentration({ ...model, time: 0 }), 0.7757 * GRAM_PER_LITRE, 1e-4);
  close(widmarkBloodConcentration({ ...model, time: 2 * HOUR }), 0.4757 * GRAM_PER_LITRE, 1e-4);
  assert.equal(widmarkBloodConcentration({ ...model, time: 10 * HOUR }), 0);
});

test("ethanol mass of 0.5 L of beer at 5 % by volume", () => {
  close(ethanolMassFromDrink({ volume: 0.5 * LITRE, volumeFraction: 0.05, ethanolDensity: substances.ethanol.density.value }), 19.73 * GRAM, 1e-3);
});

// ---- nomogram -------------------------------------------------------------

test("Rumack-Matthew lines: 200 mg/L at 4 h reaches 25 mg/L at 16 h", () => {
  const nomogram = substances.paracetamol.nomogram;
  close(exponentialLine({ referenceConcentration: nomogram.lines.original_200.value, referenceTime: 4 * HOUR, halfLife: nomogram.half_life.value, time: 16 * HOUR }), 25 * MILLIGRAM_PER_LITRE);
});

test("paracetamol nomogram: classification and validity window", () => {
  const at = (concentration, hours, line) => paracetamolNomogram({ reference, concentration: concentration * MILLIGRAM_PER_LITRE, timeSinceIngestion: hours * HOUR, line });
  close(at(100, 8).threshold, 75 * MILLIGRAM_PER_LITRE);
  assert.equal(at(100, 8).atOrAboveLine, true);
  assert.equal(at(70, 8).atOrAboveLine, false);
  assert.equal(at(70, 8, "treatment_100").atOrAboveLine, true);
  assert.equal(at(75, 8).atOrAboveLine, true, "a value on the line is treated");
  assert.deepEqual(at(300, 2), { valid: false, reason: "before_validity_window" });
  assert.deepEqual(at(5, 30), { valid: false, reason: "after_validity_window" });
  assert.equal(at(20, 15, "treatment_100").extrapolated, false);
  const late = at(20, 16, "treatment_100");
  assert.equal(late.valid, true);
  assert.equal(late.extrapolated, true, "beyond the second defining point of the UK line at 15 h");
  close(late.threshold, 12.5 * MILLIGRAM_PER_LITRE);
  assert.equal(at(20, 16, "treatment_150").extrapolated, false);
});

test("150 mg/L of paracetamol is 0.99 mmol/L", () => {
  close(massToMolarConcentration(150 * MILLIGRAM_PER_LITRE, substances.paracetamol.molar_mass.value), 0.9923, 1e-4);
});

// ---- dose assessment ------------------------------------------------------

test("age-based body mass estimates", () => {
  assert.equal(estimateBodyMassFromAge(reference, 6 * MONTH + 1).estimate, 7);
  assert.equal(estimateBodyMassFromAge(reference, 3 * JULIAN_YEAR + 1).estimate, 14);
  assert.equal(estimateBodyMassFromAge(reference, 8 * JULIAN_YEAR + 1).estimate, 31);
  assert.equal(estimateBodyMassFromAge(reference, 30 * JULIAN_YEAR), null);
  // 3 years and a day: girls' 3rd centile at 3 years, boys' 97th at 4 years.
  assert.deepEqual(estimateBodyMassFromAge(reference, 3 * JULIAN_YEAR + 1).range, { low: 11.72, high: 22.12 });
  // 4 months: girls' 3rd centile at 3 months, boys' 97th at 6 months.
  assert.deepEqual(estimateBodyMassFromAge(reference, 4 * MONTH).range, { low: 4.44, high: 9.85 });
  assert.deepEqual(estimateBodyMassFromAge(reference, 0).range, { low: 2.59, high: 7.62 });
});

test("weight-for-age centiles: ordered, monotone, and covering every formula", () => {
  const { formulas, weight_for_age_centiles: centiles } = reference.body_mass_estimation;
  const rows = centiles.rows;
  assert.equal(centiles.verified, true);
  assert.equal(rows[0].age, 0);
  assert.ok(rows.at(-1).age >= Math.max(...formulas.map((formula) => formula.age_until)));
  rows.forEach((row, index) => {
    for (const sex of ["female", "male"]) {
      assert.ok(row[sex].p3 < row[sex].p50 && row[sex].p50 < row[sex].p97, `${row.age_as_published} ${sex}`);
      if (index > 0) {
        for (const centile of ["p3", "p50", "p97"]) assert.ok(row[sex][centile] > rows[index - 1][sex][centile], `${row.age_as_published} ${sex} ${centile}`);
      }
    }
    if (index > 0) assert.ok(row.age > rows[index - 1].age);
  });
  // At every age the formulas cover, the range contains the estimate and the medians of both sexes at the bracket ends.
  for (let age = 0; age < 13 * JULIAN_YEAR; age += MONTH) {
    const { estimate, range } = estimateBodyMassFromAge(reference, age);
    const lower = rows.findLast((row) => row.age <= age);
    assert.ok(range.low <= estimate && estimate <= range.high, `age ${age}`);
    assert.ok(range.low < lower.female.p50 && lower.male.p50 < range.high, `age ${age}`);
  }
});

test("interval division gives the worst and best case", () => {
  assert.deepEqual(divideIntervals(interval(2, 6), interval(2, 4)), { low: 0.5, high: 3 });
  assert.throws(() => interval(2, 1));
  assert.throws(() => divideIntervals(interval(1), interval(0, 1)));
});

test("band boundaries: the upper bound belongs to the next band", () => {
  const { bands } = substances.paracetamol.dose_bands;
  assert.equal(bandOfDose(bands, 74.9 * MILLIGRAM_PER_KILOGRAM), "below_75_mg_per_kg");
  assert.equal(bandOfDose(bands, bands[0].upper.value), "from_75_below_140_mg_per_kg");
  assert.equal(bandOfDose(bands, bands[1].upper.value), "from_140_mg_per_kg");
});

test("paracetamol: 2 to 5 g missing, child of 10 to 14 kg", () => {
  const result = assessIngestion({ substance: substances.paracetamol, amount: interval(2 * GRAM, 5 * GRAM), bodyMass: interval(10, 14) });
  close(result.dosePerBodyMass.low, 142.857 * MILLIGRAM_PER_KILOGRAM, 1e-5);
  close(result.dosePerBodyMass.high, 500 * MILLIGRAM_PER_KILOGRAM);
  assert.equal(result.bestCaseBand, "from_140_mg_per_kg", "142.9 mg/kg is above the 140 mg/kg boundary");
  assert.equal(result.worstCaseBand, "from_140_mg_per_kg");
  assert.equal(result.reachesAbsoluteReferralMass, false, "unknown age: the absolute rules are evaluated, and 5 g does not reach 7.5 g");
});

test("paracetamol: 7.5 g from 14 years (Germany, Switzerland), 10 g from 6 years", () => {
  const assess = (grams, age) => assessIngestion({ substance: substances.paracetamol, amount: interval(grams * GRAM), bodyMass: interval(90), ...(age === undefined ? {} : { age }) });
  close(assess(8, 40 * JULIAN_YEAR).absoluteReferralMass, 7.5 * GRAM);
  assert.equal(assess(8, 40 * JULIAN_YEAR).reachesAbsoluteReferralMass, true);
  assert.equal(assess(7, 40 * JULIAN_YEAR).reachesAbsoluteReferralMass, false);
  close(assess(8, 10 * JULIAN_YEAR).absoluteReferralMass, 10 * GRAM);
  assert.equal(assess(8, 10 * JULIAN_YEAR).reachesAbsoluteReferralMass, false, "a 10-year-old: only the 10 g rule applies");
  assert.equal(assess(8, 3 * JULIAN_YEAR).absoluteReferralMass, null);
  assert.equal(assess(8).reachesAbsoluteReferralMass, true, "unknown age: the lowest rule applies");
});

test("the dose bands are not laxer than the sources of Germany, Austria and Switzerland", () => {
  const guidance = reference.regional_guidance;
  for (const finding of guidance.findings) {
    assert.match(finding.url, /^https:\/\//);
    assert.ok(["DE", "AT", "CH"].includes(finding.country) && finding.quote && finding.citation, finding.url);
  }
  const boundaries = (substance) => substance.dose_bands.bands.filter((band) => band.upper).map((band) => band.upper.value);
  const paracetamol = guidance.dose_thresholds_per_body_mass.paracetamol;
  for (const entry of paracetamol) {
    assert.ok(guidance.findings[entry.finding].substance === "paracetamol" && guidance.findings[entry.finding].country === entry.country);
    close(entry.value, Number.parseFloat(entry.as_published) * MILLIGRAM_PER_KILOGRAM);
  }
  // The top band (referral) starts at or below every threshold meant for patients without risk factors,
  // and the first boundary lies below every recorded threshold.
  const [first, top] = boundaries(substances.paracetamol);
  assert.ok(top <= Math.min(...paracetamol.filter((entry) => !/risk/.test(entry.as_published)).map((entry) => entry.value)) + 1e-12);
  assert.ok(first < Math.min(...paracetamol.map((entry) => entry.value)));
  const iron = guidance.dose_thresholds_per_body_mass.iron.map((entry) => entry.value);
  assert.ok(boundaries(substances.iron)[0] <= iron[0] + 1e-12 && Math.max(...boundaries(substances.iron)) <= iron[1] + 1e-12);
});

test("paracetamol: the 10 g rule applies from 6 years of age", () => {
  const adult = { substance: substances.paracetamol, amount: interval(12 * GRAM), bodyMass: interval(90) };
  assert.equal(assessIngestion({ ...adult, age: 40 * JULIAN_YEAR }).reachesAbsoluteReferralMass, true);
  assert.equal(assessIngestion({ ...adult, age: 40 * JULIAN_YEAR }).worstCaseBand, "from_75_below_140_mg_per_kg");
  assert.equal(assessIngestion({ ...adult, age: 3 * JULIAN_YEAR }).reachesAbsoluteReferralMass, null);
  assert.equal(assessIngestion({ ...adult, age: 8 * JULIAN_YEAR }).reachesAbsoluteReferralMass, true);
  assert.equal(assessIngestion(adult).reachesAbsoluteReferralMass, true, "unknown age is the worst case: the rule applies");
});

test("iron: ten 325 mg ferrous sulfate tablets, 13 kg child", () => {
  const result = assessIngestion({
    substance: substances.iron,
    amount: interval(10 * 325 * MILLIGRAM),
    bodyMass: interval(13),
    activeFraction: substances.iron.elemental_fraction.ferrous_sulfate.value,
  });
  close(result.dosePerBodyMass.high, 50 * MILLIGRAM_PER_KILOGRAM);
  assert.equal(result.worstCaseBand, "referral");
});

test("aspirin: absolute referral mass in an adult", () => {
  const result = assessIngestion({ substance: substances.acetylsalicylic_acid, amount: interval(8 * GRAM), bodyMass: interval(80) });
  assert.equal(result.worstCaseBand, "minimal");
  assert.equal(result.reachesAbsoluteReferralMass, true);
});

// ---- laboratory -----------------------------------------------------------

test("osmolal gap and the methanol concentration it could represent", () => {
  const { calculated, gap } = osmolalGap({ measuredOsmolality: 320, sodium: 140, glucose: 5, urea: 5 });
  assert.equal(calculated, 290);
  assert.equal(gap, 30);
  const estimate = concentrationFromOsmolalGap({ gap, molarMass: substances.methanol.molar_mass.value });
  close(estimate, 96.126 * MILLIGRAM_PER_DECILITRE, 1e-5);
  assert.ok(estimate > substances.methanol.treatment_concentration.value);
  assert.equal(concentrationFromOsmolalGap({ gap: 5, baselineGap: 10, molarMass: 0.03204 }), 0);
});

test("anion gap", () => {
  assert.equal(anionGap({ sodium: 140, chloride: 100, bicarbonate: 10 }), 30);
});

test("Poisoning Severity Score is the maximum over organ systems", () => {
  assert.deepEqual(poisoningSeverityScore(reference, { gastrointestinal: 1, nervous: 3, liver: 2 }), { grade: 3, id: "severe" });
  assert.deepEqual(poisoningSeverityScore(reference, {}), { grade: 0, id: "none" });
  assert.throws(() => poisoningSeverityScore(reference, { teeth: 1 }));
  assert.throws(() => poisoningSeverityScore(reference, { liver: 5 }));
});

// ---- toxidromes -----------------------------------------------------------

const toxidromes = reference.toxidromes;

test("likelihood table rows sum to 1", () => {
  const table = buildLikelihoodTable(toxidromes);
  for (const [classId, row] of Object.entries(table)) {
    for (const [feature, distribution] of Object.entries(row)) {
      close(Object.values(distribution).reduce((sum, p) => sum + p, 0), 1, 1e-12, `${classId}.${feature}`);
    }
  }
});

test("no findings: uniform posterior over all classes", () => {
  const classification = classifyToxidrome(toxidromes, {});
  assert.equal(classification.likelihoodsVerified, false, "the table is expert-elicited");
  assert.deepEqual(classification.strengths, toxidromes.strengths);
  const result = classification.posteriors;
  const classCount = Object.keys(toxidromes.classes).length + 1;
  for (const { posterior } of result) close(posterior, 1 / classCount, 1e-12);
  close(posteriorEntropy(result), Math.log2(classCount), 1e-12);
});

const vignettes = [
  ["opioid", { pupils: "miosis", respiratory_rate: "low", mental_state: "depressed", bowel_sounds: "decreased" }],
  ["cholinergic", { pupils: "miosis", skin: "diaphoretic", secretions: "increased", bowel_sounds: "increased", neuromuscular: "fasciculations_or_weakness" }],
  ["anticholinergic", { pupils: "mydriasis", skin: "dry", heart_rate: "high", mental_state: "agitated", bowel_sounds: "decreased", temperature: "high" }],
  ["sympathomimetic", { pupils: "mydriasis", skin: "diaphoretic", heart_rate: "high", blood_pressure: "high", mental_state: "agitated", neuromuscular: "normal" }],
  ["serotonin_syndrome", { pupils: "mydriasis", skin: "diaphoretic", heart_rate: "high", temperature: "high", mental_state: "agitated", neuromuscular: "clonus_or_hyperreflexia", bowel_sounds: "increased" }],
  ["sedative_hypnotic", { pupils: "normal", skin: "normal", mental_state: "depressed", heart_rate: "normal", temperature: "normal", neuromuscular: "normal" }],
];

for (const [expected, findings] of vignettes) {
  test(`toxidrome vignette: ${expected}`, () => {
    const result = classifyToxidrome(toxidromes, findings).posteriors;
    close(result.reduce((sum, { posterior }) => sum + posterior, 0), 1, 1e-12);
    assert.equal(result[0].id, expected, JSON.stringify(result));
    assert.ok(result[0].posterior > 0.5, JSON.stringify(result));
  });
}

test("skin moisture separates anticholinergic from sympathomimetic", () => {
  const shared = { pupils: "mydriasis", heart_rate: "high", mental_state: "agitated" };
  const gains = expectedInformationGain(toxidromes, shared);
  assert.ok(gains.every(({ gain }) => gain >= -1e-12), "information gain is non-negative");
  assert.ok(["skin", "neuromuscular", "bowel_sounds", "secretions"].includes(gains[0].feature), JSON.stringify(gains));
  assert.equal(classifyToxidrome(toxidromes, { ...shared, skin: "dry" }).posteriors[0].id, "anticholinergic");
  assert.notEqual(classifyToxidrome(toxidromes, { ...shared, skin: "diaphoretic" }).posteriors[0].id, "anticholinergic");
});

test("an atypical finding lowers but never zeroes a posterior", () => {
  const result = classifyToxidrome(toxidromes, { pupils: "mydriasis", respiratory_rate: "low", mental_state: "depressed" }).posteriors;
  for (const { posterior } of result) assert.ok(posterior > 0);
  assert.ok(result.some(({ id }) => id === BACKGROUND_CLASS));
});

test("priors shift the posterior; unknown findings are rejected", () => {
  const findings = { pupils: "miosis" };
  const flat = classifyToxidrome(toxidromes, findings).posteriors.find(({ id }) => id === "opioid").posterior;
  const informed = classifyToxidrome(toxidromes, findings, { priors: { opioid: 5, cholinergic: 1, [BACKGROUND_CLASS]: 1 } }).posteriors.find(({ id }) => id === "opioid").posterior;
  assert.ok(informed > flat);
  assert.throws(() => classifyToxidrome(toxidromes, { pupils: "square" }));
  assert.throws(() => classifyToxidrome(toxidromes, { aura: "purple" }));
});

test("priors: a class left out keeps weight 1, an unknown class is an error", () => {
  const findings = { pupils: "miosis" };
  const partial = classifyToxidrome(toxidromes, findings, { priors: { opioid: 5 } }).posteriors;
  assert.ok(partial.find(({ id }) => id === BACKGROUND_CLASS).posterior > 0, "the background class survives");
  close(partial.reduce((sum, { posterior }) => sum + posterior, 0), 1, 1e-12);
  assert.throws(() => classifyToxidrome(toxidromes, findings, { priors: { opiod: 5 } }), /unknown class/);
  assert.throws(() => classifyToxidrome(toxidromes, findings, { priors: { opioid: Number.NaN } }));
  const allZero = Object.fromEntries([...Object.keys(toxidromes.classes), BACKGROUND_CLASS].map((id) => [id, 0]));
  assert.throws(() => classifyToxidrome(toxidromes, findings, { priors: allZero }));
});

test("organophosphate pattern ranks cholinergic first", () => {
  const { posteriors } = classifyToxidrome(toxidromes, { secretions: "increased", respiratory_rate: "low", mental_state: "depressed" });
  assert.equal(posteriors[0].id, "cholinergic", JSON.stringify(posteriors));
});
