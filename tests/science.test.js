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
  close(substances.paracetamol.dose_bands.bands[1].upper.value, 150 * MILLIGRAM_PER_KILOGRAM);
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
  assert.equal(at(20, 15, "treatment_100").valid, true);
  assert.deepEqual(at(20, 16, "treatment_100"), { valid: false, reason: "after_validity_window" }, "the UK line ends at 15 h");
  assert.equal(at(20, 16, "treatment_150").valid, true);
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
  const { range } = estimateBodyMassFromAge(reference, 3 * JULIAN_YEAR + 1);
  close(range.low, 10.5);
  close(range.high, 17.5);
});

test("interval division gives the worst and best case", () => {
  assert.deepEqual(divideIntervals(interval(2, 6), interval(2, 4)), { low: 0.5, high: 3 });
  assert.throws(() => interval(2, 1));
  assert.throws(() => divideIntervals(interval(1), interval(0, 1)));
});

test("band boundaries: the upper bound belongs to the next band", () => {
  const { bands } = substances.paracetamol.dose_bands;
  assert.equal(bandOfDose(bands, 74.9 * MILLIGRAM_PER_KILOGRAM), "below_referral");
  assert.equal(bandOfDose(bands, bands[0].upper.value), "possible_toxicity");
  assert.equal(bandOfDose(bands, bands[1].upper.value), "probable_toxicity");
});

test("paracetamol: 2 to 5 g missing, child of 10 to 14 kg", () => {
  const result = assessIngestion({ substance: substances.paracetamol, amount: interval(2 * GRAM, 5 * GRAM), bodyMass: interval(10, 14) });
  close(result.dosePerBodyMass.low, 142.857 * MILLIGRAM_PER_KILOGRAM, 1e-5);
  close(result.dosePerBodyMass.high, 500 * MILLIGRAM_PER_KILOGRAM);
  assert.equal(result.bestCaseBand, "possible_toxicity");
  assert.equal(result.worstCaseBand, "probable_toxicity");
  assert.equal(result.reachesAbsoluteReferralMass, null, "the 10 g rule needs a known age of 6 years or more");
});

test("paracetamol: the 10 g rule applies from 6 years of age", () => {
  const adult = { substance: substances.paracetamol, amount: interval(12 * GRAM), bodyMass: interval(90) };
  assert.equal(assessIngestion({ ...adult, age: 40 * JULIAN_YEAR }).reachesAbsoluteReferralMass, true);
  assert.equal(assessIngestion({ ...adult, age: 40 * JULIAN_YEAR }).worstCaseBand, "possible_toxicity");
  assert.equal(assessIngestion({ ...adult, age: 3 * JULIAN_YEAR }).reachesAbsoluteReferralMass, null);
  assert.equal(assessIngestion(adult).reachesAbsoluteReferralMass, null);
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
  const result = classifyToxidrome(toxidromes, {});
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
    const result = classifyToxidrome(toxidromes, findings);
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
  assert.equal(classifyToxidrome(toxidromes, { ...shared, skin: "dry" })[0].id, "anticholinergic");
  assert.notEqual(classifyToxidrome(toxidromes, { ...shared, skin: "diaphoretic" })[0].id, "anticholinergic");
});

test("an atypical finding lowers but never zeroes a posterior", () => {
  const result = classifyToxidrome(toxidromes, { pupils: "mydriasis", respiratory_rate: "low", mental_state: "depressed" });
  for (const { posterior } of result) assert.ok(posterior > 0);
  assert.ok(result.some(({ id }) => id === BACKGROUND_CLASS));
});

test("priors shift the posterior; unknown findings are rejected", () => {
  const findings = { pupils: "miosis" };
  const flat = classifyToxidrome(toxidromes, findings).find(({ id }) => id === "opioid").posterior;
  const informed = classifyToxidrome(toxidromes, findings, { priors: { opioid: 5, cholinergic: 1, [BACKGROUND_CLASS]: 1 } }).find(({ id }) => id === "opioid").posterior;
  assert.ok(informed > flat);
  assert.throws(() => classifyToxidrome(toxidromes, { pupils: "square" }));
  assert.throws(() => classifyToxidrome(toxidromes, { aura: "purple" }));
});
