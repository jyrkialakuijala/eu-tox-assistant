// Quantitative risk assessment of an exposure. Coherent SI units throughout
// (see units.js). Constants come from data/toxicology_reference.json, passed in
// by the caller, so that every number used here is traceable to a citation.
//
// Uncertain inputs are closed intervals and are propagated to the worst case:
// the reported band of an ingestion is the band of the highest possible dose
// per body mass.

import { interval, divideIntervals, scaleInterval } from "./units.js";
import { exponentialLine } from "./toxicokinetics.js";

// Age (s) -> { formula, estimate, range } in kg, or null outside the ages the
// formulas cover (0 to 13 years). Formula, coefficients and the centile table
// all come from body_mass_estimation in the reference data:
//   estimate = slope x floor(age / age_unit) + intercept
//   range = hull of the 3rd to 97th weight-for-age centile of both sexes over
//   the bracket of table ages around the age (weight_for_age_centiles.rule)
// The range is what the worst-case dose per body mass rests on when no weight
// is known. It is a reference interval (3 % of children lie below it), and it
// does not hold for preterm infants.
export function estimateBodyMassFromAge(reference, age) {
  if (!(age >= 0)) throw new RangeError("age must be non-negative");
  const { formulas, weight_for_age_centiles: centiles } = reference.body_mass_estimation;
  const formula = formulas.find((f) => age >= f.age_from && age < f.age_until);
  if (!formula) return null;
  const estimate = formula.slope * Math.floor(age / formula.age_unit.seconds) + formula.intercept;
  // Bracket of table ages around the age: rows[lower].age <= age < rows[lower + 1].age.
  const rows = centiles.rows;
  const lower = rows.findLastIndex((row) => row.age <= age);
  if (lower < 0 || lower + 1 >= rows.length) throw new RangeError("the centile table does not cover the age range of the formulas");
  const low = Math.min(rows[lower].female.p3, rows[lower].male.p3, estimate);
  const high = Math.max(rows[lower + 1].female.p97, rows[lower + 1].male.p97, estimate);
  return { formula: formula.id, estimate, range: interval(low, high), rangeSource: centiles.verified_source };
}

// bands: ascending list of { id, upper: { value } | null }; a dose belongs to
// the first band whose upper bound it lies strictly below ("150 mg/kg or more"
// is the next band).
export function bandOfDose(bands, dosePerBodyMass) {
  if (!(dosePerBodyMass >= 0)) throw new RangeError("dose per body mass must be non-negative");
  for (const band of bands) {
    if (band.upper === null || dosePerBodyMass < band.upper.value) return band.id;
  }
  throw new Error("dose bands must end with an unbounded band");
}

// substance: an entry of reference.substances with dose_bands.
// amount, bodyMass: intervals in kg. activeFraction: interval or number, the
// mass fraction of the assessed moiety in the amount (elemental iron in a salt).
// age (s, optional): an absolute referral mass that carries applies_from_age
// is not evaluated for a person known to be younger. With an unknown age every
// rule is evaluated: that is the worst case, since a rule can only add a
// referral. absoluteReferralMass is the smallest mass among the rules that
// apply (null when none does), and reachesAbsoluteReferralMass compares the
// largest possible amount with it.
export function assessIngestion({ substance, amount, bodyMass, activeFraction = 1, age = null }) {
  if (!substance?.dose_bands) throw new Error("substance has no dose bands");
  const fraction = typeof activeFraction === "number" ? interval(activeFraction) : activeFraction;
  const activeAmount = scaleInterval(amount, fraction);
  const dosePerBodyMass = divideIntervals(activeAmount, bodyMass);
  const { bands, absolute_referral_masses: rules = [] } = substance.dose_bands;
  const applicable = rules.filter((rule) => rule.applies_from_age === undefined || age === null || age >= rule.applies_from_age);
  const absoluteReferralMass = applicable.length > 0 ? Math.min(...applicable.map((rule) => rule.value)) : null;
  return {
    activeAmount,
    dosePerBodyMass,
    bestCaseBand: bandOfDose(bands, dosePerBodyMass.low),
    worstCaseBand: bandOfDose(bands, dosePerBodyMass.high),
    absoluteReferralMass,
    reachesAbsoluteReferralMass: absoluteReferralMass === null ? null : activeAmount.high >= absoluteReferralMass,
  };
}

// Rumack-Matthew nomogram. concentration in kg/m^3, timeSinceIngestion in s.
// Returns { valid: false, reason } outside the validity window: before 4 h
// absorption is incomplete and the line does not apply; after 24 h it is not
// defined. Applies to a single acute ingestion with a known time only.
// extrapolated is true when the time lies beyond the last point by which the
// source defines the line (15 h for the UK line): the threshold is then the
// continuation of the published line, not a published value.
export function paracetamolNomogram({ reference, concentration, timeSinceIngestion, line = "treatment_150" }) {
  const nomogram = reference.substances.paracetamol.nomogram;
  const lineEntry = nomogram.lines[line];
  if (!lineEntry) throw new Error(`unknown nomogram line ${line}`);
  if (!(concentration >= 0)) throw new RangeError("concentration must be non-negative");
  if (timeSinceIngestion < nomogram.valid_from.value) return { valid: false, reason: "before_validity_window" };
  if (timeSinceIngestion > nomogram.valid_until.value) return { valid: false, reason: "after_validity_window" };
  const threshold = exponentialLine({
    referenceConcentration: lineEntry.value,
    referenceTime: nomogram.valid_from.value,
    halfLife: nomogram.half_life.value,
    time: timeSinceIngestion,
  });
  const lastDefiningTime = lineEntry.second_defining_point_time?.value ?? nomogram.valid_until.value;
  return {
    valid: true,
    line,
    threshold,
    ratio: concentration / threshold,
    atOrAboveLine: concentration >= threshold,
    extrapolated: timeSinceIngestion > lastDefiningTime,
  };
}

export function massToMolarConcentration(massConcentration, molarMass) {
  return massConcentration / molarMass;
}

export function molarToMassConcentration(molarConcentration, molarMass) {
  return molarConcentration * molarMass;
}

// Osmolal gap = measured osmolality - calculated osmolality, with
// calculated = 2 [Na+] + [glucose] + [urea] (+ [ethanol] when measured).
// Concentrations in mol/m^3 (numerically mmol/L); measured osmolality in
// mol/kg x 1e3 (numerically mOsm/kg). Treating mOsm/kg of plasma water as
// mmol/L of plasma is the approximation the clinical formula itself makes.
export function osmolalGap({ measuredOsmolality, sodium, glucose, urea, ethanol = 0 }) {
  const calculated = 2 * sodium + glucose + urea + ethanol;
  return { calculated, gap: measuredOsmolality - calculated };
}

// Upper-bound estimate of the mass concentration (kg/m^3) of one uncharged
// osmotically active substance, attributing the whole gap above the baseline
// to it. A normal gap does not exclude a toxic alcohol: the baseline gap of
// an individual varies by about +-10 mol/m^3, and late presenters have
// metabolised the parent alcohol to acids that do not raise the gap.
export function concentrationFromOsmolalGap({ gap, baselineGap = 0, molarMass }) {
  return Math.max(0, gap - baselineGap) * molarMass;
}

// Anion gap = [Na+] - [Cl-] - [HCO3-], mol/m^3 (numerically mmol/L).
export function anionGap({ sodium, chloride, bicarbonate }) {
  return sodium - chloride - bicarbonate;
}

// Poisoning Severity Score: the overall grade is the highest grade observed in
// any organ system (Persson et al. 1998). gradesBySystem: { system: 0..4 }.
export function poisoningSeverityScore(reference, gradesBySystem) {
  const { grades, organ_systems: organSystems } = reference.poisoning_severity_score;
  let overall = 0;
  for (const [system, grade] of Object.entries(gradesBySystem)) {
    if (!organSystems.includes(system)) throw new Error(`unknown organ system ${system}`);
    if (!Number.isInteger(grade) || grade < 0 || grade > 4) throw new RangeError(`grade of ${system} must be an integer from 0 to 4`);
    overall = Math.max(overall, grade);
  }
  return { grade: overall, id: grades.find((entry) => entry.grade === overall).id };
}
