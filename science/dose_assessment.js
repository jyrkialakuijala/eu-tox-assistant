// Quantitative risk assessment of an exposure. Coherent SI units throughout
// (see units.js). Constants come from data/toxicology_reference.json, passed in
// by the caller, so that every number used here is traceable to a citation.
//
// Uncertain inputs are closed intervals and are propagated to the worst case:
// the reported band of an ingestion is the band of the highest possible dose
// per body mass.

import { JULIAN_YEAR, MONTH, interval, divideIntervals, scaleInterval } from "./units.js";
import { exponentialLine } from "./toxicokinetics.js";

// Relative half-width of the body mass interval around an age-based estimate.
// Assumption (not from the cited source): +-25 % spans roughly the 3rd to 97th
// weight-for-age centiles of European children.
export const BODY_MASS_RELATIVE_SPREAD = 0.25;

// Age (s) -> { estimate, range } in kg, or null outside 0 to 13 years.
// Formulas: Advanced Paediatric Life Support (see body_mass_estimation in the
// reference data): infant 0.5 x months + 4; 1 to 5 years 2 x years + 8;
// 6 to 12 years 3 x years + 7.
export function estimateBodyMassFromAge(reference, age) {
  if (!(age >= 0)) throw new RangeError("age must be non-negative");
  const formula = reference.body_mass_estimation.formulas.find((f) => age >= f.age_from && age < f.age_until);
  if (!formula) return null;
  const years = Math.floor(age / JULIAN_YEAR);
  const months = Math.floor(age / MONTH);
  const estimate = { infant: 0.5 * months + 4, young_child: 2 * years + 8, older_child: 3 * years + 7 }[formula.id];
  return {
    formula: formula.id,
    estimate,
    range: interval(estimate * (1 - BODY_MASS_RELATIVE_SPREAD), estimate * (1 + BODY_MASS_RELATIVE_SPREAD)),
  };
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
// is evaluated only when the age is known to reach it; otherwise the result
// field is null and the dose per body mass alone decides.
export function assessIngestion({ substance, amount, bodyMass, activeFraction = 1, age = null }) {
  if (!substance?.dose_bands) throw new Error("substance has no dose bands");
  const fraction = typeof activeFraction === "number" ? interval(activeFraction) : activeFraction;
  const activeAmount = scaleInterval(amount, fraction);
  const dosePerBodyMass = divideIntervals(activeAmount, bodyMass);
  const { bands, absolute_referral_mass: absoluteReferralMass } = substance.dose_bands;
  return {
    activeAmount,
    dosePerBodyMass,
    bestCaseBand: bandOfDose(bands, dosePerBodyMass.low),
    worstCaseBand: bandOfDose(bands, dosePerBodyMass.high),
    reachesAbsoluteReferralMass: absoluteReferralMassApplies(absoluteReferralMass, age)
      ? activeAmount.high >= absoluteReferralMass.value
      : null,
  };
}

function absoluteReferralMassApplies(absoluteReferralMass, age) {
  if (!absoluteReferralMass) return false;
  if (absoluteReferralMass.applies_from_age === undefined) return true;
  return age !== null && age >= absoluteReferralMass.applies_from_age;
}

// Rumack-Matthew nomogram. concentration in kg/m^3, timeSinceIngestion in s.
// Returns { valid: false, reason } outside the validity window: before 4 h
// absorption is incomplete and the line does not apply; after the end of the
// window (24 h, or the line's own valid_until: 15 h for the UK line) it is not
// defined. Applies to a single acute ingestion with a known time only.
export function paracetamolNomogram({ reference, concentration, timeSinceIngestion, line = "treatment_150" }) {
  const nomogram = reference.substances.paracetamol.nomogram;
  const lineEntry = nomogram.lines[line];
  if (!lineEntry) throw new Error(`unknown nomogram line ${line}`);
  if (!(concentration >= 0)) throw new RangeError("concentration must be non-negative");
  if (timeSinceIngestion < nomogram.valid_from.value) return { valid: false, reason: "before_validity_window" };
  const validUntil = lineEntry.valid_until ?? nomogram.valid_until.value;
  if (timeSinceIngestion > validUntil) return { valid: false, reason: "after_validity_window" };
  const threshold = exponentialLine({
    referenceConcentration: lineEntry.value,
    referenceTime: nomogram.valid_from.value,
    halfLife: nomogram.half_life.value,
    time: timeSinceIngestion,
  });
  return { valid: true, line, threshold, ratio: concentration / threshold, atOrAboveLine: concentration >= threshold };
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
