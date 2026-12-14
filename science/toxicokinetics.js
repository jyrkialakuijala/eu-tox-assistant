// Toxicokinetic models. All arguments and results are in coherent SI units:
// mass kg, time s, volume m^3, concentration kg/m^3, rate constants 1/s.

export function rateConstantFromHalfLife(halfLife) {
  if (!(halfLife > 0)) throw new RangeError("half-life must be positive");
  return Math.LN2 / halfLife;
}

export function halfLifeFromRateConstant(rateConstant) {
  if (!(rateConstant > 0)) throw new RangeError("rate constant must be positive");
  return Math.LN2 / rateConstant;
}

// One-compartment model with first-order absorption and elimination (Bateman
// function) after a single oral dose at t = 0:
//   C(t) = F D ka / (V (ka - ke)) (exp(-ke t) - exp(-ka t))
// With ka -> ke the expression is 0/0; its limit is C(t) = (F D / V) k t exp(-k t).
// The limit form is used when |ka - ke| is small relative to ke, which also
// keeps the difference of exponentials from cancelling catastrophically.
export function oneCompartmentOralConcentration({
  dose, bioavailability, volumeOfDistribution, absorptionRateConstant, eliminationRateConstant, time,
}) {
  if (!(volumeOfDistribution > 0)) throw new RangeError("volume of distribution must be positive");
  if (!(absorptionRateConstant > 0) || !(eliminationRateConstant > 0)) throw new RangeError("rate constants must be positive");
  if (time <= 0) return 0;
  const scale = bioavailability * dose / volumeOfDistribution;
  const ka = absorptionRateConstant;
  const ke = eliminationRateConstant;
  if (Math.abs(ka - ke) < 1e-6 * ke) return scale * ke * time * Math.exp(-ke * time);
  return scale * ka / (ka - ke) * (Math.exp(-ke * time) - Math.exp(-ka * time));
}

// Time of the concentration maximum of the Bateman function:
//   t_max = ln(ka / ke) / (ka - ke), with the limit 1 / k for ka -> ke.
export function oneCompartmentOralTimeOfMaximum({ absorptionRateConstant, eliminationRateConstant }) {
  const ka = absorptionRateConstant;
  const ke = eliminationRateConstant;
  if (Math.abs(ka - ke) < 1e-6 * ke) return 1 / ke;
  return Math.log(ka / ke) / (ka - ke);
}

// Instantaneous absorption (intravenous bolus, or an upper bound for oral
// intake): C(t) = (F D / V) exp(-ke t).
export function oneCompartmentBolusConcentration({ dose, bioavailability = 1, volumeOfDistribution, eliminationRateConstant, time }) {
  if (!(volumeOfDistribution > 0)) throw new RangeError("volume of distribution must be positive");
  if (time < 0) return 0;
  return bioavailability * dose / volumeOfDistribution * Math.exp(-eliminationRateConstant * time);
}

// Exponential decision line of a nomogram: C(t) = C_ref 2^(-(t - t_ref) / T_half).
export function exponentialLine({ referenceConcentration, referenceTime, halfLife, time }) {
  return referenceConcentration * Math.pow(2, -(time - referenceTime) / halfLife);
}

// Widmark model of ethanol: complete absorption into a distribution mass r m,
// elimination of zero order (alcohol dehydrogenase saturated):
//   w(t) = A / (r m) - beta t, clamped at 0
// w is the mass fraction of ethanol in blood (1e-3 = 1 per mille), A the mass
// of ethanol, m the body mass, r the Widmark factor, beta the elimination rate
// in mass fraction per second. Absorption delay is neglected, so w(t) is an
// upper bound during the absorption phase.
export function widmarkBloodMassFraction({ ethanolMass, bodyMass, widmarkFactor, eliminationRate, time }) {
  if (!(bodyMass > 0) || !(widmarkFactor > 0)) throw new RangeError("body mass and Widmark factor must be positive");
  return Math.max(0, ethanolMass / (widmarkFactor * bodyMass) - eliminationRate * Math.max(0, time));
}

// Mass of ethanol in a drink: volume x volume fraction x density of ethanol.
export function ethanolMassFromDrink({ volume, volumeFraction, ethanolDensity }) {
  if (!(volumeFraction >= 0 && volumeFraction <= 1)) throw new RangeError("volume fraction must lie in [0, 1]");
  return volume * volumeFraction * ethanolDensity;
}

// Mass fraction in blood -> mass concentration in blood (kg/m^3).
export function bloodMassFractionToConcentration(massFraction, bloodDensity) {
  return massFraction * bloodDensity;
}
