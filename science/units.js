// Unit conversion at the boundary only. Inside the science modules every
// quantity is in coherent SI units (kg, s, m^3, mol, kg/m^3, mol/m^3), so the
// equations carry no conversion factors. These constants multiply a value in
// the named unit into SI; divide to convert back.

export const MILLIGRAM = 1e-6;          // kg
export const GRAM = 1e-3;               // kg
export const MINUTE = 60;               // s
export const HOUR = 3600;               // s
export const DAY = 86400;               // s
export const JULIAN_YEAR = 31557600;    // s
export const MONTH = JULIAN_YEAR / 12;  // s
export const LITRE = 1e-3;              // m^3
export const MILLILITRE = 1e-6;         // m^3

export const MILLIGRAM_PER_LITRE = 1e-3;       // kg/m^3
export const MILLIGRAM_PER_DECILITRE = 1e-2;   // kg/m^3
export const GRAM_PER_LITRE = 1;               // kg/m^3
export const MILLIGRAM_PER_KILOGRAM = 1e-6;    // kg/kg
export const LITRE_PER_KILOGRAM = 1e-3;        // m^3/kg
export const MILLIMOLE_PER_LITRE = 1;          // mol/m^3
export const PER_MILLE = 1e-3;                 // mass fraction

// Closed interval [low, high] for worst-case propagation of uncertain inputs
// (the amount missing from a bottle, an estimated body mass).
export function interval(low, high = low) {
  if (!(low <= high)) throw new RangeError(`interval: low ${low} must not exceed high ${high}`);
  return { low, high };
}

export function divideIntervals(numerator, denominator) {
  if (!(denominator.low > 0)) throw new RangeError("divideIntervals: denominator must be positive");
  return interval(numerator.low / denominator.high, numerator.high / denominator.low);
}

export function scaleInterval(value, factor) {
  if (!(factor.low >= 0) || !(value.low >= 0)) throw new RangeError("scaleInterval: operands must be non-negative");
  return interval(value.low * factor.low, value.high * factor.high);
}
