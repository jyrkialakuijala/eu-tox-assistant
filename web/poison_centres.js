// Reading and validating data/poison_centres.json. Pure functions, shared by
// the server, the tests and the web client. The meaning of every field is in
// the file's own field_definitions block; validateDirectory enforces it.

const LINE_KINDS = ["public_poison_line", "fallback_service", "professional_only"];
const SOURCE_TIERS = ["own_site", "directory"];
const NATIONAL_NUMBER = /^[0-9][0-9 -]*[0-9]$/;
const INTERNATIONAL_NUMBER = /^\+[1-9][0-9 ]*[0-9]$/;
const ISO_DATE = /^\d{4}-\d{2}-\d{2}$/;
const CLOCK_TIME = /^([01]\d|2[0-3]):[0-5]\d$/;
const SECONDS_PER_DAY = 86400;

function isTimeZone(name) {
  try {
    new Intl.DateTimeFormat("en-GB", { timeZone: name });
    return typeof name === "string";
  } catch {
    return false;
  }
}

export const GERMAN_FEDERAL_STATES = [
  "Baden-Württemberg", "Bayern", "Berlin", "Brandenburg", "Bremen", "Hamburg", "Hessen", "Mecklenburg-Vorpommern",
  "Niedersachsen", "Nordrhein-Westfalen", "Rheinland-Pfalz", "Saarland", "Sachsen", "Sachsen-Anhalt",
  "Schleswig-Holstein", "Thüringen",
];

export const digitsOf = (text) => String(text ?? "").replace(/\D/g, "");

// The number to dial inside the country; the international form when the
// national one is not recorded (Lithuania).
export function dialNumber(line) {
  return line.number_national ?? line.number_international ?? null;
}

// Lines a member of the public may be told to call: verified, dialable, and
// not a professionals-only centre.
export function callableLines(country) {
  return country.lines.filter((line) => line.verified && line.kind !== "professional_only" && dialNumber(line));
}

export function poisonLines(country) {
  return callableLines(country).filter((line) => line.kind === "public_poison_line");
}

export function verifiedCrisisLines(country) {
  return (country.crisis_lines ?? []).filter((line) => line.verified && line.number_national);
}

// Germany: the centre responsible for a federal state, or null.
export function lineForRegion(country, region) {
  return poisonLines(country).find((line) => (line.serves_regions ?? []).includes(region)) ?? null;
}

// Digit strings of every number that may be shown for this country. Built
// from structured fields only: provenance text may quote numbers that must
// not be dialled.
export function allowedNumberDigits(country) {
  const numbers = new Set(["112"]);
  if (!country) return numbers;
  for (const number of country.emergency_numbers) numbers.add(digitsOf(number));
  numbers.add(digitsOf(country.medical_emergency_number));
  for (const line of callableLines(country)) {
    for (const field of ["number_national", "alternative_number_national", "number_international"]) {
      if (line[field]) numbers.add(digitsOf(line[field]));
    }
  }
  for (const line of verifiedCrisisLines(country)) numbers.add(digitsOf(line.number_national));
  numbers.delete("");
  return numbers;
}

export function findCountry(directory, countryCode) {
  return directory.countries.find((country) => country.country_code === countryCode) ?? null;
}

// Age of the directory's last full check, in days.
export function directoryAgeDays(directory, nowSeconds) {
  return (nowSeconds - Date.parse(`${directory.verified_on}T00:00:00Z`) / 1000) / SECONDS_PER_DAY;
}

// Verified lines whose next_review date has passed, as "CC: name (date)".
export function overdueLines(directory, nowSeconds) {
  const today = new Date(nowSeconds * 1000).toISOString().slice(0, 10);
  return directory.countries.flatMap((country) => country.lines
    .filter((line) => line.verified && line.next_review < today)
    .map((line) => `${country.country_code}: ${line.name} (${line.next_review})`));
}

// Whether a line answers at the given instant: true, false, or null when its
// hours are not known. open_hours are local clock times in the line's time
// zone, so daylight saving time is handled by the zone database.
export function isLineOpen(line, nowSeconds) {
  if (line.is_24h === true) return true;
  if (line.is_24h !== false || !line.open_hours) return null;
  const local = new Intl.DateTimeFormat("en-GB", {
    timeZone: line.open_hours.time_zone, hour: "2-digit", minute: "2-digit", hourCycle: "h23",
  }).format(new Date(nowSeconds * 1000));
  return local >= line.open_hours.from && local < line.open_hours.until;
}

// Returns a list of human-readable violations; empty when the directory is
// consistent with its field_definitions.
export function validateDirectory(directory) {
  const errors = [];
  const check = (condition, message) => {
    if (!condition) errors.push(message);
  };
  check(ISO_DATE.test(directory?.verified_on ?? ""), "verified_on must be an ISO date");
  check(Array.isArray(directory?.countries) && directory.countries.length > 0, "countries must be a non-empty array");
  if (errors.length > 0) return errors;

  const codes = new Set();
  for (const country of directory.countries) {
    const at = country.country_code ?? "??";
    check(/^[A-Z]{2}$/.test(at), `${at}: country_code`);
    check(!codes.has(at), `${at}: duplicate country`);
    codes.add(at);
    check(Array.isArray(country.emergency_numbers) && country.emergency_numbers.length > 0 &&
      country.emergency_numbers.every((number) => /^[0-9]{3}$/.test(number)), `${at}: emergency_numbers must be dialable digit strings`);
    check(/^[0-9]{3}$/.test(country.medical_emergency_number ?? ""), `${at}: medical_emergency_number`);
    check(Array.isArray(country.lines), `${at}: lines`);
    if (!Array.isArray(country.lines)) continue;

    for (const [index, line] of country.lines.entries()) {
      const where = `${at} line ${index + 1}`;
      check(LINE_KINDS.includes(line.kind), `${where}: kind`);
      check(SOURCE_TIERS.includes(line.source_tier), `${where}: source_tier`);
      check(typeof line.verified === "boolean", `${where}: verified`);
      check(line.number_national == null || NATIONAL_NUMBER.test(line.number_national), `${where}: number_national format`);
      check(line.number_international == null || INTERNATIONAL_NUMBER.test(line.number_international), `${where}: number_international format`);
      check(line.is_24h === null || typeof line.is_24h === "boolean", `${where}: is_24h`);
      if (line.verified) {
        check(dialNumber(line) !== null, `${where}: a verified line needs a dialable number`);
        check(/^https:\/\//.test(line.source_url ?? ""), `${where}: a verified line needs an https source_url`);
        check(ISO_DATE.test(line.checked_on ?? ""), `${where}: a verified line needs checked_on`);
        check(ISO_DATE.test(line.next_review ?? "") && line.next_review > line.checked_on, `${where}: a verified line needs next_review after checked_on`);
      }
      if (line.kind === "professional_only") {
        check(dialNumber(line) === null, `${where}: a professionals-only centre must not carry a number`);
      }
      if (line.is_24h === false && line.kind === "public_poison_line" && line.verified) {
        check(typeof country.out_of_hours_instruction?.text === "string", `${where}: limited hours need the country's out_of_hours_instruction`);
        check(CLOCK_TIME.test(line.open_hours?.from ?? "") && CLOCK_TIME.test(line.open_hours?.until ?? "") &&
          line.open_hours.from < line.open_hours.until && isTimeZone(line.open_hours.time_zone), `${where}: limited hours need open_hours {from, until, time_zone}`);
      }
    }

    const hasPublicLine = poisonLines(country).length > 0;
    check(country.public_line_available === hasPublicLine, `${at}: public_line_available must equal "a verified dialable public poison line exists"`);
    if (!hasPublicLine) check(typeof country.if_no_public_line === "string" && country.if_no_public_line.length > 0, `${at}: if_no_public_line is required without a public line`);
    check(typeof country.also_show_emergency_number === "boolean", `${at}: also_show_emergency_number`);
    for (const [index, line] of (country.crisis_lines ?? []).entries()) {
      check(!line.verified || /^https:\/\//.test(line.source_url ?? ""), `${at} crisis line ${index + 1}: source_url`);
    }
  }

  const germany = findCountry(directory, "DE");
  if (germany) {
    const served = poisonLines(germany).flatMap((line) => line.serves_regions ?? []);
    check(served.length === new Set(served).size, "DE: a federal state is assigned to two centres");
    check(GERMAN_FEDERAL_STATES.every((state) => served.includes(state)) && served.length === GERMAN_FEDERAL_STATES.length,
      "DE: serves_regions must cover the 16 federal states exactly");
  }
  return errors;
}
