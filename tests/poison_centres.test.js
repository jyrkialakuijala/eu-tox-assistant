import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  validateDirectory, overdueLines, isLineOpen, findCountry, callableLines, poisonLines, dialNumber, lineForRegion,
  allowedNumberDigits, verifiedCrisisLines, digitsOf, GERMAN_FEDERAL_STATES,
} from "../web/poison_centres.js";

const here = path.dirname(fileURLToPath(import.meta.url));
const directory = JSON.parse(fs.readFileSync(path.join(here, "../data/poison_centres.json"), "utf8"));
const clone = () => structuredClone(directory);

const EXPECTED_COUNTRIES = [
  "AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE", "IT", "LV", "LT", "LU", "MT", "NL",
  "PL", "PT", "RO", "SK", "SI", "ES", "SE", "IS", "LI", "NO", "GB", "CH",
];

test("the directory satisfies its field definitions", () => {
  assert.deepEqual(validateDirectory(directory), []);
});

test("every EU and EEA country, the United Kingdom and Switzerland is present", () => {
  assert.deepEqual(directory.countries.map((country) => country.country_code).sort(), [...EXPECTED_COUNTRIES].sort());
});

test("no verified line is past its next_review date", () => {
  assert.deepEqual(overdueLines(directory, Date.now() / 1000), [], "re-verify these numbers against live pages and update checked_on and next_review");
  const late = Date.parse("2027-04-01T00:00:00Z") / 1000;
  assert.ok(overdueLines(directory, late).some((entry) => entry.startsWith("DE:")), "German lines are on the 92-day cycle");
  assert.ok(!overdueLines(directory, late).some((entry) => entry.startsWith("FR:")), "other lines are on the 183-day cycle");
});

test("opening hours: around the clock, limited, unknown", () => {
  const at = (iso) => Date.parse(iso) / 1000;
  const irish = poisonLines(findCountry(directory, "IE"))[0];
  assert.equal(isLineOpen(irish, at("2027-01-15T07:59:00Z")), false);
  assert.equal(isLineOpen(irish, at("2027-01-15T08:00:00Z")), true);
  assert.equal(isLineOpen(irish, at("2027-01-15T21:59:00Z")), true);
  assert.equal(isLineOpen(irish, at("2027-01-15T22:00:00Z")), false);
  assert.equal(isLineOpen(irish, at("2027-07-15T07:30:00Z")), true, "Irish summer time: 08:30 local");
  assert.equal(isLineOpen(poisonLines(findCountry(directory, "AT"))[0], at("2027-01-15T03:00:00Z")), true);
  const unknown = findCountry(directory, "IT").lines.find((line) => line.is_24h === null);
  assert.equal(isLineOpen(unknown, at("2027-01-15T03:00:00Z")), null);
});

test("every country gives the caller something to do", () => {
  for (const country of directory.countries) {
    assert.ok(poisonLines(country).length > 0 || country.if_no_public_line, country.country_code);
    for (const line of callableLines(country)) assert.ok(digitsOf(dialNumber(line)).length >= 3, country.country_code);
  }
});

test("Germany, Austria and Switzerland: lines, regions and emergency numbers", () => {
  const germany = findCountry(directory, "DE");
  assert.equal(poisonLines(germany).length, 7);
  for (const state of GERMAN_FEDERAL_STATES) assert.ok(lineForRegion(germany, state), state);
  assert.equal(lineForRegion(germany, "Saarland").region, "Mainz");
  assert.equal(lineForRegion(germany, "Atlantis"), null);
  assert.equal(dialNumber(poisonLines(findCountry(directory, "AT"))[0]), "01 406 43 43");
  assert.equal(dialNumber(poisonLines(findCountry(directory, "CH"))[0]), "145");
  assert.equal(findCountry(directory, "CH").medical_emergency_number, "144");
  assert.equal(findCountry(directory, "DE").medical_emergency_number, "112");
  for (const code of ["DE", "AT", "CH"]) {
    const country = findCountry(directory, code);
    assert.ok(poisonLines(country).every((line) => line.is_24h === true && line.source_tier === "own_site"), code);
    assert.ok(verifiedCrisisLines(country).length > 0, `${code}: crisis line`);
  }
});

test("crisis lines: every country but two has a verified one, with a dialable number and a source", () => {
  const without = directory.countries.filter((country) => verifiedCrisisLines(country).length === 0).map((country) => country.country_code);
  assert.deepEqual(without.sort(), ["BG", "LI"]);
  for (const country of directory.countries) {
    for (const line of country.crisis_lines ?? []) {
      assert.match(line.number_national, /^\d[\d ]*\d$/, `${country.country_code}: ${line.name}`);
      assert.match(line.source_url, /^https:\/\//, `${country.country_code}: ${line.name}`);
      assert.match(line.checked_on, /^\d{4}-\d{2}-\d{2}$/, `${country.country_code}: ${line.name}`);
      assert.ok(["own_site", "directory"].includes(line.source_tier), `${country.country_code}: ${line.name}`);
    }
  }
  assert.equal(findCountry(directory, "LI").medical_emergency_number, "144");
  assert.ok(!allowedNumberDigits(findCountry(directory, "BG")).has("080011466"), "a withheld line is not an allowed number");
});

test("a line without a national form is dialled by its international form", () => {
  const lines = poisonLines(findCountry(directory, "LT"));
  assert.equal(lines.length, 1);
  assert.match(dialNumber(lines[0]), /^\+370 /);
});

test("allowed numbers come from structured fields, never from provenance", () => {
  const netherlands = allowedNumberDigits(findCountry(directory, "NL"));
  assert.deepEqual([...netherlands].sort(), ["112", "113"], "the emergency number and the crisis line; no poison line number");
  const spain = findCountry(directory, "ES");
  assert.match(spain.provenance, /914 112 676/, "the doctors-only number is quoted in provenance");
  assert.ok(!allowedNumberDigits(spain).has("914112676"));
  assert.ok(allowedNumberDigits(spain).has("915620420"));
  const switzerland = allowedNumberDigits(findCountry(directory, "CH"));
  for (const number of ["112", "144", "145", "41442515151", "143"]) assert.ok(switzerland.has(number), number);
  assert.deepEqual([...allowedNumberDigits(null)], ["112"]);
});

test("the validator catches the defects it exists for", () => {
  const expectError = (mutate, pattern) => {
    const copy = clone();
    mutate(copy);
    const errors = validateDirectory(copy);
    assert.ok(errors.some((error) => pattern.test(error)), `${pattern}: ${JSON.stringify(errors)}`);
  };
  const country = (copy, code) => findCountry(copy, code);
  expectError((copy) => { country(copy, "AT").lines[0].number_national = null; country(copy, "AT").lines[0].number_international = null; }, /verified line needs a dialable number/);
  expectError((copy) => { country(copy, "CY").public_line_available = true; }, /CY: public_line_available/);
  expectError((copy) => { country(copy, "LV").if_no_public_line = null; }, /LV: if_no_public_line/);
  expectError((copy) => { country(copy, "GB").emergency_numbers = ["999 or 112"]; }, /GB: emergency_numbers/);
  expectError((copy) => { country(copy, "SI").lines[0].number_national = "01 522 52 83"; }, /professionals-only/);
  expectError((copy) => { delete country(copy, "IE").out_of_hours_instruction; }, /out_of_hours_instruction/);
  expectError((copy) => { country(copy, "DE").lines[0].serves_regions = ["Berlin"]; }, /16 federal states/);
  expectError((copy) => { country(copy, "DE").lines[1].kind = "hotline"; }, /kind/);
  expectError((copy) => { country(copy, "FR").lines[0].source_url = "http://example.org"; }, /https source_url/);
  expectError((copy) => { copy.verified_on = "yesterday"; }, /verified_on/);
  expectError((copy) => { delete country(copy, "MT").lines[0].open_hours; }, /open_hours/);
  expectError((copy) => { country(copy, "IE").lines[0].open_hours.time_zone = "Europe/Atlantis"; }, /open_hours/);
  expectError((copy) => { delete country(copy, "DE").lines[0].next_review; }, /next_review/);
  assert.deepEqual(validateDirectory({}), ["verified_on must be an ISO date", "countries must be a non-empty array"]);
});

test("numbers in the no-script fallback of the page are verified numbers of the directory", () => {
  const page = fs.readFileSync(path.join(here, "../web/index.html"), "utf8");
  const block = /<noscript>([\s\S]*?)<\/noscript>/.exec(page)[1];
  const known = new Set(directory.countries.flatMap((country) => [...allowedNumberDigits(country)]));
  const numbers = block.match(/\d[\d ]*\d/g) ?? [];
  assert.ok(numbers.length >= 3, block);
  for (const number of numbers) assert.ok(known.has(digitsOf(number)), `${number} is not a verified number of the directory`);
});
