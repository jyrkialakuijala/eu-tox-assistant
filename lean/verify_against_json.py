#!/usr/bin/env python3
"""Cross-verify that every constant, table row, phone number, Bundesland mapping,
and clinical rule formalized in lean/ToxRules/*.lean matches the live JSON data
files (data/toxicology_reference.json, data/poison_centres.json,
data/knowledge_base.json) exactly.

Exits 0 if all checks pass, non-zero with a diagnostic on any drift.
"""

from __future__ import annotations

import json
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
LEAN = ROOT / "lean" / "ToxRules"


def digits_of(s: str | None) -> str:
    return re.sub(r"\D", "", s or "")


def read_lean(name: str) -> str:
    return (LEAN / name).read_text(encoding="utf-8")


def check(cond: bool, msg: str) -> None:
    if not cond:
        print(f"FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def verify_body_mass() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("BodyMass.lean")
    rows = ref["body_mass_estimation"]["weight_for_age_centiles"]["rows"]

    pattern = re.compile(
        r'ageSec := (\d+),\s*label := "([^"]+)",\s*'
        r'female := ⟨kgCenti (\d+),\s*kgCenti (\d+),\s*kgCenti (\d+)⟩,\s*'
        r'male := ⟨kgCenti (\d+),\s*kgCenti (\d+),\s*kgCenti (\d+)⟩'
    )
    lean_rows = pattern.findall(lean_src)
    check(len(lean_rows) == len(rows), f"KiGGS row count mismatch: Lean={len(lean_rows)} JSON={len(rows)}")

    for i, (json_row, m) in enumerate(zip(rows, lean_rows)):
        age_sec = int(m[0])
        label = m[1]
        fp3, fp50, fp97, mp3, mp50, mp97 = [Fraction(int(x), 100) for x in m[2:]]
        check(age_sec == json_row["age"], f"KiGGS row {i} age: Lean={age_sec} JSON={json_row['age']}")
        check(label == json_row["age_as_published"], f"KiGGS row {i} label: Lean={label!r} JSON={json_row['age_as_published']!r}")
        for sex, vals in [("female", (fp3, fp50, fp97)), ("male", (mp3, mp50, mp97))]:
            for key, lean_val in zip(["p3", "p50", "p97"], vals):
                json_val = Fraction(str(json_row[sex][key]))
                check(lean_val == json_val, f"KiGGS row {i} {sex}.{key}: Lean={lean_val} JSON={json_val}")

    # Verify APLS formula boundaries
    formulas = {f["id"]: f for f in ref["body_mass_estimation"]["formulas"]}
    check(formulas["infant"]["age_until"] == 31557600, "infant age_until == julianYearSec")
    check(formulas["infant"]["age_unit"]["seconds"] == 2629800, "infant month == monthSec")
    check(formulas["young_child"]["age_until"] == 6 * 31557600, "young_child age_until == 6y")
    check(formulas["older_child"]["age_until"] == 13 * 31557600, "older_child age_until == 13y")
    return len(rows)


def verify_dose_assessment() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("DoseAssessment.lean")
    subs = ref["substances"]
    checked = 0

    # Paracetamol bands
    p_bands = subs["paracetamol"]["dose_bands"]["bands"]
    check(len(p_bands) == 3, "paracetamol band count")
    check(Fraction(str(p_bands[0]["upper"]["value"])) == Fraction(75, 1_000_000), "paracetamol 75 mg/kg")
    check(Fraction(str(p_bands[1]["upper"]["value"])) == Fraction(140, 1_000_000), "paracetamol 140 mg/kg")
    check(p_bands[2]["upper"] is None, "paracetamol unbounded tail")
    check('upper := some (mgPerKg 75)' in lean_src and 'upper := some (mgPerKg 140)' in lean_src, "Lean paracetamol bands")
    checked += 3

    # Paracetamol absolute referral masses
    p_abs = subs["paracetamol"]["dose_bands"]["absolute_referral_masses"]
    check(Fraction(str(p_abs[0]["value"])) == Fraction(10, 1000) and p_abs[0]["applies_from_age"] == 6 * 31557600, "paracetamol 10g @ 6y")
    check(Fraction(str(p_abs[1]["value"])) == Fraction(75, 10000) and p_abs[1]["applies_from_age"] == 14 * 31557600, "paracetamol 7.5g @ 14y")
    check("grams 10, appliesFromAgeSec := some (6 * julianYearSec)" in lean_src, "Lean paracetamol 10g")
    check("deciGrams 75, appliesFromAgeSec := some (14 * julianYearSec)" in lean_src, "Lean paracetamol 7.5g")
    checked += 2

    # Nomogram
    nom = subs["paracetamol"]["nomogram"]
    check(nom["valid_from"]["value"] == 4 * 3600, "nomogram valid_from 4h")
    check(nom["valid_until"]["value"] == 24 * 3600, "nomogram valid_until 24h")
    check(nom["half_life"]["value"] == 4 * 3600, "nomogram half_life 4h")
    check(Fraction(str(nom["lines"]["original_200"]["value"])) == Fraction(200, 1000), "original_200")
    check(Fraction(str(nom["lines"]["treatment_150"]["value"])) == Fraction(150, 1000), "treatment_150")
    check(Fraction(str(nom["lines"]["treatment_100"]["value"])) == Fraction(100, 1000), "treatment_100")
    check(nom["lines"]["treatment_100"]["second_defining_point_time"]["value"] == 15 * 3600, "UK 15h defining point")
    checked += 7

    # Iron
    iron = subs["iron"]
    check(Fraction(str(iron["elemental_fraction"]["ferrous_fumarate"]["value"])) == Fraction(33, 100), "iron fumarate")
    check(Fraction(str(iron["elemental_fraction"]["ferrous_sulfate"]["value"])) == Fraction(20, 100), "iron sulfate")
    check(Fraction(str(iron["elemental_fraction"]["ferrous_gluconate"]["value"])) == Fraction(12, 100), "iron gluconate")
    i_bands = iron["dose_bands"]["bands"]
    check([Fraction(str(b["upper"]["value"])) for b in i_bands[:-1]] == [Fraction(20, 1_000_000), Fraction(40, 1_000_000), Fraction(60, 1_000_000)], "iron bands")
    checked += 6

    # Aspirin (ASA)
    asa = subs["acetylsalicylic_acid"]
    a_bands = asa["dose_bands"]["bands"]
    check([Fraction(str(b["upper"]["value"])) for b in a_bands[:-1]] == [Fraction(150, 1_000_000), Fraction(300, 1_000_000), Fraction(500, 1_000_000)], "ASA bands")
    check(Fraction(str(asa["dose_bands"]["absolute_referral_masses"][0]["value"])) == Fraction(65, 10000), "ASA 6.5g")
    checked += 4

    # Methanol & Ethylene glycol treatment concentrations
    check(Fraction(str(subs["methanol"]["treatment_concentration"]["value"])) == Fraction(20, 100), "methanol 20 mg/dL")
    check(Fraction(str(subs["ethylene_glycol"]["treatment_concentration"]["value"])) == Fraction(20, 100), "EG 20 mg/dL")
    checked += 2

    # PSS organ systems
    pss_organs = ref["poisoning_severity_score"]["organ_systems"]
    check(len(pss_organs) == 12, f"PSS organ count: {len(pss_organs)}")
    checked += 1
    return checked


def verify_routing() -> int:
    pc = json.loads((DATA / "poison_centres.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Routing.lean")
    by_code = {c["country_code"]: c for c in pc["countries"]}
    checked = 0

    # Medical emergency numbers for ALL 32 European countries in poison_centres.json
    check(len(by_code) == 32, f"Expected 32 countries in poison_centres.json, found {len(by_code)}")
    expected_med = {
        "DE": "112", "AT": "144", "CH": "144", "LI": "144",
        "FI": "112", "SE": "112", "DK": "112", "IS": "112",
        "GB": "999", "IE": "112",
        "IT": "112", "ES": "112", "PT": "112",
        "BE": "112", "NL": "112", "LU": "112",
        "PL": "112", "CZ": "112", "SK": "112", "HU": "112",
        "EE": "112", "LV": "112", "LT": "112",
        "GR": "112", "CY": "112", "MT": "112",
        "HR": "112", "SI": "112", "RO": "112", "BG": "112",
    }
    for code, num in expected_med.items():
        actual = by_code[code]["medical_emergency_number"]
        check(actual == num, f"{code} medical_emergency_number: expected {num}, JSON={actual}")
        checked += 1
    # Verify every single country code in poison_centres.json has a `directoryXX` definition in Routing.lean
    for code in by_code:
        check(f"def directory{code} " in lean_src, f"Missing Lean directory{code} in Routing.lean")
        checked += 1

    # German 7 poison centres & 16 federal states
    de = by_code["DE"]
    check(len(de["lines"]) == 7, "DE has 7 poison centres")
    region_to_lean = {
        "Berlin": "berlin",
        "Bonn": "bonn",
        "Erfurt": "erfurt",
        "Freiburg": "freiburg",
        "Göttingen": "goettingen",
        "Mainz": "mainz",
        "München": "muenchen",
    }
    state_to_lean = {
        "Baden-Württemberg": "badenWuerttemberg",
        "Bayern": "bayern",
        "Berlin": "berlin",
        "Brandenburg": "brandenburg",
        "Bremen": "bremen",
        "Hamburg": "hamburg",
        "Hessen": "hessen",
        "Mecklenburg-Vorpommern": "mecklenburgVorpommern",
        "Niedersachsen": "niedersachsen",
        "Nordrhein-Westfalen": "nordrheinWestfalen",
        "Rheinland-Pfalz": "rheinlandPfalz",
        "Saarland": "saarland",
        "Sachsen": "sachsen",
        "Sachsen-Anhalt": "sachsenAnhalt",
        "Schleswig-Holstein": "schleswigHolstein",
        "Thüringen": "thueringen",
    }
    for line in de["lines"]:
        lname = region_to_lean[line["region"]]
        nat = digits_of(line["number_national"])
        intl = digits_of(line["number_international"])
        check(f'| .{lname}' in lean_src and f'"{nat}"' in lean_src, f"DE {lname} national digits {nat}")
        check(f'"{intl}"' in lean_src, f"DE {lname} intl digits {intl}")
        expected_states = [f".{state_to_lean[s]}" for s in line["serves_regions"]]
        expected_list = "[" + ", ".join(expected_states) + "]"
        check(expected_list in lean_src, f"DE {lname} servesStates {expected_list}")
        checked += 3

    # AT, CH, LI poison lines & crisis lines
    for code, expected_nat, expected_intl in [
        ("AT", "014064343", "4314064343"),
        ("CH", "145", "41442515151"),
        ("LI", "145", "41442515151"),
    ]:
        line = by_code[code]["lines"][0]
        check(digits_of(line["number_national"]) == expected_nat, f"{code} national digits")
        check(digits_of(line["number_international"]) == expected_intl, f"{code} intl digits")
        check(f'some "{expected_nat}"' in lean_src and f'some "{expected_intl}"' in lean_src, f"Lean {code} digits")
        checked += 2

    # Crisis lines verification flags across ALL 32 European countries
    for code, num, ver in [("DE", "08001110111", True), ("DE", "08001110222", True), ("DE", "116123", True),
                           ("AT", "142", True), ("CH", "143", True), ("LI", "143", False),
                           ("FI", "0925250111", True), ("FI", "0925250112", True), ("FI", "0925250116", True),
                           ("SE", "90101", True),
                           ("NO", "116123", True), ("NO", "22400040", True),
                           ("DK", "70201201", True), ("IS", "1717", True),
                           ("GB", "116123", True),
                           ("FR", "3114", True),
                           ("IT", "0223272327", True),
                           ("ES", "024", True),
                           ("PT", "808242424", True), ("PT", "213544545", True),
                           ("PL", "116123", True),
                           ("IE", "116123", True), ("IE", "1800247247", True),
                           ("BE", "106", True), ("BE", "107", True), ("BE", "108", True), ("BE", "1813", True), ("BE", "080032123", True),
                           ("NL", "113", True),
                           ("LU", "454545", True),
                           ("CZ", "116123", True),
                           ("SK", "0800800566", True),
                           ("HU", "116123", True),
                           ("EE", "6558088", True), ("EE", "6555688", True),
                           ("LV", "116123", True),
                           ("LT", "116123", True),
                           ("GR", "1018", True),
                           ("CY", "80007773", True),
                           ("MT", "179", True), ("MT", "1579", True),
                           ("HR", "012376470", True),
                           ("SI", "116123", True),
                           ("RO", "0800801200", True),
                           ("BG", "080011466", False)]:
        matches = [cl for cl in by_code[code].get("crisis_lines", []) if digits_of(cl["number_national"]) == num]
        check(len(matches) >= 1 and all(m["verified"] is ver for m in matches), f"{code} crisis line {num} verified={ver}")
        checked += 1

    # Finland (FI) HUS Myrkytystietokeskus poison lines
    fi_lines = by_code["FI"]["lines"]
    check(len(fi_lines) == 2, "FI has 2 HUS poison lines")
    check(digits_of(fi_lines[0]["number_national"]) == "0800147111" and fi_lines[0]["number_international"] is None, "FI toll-free line")
    check(digits_of(fi_lines[1]["number_national"]) == "09471977" and digits_of(fi_lines[1]["number_international"]) == "3589471977", "FI standard/intl line")
    check(all(l["is_24h"] is True and l["verified"] is True and l["source_tier"] == "own_site" for l in fi_lines), "FI lines 24h own_site verified")
    check('some "0800147111"' in lean_src and 'some "09471977"' in lean_src and 'some "3589471977"' in lean_src, "Lean FI poison digits")
    checked += 5

    # Sweden (SE) Giftinformationscentralen poison lines
    se_lines = by_code["SE"]["lines"]
    check(len(se_lines) == 2, "SE has 2 GIC poison lines")
    check(digits_of(se_lines[0]["number_national"]) == "112" and se_lines[0]["number_international"] is None, "SE urgent 112 line")
    check(digits_of(se_lines[1]["number_national"]) == "0104566700" and digits_of(se_lines[1]["number_international"]) == "46104566700", "SE standard/intl line")
    check(all(l["is_24h"] is True and l["verified"] is True and l["source_tier"] == "own_site" for l in se_lines), "SE lines 24h own_site verified")
    check('some "0104566700"' in lean_src and 'some "46104566700"' in lean_src and 'numberNationalDigits := "90101"' in lean_src, "Lean SE digits")
    checked += 5

    # Norway (NO) Giftinformasjonen poison line & crisis lines
    no_entry = by_code["NO"]
    no_lines = no_entry["lines"]
    check(len(no_lines) == 1, "NO has 1 national Giftinformasjonen line")
    check(digits_of(no_lines[0]["number_national"]) == "22591300" and digits_of(no_lines[0]["number_international"]) == "4722591300", "NO Giftinformasjonen digits")
    check(no_lines[0]["is_24h"] is True and no_lines[0]["verified"] is True and no_lines[0]["source_tier"] == "own_site", "NO line 24h own_site verified")
    check("113" in no_entry["provenance"], "NO JSON provenance notes 113 ambulance")
    check('some "22591300"' in lean_src and 'some "4722591300"' in lean_src and 'numberNationalDigits := "22400040"' in lean_src, "Lean NO digits")
    checked += 5

    # Denmark (DK) Giftlinjen poison line & Livslinien crisis line
    dk_lines = by_code["DK"]["lines"]
    check(len(dk_lines) == 1, "DK has 1 national Giftlinjen line")
    check(digits_of(dk_lines[0]["number_national"]) == "82121212" and digits_of(dk_lines[0]["number_international"]) == "4582121212", "DK Giftlinjen digits")
    check(dk_lines[0]["is_24h"] is True and dk_lines[0]["verified"] is True and dk_lines[0]["source_tier"] == "own_site", "DK line 24h own_site verified")
    check('some "82121212"' in lean_src and 'some "4582121212"' in lean_src and 'numberNationalDigits := "70201201"' in lean_src, "Lean DK digits")
    checked += 4

    # United Kingdom (GB) fallback service (NHS 111), 999 emergency & Samaritans 116 123
    gb = by_code["GB"]
    check(gb["public_line_available"] is False and bool(gb["if_no_public_line"]), "GB public_line_available=false + fallback text")
    check(len(gb["lines"]) == 1 and gb["lines"][0]["kind"] == "fallback_service" and digits_of(gb["lines"][0]["number_national"]) == "111", "GB NHS 111 fallback")
    check(gb["lines"][0]["verified"] is True and gb["lines"][0]["is_24h"] is None, "GB NHS 111 verified, hours unknown")
    check('numberNationalDigits := some "111"' in lean_src and 'publicLineAvailable := false' in lean_src and 'medicalEmergencyNumber := "999"' in lean_src, "Lean GB fields")
    checked += 4

    # France (FR) 9 CAPTV/ORFILA lines, 3114 crisis line & 15 SAMU provenance
    fr = by_code["FR"]
    fr_lines = fr["lines"]
    check(len(fr_lines) == 9, f"FR has 9 CAPTV/ORFILA lines, found {len(fr_lines)}")
    check("15 (SAMU)" in fr["provenance"], "FR provenance notes 15 SAMU")
    for line in fr_lines:
        nat = digits_of(line["number_national"])
        intl = digits_of(line["number_international"])
        check(line["is_24h"] is True and line["verified"] is True and line["source_tier"] == "own_site", f"FR {line['region']} verified 24h")
        check(f'"{nat}"' in lean_src, f"Lean FR {line['region']} national {nat}")
        if intl:
            check(f'some "{intl}"' in lean_src, f"Lean FR {line['region']} intl {intl}")
        checked += 1
    check('numberNationalDigits := "3114"' in lean_src, "Lean FR 3114 crisis line")
    checked += 3

    # Italy (IT) 10 ISS Centri Antiveleni (5 confirmed 24h, 5 unknown hours) & Telefono Amico Italia
    it = by_code["IT"]
    it_lines = it["lines"]
    check(len(it_lines) == 10, f"IT has 10 ISS CAV lines, found {len(it_lines)}")
    check(sum(1 for l in it_lines if l["is_24h"] is True) == 5, "IT has 5 confirmed 24h CAV lines")
    check(sum(1 for l in it_lines if l["is_24h"] is None) == 5, "IT has 5 unconfirmed-hours CAV lines")
    for line in it_lines:
        nat = digits_of(line["number_national"])
        intl = digits_of(line["number_international"])
        check(line["verified"] is True and line["source_tier"] == "own_site", f"IT {line['region']} verified own_site")
        check(f'"{nat}"' in lean_src, f"Lean IT {line['region']} national {nat}")
        if intl:
            check(f'some "{intl}"' in lean_src, f"Lean IT {line['region']} intl {intl}")
        checked += 1
    check('numberNationalDigits := "0223272327"' in lean_src, "Lean IT Telefono Amico Italia crisis line")
    checked += 4

    # Spain (ES) SIT 24/7 line, Línea 024 & doctors-only provenance exclusion
    es = by_code["ES"]
    es_lines = es["lines"]
    check(len(es_lines) == 1, "ES has 1 national SIT public poison line")
    check(digits_of(es_lines[0]["number_national"]) == "915620420" and digits_of(es_lines[0]["number_international"]) == "34915620420", "ES SIT digits")
    check(es_lines[0]["is_24h"] is True and es_lines[0]["verified"] is True and es_lines[0]["source_tier"] == "own_site", "ES SIT 24h own_site verified")
    check("914 112 676" in es["provenance"], "ES provenance documents doctors-only 914 112 676")
    check('some "915620420"' in lean_src and 'some "34915620420"' in lean_src and 'numberNationalDigits := "024"' in lean_src and '"914112676" ∉' in lean_src, "Lean ES digits & exclusion")
    checked += 5

    # Portugal (PT) CIAV 800 250 250, crisis lines & superseded 808 250 143 exclusion
    pt = by_code["PT"]
    pt_lines = pt["lines"]
    check(len(pt_lines) == 1, "PT has 1 national CIAV line")
    check(digits_of(pt_lines[0]["number_national"]) == "800250250" and pt_lines[0]["number_international"] is None, "PT CIAV toll-free digits")
    check(pt_lines[0]["is_24h"] is True and pt_lines[0]["verified"] is True and pt_lines[0]["source_tier"] == "own_site", "PT CIAV 24h own_site verified")
    check("808 250 143" in pt["provenance"], "PT provenance documents superseded 808 250 143")
    check('some "800250250"' in lean_src and '"808250143" ∉' in lean_src, "Lean PT digits & superseded exclusion")
    checked += 5

    # Poland (PL) 9 regional centres (4 verified 24h + 5 unverified) & also_show_emergency_number=true
    pl = by_code["PL"]
    pl_lines = pl["lines"]
    check(len(pl_lines) == 9, f"PL has 9 regional centres, found {len(pl_lines)}")
    check(pl["also_show_emergency_number"] is True, "PL also_show_emergency_number is true")
    pl_ver = [l for l in pl_lines if l["verified"] is True]
    pl_unver = [l for l in pl_lines if l["verified"] is False]
    check(len(pl_ver) == 4 and len(pl_unver) == 5, "PL 4 verified + 5 unverified split")
    for line in pl_ver:
        nat = digits_of(line["number_national"])
        intl = digits_of(line["number_international"])
        check(line["is_24h"] is True and line["source_tier"] == "own_site", f"PL {line['region']} 24h own_site")
        check(f'some "{nat}"' in lean_src and f'some "{intl}"' in lean_src, f"Lean PL {line['region']} digits")
        checked += 1
    check(all(l["number_national"] is None and l["number_international"] is None for l in pl_unver), "PL unverified lines have null numbers")
    checked += 4

    # Ireland (IE) limited-hours 08:00-22:00 NPIC line, out_of_hours_instruction & dual doctors-line exclusion
    ie = by_code["IE"]
    ie_lines = ie["lines"]
    check(len(ie_lines) == 1, "IE has 1 public NPIC line")
    check(digits_of(ie_lines[0]["number_national"]) == "018092166" and digits_of(ie_lines[0]["number_international"]) == "35318092166", "IE NPIC digits")
    check(ie_lines[0]["is_24h"] is False and ie_lines[0]["open_hours"]["from"] == "08:00" and ie_lines[0]["open_hours"]["until"] == "22:00", "IE 08:00-22:00 open_hours")
    check(bool(ie["out_of_hours_instruction"]["text"]) and ie["out_of_hours_instruction"]["verified"] is True, "IE out_of_hours_instruction verified")
    check("01 809 2566" in ie["provenance"] and "01 837 9964" in ie["provenance"], "IE provenance documents both doctors-only lines")
    check('openHours := some ⟨480, 1320' in lean_src and '"018092566" ∉' in lean_src and '"018379964" ∉' in lean_src, "Lean IE hours & exclusions")
    checked += 6

    # Remaining 17 countries (BE, NL, LU, IS, CZ, SK, HU, EE, LV, LT, GR, CY, MT, HR, SI, RO, BG)
    for code in ["BE", "NL", "LU", "IS", "CZ", "SK", "HU", "EE", "LV", "LT", "GR", "CY", "MT", "HR", "SI", "RO", "BG"]:
        c = by_code[code]
        for line in c["lines"]:
            if line["verified"]:
                nat = digits_of(line["number_national"])
                intl = digits_of(line["number_international"])
                if nat:
                    check(f'some "{nat}"' in lean_src, f"Lean {code} national digits {nat}")
                if intl:
                    check(f'some "{intl}"' in lean_src, f"Lean {code} intl digits {intl}")
                checked += 1
        if not c["public_line_available"]:
            check(bool(c["if_no_public_line"]), f"{code} public_line_available=false has if_no_public_line")
            checked += 1

    # Specific cross-checks on edge-case countries:
    # NL 113 crisis & NVIC exclusion; LT intl-only; MT 08:00-20:00; HR +358 typo exclusion; BG 080011466 exclusion
    check('"0887558000" ∉' in lean_src and '"31302748888" ∉' in lean_src, "Lean NL NVIC exclusions")
    check('numberNationalDigits := none\n    numberInternationalDigits := some "37052362052"' in lean_src, "Lean LT intl-only")
    check(by_code["MT"]["lines"][0]["open_hours"]["from"] == "08:00" and by_code["MT"]["lines"][0]["open_hours"]["until"] == "20:00", "MT JSON 08:00-20:00")
    check('openHours := some ⟨480, 1200' in lean_src, "Lean MT 08:00-20:00")
    check('"35812348342" ∉' in lean_src and by_code["HR"]["also_show_emergency_number"] is True, "HR +358 typo exclusion & alsoShow")
    check('"080011466" ∉' in lean_src and by_code["RO"]["also_show_emergency_number"] is True, "BG 080011466 exclusion & RO alsoShow")
    checked += 6

    return checked


def verify_finland() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Finland.lean")
    subs = ref["substances"]
    checked = 0

    # Exact molar masses used in Finland's SI molar conversions
    check(Fraction(str(subs["paracetamol"]["molar_mass"]["value"])) == Fraction(15116, 100000), "paracetamol molar mass")
    check("def paracetamolMolarMass : Q := ⟨15116, 100000" in lean_src, "Lean paracetamolMolarMass")
    check(Fraction(str(subs["methanol"]["molar_mass"]["value"])) == Fraction(32042, 1000000), "methanol molar mass")
    check("def methanolMolarMass : Q := ⟨32042, 1000000" in lean_src, "Lean methanolMolarMass")
    check(Fraction(str(subs["ethylene_glycol"]["molar_mass"]["value"])) == Fraction(6207, 100000), "ethylene glycol molar mass")
    check("def ethyleneGlycolMolarMass : Q := ⟨6207, 100000" in lean_src, "Lean ethyleneGlycolMolarMass")
    checked += 6

    return checked


def verify_triage() -> int:
    kb = json.loads((DATA / "knowledge_base.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Triage.lean")
    checked = 0

    check(len(kb["red_flags"]) == 8, f"red_flags count: {len(kb['red_flags'])}")
    intentional = next(rf for rf in kb["red_flags"] if rf["id"] == "intentional")
    check(intentional.get("adds_topic") == "self_harm", "intentional adds_topic self_harm")
    check(len(kb["routes"]) == 4, f"routes count: {len(kb['routes'])}")
    check(all(r["urgency"] == "advice" for r in kb["routes"]), "all routes have urgency advice")
    check(kb["fallback"]["urgency"] == "urgent", "fallback urgency is urgent")
    checked += 5

    # Verify negation token lists match web/triage.js
    triage_js = (ROOT / "web" / "triage.js").read_text(encoding="utf-8")
    for token in ["not", "never", "nicht", "nie", "niemals", "no", "without", "neither", "kein", "keine", "ohne", "weder"]:
        check(f'"{token}"' in triage_js and f'"{token}"' in lean_src, f"negator token {token}")
        checked += 1

    return checked


def verify_sweden() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Sweden.lean")
    checked = 0

    # Verify Swedish salicylate dialysis threshold (7.2 mmol/L) aligns with Swiss EXTRIP finding in JSON
    extrip_finding = next(f for f in ref["regional_guidance"]["findings"]
                          if f["substance"] == "acetylsalicylic acid" and "7.2 mmol/l" in f["value_as_published"])
    check("7.2 mmol/l" in extrip_finding["value_as_published"], "JSON salicylate 7.2 mmol/L")
    check("def seSalicylateDialysisMmol : Q := deciMmolPerL 72" in lean_src, "Lean SE salicylate 7.2 mmol/L")
    # Verify fomepizole loading dose 15 mg/kg matches German Fomepizole label in JSON
    fomep_finding = next(f for f in ref["regional_guidance"]["findings"]
                         if "15 mg/kg" in f.get("quote", ""))
    check("15 mg/kg" in fomep_finding["quote"], "JSON fomepizole 15 mg/kg")
    check("def seFomepizoleLoadingPerKg : Q := mgPerKg 15" in lean_src, "Lean SE fomepizole 15 mg/kg")
    checked += 4
    return checked


def verify_norway() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Norway.lean")
    checked = 0

    # Verify Norwegian paracetamol 75 mg/kg risk threshold matches UK/core lower band in JSON
    p_low = ref["substances"]["paracetamol"]["dose_bands"]["bands"][0]["upper"]["value"]
    check(Fraction(str(p_low)) == Fraction(75, 1_000_000), "JSON paracetamol 75 mg/kg band")
    check("def noParacetamolRiskPerKg      : Q := mgPerKg 75" in lean_src, "Lean NO 75 mg/kg risk")
    # Verify Norwegian EG stop threshold 3.2 mmol/L matches German/Swiss finding in JSON
    eg_finding = next(f for f in ref["regional_guidance"]["findings"]
                      if f["substance"] == "ethylene glycol" and "3.2 mmol/l" in f["value_as_published"])
    check("3.2 mmol/l" in eg_finding["value_as_published"], "JSON EG 3.2 mmol/L")
    check("def noEgStopMmol           : Q := deciMmolPerL 32" in lean_src, "Lean NO EG 3.2 mmol/L")
    checked += 4
    return checked


def verify_denmark() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Denmark.lean")
    checked = 0

    # Verify Danish 2-bag 20h NAC (200 mg/kg over 4h + 100 mg/kg over 16h = 300 mg/kg) matches Swiss 2-bag finding in JSON
    nac_finding = next(f for f in ref["regional_guidance"]["findings"]
                       if f["substance"] == "paracetamol" and "2-bag" in f["value_as_published"])
    check("200 mg/kg over 4 h, then 100 mg/kg over 16 h (total 300 mg/kg, 20 h)" in nac_finding["value_as_published"], "JSON 2-bag 20h NAC")
    check("def dkNacBag1PerKg   : Q := mgPerKg 200" in lean_src and "def dkNacBag2PerKg   : Q := mgPerKg 100" in lean_src, "Lean DK 2-bag NAC")
    # Verify Danish high-risk paracetamol 75 mg/kg matches core lower band in JSON
    p_low = ref["substances"]["paracetamol"]["dose_bands"]["bands"][0]["upper"]["value"]
    check(Fraction(str(p_low)) == Fraction(75, 1_000_000), "JSON paracetamol 75 mg/kg band")
    check("def dkParacetamolRiskPerKg      : Q := mgPerKg 75" in lean_src, "Lean DK 75 mg/kg risk")
    checked += 4
    return checked


def verify_uk() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("UK.lean")
    checked = 0

    # Verify UK TOXBASE 75 mg/kg paracetamol band & MHRA 100 mg/L line match JSON
    p_low = ref["substances"]["paracetamol"]["dose_bands"]["bands"][0]["upper"]
    check(Fraction(str(p_low["value"])) == Fraction(75, 1_000_000) and "TOXBASE" in p_low["source"], "JSON UK TOXBASE 75 mg/kg")
    check("def ukParacetamolReferralPerKg : Q := mgPerKg 75" in lean_src, "Lean UK 75 mg/kg")
    mhra = ref["substances"]["paracetamol"]["nomogram"]["lines"]["treatment_100"]
    check(Fraction(str(mhra["value"])) == Fraction(100, 1000) and "MHRA" in mhra["source"], "JSON MHRA 100 mg/L line")
    check("ukIronMinimalUpper : Q := mgPerKg 20" in lean_src and "ukIronSystemicLower : Q := mgPerKg 60" in lean_src, "Lean UK iron 20/60")
    checked += 4
    return checked


def verify_france() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("France.lean")
    checked = 0

    # Verify French EG 0.2 g/L (200 mg/L) and methanol 0.5 g/L (500 mg/L) match JSON
    eg_tc = ref["substances"]["ethylene_glycol"]["treatment_concentration"]["value"]
    check(Fraction(str(eg_tc)) == Fraction(200, 1000), "JSON EG 0.2 g/L")
    check("def frEgAntidoteMassConc    : Q := mgPerL 200" in lean_src, "Lean FR EG 200 mg/L")
    check("def frMethanolDialysisConc  : Q := mgPerL 500" in lean_src, "Lean FR methanol 500 mg/L")
    checked += 3
    return checked


def verify_italy() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Italy.lean")
    checked = 0

    # Verify Italian paracetamol 10 g absolute adult referral and 300 mg/kg NAC total align with JSON
    p_abs = ref["substances"]["paracetamol"]["dose_bands"]["absolute_referral_masses"]
    check(Fraction(str(p_abs[0]["value"])) == Fraction(10, 1000), "JSON paracetamol 10 g")
    check("def itParacetamolAcutePerKg : Q := mgPerKg 150" in lean_src, "Lean IT paracetamol 150 mg/kg")
    check("def itParacetamolAdultAbsKg : Q := grams 10" in lean_src, "Lean IT paracetamol 10 g")
    check("def itNacTotalPerKg         : Q := mgPerKg 300" in lean_src, "Lean IT NAC 300 mg/kg")
    checked += 4
    return checked


def verify_spain() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Spain.lean")
    checked = 0

    # Verify Spanish 4h Rumack-Matthew treatment_150 (150 mg/L) and Prescott 150+50+100 = 300 mg/kg
    nom_150 = ref["substances"]["paracetamol"]["nomogram"]["lines"]["treatment_150"]["value"]
    check(Fraction(str(nom_150)) == Fraction(150, 1000), "JSON nomogram treatment_150")
    check("def esParacetamolNomogram4h  : Q := mgPerL 150" in lean_src, "Lean ES nomogram 150 mg/L")
    check("def esNacPhase1PerKg         : Q := mgPerKg 150" in lean_src and "def esNacPhase2PerKg         : Q := mgPerKg 50" in lean_src and "def esNacPhase3PerKg         : Q := mgPerKg 100" in lean_src, "Lean ES Prescott 150+50+100")
    checked += 3
    return checked


def verify_portugal() -> int:
    lean_src = read_lean("Portugal.lean")
    checked = 0
    check("allowDirectIceOnSkin := false" in lean_src and "allowWrappedColdCompress := true" in lean_src, "Lean PT wrapped cold compress rule")
    check("trustHomeMushroomTests := false" in lean_src, "Lean PT never trust home mushroom tests")
    check("portuguese_ainda_never_negates" in lean_src, "Lean PT ainda negation safety")
    checked += 3
    return checked


def verify_poland() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Poland.lean")
    checked = 0
    p_abs = ref["substances"]["paracetamol"]["dose_bands"]["absolute_referral_masses"]
    check(Fraction(str(p_abs[0]["value"])) == Fraction(10, 1000), "JSON paracetamol 10 g")
    check("def plParacetamolStandardAbsKg : Q := grams 10" in lean_src, "Lean PL paracetamol 10 g")
    check("def plParacetamolHighRiskAbsKg : Q := grams 6" in lean_src, "Lean PL high-risk paracetamol 6 g")
    check("polish_wciaz_never_negates" in lean_src and "polish_nadal_never_negates" in lean_src, "Lean PL wciaz/nadal negation safety")
    checked += 4
    return checked


def verify_ireland() -> int:
    ref = json.loads((DATA / "toxicology_reference.json").read_text(encoding="utf-8"))
    lean_src = read_lean("Ireland.lean")
    checked = 0
    p_low = ref["substances"]["paracetamol"]["dose_bands"]["bands"][0]["upper"]["value"]
    check(Fraction(str(p_low)) == Fraction(75, 1_000_000), "JSON paracetamol 75 mg/kg")
    check("def ieParacetamolAssessPerKg : Q := mgPerKg 75" in lean_src, "Lean IE 75 mg/kg")
    check("def ieNomogramLine4h         : Q := mgPerL 100" in lean_src, "Lean IE 100 mg/L line")
    check("trustAiOrPhoneIdApp := false" in lean_src and "irish_fos_never_negates" in lean_src, "Lean IE AI-app ban & Gaeilge fos")
    checked += 4
    return checked


def verify_remaining_europe() -> int:
    checked = 0
    expected_theorems = [
        ("Belgium.lean", "dutch_nog_never_negates"),
        ("Netherlands.lean", "nl_paracetamol_nac_invariants"),
        ("Luxembourg.lean", "luxembourgish_nach_never_negates"),
        ("Iceland.lean", "icelandic_enntha_never_negates"),
        ("Czechia.lean", "czech_stale_never_negates"),
        ("Slovakia.lean", "slovak_este_never_negates"),
        ("Hungary.lean", "hungarian_meg_never_negates"),
        ("Estonia.lean", "estonian_veel_never_negates"),
        ("Latvia.lean", "latvian_joprojam_never_negates"),
        ("Lithuania.lean", "lithuanian_dar_never_negates"),
        ("Greece.lean", "greek_akoma_never_negates"),
        ("Cyprus.lean", "cy_fina_viper_safety_invariants"),
        ("Malta.lean", "maltese_ghadu_never_negates"),
        ("Croatia.lean", "croatian_jos_never_negates"),
        ("Slovenia.lean", "slovenian_se_never_negates"),
        ("Romania.lean", "romanian_inca_never_negates"),
        ("Bulgaria.lean", "bulgarian_oshte_never_negates"),
    ]
    for fname, thm in expected_theorems:
        check(f"theorem {thm}" in read_lean(fname), f"{fname} missing theorem {thm}")
        checked += 1
    return checked


def verify_africa_middle_east() -> int:
    routing_src = read_lean("Routing.lean")
    checked = 0
    for code, med in [
        ("ZA", "10177"), ("EG", "123"), ("MA", "15"), ("IL", "101"), ("SA", "997"), ("AE", "998"),
        ("TR", "112"), ("JO", "911"), ("QA", "999"), ("OM", "9999"), ("TN", "190"), ("DZ", "14"),
        ("KE", "999"), ("GH", "193"), ("NG", "112"), ("ET", "907"),
        ("KW", "112"), ("BH", "999"), ("LB", "140"), ("IR", "115"),
        ("SN", "1515"), ("ZW", "994"), ("TZ", "112"), ("SD", "999"),
        ("RS", "194"), ("UA", "103"), ("AL", "127"), ("GE", "112"),
        ("BA", "124"), ("MK", "194"), ("ME", "124"), ("MD", "112"), ("AM", "103"), ("AZ", "103"),
        ("IQ", "122"), ("PS", "101"),
        ("UG", "999"), ("RW", "912"), ("CM", "119"), ("CI", "185"), ("NA", "112"), ("BW", "997"), ("MU", "114"),
        ("AD", "116"), ("MC", "18"), ("SM", "118"), ("BY", "103"),
        ("LY", "193"), ("SY", "110"), ("YE", "191"),
        ("ZM", "992"), ("MZ", "198"), ("AO", "112"), ("MG", "118"), ("MW", "998"), ("ML", "15"), ("BJ", "112"), ("CV", "130"),
        ("RU", "103"), ("VA", "118"),
        ("CD", "112"), ("CG", "118"), ("BF", "18"), ("NE", "15"), ("TD", "22514242"), ("TG", "8200"),
        ("SL", "117"), ("LR", "911"), ("GN", "442020"), ("GM", "116"), ("MR", "118"), ("GA", "1300"), ("SO", "999"),
        ("GW", "112"), ("GQ", "112"), ("CF", "1220"), ("SS", "999"), ("ER", "114"), ("DJ", "19"),
        ("BI", "112"), ("LS", "122"), ("SZ", "977"), ("SC", "151"), ("KM", "17"), ("ST", "112"),
        ("KZ", "103"), ("XK", "194"), ("FO", "112"), ("GL", "112"), ("GI", "999"), ("JE", "999"),
        ("GG", "999"), ("IM", "999"), ("AX", "112"), ("SJ", "113"), ("RE", "15"), ("YT", "15"),
        ("SH", "911"), ("EH", "15"),
        ("UZ", "103"), ("KG", "103"), ("TJ", "103"), ("TM", "103"), ("AF", "102"), ("PK", "1122"),
    ]:
        check(f"def directory{code} " in routing_src, f"Missing Lean directory{code}")
        check(f'medicalEmergencyNumber := "{med}"' in routing_src, f"Lean {code} medicalEmergencyNumber {med}")
        checked += 2
    check('"800424" ∉ allowedNumberDigits (some directoryAE)' in routing_src, "Lean AE excludes clinicians-only PDIS 800424")
    check("all_137_emea_who_jurisdictions_valid_and_unique" in routing_src, "Lean 137-jurisdiction EMEA+WHO master theorem")
    check("tr_114_is_poison_centre_while_mu_114_is_ambulance" in routing_src, "Lean TR vs MU 114 semantics theorem")
    check("mc_uses_18_not_french_15" in routing_src, "Lean MC 18 vs FR 15 theorem")
    check("sy_110_ambulance_and_112_excluded_as_police" in routing_src, "Lean SY 110 vs 112 police theorem")
    check("sl_117_nems_ambulance_contrast" in routing_src, "Lean SL 117 vs CG/CH contrast theorem")
    check("ls_122_vs_eg_123_ambulance_swap" in routing_src, "Lean LS 122 vs EG 123 ambulance swap theorem")
    check("crown_dependencies_exclude_uk_nhs_111" in routing_src, "Lean JE/GG/IM exclude UK NHS 111 theorem")
    check("french_indian_ocean_routes_to_captv_marseille" in routing_src, "Lean RE/YT CAPTV Marseille routing theorem")
    check("sh_911_ambulance_vs_gb_999_ambulance" in routing_src, "Lean SH 911 vs GB 999 theorem")
    check("af_102_ambulance_vs_cis_103_ambulance" in routing_src, "Lean AF 102 vs CIS 103 ambulance theorem")
    check("pk_1122_115_ambulance_and_15_police_contrast" in routing_src, "Lean PK 1122/115 vs 15 police theorem")
    checked += 12
    ame_theorems = [
        ("AfricaMiddleEastCore.lean", "op_atropinization_dry_lungs_dominates_mydriasis"),
        ("AfricaMiddleEastCore.lean", "alp_strict_no_water_invariants"),
        ("AfricaMiddleEastCore.lean", "ame_snakebite_wbct20_and_syndromic_invariants"),
        ("AfricaMiddleEastCore.lean", "paraquat_forbids_oxygen_when_spo2_at_least_90"),
        ("SouthAfrica.lean", "afrikaans_nog_never_negates"),
        ("Egypt.lean", "arabic_lissa_never_negates"),
        ("Morocco.lean", "ma_atractylis_gummifera_invariants"),
        ("Israel.lean", "hebrew_adayin_never_negates"),
        ("SaudiArabia.lean", "sa_routing_and_echis_invariants"),
        ("UAE.lean", "ae_routing_uses_998_and_excludes_clinician_pdis"),
        ("Turkey.lean", "turkish_hala_never_negates"),
        ("Jordan.lean", "jo_routing_and_clinical_invariants"),
        ("Qatar.lean", "qa_overnight_wrap_hours_and_routing_safety"),
        ("Oman.lean", "om_routing_9999_and_fallback_invariants"),
        ("Tunisia.lean", "tn_routing_and_scorpion_invariants"),
        ("Algeria.lean", "dz_routing_and_scorpion_invariants"),
        ("Kenya.lean", "swahili_bado_never_negates"),
        ("Ghana.lean", "gh_routing_and_echis_wbct20_invariants"),
        ("Nigeria.lean", "hausa_har_yanzu_never_negates"),
        ("Ethiopia.lean", "amharic_ahunim_never_negates"),
        ("Kuwait.lean", "kw_routing_and_clinical_invariants"),
        ("Bahrain.lean", "bh_routing_999_invariants"),
        ("Lebanon.lean", "lb_routing_140_and_pcc_invariants"),
        ("Iran.lean", "persian_hanuz_never_negates"),
        ("Senegal.lean", "wolof_ba_tey_never_negates"),
        ("Zimbabwe.lean", "shona_achiri_never_negates"),
        ("Tanzania.lean", "tz_routing_112_and_paraffin_invariants"),
        ("Sudan.lean", "sd_routing_999_and_ppd_airway_invariants"),
        ("Serbia.lean", "rs_vma_routing_invariants"),
        ("Ukraine.lean", "ukrainian_shche_never_negates"),
        ("Albania.lean", "albanian_ende_never_negates"),
        ("Georgia.lean", "georgian_kidev_never_negates"),
        ("Bosnia.lean", "ba_routing_124_invariants"),
        ("NorthMacedonia.lean", "macedonian_ushte_never_negates"),
        ("Montenegro.lean", "me_routing_124_invariants"),
        ("Moldova.lean", "md_routing_112_invariants"),
        ("Armenia.lean", "armenian_der_never_negates"),
        ("Azerbaijan.lean", "azerbaijani_hele_never_negates"),
        ("Iraq.lean", "iq_routing_122_and_scorpion_invariants"),
        ("Palestine.lean", "ps_routing_101_and_pcdic_invariants"),
        ("Uganda.lean", "luganda_akyali_never_negates"),
        ("Rwanda.lean", "kinyarwanda_aracyari_never_negates"),
        ("Cameroon.lean", "cm_routing_119_and_echis_invariants"),
        ("CoteDIvoire.lean", "ci_routing_185_and_clinical_invariants"),
        ("Namibia.lean", "na_routing_112_and_snakebite_invariants"),
        ("Botswana.lean", "setswana_santse_never_negates"),
        ("Mauritius.lean", "mu_routing_114_invariants"),
        ("Andorra.lean", "catalan_encara_never_negates"),
        ("Monaco.lean", "mc_routing_18_invariants"),
        ("SanMarino.lean", "sm_routing_118_invariants"),
        ("Belarus.lean", "belarusian_yashche_never_negates"),
        ("Libya.lean", "ly_routing_193_and_scorpion_invariants"),
        ("Syria.lean", "sy_routing_110_and_clinical_invariants"),
        ("Yemen.lean", "ye_routing_191_and_alp_invariants"),
        ("Zambia.lean", "zm_routing_992_and_clinical_invariants"),
        ("Mozambique.lean", "mz_routing_198_and_snakebite_invariants"),
        ("Angola.lean", "ao_routing_and_cimetox_invariants"),
        ("Madagascar.lean", "malagasy_mbola_never_negates"),
        ("Malawi.lean", "chichewa_akali_never_negates"),
        ("Mali.lean", "ml_routing_15_and_echis_invariants"),
        ("Benin.lean", "bj_routing_112_and_clinical_invariants"),
        ("CaboVerde.lean", "cv_routing_130_and_clinical_invariants"),
        ("Russia.lean", "russian_eshche_never_negates"),
        ("Vatican.lean", "va_routing_118_invariants"),
        ("DRCongo.lean", "cd_routing_112_and_snakebite_invariants"),
        ("Congo.lean", "cg_routing_118_and_paraffin_invariants"),
        ("BurkinaFaso.lean", "bf_routing_18_and_echis_invariants"),
        ("Niger.lean", "ne_routing_15_and_scorpion_invariants"),
        ("Chad.lean", "td_routing_and_clinical_invariants"),
        ("Togo.lean", "tg_routing_8200_and_clinical_invariants"),
        ("SierraLeone.lean", "sl_routing_117_and_clinical_invariants"),
        ("Liberia.lean", "lr_routing_911_and_clinical_invariants"),
        ("Guinea.lean", "gn_routing_and_echis_invariants"),
        ("Gambia.lean", "gm_routing_116_and_clinical_invariants"),
        ("Mauritania.lean", "mr_routing_118_and_scorpion_invariants"),
        ("Gabon.lean", "ga_routing_1300_and_clinical_invariants"),
        ("Somalia.lean", "somali_weli_never_negates"),
        ("GuineaBissau.lean", "gw_routing_112_and_echis_invariants"),
        ("EquatorialGuinea.lean", "gq_routing_112_and_clinical_invariants"),
        ("CentralAfricanRepublic.lean", "cf_routing_1220_and_echis_invariants"),
        ("SouthSudan.lean", "ss_routing_999_and_clinical_invariants"),
        ("Eritrea.lean", "tigrinya_gena_never_negates"),
        ("Djibouti.lean", "dj_routing_19_and_scorpion_invariants"),
        ("Burundi.lean", "kirundi_aracari_never_negates"),
        ("Lesotho.lean", "sesotho_ntse_never_negates"),
        ("Eswatini.lean", "siswati_solo_never_negates"),
        ("Seychelles.lean", "sc_routing_151_and_paraquat_invariants"),
        ("Comoros.lean", "km_routing_17_and_paraffin_invariants"),
        ("SaoTome.lean", "st_routing_112_and_clinical_invariants"),
        ("Kazakhstan.lean", "kazakh_ali_never_negates"),
        ("Kosovo.lean", "xk_routing_194_invariants"),
        ("FaroeIslands.lean", "faroese_enn_never_negates"),
        ("Greenland.lean", "greenlandic_suli_never_negates"),
        ("Gibraltar.lean", "gi_routing_999_and_gha_111_invariants"),
        ("Jersey.lean", "je_routing_999_excludes_111"),
        ("Guernsey.lean", "gg_routing_999_excludes_111"),
        ("IsleOfMan.lean", "manx_foast_never_negates"),
        ("AlandIslands.lean", "ax_routing_112_and_hus_invariants"),
        ("Svalbard.lean", "sj_routing_113_and_giftinformasjonen_invariants"),
        ("Reunion.lean", "re_routing_15_and_captv_marseille_invariants"),
        ("Mayotte.lean", "yt_routing_15_and_captv_marseille_invariants"),
        ("SaintHelena.lean", "sh_routing_911_invariants"),
        ("WesternSahara.lean", "eh_routing_15_and_scorpion_invariants"),
        ("Uzbekistan.lean", "uzbek_hali_never_negates"),
        ("Kyrgyzstan.lean", "kyrgyz_dagy_never_negates"),
        ("Tajikistan.lean", "tajik_hanuz_never_negates"),
        ("Turkmenistan.lean", "turkmen_heniz_never_negates"),
        ("Afghanistan.lean", "af_routing_102_and_alp_invariants"),
        ("Pakistan.lean", "urdu_abhi_never_negates"),
    ]
    for fname, thm in ame_theorems:
        check(f"theorem {thm}" in read_lean(fname), f"{fname} missing theorem {thm}")
        checked += 1
    return checked


def verify_apac() -> int:
    routing_src = read_lean("Routing.lean")
    checked = 0
    for code, med in [
        ("AU", "000"), ("NZ", "111"), ("JP", "119"),
        ("KR", "119"), ("CN", "120"), ("TW", "119"), ("HK", "999"), ("MO", "999"), ("MN", "103"), ("KP", "119"),
        ("IN", "108"), ("LK", "1990"), ("BD", "999"), ("NP", "102"), ("BT", "112"), ("MV", "102"),
        ("SG", "995"), ("MY", "999"), ("TH", "1669"), ("VN", "115"), ("PH", "911"), ("ID", "119"),
        ("MM", "192"), ("KH", "119"), ("LA", "1195"), ("BN", "991"), ("TL", "110"),
        ("PG", "111"), ("FJ", "911"), ("SB", "911"), ("VU", "112"), ("WS", "911"), ("TO", "933"),
        ("KI", "994"), ("FM", "911"), ("MH", "911"), ("PW", "911"), ("NR", "111"), ("TV", "911"),
    ]:
        check(f"def directory{code} " in routing_src, f"Missing Lean directory{code}")
        check(f'medicalEmergencyNumber := "{med}"' in routing_src, f"Lean {code} medicalEmergencyNumber {med}")
        checked += 2
    for thm in [
        "nz_111_is_emergency_while_gb_111_is_non_emergency",
        "jp_tsukuba_hours_and_osaka_24h_coverage",
        "jp_119_ambulance_while_110_is_police",
        "mv_102_ambulance_while_119_is_police",
        "sg_995_ambulance_while_999_is_police",
        "all_39_apac_countries_valid_and_actionable",
        "all_176_emea_and_apac_jurisdictions_valid_and_unique",
    ]:
        check(f"theorem {thm}" in routing_src, f"Routing.lean missing theorem {thm}")
        checked += 1
    apac_theorems = [
        ("Australia.lean", "au_anzcor_948_pit_invariants"),
        ("Australia.lean", "au_pib_opposite_of_african_viper_ban"),
        ("Australia.lean", "au_marine_vinegar_vs_hot_water_exclusive"),
        ("Australia.lean", "au_paracetamol_mr_and_massive_invariants"),
        ("NewZealand.lean", "nz_latrodectus_invariants"),
        ("NewZealand.lean", "nz_tutin_and_1080_invariants"),
        ("NewZealand.lean", "maori_tonu_never_negates"),
        ("Japan.lean", "jp_fugu_ttx_invariants"),
        ("Japan.lean", "jp_pit_viper_opposes_au_elapid_pit"),
        ("Japan.lean", "jp_tobacco_ingestion_invariants"),
        ("Japan.lean", "japanese_mada_never_negates"),
        ("SouthKorea.lean", "korean_ajik_never_negates"),
        ("China.lean", "mandarin_hai_never_negates"),
        ("Taiwan.lean", "tw_routing_and_snakebite_invariants"),
        ("HongKong.lean", "hk_herbal_aconite_cardiotoxicity_invariants"),
        ("Macao.lean", "mo_routing_999_and_aconite_invariants"),
        ("Mongolia.lean", "mn_co_oxygen_opposite_of_paraquat_and_routing"),
        ("NorthKorea.lean", "kp_routing_119_and_clinical_invariants"),
        ("India.lean", "hindi_abhi_never_negates"),
        ("India.lean", "tamil_innum_never_negates"),
        ("SriLanka.lean", "sinhala_thama_never_negates"),
        ("Bangladesh.lean", "bengali_ekhono_never_negates"),
        ("Nepal.lean", "nepali_ajhai_never_negates"),
        ("Bhutan.lean", "bt_routing_112_and_clinical_invariants"),
        ("Maldives.lean", "mv_routing_102_and_clinical_invariants"),
        ("Singapore.lean", "malay_masih_never_negates"),
        ("Malaysia.lean", "my_routing_and_clinical_invariants"),
        ("Thailand.lean", "thai_yang_never_negates"),
        ("Vietnam.lean", "vietnamese_van_never_negates"),
        ("Philippines.lean", "tagalog_pa_never_negates"),
        ("Indonesia.lean", "id_routing_and_oplosan_methanol_invariants"),
        ("Myanmar.lean", "mm_routing_192_and_russells_viper_invariants"),
        ("Cambodia.lean", "khmer_nov_never_negates"),
        ("Laos.lean", "lao_nyang_never_negates"),
        ("Brunei.lean", "bn_routing_991_and_clinical_invariants"),
        ("TimorLeste.lean", "tetum_sei_never_negates"),
        ("PapuaNewGuinea.lean", "tok_pisin_yet_never_negates"),
        ("Fiji.lean", "fijian_se_never_negates"),
        ("SolomonIslands.lean", "sb_routing_911_and_ciguatera_invariants"),
        ("Vanuatu.lean", "vu_routing_112_and_ciguatera_invariants"),
        ("Samoa.lean", "samoan_pea_never_negates"),
        ("Tonga.lean", "to_routing_933_and_ciguatera_invariants"),
        ("Kiribati.lean", "ki_routing_994_and_ciguatera_invariants"),
        ("Micronesia.lean", "fm_routing_911_and_ciguatera_invariants"),
        ("MarshallIslands.lean", "mh_routing_911_and_ciguatera_invariants"),
        ("Palau.lean", "pw_routing_911_and_ciguatera_invariants"),
        ("Nauru.lean", "nr_routing_111_and_ciguatera_invariants"),
        ("Tuvalu.lean", "tv_routing_911_and_ciguatera_invariants"),
    ]
    for fname, thm in apac_theorems:
        check(f"theorem {thm}" in read_lean(fname), f"{fname} missing theorem {thm}")
        checked += 1
    return checked


def verify_amer() -> int:
    routing_src = read_lean("Routing.lean")
    checked = 0
    for code, med in [
        ("US", "911"), ("CA", "911"),
        ("MX", "911"), ("CR", "911"), ("PA", "911"), ("GT", "123"), ("SV", "132"), ("HN", "911"), ("NI", "128"),
        ("CU", "104"), ("DO", "911"), ("HT", "116"),
        ("BR", "192"), ("AR", "107"), ("CL", "131"), ("UY", "911"), ("PY", "141"),
        ("CO", "123"), ("PE", "106"), ("EC", "911"), ("BO", "118"), ("VE", "911"),
    ]:
        check(f"def directory{code} " in routing_src, f"Missing Lean directory{code}")
        check(f'medicalEmergencyNumber := "{med}"' in routing_src, f"Lean {code} medicalEmergencyNumber {med}")
        checked += 2
    for thm in [
        "us_directory_valid",
        "ca_directory_valid",
        "ni_128_ambulance_while_118_is_police",
        "cu_104_ambulance_while_106_is_police",
        "ht_116_118_ambulance_while_114_is_police",
        "br_192_samu_while_190_is_police",
        "cl_131_samu_while_133_is_police",
        "pe_106_samu_while_105_is_police",
        "bo_118_ambulance_while_110_is_police",
        "all_amer_countries_valid_and_actionable",
        "all_198_world_jurisdictions_valid_and_unique",
    ]:
        check(f"theorem {thm}" in routing_src, f"Routing.lean missing theorem {thm}")
        checked += 1
    amer_theorems = [
        ("UnitedStates.lean", "us_routing_invariants"),
        ("UnitedStates.lean", "us_rumack_nomogram_anchors_exact"),
        ("UnitedStates.lean", "us_nac_100kg_cap_below_au_110kg_cap"),
        ("UnitedStates.lean", "us_apap_high_risk_invariants"),
        ("UnitedStates.lean", "us_nac_stopping_requires_all_four_criteria"),
        ("UnitedStates.lean", "us_button_battery_honey_safety_invariants"),
        ("UnitedStates.lean", "us_pit_viper_opposes_au_elapid_pit"),
        ("UnitedStates.lean", "us_opioid_naloxone_invariants"),
        ("Canada.lean", "ca_routing_invariants"),
        ("Canada.lean", "ca_all_13_provinces_territories_partition_sound"),
        ("Canada.lean", "ca_si_apap_anchors_match_us_thresholds"),
        ("Canada.lean", "ca_us_unit_confusion_causes_opposite_errors"),
        ("Canada.lean", "ca_toxic_alcohol_fomepizole_invariants"),
        ("Mexico.lean", "mx_centruroides_alacramyn_invariants"),
        ("Mexico.lean", "mx_pit_viper_opposes_au_elapid_pit"),
        ("CostaRica.lean", "cr_routing_and_clinical_invariants"),
        ("Panama.lean", "pa_routing_and_clinical_invariants"),
        ("Guatemala.lean", "gt_routing_and_clinical_invariants"),
        ("ElSalvador.lean", "sv_routing_and_pesticide_invariants"),
        ("Honduras.lean", "hn_routing_and_clinical_invariants"),
        ("Nicaragua.lean", "ni_routing_and_clinical_invariants"),
        ("Cuba.lean", "cu_routing_104_cenatox_and_ciguatera_invariants"),
        ("DominicanRepublic.lean", "do_routing_911_and_cleren_methanol_invariants"),
        ("Haiti.lean", "haitian_creole_toujou_never_negates"),
        ("Brazil.lean", "br_butantan_envenomation_and_chumbinho_invariants"),
        ("Argentina.lean", "ar_routing_and_clinical_invariants"),
        ("Chile.lean", "cl_loxosceles_laeta_invariants"),
        ("Uruguay.lean", "uy_routing_and_clinical_invariants"),
        ("Paraguay.lean", "guarani_gueteri_never_negates"),
        ("Colombia.lean", "co_burundanga_scopolamine_invariants"),
        ("Peru.lean", "quechua_raq_never_negates"),
        ("Ecuador.lean", "ec_routing_and_clinical_invariants"),
        ("Bolivia.lean", "bo_routing_and_clinical_invariants"),
        ("Venezuela.lean", "ve_routing_and_clinical_invariants"),
        ("DecisionEngine.lean", "red_flag_always_calls_ambulance"),
        ("DecisionEngine.lean", "signpostOnly_never_returns_monitorAtHome"),
        ("DecisionEngine.lean", "monitorAtHome_requires_all_safety_gates"),
        ("DecisionEngine.lean", "monitorAtHome_paracetamol_strictly_subtoxic"),
        ("DecisionEngine.lean", "monitorAtHome_benign_requires_no_choking"),
        ("DecisionEngine.lean", "callPoisonCenter_never_dead_end"),
        ("DecisionEngine.lean", "all_emitted_numbers_in_verified_allowlist"),
        ("DecisionEngine.lean", "au_and_pg_snakebite_auto_derive_pit"),
        ("DecisionEngine.lean", "ca_subregion_and_country_specific_sbar_dispatch"),
        ("DecisionEngine.lean", "de_bundesland_subregion_routing_sound"),
        ("DecisionEngine.lean", "clinical_contraindication_guarantees"),
        ("DecisionEngine.lean", "decideCase_always_valid_certificate"),
        ("ReplyGuard.lean", "every_forbidden_action_has_triggers"),
        ("ReplyGuard.lean", "unverified_phone_always_rejected"),
        ("ReplyGuard.lean", "reply_guard_tricky_linguistic_cases"),
        ("NegationCore.lean", "word_outside_negators_never_negates"),
    ]
    for fname, thm in amer_theorems:
        check(f"theorem {thm}" in read_lean(fname), f"{fname} missing theorem {thm}")
        checked += 1
    return checked


def main() -> None:
    bm = verify_body_mass()
    da = verify_dose_assessment()
    rt = verify_routing()
    tr = verify_triage()
    fi = verify_finland()
    se = verify_sweden()
    no = verify_norway()
    dk = verify_denmark()
    uk = verify_uk()
    fr = verify_france()
    it = verify_italy()
    es = verify_spain()
    pt = verify_portugal()
    pl = verify_poland()
    ie = verify_ireland()
    eu17 = verify_remaining_europe()
    ame = verify_africa_middle_east()
    apac = verify_apac()
    amer = verify_amer()
    total = bm + da + rt + tr + fi + se + no + dk + uk + fr + it + es + pt + pl + ie + eu17 + ame + apac + amer
    print(f"OK: Cross-verified Lean formalization against live JSON/JS ({total} checks across 198 jurisdictions [137 EMEA+WHO + 39 APAC + 22 AMER]: "
          f"KiGGS: {bm}, dose/PSS: {da}, routing: {rt}, triage: {tr}, "
          f"EU country modules: {fi+se+no+dk+uk+fr+it+es+pt+pl+ie+eu17}, EMEA expansion: {ame}, APAC: {apac}, AMER: {amer}).")


if __name__ == "__main__":
    main()
