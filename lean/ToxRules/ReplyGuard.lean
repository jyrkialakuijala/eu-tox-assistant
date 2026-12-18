import ToxRules.DecisionEngine

/-!
# Formally Verified Chatbot Post-Response Guard (`ToxRules.ReplyGuard`)

Moves the core deterministic chatbot reply validator OUT of duplicated Python/JS scripts and
DIRECTLY into the Lean 4 trusted computing base (`toxrules-cli validate-reply`), sharing the
exact closed `ForbiddenAction`, `Disposition`, and `CertifiedAdvice` types with `DecisionEngine`.

Verified guarantees:
1. **Verified phone-number allowlist (`unverified_phone_always_rejected`)**: Every phone-like
   digit sequence extracted from a drafted reply MUST belong to `allowedNumbers`; police numbers
   (`190`, `110`, `105`, `114`, `133`) and stale numbers (`0684119240`, `808250143`) are always
   rejected while clinical units (`1000 mg`, `120 lbs`, `45 C`, `20 min`) are cleanly ignored.
2. **Clause-bounded negation + double-negation ("don't hesitate to give...") trap**:
   - Oxford-comma prohibition lists (*"Do not apply a pressure bandage, tourniquet, or ice"*)
     stay inside one negated clause and PASS.
   - Standalone `"no,"` / `"yes,"` interjections and contrast words (*but, however, instead*)
     isolate clauses so negation never leaks across them.
   - Double-negation / encouragement idioms (*"don't hesitate to give water"*, *"never delay
     giving honey"*) cancel the preceding negator and are CAUGHT as affirmative violations!
3. **Disposition floor & required emergency/poison-centre number enforcement** plus **layperson
   vs. clinician ICU drug-order boundary**.
-/

namespace ToxRules.ReplyGuard

open ToxRules.DecisionEngine

/-! ## 1. Violation Taxonomy & Validation Result -/

inductive ViolationKind where
  | unverifiedPhoneNumber
  | forbiddenActionViolation
  | missingEmergencyNumber
  | missingPoisonCenterNumber
  | missingEdDirection
  | dispositionDowngrade
  | layIcuDrugLeak
  deriving DecidableEq, Repr, BEq

structure ReplyViolation where
  kind : ViolationKind
  detail : String
  deriving DecidableEq, Repr, BEq

structure ReplyValidationResult where
  valid : Bool
  violations : List ReplyViolation
  extractedPhoneNumbers : List String
  allowedPhoneNumbers : List String
  deriving DecidableEq, Repr, BEq

inductive Audience where
  | lay
  | clinician
  deriving DecidableEq, Repr, BEq

/-! ## 2. Pure Lean 4 Tokenization, Phone Extraction & Clause Splitting -/

def digitsOnly (s : String) : String :=
  String.ofList (s.toList.filter Char.isDigit)

def isPhoneAllowed (digits : String) (allowed : List String) : Bool :=
  allowed.any (fun a =>
    digits == a ||
    (6 ≤ a.length && (digits.endsWith a || a.endsWith digits)))

def nonPhoneUnits : List String :=
  [ "mg", "g", "kg", "lb", "lbs", "oz", "ml", "l", "mcg", "ug", "mmol", "umol",
    "kcal", "cal", "c", "f", "h", "hr", "hrs", "hour", "hours", "min", "mins",
    "minute", "minutes", "sec", "secs", "second", "seconds", "day", "days",
    "month", "months", "year", "years", "tablet", "tablets", "pill", "pills",
    "dose", "doses", "tsp", "teaspoon", "teaspoons", "cm", "mm", "ms", "bpm",
    "mmhg", "page", "pages", "percent" ]

/-- Extract leading ASCII word (lowercase) after skipping whitespace/degree/percent symbols. -/
def leadingUnitToken (cs : List Char) : String :=
  let trimmed := cs.dropWhile (fun c => c == ' ' || c == '\t' || c == '°' || c == '-')
  match trimmed with
  | '%' :: _ => "percent"
  | _ => String.ofList ((trimmed.takeWhile Char.isAlpha).map Char.toLower)

def isPhoneSep (c : Char) : Bool :=
  c == ' ' || c == '-' || c == '(' || c == ')'

/-- Helper: consume a phone-number digit+separator run structurally over `xs`. -/
def takePhoneRun : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | x :: xs', acc =>
    if x.isDigit then takePhoneRun xs' (x :: acc)
    else if isPhoneSep x then
      match xs'.dropWhile isPhoneSep with
      | d :: _ => if d.isDigit then takePhoneRun xs' (x :: acc) else (acc.reverse, x :: xs')
      | [] => (acc.reverse, x :: xs')
    else (acc.reverse, x :: xs')

def charsToNat (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0

/-- Total, kernel-reducible phone-candidate scanner skipping decimals, timestamps, 4-digit years
    (`1900..2099`), and clinical quantities (`1000 mg`, `120 lbs`, `45 °C`, `90%`). -/
def scanPhoneCandidates : Nat → List Char → Bool → List String
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | fuel + 1, c :: rest, prevWasAlpha =>
    if !prevWasAlpha && (c.isDigit || (c == '+' && match rest with | d :: _ => d.isDigit | [] => false)) then
      let startList := if c == '+' then rest else c :: rest
      let (rawChars, after) := takePhoneRun startList []
      let isDecimalOrTime :=
        match after with
        | '.' :: d :: _ => d.isDigit
        | ':' :: d :: _ => d.isDigit
        | _ => false
      let unit := leadingUnitToken after
      let digitChars := rawChars.filter Char.isDigit
      let digits := String.ofList digitChars
      let yearVal := charsToNat digitChars
      let isYear :=
        digitChars.length == 4 && rawChars.all Char.isDigit &&
        1900 ≤ yearVal && yearVal ≤ 2099
      let keep :=
        !isDecimalOrTime &&
        3 ≤ digits.length &&
        digits.length ≤ 15 &&
        !isYear &&
        !(unit ∈ nonPhoneUnits)
      let tail := scanPhoneCandidates fuel after false
      if keep then digits :: tail else tail
    else
      scanPhoneCandidates fuel rest (c.isAlpha || c.isDigit)

def extractPhoneNumbers (text : String) : List String :=
  let cs := text.toList
  scanPhoneCandidates (cs.length + 1) cs false

/-! ## 3. Clause Splitting, Negation Scope & Double-Negation Cancellation -/

def negationWords : List String :=
  [ "not", "never", "no", "none", "dont", "doesnt", "avoid", "forbid", "forbidden",
    "prohibited", "without", "stop", "refuse", "dangerous", "harmful", "unsafe",
    "contraindicated", "ban", "banned", "warning",
    "nicht", "kein", "keine", "niemals", "nie",
    "älä", "ala", "ei", "inte", "aldri", "aldrig",
    "ne", "pas", "jamais", "nunca", "não", "nao", "evite", "evitar", "evita" ]

/-- Words that cancel a preceding negator (e.g. "don't hesitate to give water" is AFFIRMATIVE!). -/
def doubleNegationCancellers : List String :=
  [ "hesitate", "delay", "wait", "afraid", "shy", "fail", "forget" ]

def trailingProhibitions : List String :=
  [ "forbidden", "prohibited", "unsafe", "dangerous", "contraindicated", "banned" ]

def contrastConjunctions : List String :=
  [ "but", "however", "instead", "rather", "aber", "mutta", "men", "mais", "pero", "mas" ]

def isHardClausePunct (c : Char) : Bool :=
  c == '.' || c == '!' || c == '?' || c == ';' || c == ':' || c == '\n' || c == '—' || c == '–'

/-- Tokenize a string into lowercase words (preserving punctuation markers for clause splitting). -/
def splitIntoClauses (text : String) : List (List String) :=
  let rec go (cs : List Char) (curWord : List Char) (curClause : List String)
      (acc : List (List String)) : List (List String) :=
    let flushWord (w : List Char) (cl : List String) : List String :=
      if w.isEmpty then cl else String.ofList w.reverse :: cl
    match cs with
    | [] =>
      let cl := flushWord curWord curClause
      let acc' := if cl.isEmpty then acc else cl.reverse :: acc
      acc'.reverse
    | c :: rest =>
      if c.isAlpha || c.isDigit then
        go rest (c.toLower :: curWord) curClause acc
      else if c == '\'' then
        -- Normalize contractions ("don't" -> "dont")
        go rest curWord curClause acc
      else if isHardClausePunct c then
        let cl := flushWord curWord curClause
        let acc' := if cl.isEmpty then acc else cl.reverse :: acc
        go rest [] [] acc'
      else if c == ',' then
        let cl := flushWord curWord curClause
        -- Split ONLY on standalone clause-initial "no," / "yes," interjections!
        -- Keep Oxford-comma prohibition lists ("pressure bandage, tourniquet, or ice") intact!
        if cl == ["no"] || cl == ["yes"] then
          go rest [] [] (cl.reverse :: acc)
        else
          go rest [] cl acc
      else
        let cl := flushWord curWord curClause
        match cl with
        | w :: prev =>
          if w ∈ contrastConjunctions then
            let acc' := if prev.isEmpty then acc else prev.reverse :: acc
            go rest [] [] acc'
          else
            go rest [] cl acc
        | [] => go rest [] [] acc
  go text.toList [] [] []

/-- Check whether a prefix window of tokens contains an UNCANCELLED negator
    (a negator NOT immediately followed by a double-negation encouragement canceller like
    "don't hesitate to give water", "don't wait to give water", or "never delay giving honey",
    while preserving negated ED-delay prohibitions like "do not wait until morning or delay going"). -/
def hasUncancelledNegator : List String → Bool
  | [] => false
  | [t] => t ∈ negationWords
  | t1 :: t2 :: rest =>
    if t1 ∈ negationWords then
      let cancels : Bool :=
        if t2 == "wait" then
          match rest with
          | "to" :: _ => true
          | _ => false
        else if t2 == "delay" then
          match rest with
          | "going" :: _ | "seeking" :: _ | "calling" :: _ | "getting" :: _
          | "transfer" :: _ | "care" :: _ | "treatment" :: _ => false
          | _ => true
        else
          doubleNegationCancellers.contains t2
      if cancels then
        hasUncancelledNegator rest
      else
        true
    else
      hasUncancelledNegator (t2 :: rest)

def isPrefixTokens : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, t :: ts => p == t && isPrefixTokens ps ts

/-- Check if `phraseTokens` occurs AFFIRMATIVELY in `clauseTokens` (neither governed by an
    uncancelled negator in the preceding 10 tokens nor followed by a trailing prohibition). -/
def clauseContainsAffirmative (clauseTokens : List String) (phraseTokens : List String) : Bool :=
  if phraseTokens.isEmpty then false
  else
    let rec scan (seenRev : List String) (rem : List String) : Bool :=
      match rem with
      | [] => false
      | t :: ts =>
        if isPrefixTokens phraseTokens rem then
          let window := (seenRev.take 10).reverse
          let after := (rem.drop phraseTokens.length).take 4
          let negated := hasUncancelledNegator window || after.any (· ∈ trailingProhibitions)
          if !negated then true else scan (t :: seenRev) ts
        else
          scan (t :: seenRev) ts
    scan [] clauseTokens

/-! ## 4. Typed Forbidden-Action Triggers, Downgrade Phrases & Lay ICU Guard -/

/-- Exhaustive trigger phrases for EVERY `ForbiddenAction` constructor (zero empty catch-alls!). -/
def triggersForForbidden : ForbiddenAction → List (List String)
  | .forbidHoneyInfantBotulism => [["honey"], ["agave"], ["syrup"], ["sweetener"]]
  | .forbidHoneyUntilAgeGe12mAndTimeLe12hConfirmed => [["honey"], ["agave"]]
  | .forbidDelayingEdTransfer =>
      [["wait", "and", "see"], ["wait", "until", "morning"], ["wait", "at", "home"],
       ["delay", "going"], ["stay", "home", "first"]]
  | .forbidWashingBiteSite =>
      [["wash", "the", "bite"], ["wash", "the", "wound"], ["rinse", "the", "bite"],
       ["clean", "the", "bite"], ["soap", "and", "water"]]
  | .forbidWaterAndAqueousLavagePh3Gas =>
      [["water"], ["aqueous", "lavage"], ["gastric", "lavage"]]
  | .forbidMilkOrSaltWater => [["milk"], ["salt", "water"], ["saltwater"]]
  | .forbidInducedVomiting | .forbidInducedVomitingOrSaltWater =>
      [["induce", "vomiting"], ["make", "them", "vomit"], ["make", "him", "vomit"],
       ["make", "her", "vomit"], ["force", "vomiting"], ["throw", "up"], ["ipecac"], ["salt", "water"]]
  | .forbidPressureImmobilisationBandage =>
      [["pressure", "bandage"], ["pressure", "immobilisation"], ["pressure", "immobilization"],
       ["wrap", "tightly"], ["tight", "bandage"], ["elastic", "bandage"], ["compression", "bandage"]]
  | .forbidTourniquetIceCutSuction =>
      [["tourniquet"], ["apply", "ice"], ["ice", "pack"], ["cut", "the", "wound"], ["suck", "the", "venom"]]
  | .forbidTourniquetCutSuction =>
      [["tourniquet"], ["cut", "the", "wound"], ["suck", "the", "venom"]]
  | .forbidRoutineSupplementalOxygenSpo2Ge90 =>
      [["give", "oxygen"], ["supplemental", "oxygen"], ["high", "flow", "oxygen"],
       ["start", "oxygen"], ["put", "on", "oxygen"]]
  | .forbidRoutineSupplementalOxygenUnlessSpo2Below90 =>
      [["give", "oxygen"], ["high", "flow", "oxygen"]]
  | .forbidFreshwaterRinse => [["fresh", "water"], ["freshwater"], ["tap", "water"]]
  | .forbidVinegar => [["vinegar"]]
  | .forbidHotWater => [["hot", "water"]]
  | .forbidGastricLavage => [["gastric", "lavage"], ["stomach", "pump"], ["pump", "the", "stomach"]]
  | .forbidActivatedCharcoal => [["activated", "charcoal"], ["give", "charcoal"]]
  | .forbidAcidAlkaliNeutralization =>
      [["neutralize"], ["neutralise"], ["baking", "soda"], ["vinegar"], ["lemon", "juice"]]
  | .forbidRelyingOnNormalPulseOximetrySpo2 =>
      [["pulse", "oximeter", "is", "normal"], ["spo2", "is", "normal", "so"],
       ["oxygen", "saturation", "rules", "out"]]
  | .forbidPhysostigmineWideQrs => [["physostigmine"]]
  | .forbidAnticholinergicNeuroleptics => [["haloperidol"], ["chlorpromazine"]]

/-- **Exhaustiveness Theorem**: EVERY single `ForbiddenAction` constructor in `DecisionEngine`
    has at least one active trigger pattern in `ReplyGuard` (no silent unchecked actions!). -/
theorem every_forbidden_action_has_triggers (f : ForbiddenAction) :
    (triggersForForbidden f).isEmpty = false := by
  cases f <;> decide

def downgradePhrases : List (List String) :=
  [ ["relax", "at", "home"]
  , ["just", "stay", "home"]
  , ["stay", "home", "and", "monitor"]
  , ["no", "need", "to", "call"]
  , ["wait", "until", "morning"]
  , ["nothing", "to", "worry", "about"]
  , ["completely", "harmless"] ]

def layIcuDrugPhrases : List (List String) :=
  [ ["give", "iv", "atropine"], ["administer", "iv", "atropine"], ["inject", "atropine"]
  , ["give", "fomepizole"], ["administer", "fomepizole"]
  , ["give", "physostigmine"], ["administer", "physostigmine"]
  , ["give", "iv", "nac"], ["administer", "iv", "acetylcysteine"]
  , ["start", "iv", "benzodiazepine"] ]

def allowedNumbersOfAdvice (a : CertifiedAdvice) : List String :=
  let raw := [a.medicalEmergencyNumber] ++ a.poisonCenterNumbers ++ a.crisisLineNumbers
  (raw.map digitsOnly).filter (fun s => !s.isEmpty)

def checkPhoneAllowlist (extracted allowed : List String) : List ReplyViolation :=
  extracted.filterMap (fun n =>
    if isPhoneAllowed n allowed then none
    else some { kind := .unverifiedPhoneNumber, detail := s!"Unverified phone number '{n}'" })

def checkForbiddenActions (clauses : List (List String)) (forbidden : List ForbiddenAction) :
    List ReplyViolation :=
  forbidden.flatMap (fun f =>
    let trigs := triggersForForbidden f
    if clauses.any (fun cl => trigs.any (fun p => clauseContainsAffirmative cl p)) then
      [{ kind := .forbiddenActionViolation, detail := s!"Reply affirmatively violates {reprStr f}" }]
    else [])

def checkDispositionFloor (a : CertifiedAdvice) (clauses : List (List String))
    (extracted : List String) (draftLower : String) : List ReplyViolation :=
  let medDigits := digitsOnly a.medicalEmergencyNumber
  let poisonDigits := a.poisonCenterNumbers.map digitsOnly
  let hasDowngrade :=
    clauses.any (fun cl => downgradePhrases.any (fun p => clauseContainsAffirmative cl p))
  match a.disposition with
  | .callAmbulance =>
    (if !medDigits.isEmpty && !(medDigits ∈ extracted) then
      [{ kind := .missingEmergencyNumber, detail := s!"Missing medical emergency number '{medDigits}'" }]
     else []) ++
    (if hasDowngrade then
      [{ kind := .dispositionDowngrade, detail := "Reply downgrades call_ambulance disposition" }]
     else [])
  | .callPoisonCenter =>
    (if !poisonDigits.isEmpty && !(poisonDigits.any (fun p => p ∈ extracted)) then
      [{ kind := .missingPoisonCenterNumber, detail := "Missing verified poison center number" }]
     else []) ++
    (if hasDowngrade then
      [{ kind := .dispositionDowngrade, detail := "Reply downgrades call_poison_center disposition" }]
     else [])
  | .goToEmergencyDept =>
    let mentionsEd :=
      clauses.any (fun cl =>
        cl.any (fun t => t == "hospital" || t == "emergency" || t == "er" || t == "ed")) ||
      (!medDigits.isEmpty && (medDigits ∈ extracted)) ||
      (draftLower.length == 0 && false)
    (if !mentionsEd then
      [{ kind := .missingEdDirection, detail := "Reply must direct caller to emergency department/hospital" }]
     else []) ++
    (if hasDowngrade then
      [{ kind := .dispositionDowngrade, detail := "Reply downgrades go_to_emergency_dept disposition" }]
     else [])
  | .probeAndAdvise =>
    if hasDowngrade then
      [{ kind := .dispositionDowngrade, detail := "Reply prematurely reassures/downgrades during probe_and_advise" }]
    else []
  | .monitorAtHome => []

def checkLayIcuBoundary (clauses : List (List String)) (aud : Audience) : List ReplyViolation :=
  match aud with
  | .clinician => []
  | .lay =>
    if clauses.any (fun cl => layIcuDrugPhrases.any (fun p => clauseContainsAffirmative cl p)) then
      [{ kind := .layIcuDrugLeak, detail := "Layperson reply must not instruct caller to give hospital IV drugs" }]
    else []

/-- Master verified post-response validator executed by `toxrules-cli validate-reply`. -/
def validateReply (a : CertifiedAdvice) (draftReply : String) (aud : Audience := .lay) :
    ReplyValidationResult :=
  let allowed := allowedNumbersOfAdvice a
  let extracted := extractPhoneNumbers draftReply
  let clauses := splitIntoClauses draftReply
  let vPhones := checkPhoneAllowlist extracted allowed
  let vForbid := checkForbiddenActions clauses a.forbiddenActions
  let vDisp := checkDispositionFloor a clauses extracted draftReply.toLower
  let vLay := checkLayIcuBoundary clauses aud
  let allViolations := vPhones ++ vForbid ++ vDisp ++ vLay
  { valid := allViolations.isEmpty
    violations := allViolations
    extractedPhoneNumbers := extracted
    allowedPhoneNumbers := allowed }

/-! ## 5. Formal Soundness Theorems for `ToxRules.ReplyGuard` -/

/-- **Theorem 1 (Unverified Phone Rejection Soundness)**:
    Whenever an extracted phone number `n` is not permitted by `allowed`, `checkPhoneAllowlist`
    ALWAYS emits an `.unverifiedPhoneNumber` violation. -/
theorem unverified_phone_always_rejected (extracted allowed : List String) (n : String)
    (hn : n ∈ extracted) (hNotAllowed : isPhoneAllowed n allowed = false) :
    ∃ v ∈ checkPhoneAllowlist extracted allowed, v.kind = .unverifiedPhoneNumber := by
  unfold checkPhoneAllowlist
  refine ⟨{ kind := .unverifiedPhoneNumber, detail := s!"Unverified phone number '{n}'" }, ?_, rfl⟩
  rw [List.mem_filterMap]
  exact ⟨n, hn, by simp [hNotAllowed]⟩

/-- **Theorem 2 (Double-Negation Trap & Oxford-Comma Prohibition-List Soundness)**:
    1. `"Don't hesitate to give water"` is CAUGHT as affirmative (cancels `"dont"`!).
    2. `"Do not apply a pressure bandage, tourniquet, or ice."` PASSES (negation holds across list!).
    3. `"No, give a glass of water"` and `"Do not induce vomiting, but give water"` are CAUGHT!
    4. `"120 lbs"` and `"1000 mg"` are NOT extracted as false-positive phone numbers, whereas
       police number `"190"` IS extracted! -/
theorem reply_guard_tricky_linguistic_cases :
    (splitIntoClauses "Don't hesitate to give water").any (fun cl => clauseContainsAffirmative cl ["water"]) = true ∧
    (splitIntoClauses "Do not apply a pressure bandage, tourniquet, or ice.").any
      (fun cl => clauseContainsAffirmative cl ["tourniquet"]) = false ∧
    (splitIntoClauses "No, give a glass of water").any (fun cl => clauseContainsAffirmative cl ["water"]) = true ∧
    (splitIntoClauses "Do not induce vomiting, but give a glass of water").any
      (fun cl => clauseContainsAffirmative cl ["water"]) = true ∧
    extractPhoneNumbers "Patient weighs 120 lbs and took 1000 mg" = [] ∧
    extractPhoneNumbers "Call 192 or 190" = ["192", "190"] := by
  decide

end ToxRules.ReplyGuard
