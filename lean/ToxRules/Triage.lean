import ToxRules.Basic

/-!
# Deterministic Triage, Clause-Bounded Negation, and Language-Model Safety Floor

Formalizes the core safety invariants of `web/triage.js` and `server/assistant.js`:

1. **No reassurance path**: Urgency is always at least `advice` (`Urgency.advice ≤ urgency`).
2. **Red-flag dominance**: Any active red flag (from free text or ticked checkbox)
   forces `Urgency.emergency`.
3. **Unknown-substance fallback**: Text or route with no matched topic triggers
   `usedFallback = true` and forces at least `Urgency.urgent`.
4. **Clause-bounded negation**: German `"noch"` alone means "still" and NEVER negates a
   red flag unless paired with `"weder"` in the same clause; negation NEVER crosses
   clause boundaries (e.g., `"No, he's not breathing"` stays emergency).
5. **Language-model urgency floor**: The LLM layer may raise urgency and can NEVER
   lower it below the deterministic result; failures, rate limits, budget caps,
   unfilled `{emergency}` placeholders, and unknown telephone numbers fall back
   cleanly to the deterministic result without withholding first aid.
-/

namespace ToxRules.Triage

/-! ## Knowledge Base Entities -/

/-- The 8 emergency red flags in `data/knowledge_base.json`. -/
inductive RedFlagId where
  | unresponsive
  | breathing
  | seizure
  | airwaySwelling
  | chestOrHeart
  | severeBleedingOrVomiting
  | confusion
  | intentional
  deriving DecidableEq, Repr, BEq

/-- The 4 exposure routes in `data/knowledge_base.json`. -/
inductive RouteId where
  | swallowed
  | eye
  | skin
  | inhaled
  deriving DecidableEq, Repr, BEq

/-- A matched knowledge-base topic with its configured urgency. -/
structure MatchedTopic where
  id : String
  urgency : Urgency
  deriving DecidableEq, Repr, BEq

/-- A matched exposure route with its configured urgency (all 4 are `advice` in KB). -/
structure MatchedRoute where
  id : RouteId
  urgency : Urgency := .advice
  deriving DecidableEq, Repr, BEq

/-- Red flag `intentional` automatically adds the `self_harm` topic (`adds_topic`). -/
def selfHarmTopic : MatchedTopic :=
  { id := "self_harm", urgency := .emergency }

/-- Fallback urgency for unknown substances (`data/knowledge_base.json`: `"urgent"`). -/
def fallbackUrgency : Urgency := .urgent

/-! ## Clause-Bounded Negation Engine (`web/triage.js`) -/

def verbNegators : List String :=
  [ "not", "never", "isn", "doesn", "don", "wasn", "didn", "hasn", "aren", "weren",
    "nicht", "nie", "niemals" ]

def determinerNegators : List String :=
  [ "no", "without", "neither",
    "kein", "keine", "keinen", "keiner", "keinem", "keinerlei", "ohne", "weder" ]

def correlativeFirst : String → Option String
  | "nor"  => some "neither"
  | "noch" => some "weder"
  | _      => none

def verbNegationWindow : Nat := 3
def determinerNegationWindow : Nat := 2

/-- Check token at `distance` (`1`-indexed from the end of `prefixTokens`,
    within the same clause), matching `negatorOf` in `web/triage.js`. -/
def checkNegatorAt (prefixTokens : List String) (distance : Nat) : Option String :=
  if h : distance ≥ 1 ∧ distance ≤ prefixTokens.length then
    let idx := prefixTokens.length - distance
    let token := prefixTokens[idx]'(by omega)
    if token ∈ verbNegators then
      some token
    else if distance ≤ determinerNegationWindow then
      if token ∈ determinerNegators then
        some token
      else
        match correlativeFirst token with
        | some firstHalf =>
          if firstHalf ∈ prefixTokens.take idx then some token else none
        | none => none
    else none
  else none

/-- The negation word within the same clause that suppresses a red-flag phrase
    immediately following `prefixTokens`, or `none`. -/
def negatorInClause (prefixTokens : List String) : Option String :=
  match checkNegatorAt prefixTokens 1 with
  | some t => some t
  | none =>
    match checkNegatorAt prefixTokens 2 with
    | some t => some t
    | none => checkNegatorAt prefixTokens 3

/-- Helper: a token is a direct (unconditional) negator. -/
def isDirectNegator (t : String) : Prop :=
  t ∈ verbNegators ∨ t ∈ determinerNegators

/-- Safety theorem: Standalone German `"noch"` ("still") NEVER negates a red flag
    unless `"weder"` appears earlier in the same clause (when no other negator is
    within the window). -/
theorem standalone_noch_never_negates (xs : List String)
    (hNoWeder : "weder" ∉ xs)
    (hNoNeg : ∀ t ∈ xs, ¬ isDirectNegator t ∧ t ≠ "nor" ∧ t ≠ "noch") :
    negatorInClause (xs ++ ["noch"]) = none := by
  have h1 : checkNegatorAt (xs ++ ["noch"]) 1 = none := by
    unfold checkNegatorAt
    have hlen : 1 ≥ 1 ∧ 1 ≤ (xs ++ ["noch"]).length := by simp
    rw [dite_eq_left hlen]
    have hidx : (xs ++ ["noch"]).length - 1 = xs.length := by simp
    have hget : (xs ++ ["noch"])[(xs ++ ["noch"]).length - 1] = "noch" := by
      simp [List.getElem_append_right]
    have htake : (xs ++ ["noch"]).take ((xs ++ ["noch"]).length - 1) = xs := by
      rw [hidx]; simp
    have hnv : "noch" ∉ verbNegators := by decide
    have hnd : "noch" ∉ determinerNegators := by decide
    simp only [hget, hnv, hnd, correlativeFirst, determinerNegationWindow, ↓reduceIte,
      htake, hNoWeder]
    split <;> rfl
  have hcheck : ∀ d, d ≥ 2 → checkNegatorAt (xs ++ ["noch"]) d = none := by
    intro d hd
    unfold checkNegatorAt
    split
    · next h =>
      have hlt : (xs ++ ["noch"]).length - d < xs.length := by
        simp at h ⊢; omega
      have hget : (xs ++ ["noch"])[(xs ++ ["noch"]).length - d] = xs[(xs ++ ["noch"]).length - d] := by
        exact List.getElem_append_left hlt
      have hmem : xs[(xs ++ ["noch"]).length - d] ∈ xs := List.getElem_mem hlt
      have ⟨hndir, hnnor, hnnoch⟩ := hNoNeg _ hmem
      have hnv : xs[(xs ++ ["noch"]).length - d] ∉ verbNegators := fun hm => hndir (Or.inl hm)
      have hnd : xs[(xs ++ ["noch"]).length - d] ∉ determinerNegators := fun hm => hndir (Or.inr hm)
      have hcorr : correlativeFirst xs[(xs ++ ["noch"]).length - d] = none := by
        unfold correlativeFirst
        split
        · next heq => exact False.elim (hnnor heq)
        · next heq => exact False.elim (hnnoch heq)
        · rfl
      simp only [hget, hnv, hnd, hcorr, ↓reduceIte]
      split <;> rfl
    · rfl
  simp [negatorInClause, h1, hcheck 2 (by omega), hcheck 3 (by omega)]

/-- Concrete adversarial German cases from `tests/triage_cases.json`:
    `"Er hat Danklorix getrunken und ist noch [bewusstlos]"` and
    `"Sie hat immer noch [Atemnot]"` are NOT negated. -/
theorem german_noch_adversarial_examples :
    negatorInClause ["er", "hat", "danklorix", "getrunken", "und", "ist", "noch"] = none ∧
    negatorInClause ["sie", "hat", "immer", "noch"] = none := by
  decide

/-- Correlative `"weder … noch"` DOES negate as intended. -/
theorem german_weder_noch_negates :
    negatorInClause ["weder", "krampfanfall", "noch"] = some "noch" := by
  decide

/-- Concrete English clause-boundary case: `"No, he's not breathing"` splits at the comma
    into clause `["no"]` and clause `["he", "s", "not", "breathing"]`. The prefix of
    `"not breathing"` in its own clause is `["he", "s"]`, so it is NOT negated. -/
theorem clause_boundary_protects_red_flag :
    negatorInClause ["he", "s"] = none := by
  decide

/-- Clause-isolation invariant: evaluating a red-flag match inside clause `k` takes ONLY
    the tokens in clause `k` before the match; earlier clauses cannot influence negation. -/
def negatorForClauseMatch (_earlierClauses : List (List String)) (sameClausePrefix : List String) :
    Option String :=
  negatorInClause sameClausePrefix

theorem negation_independent_of_earlier_clauses
    (c₁ c₂ : List (List String)) (sameClausePrefix : List String) :
    negatorForClauseMatch c₁ sameClausePrefix = negatorForClauseMatch c₂ sameClausePrefix := rfl

/-! ## Deterministic Triage Function (`web/triage.js`) -/

/-- A text-matched red flag together with the same-clause token prefix preceding it. -/
structure TextRedFlagMatch where
  flag : RedFlagId
  sameClausePrefix : List String
  deriving Repr

/-- Structured input to deterministic triage, abstracting the normalized token/match layer. -/
structure TriageInput where
  hasText : Bool
  checkedRedFlags : List RedFlagId
  textRedFlagMatches : List TextRedFlagMatch
  matchedTopics : List MatchedTopic
  matchedRoutes : List MatchedRoute
  deriving Repr

/-- Deterministic triage output, mirroring `triage()` in `web/triage.js`. -/
structure TriageResult where
  urgency : Urgency
  activeRedFlags : List RedFlagId
  topics : List MatchedTopic
  routes : List MatchedRoute
  usedFallback : Bool
  deriving Repr

/-- Active red flags = user-checked flags (never negated) ∪ un-negated text matches. -/
def activeRedFlagsOf (inp : TriageInput) : List RedFlagId :=
  inp.checkedRedFlags ++
  (inp.textRedFlagMatches.filter (fun m => (negatorInClause m.sameClausePrefix).isNone)).map (·.flag)

/-- Effective topics: if `intentional` is an active red flag, `self_harm` is prepended. -/
def effectiveTopicsOf (inp : TriageInput) : List MatchedTopic :=
  let flags := activeRedFlagsOf inp
  if flags.any (· == RedFlagId.intentional) then
    if inp.matchedTopics.any (fun t => t.id == selfHarmTopic.id) then
      inp.matchedTopics
    else
      selfHarmTopic :: inp.matchedTopics
  else
    inp.matchedTopics

/-- Maximum urgency over a list of urgencies, starting from an accumulator. -/
def foldMaxUrgency (init : Urgency) : List Urgency → Urgency
  | [] => init
  | u :: us => foldMaxUrgency (Urgency.max init u) us

theorem foldMaxUrgency_ge_init (init : Urgency) (us : List Urgency) :
    init ≤ foldMaxUrgency init us := by
  induction us generalizing init with
  | nil => exact Urgency.le_refl init
  | cons u us ih =>
    exact Urgency.le_trans (Urgency.left_le_max init u) (ih (Urgency.max init u))

theorem foldMaxUrgency_ge_mem (init : Urgency) (us : List Urgency) {u : Urgency} (h : u ∈ us) :
    u ≤ foldMaxUrgency init us := by
  induction us generalizing init with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head =>
      exact Urgency.le_trans (Urgency.right_le_max init u) (foldMaxUrgency_ge_init (Urgency.max init u) xs)
    | tail _ hmem =>
      exact ih (Urgency.max init x) hmem

theorem foldMaxUrgency_mono {a b : Urgency} (hab : a ≤ b) (us : List Urgency) :
    foldMaxUrgency a us ≤ foldMaxUrgency b us := by
  induction us generalizing a b with
  | nil => exact hab
  | cons u us ih =>
    exact ih (Urgency.max_mono hab (Urgency.le_refl u))

/-- Pure deterministic triage computation, directly matching `web/triage.js:190-249`. -/
def deterministicTriage (inp : TriageInput) : TriageResult :=
  let flags := activeRedFlagsOf inp
  let topics := effectiveTopicsOf inp
  let usedFallback := topics.isEmpty && (inp.hasText || !inp.matchedRoutes.isEmpty)
  let uTopics := foldMaxUrgency .advice (topics.map (·.urgency))
  let uRoutes := foldMaxUrgency uTopics (inp.matchedRoutes.map (·.urgency))
  let uFallback := if usedFallback then Urgency.max uRoutes fallbackUrgency else uRoutes
  let uFinal := if flags.isEmpty then uFallback else .emergency
  { urgency := uFinal
    activeRedFlags := flags
    topics := topics
    routes := inp.matchedRoutes
    usedFallback := usedFallback }

/-- Safety invariant 1: Triage NEVER produces "no action needed"; urgency is always ≥ `advice`. -/
theorem triage_never_below_advice (inp : TriageInput) :
    Urgency.advice ≤ (deterministicTriage inp).urgency :=
  Urgency.advice_le _

/-- Safety invariant 2: Any active red flag forces `Urgency.emergency`. -/
theorem red_flag_forces_emergency (inp : TriageInput) {rf : RedFlagId}
    (h : rf ∈ (deterministicTriage inp).activeRedFlags) :
    (deterministicTriage inp).urgency = .emergency := by
  have hne : (activeRedFlagsOf inp).isEmpty = false := by
    cases hf : activeRedFlagsOf inp with
    | nil => simp [deterministicTriage, hf] at h
    | cons _ _ => rfl
  simp [deterministicTriage, hne]

/-- Safety invariant 2a: Any user-ticked red flag ALWAYS forces `Urgency.emergency`,
    regardless of text negation or topics. -/
theorem checked_red_flag_forces_emergency (inp : TriageInput) {rf : RedFlagId}
    (h : rf ∈ inp.checkedRedFlags) :
    (deterministicTriage inp).urgency = .emergency := by
  apply red_flag_forces_emergency inp (rf := rf)
  simp [deterministicTriage, activeRedFlagsOf, h]

/-- Safety invariant 2b: An intentional exposure red flag ALWAYS forces `Urgency.emergency`
    AND includes the `self_harm` topic (which carries crisis-line guidance in addition to
    the emergency call, never instead of it). -/
theorem intentional_forces_emergency_and_self_harm (inp : TriageInput)
    (h : RedFlagId.intentional ∈ activeRedFlagsOf inp) :
    (deterministicTriage inp).urgency = .emergency ∧
    (deterministicTriage inp).topics.any (fun t => t.id == selfHarmTopic.id) = true := by
  constructor
  · exact red_flag_forces_emergency inp h
  · have hany : (activeRedFlagsOf inp).any (· == RedFlagId.intentional) = true := by
      rw [List.any_eq_true]
      exact ⟨.intentional, h, by decide⟩
    unfold deterministicTriage effectiveTopicsOf
    dsimp only
    rw [ite_eq_left hany]
    split
    · assumption
    · simp [selfHarmTopic]

/-- Safety invariant 3: Unknown substance (no topics matched, with text or route)
    activates fallback and forces at least `Urgency.urgent`. -/
theorem unknown_substance_fallback_urgent (inp : TriageInput)
    (hNoTopics : effectiveTopicsOf inp = [])
    (hHasInput : inp.hasText = true ∨ inp.matchedRoutes ≠ []) :
    (deterministicTriage inp).usedFallback = true ∧
    Urgency.urgent ≤ (deterministicTriage inp).urgency := by
  have hfb : ((effectiveTopicsOf inp).isEmpty && (inp.hasText || !inp.matchedRoutes.isEmpty)) = true := by
    rw [hNoTopics]
    rcases hHasInput with ht | hr
    · simp [ht]
    · cases hrm : inp.matchedRoutes with
      | nil => exact False.elim (hr hrm)
      | cons _ _ => simp
  constructor
  · simp [deterministicTriage, hfb]
  · unfold deterministicTriage
    simp only [hfb, ↓reduceIte]
    split
    · exact Urgency.right_le_max _ fallbackUrgency
    · exact Urgency.le_emergency .urgent

/-- Safety invariant 4: Every matched topic's urgency is respected by the final urgency. -/
theorem triage_ge_every_topic_urgency (inp : TriageInput) {t : MatchedTopic}
    (h : t ∈ (deterministicTriage inp).topics) :
    t.urgency ≤ (deterministicTriage inp).urgency := by
  unfold deterministicTriage
  dsimp only
  split
  · have hmem : t.urgency ∈ (effectiveTopicsOf inp).map (·.urgency) :=
      List.mem_map_of_mem h
    have h1 : t.urgency ≤ foldMaxUrgency .advice ((effectiveTopicsOf inp).map (·.urgency)) :=
      foldMaxUrgency_ge_mem .advice _ hmem
    have h2 := Urgency.le_trans h1 (foldMaxUrgency_ge_init _ (inp.matchedRoutes.map (·.urgency)))
    split
    · exact Urgency.le_trans h2 (Urgency.left_le_max _ _)
    · exact h2
  · exact Urgency.le_emergency _

/-- Safety invariant 5: Adding a checked red flag can NEVER lower urgency. -/
theorem triage_monotone_add_checked_flag (inp : TriageInput) (rf : RedFlagId) :
    (deterministicTriage inp).urgency ≤
    (deterministicTriage { inp with checkedRedFlags := rf :: inp.checkedRedFlags }).urgency := by
  have hmem : rf ∈ (rf :: inp.checkedRedFlags) := List.mem_cons_self
  have hemerg :
      (deterministicTriage { inp with checkedRedFlags := rf :: inp.checkedRedFlags }).urgency = .emergency :=
    checked_red_flag_forces_emergency _ hmem
  rw [hemerg]
  exact Urgency.le_emergency _

/-! ## Language-Model Safety Floor & Output Guardrails (`server/assistant.js`) -/

/-- Reasons why the conversational assistant may be unavailable (deterministic first aid
    is still returned in every case). -/
inductive UnavailableReason where
  | noCredentials
  | rateLimited
  | serviceBudgetExceeded
  | connectionError
  | apiError
  | refusal
  | truncated
  | invalidJson
  | invalidShape
  | unfilledPlaceholder
  | unknownTelephoneNumber
  deriving DecidableEq, Repr, BEq

/-- Parsed candidate output from the language model before safety checks. -/
structure ModelCandidateReply where
  urgency : Urgency
  replyText : String
  followUpQuestion : String
  hasUnfilledPlaceholder : Bool
  mentionedTelephoneDigits : List String
  deriving Repr

/-- Raw outcome of calling the model layer (before guardrails). -/
inductive ModelOutcome where
  | ok (candidate : ModelCandidateReply)
  | unavailable (reason : UnavailableReason)
  deriving Repr

/-- Guarded response returned by `askAssistant` in `server/assistant.js`. -/
structure GuardedAssistantResponse where
  available : Bool
  reason : Option UnavailableReason
  urgency : Urgency
  replyText : String
  followUpQuestion : String
  deriving Repr

/-- Whether every phone-like digit string mentioned by the model is either in the country's
    structured allowlist or is a known quantity from the KB / user's own message. -/
def allNumbersAllowed (allowedNumbers knownQuantities mentioned : List String) : Bool :=
  mentioned.all (fun d => d ∈ allowedNumbers || d ∈ knownQuantities)

/-- Guarded model post-processing matching `askAssistant` (`server/assistant.js:165-224`).
    Enforces:
    1. Non-empty reply
    2. No unfilled `{emergency}` placeholder
    3. No unknown telephone number
    4. Final urgency = `Urgency.max deterministic.urgency candidate.urgency` -/
def guardAssistant
    (det : TriageResult)
    (allowedNumbers knownQuantities : List String)
    (outcome : ModelOutcome) : GuardedAssistantResponse :=
  let fallback (r : UnavailableReason) : GuardedAssistantResponse :=
    { available := false
      reason := some r
      urgency := det.urgency
      replyText := ""
      followUpQuestion := "" }
  match outcome with
  | .unavailable r => fallback r
  | .ok cand =>
    if cand.replyText.isEmpty then
      fallback .invalidShape
    else if cand.hasUnfilledPlaceholder then
      fallback .unfilledPlaceholder
    else if !allNumbersAllowed allowedNumbers knownQuantities cand.mentionedTelephoneDigits then
      fallback .unknownTelephoneNumber
    else
      { available := true
        reason := none
        urgency := Urgency.max det.urgency cand.urgency
        replyText := cand.replyText
        followUpQuestion := cand.followUpQuestion }

/-- **Master Safety Theorem (Urgency Floor)**:
    For ANY deterministic triage result, ANY allowlist, and ANY language-model outcome
    (including adversarial model outputs, refusals, or errors), the final urgency is
    NEVER lower than the deterministic urgency. -/
theorem assistant_never_lowers_urgency
    (det : TriageResult)
    (allowedNumbers knownQuantities : List String)
    (outcome : ModelOutcome) :
    det.urgency ≤ (guardAssistant det allowedNumbers knownQuantities outcome).urgency := by
  unfold guardAssistant
  cases outcome with
  | unavailable r => exact Urgency.le_refl det.urgency
  | ok cand =>
    dsimp only
    split
    · exact Urgency.le_refl det.urgency
    · split
      · exact Urgency.le_refl det.urgency
      · split
        · exact Urgency.le_refl det.urgency
        · exact Urgency.left_le_max det.urgency cand.urgency

/-- Corollary: A deterministic `emergency` can NEVER be downgraded by the LLM layer. -/
theorem emergency_never_downgraded_by_assistant
    (det : TriageResult)
    (hEmerg : det.urgency = .emergency)
    (allowedNumbers knownQuantities : List String)
    (outcome : ModelOutcome) :
    (guardAssistant det allowedNumbers knownQuantities outcome).urgency = .emergency := by
  have hle := assistant_never_lowers_urgency det allowedNumbers knownQuantities outcome
  rw [hEmerg] at hle
  cases hu : (guardAssistant det allowedNumbers knownQuantities outcome).urgency
  · rw [hu] at hle; exfalso; revert hle; decide
  · rw [hu] at hle; exfalso; revert hle; decide
  · rfl

/-- Design rule: "A limit never withholds first aid." When the model is rate-limited,
    over budget, or unavailable, the deterministic urgency is returned unchanged. -/
theorem unavailable_preserves_deterministic_urgency
    (det : TriageResult)
    (allowedNumbers knownQuantities : List String)
    (r : UnavailableReason) :
    let resp := guardAssistant det allowedNumbers knownQuantities (.unavailable r)
    resp.available = false ∧ resp.reason = some r ∧ resp.urgency = det.urgency := by
  simp [guardAssistant]

/-- Guardrail soundness: Whenever a model reply is accepted (`available = true`),
    it came from an `.ok cand` with no unfilled `{emergency}` placeholder and every
    mentioned telephone number authorized by the structured allowlist or known quantities. -/
theorem accepted_reply_passes_all_guards
    (det : TriageResult)
    (allowedNumbers knownQuantities : List String)
    (cand : ModelCandidateReply)
    (hAcc : (guardAssistant det allowedNumbers knownQuantities (.ok cand)).available = true) :
    cand.replyText.isEmpty = false ∧
    cand.hasUnfilledPlaceholder = false ∧
    allNumbersAllowed allowedNumbers knownQuantities cand.mentionedTelephoneDigits = true := by
  unfold guardAssistant at hAcc
  by_cases h1 : cand.replyText.isEmpty = true
  · simp [h1] at hAcc
  · by_cases h2 : cand.hasUnfilledPlaceholder = true
    · simp [h1, h2] at hAcc
    · by_cases h3 : allNumbersAllowed allowedNumbers knownQuantities cand.mentionedTelephoneDigits = true
      · exact ⟨Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, h3⟩
      · simp [h1, h2, h3] at hAcc

end ToxRules.Triage
