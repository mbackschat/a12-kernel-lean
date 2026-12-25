module

public import A12Kernel.Reference.Dm.Document
public meta import A12Kernel.Reference.Dm.Document
public import A12Kernel.Reference.Dm.ParallelValidation
public meta import A12Kernel.Reference.Dm.ParallelValidation
public import A12Kernel.Reference.Dm.GeneratedComputationRule
public meta import A12Kernel.Reference.Dm.GeneratedComputationRule
public import A12Kernel.Elaboration.ValidationCondition.Omission
public meta import A12Kernel.Elaboration.ValidationCondition.Omission

@[expose] public section

/-! # Replaying one retained observation row through Lean

For one document row this compares, rule by rule, the messages Lean fires against the messages the
Kernel reported under the same code. A rule is the unit of comparison because it is the unit a
divergence is fixed in, and a code the Kernel reports for no rule (a formal check, a mandatory
field) is outside this comparison. Each rule ends in one of the replay's tiers: it matches, it
diverges (tier 1: a different message set), or Lean cannot represent it (tier 2: the refusal names
the construct no carrier admits).
-/

namespace A12Kernel.Dm

inductive RuleStatus
  | matched
  | diverged (lean kernel : List ObservedMessage)
  | divergedReferences (lean kernel : List String)
  | refused (refusal : Refusal)
  | runFault (detail : String)
  deriving Repr

/-- A rule's verdict, and separately its fired messages' reference channels, compared only where the
messages themselves matched: the channels are a separate observation of the same messages. -/
structure RuleVerdict where
  rule : DmRule
  status : RuleStatus
  references : Option RuleStatus := none
  deriving Repr

def RuleStatus.tier : RuleStatus → String
  | .matched => "match"
  | .diverged _ _ | .divergedReferences _ _ => "tier1"
  | .refused _ => "tier2"
  | .runFault _ => "fault"

def RuleStatus.detail : RuleStatus → String
  | .matched => ""
  | .diverged lean kernel => s!"Divergence\tlean={lean} kernel={kernel}"
  | .divergedReferences lean kernel => s!"References\tlean={lean} kernel={kernel}"
  | .refused refusal => s!"{refusal.construct}\t{oneLine refusal.detail}"
  | .runFault detail => s!"Fault\t{oneLine detail}"

/-- The rules full validation runs: the authored ones, then each computation's generated rule. A
computation whose target path has no group-relative reading keeps an unparsable condition, so it is
refused rather than silently dropped. -/
def validationRules (model : DmModel) (language : Language) : List DmRule :=
  model.rules ++ model.computations.map fun computation =>
    (computation.generatedRule? language).getD
      { group := computation.group, name := computation.name, errorEntityRelPath := computation.targetRelPath
        errorCode := computation.effectiveCode, condition := "(", severity := "ERROR" }

/-- The model path of a rule's error field as an unindexed message pointer spells it. The path is
written relative to the rule element, one level below its declaring group, and read lexically as the
reader reads it. -/
def errorFieldPath (rule : DmRule) : String :=
  let segments := rule.errorEntityRelPath.splitOn "/"
  let path := match lexicalErrorPath rule.group rule.errorEntityRelPath with
    | some path => path
    | none => if segments.head? == some "" then segments.drop 1 else
      let ups := (segments.takeWhile (· == "..")).length
      rule.group.take (rule.group.length + 1 - ups) ++ segments.drop ups
  "/".intercalate path

/-- A message pointer without its row coordinates or partial-pointer prefix. -/
def unindexedPointer (pointer : String) : String :=
  "/".intercalate (((pointer.splitOn "/").filter (· != "")).map fun segment => (segment.splitOn "[").head!)

private def errorAt (group : GroupPath) (errorEntityRelPath : String) : DmRule :=
  { group, name := "", errorEntityRelPath, errorCode := "", condition := "", severity := "" }

example : errorFieldPath (errorAt ["Form", "Rows"] "../../Total") = "Form/Total" ∧
    errorFieldPath (errorAt ["Form"] "../Rows/X") = "Form/Rows/X" ∧
    errorFieldPath (errorAt ["Form"] "../Rows/../X") = "Form/X" ∧
    unindexedPointer "/Form[1]/Rows[0]/X" = "Form/Rows/X" := by native_decide

/-- One message's reference channels as the probe reports them: its pointer and type, and the
`referenced` and `fillToFix` pointer sets, each sorted because the Kernel collects them in hash sets. -/
structure ObservedReferences where
  message : ObservedMessage
  referenced : List String
  fillToFix : List String
  deriving Repr, BEq, Inhabited

def ObservedReferences.render (observed : ObservedReferences) : String :=
  s!"{observed.message} referenced={observed.referenced} fillToFix={observed.fillToFix}"

private def sortedSet (pointers : List String) : List String :=
  pointers.eraseDups.mergeSort (compare · · != .gt)

private def observedReferences (model : FlatModel) (message : FlatRuleMessage)
    (references : ValidationMessageReferences) : ObservedReferences :=
  { message := observe model message
    referenced := sortedSet (references.referenced.map (renderFieldPointer model))
    fillToFix := sortedSet (references.fillToFix.map (renderFieldPointer model)) }

/-- Compare the projected channels with the Kernel's as sets, message by message. -/
private def compareReferences (lean kernel : List ObservedReferences) : RuleStatus :=
  let normalize (observed : List ObservedReferences) : List String :=
    (observed.map ObservedReferences.render).mergeSort (fun a b => compare a b != .gt)
  let kernel := kernel.map fun (observed : ObservedReferences) =>
    { observed with referenced := sortedSet observed.referenced, fillToFix := sortedSet observed.fillToFix }
  if normalize lean == normalize kernel then .matched
  else .divergedReferences (normalize lean) (normalize kernel)

/-- Project every fired message's reference channels at the environment it fired at, with the
message-cache inputs of full validation for selected operands, and compare them as sets. Full validation's
inputs and its message-cache inputs depend on the document alone, so the caller builds them once per document
(`input`, `documentInputs`); built per rule they were most of a replay's time (2026-11-16). -/
@[no_expose] def replayReferences (model : FlatModel) (rule : CheckedResolvedValidationRule model) (fired : List (Env × FlatRuleMessage))
    (kernel : List ObservedReferences) (input : Option (FullValidationInput model))
    (documentInputs : Option MessageReferenceInputs) : RuleStatus :=
  let repetitionAt := (input.bind (rule.fullRowsAndRepetitionResultsFrom · |>.toOption)).map
    fun (_, results) environment => results.find? (·.row == environment)
  let inputs := documentInputs.map ({ · with repetitionAt })
  match fired.mapM fun (environment, message) =>
      (rule.condition.core.messageReferences message environment inputs).map
        (observedReferences model message) with
  | .error error => .refused { construct := "References", detail := (repr error).pretty }
  | .ok lean => compareReferences lean kernel

/-- The parallel counterpart: each fired row projects its reference channels at its own resolved join
row, so a duplicate side or an unmatched side is pointed at as the error pointer is. -/
@[no_expose] def replayParallelReferences (model : FlatModel) (document : CheckedDocument model)
    (rule : CheckedParallelFieldRule model) (kernel : List ObservedReferences)
    (world : Option World := none) (registry : CustomValidationRegistry model := {})
    (input : Option (FullValidationInput model) := none) : RuleStatus :=
  let projected := match input with
    | some input => runParallelRuleReferencesWith input rule world registry
    | none => runParallelRuleReferences document rule world registry
  match projected with
  | .error detail => .runFault detail
  | .ok fired =>
      match fired.mapM fun (message, references) => references.map (observedReferences model message) with
      | .error error => .refused { construct := "References", detail := (repr error).pretty }
      | .ok lean => compareReferences lean kernel

private def sortedMessages (messages : List ObservedMessage) : List ObservedMessage :=
  messages.mergeSort (compare · · != .gt)

/-- The entries of `xs` filed by a key, so a caller selecting the entries of many keys reads one slot per key
rather than filtering the whole list per key. A value, not a closure: a lookup closed over its table is
eta-expanded by the compiler and rebuilds the table per call (`KeySet`). -/
structure Filed (κ α : Type) where
  slots : Nat
  table : Array (List (κ × α))

def Filed.of [Hashable κ] (key : α → κ) (xs : List α) : Filed κ α :=
  let slots := xs.length + 1
  ⟨slots, slotted slots (fun (k, _) => (hash k).toNat) (xs.map fun x => (key x, x))⟩

/-- The entries filed under `key`, in their order in the list. -/
def Filed.get [BEq κ] [Hashable κ] (filed : Filed κ α) (key : κ) : List α :=
  ((filed.table.getD ((hash key).toNat % filed.slots) []).filter (·.1 == key)).map (·.2)

/-- A Kernel message's attribution key: its code and its unindexed pointer. A message is one a rule raised
when this is the rule's code and error field. -/
private def attributionKey (message : ObservedMessage) : String × String :=
  (message.code, unindexedPointer message.pointer)

/-- Every rule full validation runs, each checked for comparison. A message names its code and error
field, so only two rules sharing both cannot be told apart, and such a rule is refused. None of this reads a
document, so a caller replaying many documents checks once: per document, every rule's check validated the
model again and compared its code and error field with every other rule's (2026-11-16). -/
@[no_expose] def checkedReplayRules (model : DmModel) (language : Language) (world : World) :
    List (DmRule × Lowering (CheckedDmValidationRule model.flat)) :=
  -- The model's check is bound before its instance so that the compiler cannot copy it into the loop (LF229).
  let validity := model.flat.checkValidity
  have : FlatModel.Validity model.flat := ⟨.pure validity, rfl⟩
  let keyed := (validationRules model language).map fun rule => (rule, (rule.errorCode, errorFieldPath rule))
  let slots := keyed.length + 1
  let byKey := slotted slots (fun (_, key) => (hash key).toNat) keyed
  let attempts := keyed.map fun (rule, key) =>
    let shared := ((byKey.getD ((hash key).toNat % slots) []).filter (·.2 == key)).length > 1
    if shared then .settled (.error { construct := "ErrorCode", detail := s!"{rule.errorCode} is shared" })
    else validationRuleAttempt model language world rule
  (keyed.map (·.1)).zip (finishAttempts model.flat attempts)

/-- Run one checked rule for one partial-validation call over a caller-supplied relevant set. Each plan
applies its own call-local partial preliminary, so it reads the checked document, not full validation's. -/
def runRulePartial (world : World) (checked : CheckedDocument model) (relevant : List RelevantEntityPattern)
    (rule : CheckedDmValidationRule model) (registry : CustomValidationRegistry model := {}) :
    Except String (List FlatRuleMessage) :=
  let scope := ValidationRelevanceScope.partialSet relevant
  let failed (error : OrdinaryRepeatableRuleEvaluationError) : Except String (List FlatRuleMessage) :=
    .error (repr error).pretty
  match rule with
  | .parallel parallel => runPartialParallelRule checked parallel relevant none (some world) registry
  | .ordinary ordinary =>
      match ordinary.ordinaryIterationPlan with
      | .rows _ =>
          match ordinary.evalOrdinaryRepeatablePartial checked scope (some world) registry with
          | .ok .skipped => .ok []
          | .ok (.evaluated rows) => .ok (rows.filterMap fun
              | (_, .evaluated outcome) => outcome.message?
              | (_, .skipped) => none)
          | .error error => failed error
      | .once _ =>
          match ordinary.evalOrdinaryOncePartial checked scope (some world) registry with
          | .ok .skipped => .ok []
          | .ok (.evaluated _ outcome) => .ok outcome.message?.toList
          | .error error => failed error
      | .scalar =>
          match ordinary.evalAddressedPartial checked scope (some world) registry with
          | .ok .skipped => .ok []
          | .ok (.evaluated outcome) => .ok outcome.message?.toList
          | .error error => failed error

/-- `runRulePartial` over a preliminary the caller derived once for the call from the same relevant set. -/
def runRulePartialPrepared (world : World) (preliminary : CheckedPartialPreliminary model)
    (rule : CheckedDmValidationRule model) (registry : CustomValidationRegistry model := {})
    (references : Thunk (Except CheckedMessageCacheError MessageReferenceInputs) := preliminary.referenceInputs) :
    Except String (List FlatRuleMessage) :=
  let failed (error : OrdinaryRepeatableRuleEvaluationError) : Except String (List FlatRuleMessage) :=
    .error (repr error).pretty
  match rule with
  | .parallel parallel => runPartialParallelRulePrepared preliminary parallel none (some world) registry
  | .ordinary ordinary =>
      match ordinary.ordinaryIterationPlan with
      | .rows _ =>
          match ordinary.evalOrdinaryRepeatablePartialPrepared preliminary (some world) registry references with
          | .ok .skipped => .ok []
          | .ok (.evaluated rows) => .ok (rows.filterMap fun
              | (_, .evaluated outcome) => outcome.message?
              | (_, .skipped) => none)
          | .error error => failed error
      | .once _ =>
          match ordinary.evalOrdinaryOncePartialPrepared preliminary (some world) registry references with
          | .ok .skipped => .ok []
          | .ok (.evaluated _ outcome) => .ok outcome.message?.toList
          | .error error => failed error
      | .scalar =>
          match ordinary.evalAddressedPartialPrepared preliminary (some world) registry references with
          | .ok .skipped => .ok []
          | .ok (.evaluated outcome) => .ok outcome.message?.toList
          | .error error => failed error

/-- Once the call's preliminary is derived, each rule's partial run equals its prepared run. -/
theorem runRulePartial_eq_prepared (world : World) (checked : CheckedDocument model)
    (relevant : List RelevantEntityPattern) (preliminary : CheckedPartialPreliminary model)
    (derived : checked.applyPartialGeneratedPreliminary relevant = .ok preliminary)
    (rule : CheckedDmValidationRule model) (registry : CustomValidationRegistry model) :
    runRulePartial world checked relevant rule registry = runRulePartialPrepared world preliminary rule registry := by
  have forScope : checked.applyPartialGeneratedPreliminaryForScope (.partialSet relevant) = .ok preliminary := by
    rw [← CheckedDocument.applyPartialGeneratedPreliminary_eq]; exact derived
  cases rule with
  | parallel parallel =>
      simp [runRulePartial, runRulePartialPrepared, runPartialParallelRule, derived, bind, Except.bind,
        Except.mapError]
  | ordinary ordinary =>
      simp only [runRulePartial, runRulePartialPrepared]
      cases ordinary.ordinaryIterationPlan <;>
        simp [CheckedResolvedValidationRule.evalOrdinaryRepeatablePartial_eq_prepared _ _ _ _ forScope,
          CheckedResolvedValidationRule.evalOrdinaryOncePartial_eq_prepared _ _ _ _ forScope,
          CheckedResolvedValidationRule.evalAddressedPartial_eq_prepared _ _ _ _ forScope]

/-- Every rule of one partial call over `relevant`, its preliminary derived once for the call rather than once
per rule; where it cannot be derived each rule takes its own route, reporting as `runRulePartial` does. -/
def runRulesPartial (world : World) (checked : CheckedDocument model) (relevant : List RelevantEntityPattern)
    (rules : List (CheckedDmValidationRule model)) (registry : CustomValidationRegistry model := {}) :
    List (Except String (List FlatRuleMessage)) :=
  match checked.applyPartialGeneratedPreliminary relevant with
  | .ok preliminary =>
      let references := preliminary.referenceInputs
      rules.map (runRulePartialPrepared world preliminary · registry references)
  | .error _ => rules.map (runRulePartial world checked relevant · registry)

/-- `runRulesPartial` is `runRulePartial` per rule. -/
theorem runRulesPartial_eq (world : World) (checked : CheckedDocument model)
    (relevant : List RelevantEntityPattern) (rules : List (CheckedDmValidationRule model))
    (registry : CustomValidationRegistry model) :
    runRulesPartial world checked relevant rules registry =
      rules.map (runRulePartial world checked relevant · registry) := by
  unfold runRulesPartial
  split
  · next preliminary derived =>
      exact List.map_congr_left fun rule _ => (runRulePartial_eq_prepared world checked relevant preliminary derived rule registry).symm
  · rfl

/-- The partial-validation counterpart of `replayCheckedRules` for one caller-supplied relevant set,
attributing the Kernel's partial messages the same way. Message rendering and the reference channels are
not compared on this channel. -/
@[no_expose] def replayCheckedRulesPartial (model : DmModel) (world : World)
    (rules : List (DmRule × Lowering (CheckedDmValidationRule model.flat)))
    (checked : CheckedDocument model.flat) (relevant : List RelevantEntityPattern)
    (kernel : List ObservedMessage) (registry : CustomValidationRegistry model.flat := {}) :
    List RuleVerdict :=
  let kernelAt := Filed.of attributionKey kernel
  let preliminary := checked.applyPartialGeneratedPreliminary relevant
  let references := preliminary.toOption.map (·.referenceInputs)
  rules.map fun (rule, check) =>
    let expected := sortedMessages (kernelAt.get (rule.errorCode, errorFieldPath rule))
    match check with
    | .error refusal => { rule, status := .refused refusal }
    | .ok checked' =>
        let run := match preliminary with
          | .ok preliminary => runRulePartialPrepared world preliminary checked' registry
              (references.getD preliminary.referenceInputs)
          | .error _ => runRulePartial world checked relevant checked' registry
        match run with
        | .error detail => { rule, status := .runFault detail }
        | .ok messages =>
            let actual := sortedMessages (messages.map (observe model.flat))
            { rule, status := if actual == expected then .matched else .diverged actual expected }

/-- `replayCheckedRulesPartial` with the rules checked for this call. -/
@[no_expose] def replayRulesPartial (model : DmModel) (language : Language) (world : World)
    (checked : CheckedDocument model.flat) (relevant : List RelevantEntityPattern)
    (kernel : List ObservedMessage) (registry : CustomValidationRegistry model.flat := {}) :
    List RuleVerdict :=
  replayCheckedRulesPartial model world (checkedReplayRules model language world) checked relevant kernel registry

/-- Compare every authored and generated rule of `model`, checked by `checkedReplayRules`, on one checked
document against the Kernel's messages, attributed by code and error field. A custom condition resolves
through `registry`, the host's factories. -/
@[no_expose] def replayCheckedRules (model : DmModel) (world : World)
    (rules : List (DmRule × Lowering (CheckedDmValidationRule model.flat)))
    (checked : CheckedDocument model.flat) (kernel : List ObservedMessage)
    (kernelReferences : List ObservedReferences := [])
    (registry : CustomValidationRegistry model.flat := {}) :
    List RuleVerdict :=
  -- Rules read required-empty cells as formally unavailable (spec/03 §B.2), so they run on the
  -- document carrying full validation's generated `.required` findings.
  let validated := checked.fullValidationDocument
  -- Full validation's inputs and its message-cache inputs are built once for the document. Where its
  -- preliminary fails, each rule keeps its own per-call route, whose error a rule reports.
  let preliminary := validated.toOption.map (·.applyFullIndexPreliminary)
  let input := match preliminary with
    | some (.ok staged) => some (FullValidationInput.ofPreliminary staged)
    | _ => none
  -- The Kernel's messages are filed by attribution once per document rather than filtered per rule.
  let kernelAt := Filed.of attributionKey kernel
  let referencesAt := Filed.of (attributionKey ·.message) kernelReferences
  rules.map fun (rule, check) =>
    let key := (rule.errorCode, errorFieldPath rule)
    let expected := sortedMessages (kernelAt.get key)
    match check, validated with
    | .error refusal, _ => { rule, status := .refused refusal }
    | .ok _, .error error => { rule, status := .runFault (repr error).pretty }
    | .ok checked', .ok document =>
        let run : Except String (List FlatRuleMessage × Option (List (Env × FlatRuleMessage))) :=
          match checked' with
          | .parallel _ => match input with
              | some input => (runValidationRuleWith world input checked' (registry := registry)).map (·, none)
              | none => (runValidationRule world document checked' (registry := registry)).map (·, none)
          | .ordinary ordinary =>
              let fired := match input with
                | some input => runRuleAtWith world input ordinary registry
                | none => runRuleAt world document ordinary registry
              fired.map fun fired => (fired.map (·.2), some fired)
        match run with
        | .error detail => { rule, status := .runFault detail }
        | .ok (messages, fired) =>
            let actual := sortedMessages (messages.map (observe model.flat))
            if actual != expected then { rule, status := .diverged actual expected } else
            let references := match checked', fired with
              | .parallel parallel, _ => some (replayParallelReferences model.flat document parallel
                  (referencesAt.get key) (some world) registry input)
              | .ordinary ordinary, some fired => some (replayReferences model.flat ordinary fired
                  (referencesAt.get key) input (input.bind (·.references.get.toOption)))
              | .ordinary _, none => none
            { rule, status := .matched, references }

/-- `replayCheckedRules` with the rules checked for this call. -/
@[no_expose] def replayRules (model : DmModel) (language : Language) (world : World)
    (checked : CheckedDocument model.flat) (kernel : List ObservedMessage)
    (kernelReferences : List ObservedReferences := [])
    (registry : CustomValidationRegistry model.flat := {}) :
    List RuleVerdict :=
  replayCheckedRules model world (checkedReplayRules model language world) checked kernel kernelReferences registry

end A12Kernel.Dm
