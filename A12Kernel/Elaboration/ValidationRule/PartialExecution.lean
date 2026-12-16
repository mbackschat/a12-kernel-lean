module

public import A12Kernel.Elaboration.ValidationRule.Execution

@[expose] public section

/-! # Partial-call execution of checked resolved validation rules

A partial call evaluates a checked rule over the call's relevance-normalized preliminary view: a filtered
rule skips before plan construction, an error path outside the relevant set skips before condition reads,
and an admitted row maps only nonrelevant supported leaves to semantic UNKNOWN. Full-call execution and
the steps both share live in [execution](Execution.lean).
-/

namespace A12Kernel

namespace CheckedResolvedValidationRule

/-- A partial call's structural-reference inputs, derived on first use: a key-selected error placement reads
them per fired row, and derived there each row cost the whole document. A caller running many rules shares
one across them. -/
def _root_.A12Kernel.CheckedPartialPreliminary.referenceInputs (preliminary : CheckedPartialPreliminary model) :
    Thunk (Except CheckedMessageCacheError MessageReferenceInputs) :=
  Thunk.mk fun _ => preliminary.messageReferenceInputs

private def partialMessageReferenceInputs
    (references : Thunk (Except CheckedMessageCacheError MessageReferenceInputs)) :
    Except OrdinaryRepeatableRuleEvaluationError MessageReferenceInputs :=
  references.get |>.mapError .messageCache

/-- The addressed context of one partial instance, before any custom-condition callbacks. -/
def _root_.A12Kernel.CheckedPartialPreliminary.addressedValidationContext
    (preliminary : CheckedPartialPreliminary model) (environment : Env)
    (world : Option World := none) : AddressedValidationEvaluationContext model := {
  scalar := {
    fields := { preliminary.index.base.flatContext with world }
    groups := GroupPresenceContext.unavailable
  }
  outer := environment
  input := .partialView preliminary.index.base (partialValidationAddressedCell? preliminary)
}

/-- The relevance-aware verdict of `condition` at `environment` in a partial call. Reached temporal
faults stay distinct from structural errors, for the caller's runtime-failure handler. -/
def _root_.A12Kernel.ValidationCondition.evalPartialAddressedResult (condition : ValidationCondition model)
    (preliminary : CheckedPartialPreliminary model)
    (context : AddressedValidationEvaluationContext model) (environment : Env)
    (repetitionNotUniqueResult? : Option RepetitionNotUniqueResult) :
    Except (Sum OrdinaryRepeatableRuleEvaluationError ScalarTemporalEvaluationFault) Verdict :=
  let checked := preliminary.index.base
  let scope := preliminary.relevance
  let isRelevant : FlatRelevance := fun field =>
    scope.coversField model field environment
  let resolveGroup (groupPath : GroupPath) (current : Env) :=
    (preliminary.groupPresenceState groupPath current false).mapError .group
  let liftLeafError : Sum CheckedAddressingError ScalarTemporalEvaluationFault →
      Sum (Sum OrdinaryRepeatableRuleEvaluationError ScalarTemporalEvaluationFault)
        ScalarTemporalEvaluationFault := fun
    | .inl error => .inl (.inl (.conditionAddressing error))
    | .inr fault => .inr fault
  condition.evalWithTemporalResult context.scalar isRelevant (fun leaf =>
      match leaf.evalAddressedPartial? context scope isRelevant resolveGroup repetitionNotUniqueResult? with
      | some result => result.mapError (fun error => .inl (.conditionAddressing error))
      | none => .error (.inl .unsupportedCondition)) (.error (.inl .unsupportedCondition))
      (onTemporalValueFailure := fun fault => .error (.inr fault))
      (leafRuntimeFault? := fun
        | .inl (.conditionAddressing error) => ValidationCondition.ruleRuntimeFailure? error
        | _ => none)
      (firstFilledResult := fun comparison =>
        match comparison.evaluatePartial? checked environment context.scalar.fields scope context.readPartialCell with
        | none => .error (.inl (.inl .unsupportedCondition))
        | some result => result.mapError liftLeafError)
      (temporalPartialResult? := fun leaf =>
        (leaf.evalTemporalPartialResult? context scope (some resolveGroup)).map
          (Except.mapError liftLeafError))
      (numericResult := fun comparison =>
        match comparison.evalAddressedPartialResult? context scope isRelevant resolveGroup with
        | none => .error (.inl (.inl (.conditionAddressing .temporalUnavailable)))
        | some result => result.mapError liftLeafError)
      (customResult := fun name => (context.scalar.customResult name).mapError
        (fun error => .inl (.conditionAddressing (.customCondition error))))

/-- Evaluate an already-admitted partial instance at a derived target path. The caller owns filtering, relevance admission, and path construction; this helper owns leaf evaluation and message emission. -/
private def evalOrdinaryPartialAdmittedAt
    (rule : CheckedResolvedValidationRule model)
    (preliminary : CheckedPartialPreliminary model)
    (references : Thunk (Except CheckedMessageCacheError MessageReferenceInputs))
    (environment : Env)
    (errorPath : List Nat)
    (repetitionNotUniqueResult? : Option RepetitionNotUniqueResult)
    (failureErrorPath : List Nat := errorPath)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError OrdinaryRuleStep := do
  let context := rule.withCustomConditions (preliminary.addressedValidationContext environment world)
    (.partialEntities preliminary.relevance) registry preliminary.generatedFormalFailures
  let result := rule.condition.core.evalPartialAddressedResult preliminary context environment
    repetitionNotUniqueResult?
  match result with
  | .ok verdict => do
      let outcome ← rule.reanchorSelectedError environment (rule.core.emitAt errorPath verdict)
        (fun _ => partialMessageReferenceInputs references)
      pure (.next environment outcome)
  | .error (.inl error) => throw error
  | .error (.inr (.addressing error)) =>
      if ValidationCondition.caughtByRule error then
        pure (.abort environment (rule.core.emitRuntimeFailureAt failureErrorPath))
      else throw (.conditionAddressing error)
  | .error (.inr _) => pure (.abort environment (rule.core.emitRuntimeFailureAt failureErrorPath))

/-- The checks a scalar rule passes before a partial call reads anything: its error field, or `none` where a
filtered rule or a group target skips. A once or row plan and an unsupported leaf are structural errors. -/
private def addressedPartialGate (rule : CheckedResolvedValidationRule model) :
    Except OrdinaryRepeatableRuleEvaluationError (Option FieldId) := do
  if rule.skipsPartialCall then return none
  let some errorField := rule.errorField? | return none
  match rule.ordinaryIterationPlan with
  | .once _ | .rows _ => throw .unsupportedCondition
  | .scalar =>
      if !rule.supportsOrdinaryRepeatablePartial then
        throw .unsupportedCondition
      pure (some errorField)

/-- A gated scalar rule over a normalized call-local preliminary: the error field's relevance skips it before any
leaf is read. -/
private def evalAddressedPartialGated (rule : CheckedResolvedValidationRule model) (errorField : FieldId)
    (preliminary : CheckedPartialPreliminary model) (world : Option World)
    (registry : CustomValidationRegistry model)
    (references : Thunk (Except CheckedMessageCacheError MessageReferenceInputs)) :
    Except OrdinaryRepeatableRuleEvaluationError PartialRuleOutcome := do
  if !preliminary.relevance.coversFieldAtBoundLevels model
      errorField rule.partialErrorBoundLevels [] then
    pure .skipped
  else
    pure (.evaluated
      (← rule.evalOrdinaryPartialAdmittedAt preliminary references [] [] none (world := world)
        (registry := registry)).outcome)

/-- Execute one checked nonrepeatable addressed rule against an already-normalized partial preliminary view,
which a caller running many rules derives once per call. -/
@[no_expose] def evalAddressedPartialPrepared
    (rule : CheckedResolvedValidationRule model)
    (preliminary : CheckedPartialPreliminary model)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {})
    (references : Thunk (Except CheckedMessageCacheError MessageReferenceInputs) := preliminary.referenceInputs) :
    Except OrdinaryRepeatableRuleEvaluationError PartialRuleOutcome := do
  let some errorField ← rule.addressedPartialGate | return .skipped
  rule.evalAddressedPartialGated errorField preliminary world registry references

/-- Execute one checked nonrepeatable addressed rule against the normalized partial document view. The scalar iteration plan fixes the empty environment and root error path; filtering and error-field relevance still gate execution before addressed leaf reads, while unsupported shapes and addressing failures remain structural errors outside semantic UNKNOWN. -/
@[no_expose] def evalAddressedPartial
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model)
    (scope : ValidationRelevanceScope)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError PartialRuleOutcome := do
  let some errorField ← rule.addressedPartialGate | return .skipped
  let preliminary ←
    checked.applyPartialGeneratedPreliminaryForScope scope
      |>.mapError .preliminary
  rule.evalAddressedPartialGated errorField preliminary world registry preliminary.referenceInputs

/-- Once the call's preliminary is derived, the scalar entry equals its prepared form. -/
theorem evalAddressedPartial_eq_prepared (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model) (scope : ValidationRelevanceScope)
    (preliminary : CheckedPartialPreliminary model)
    (derived : checked.applyPartialGeneratedPreliminaryForScope scope = .ok preliminary)
    (world : Option World) (registry : CustomValidationRegistry model) :
    rule.evalAddressedPartial checked scope world registry =
      rule.evalAddressedPartialPrepared preliminary world registry := by
  unfold evalAddressedPartial evalAddressedPartialPrepared
  cases rule.addressedPartialGate with
  | error => rfl
  | ok gate => cases gate <;> simp [derived, bind, Except.bind, Except.mapError]

/-- Evaluate one validation-produced ordinary environment against an already-normalized partial preliminary view. An error path not relevant at the plan's bound levels skips before addressed reads; an admitted row maps only nonrelevant supported leaves to semantic UNKNOWN. -/
@[no_expose] def evalOrdinaryRepeatablePartialAtPrepared
    (rule : CheckedResolvedValidationRule model)
    (preliminary : CheckedPartialPreliminary model)
    (environment : Env)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {})
    (references : Thunk (Except CheckedMessageCacheError MessageReferenceInputs) := preliminary.referenceInputs) :
    Except OrdinaryRepeatableRuleEvaluationError
      (Env × PartialRuleOutcome) := do
  if !rule.supportsOrdinaryRepeatablePartial then
    throw .unsupportedCondition
  let checked := preliminary.index.base
  let some errorField := rule.errorField? | throw .unsupportedCondition
  if !preliminary.relevance.coversFieldAtBoundLevels model errorField
      rule.partialErrorBoundLevels (rule.partialErrorGateRow environment) then
    pure (environment, .skipped)
  -- Outside the selected row the rule has no instance.
  else if (← rule.selectedRowEnvironments
      (fun _ => partialMessageReferenceInputs references) [environment]).isEmpty then
    pure (environment, .skipped)
  else
    let repetitionNotUniqueResults ←
      rule.repetitionNotUniqueResults checked preliminary.relevance [environment]
    let result? :=
      repetitionNotUniqueResults.find? fun result =>
        result.row == environment
    let errorPath ← rule.errorPathAt environment
    let outcome ←
      rule.evalOrdinaryPartialAdmittedAt preliminary references
        environment errorPath result? (world := world) (registry := registry)
    pure (environment, .evaluated outcome.outcome)

/-- Convenience boundary for one row when the caller has not retained the call-local preliminary certificate. Filtered whole-rule execution still owns its earlier skip. -/
def evalOrdinaryRepeatablePartialAt
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model)
    (scope : ValidationRelevanceScope) (environment : Env)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError
      (Env × PartialRuleOutcome) := do
  let preliminary ←
    checked.applyPartialGeneratedPreliminaryForScope scope
      |>.mapError .preliminary
  rule.evalOrdinaryRepeatablePartialAtPrepared preliminary environment world registry

/-- Execute the once plan against an already-normalized partial preliminary view. A filtered rule skips before plan construction, an error path absent from the relevant set skips before condition reads, and an admitted path bypasses the full root-content gate. A once plan binds no repeatable level for this gate even though its message pointer defaults to the all-one environment. Relevance never creates the target row. -/
@[no_expose] def evalOrdinaryOncePartialPrepared
    (rule : CheckedResolvedValidationRule model)
    (preliminary : CheckedPartialPreliminary model)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {})
    (references : Thunk (Except CheckedMessageCacheError MessageReferenceInputs) := preliminary.referenceInputs) :
    Except OrdinaryRepeatableRuleEvaluationError
      PartialOnceRuleOutcome := do
  if rule.skipsPartialCall then return .skipped
  let some errorField := rule.errorField? | return .skipped
  if !rule.supportsOrdinaryRepeatablePartial then
    throw .unsupportedCondition
  let environment ← rule.onceEnvironment
  if !preliminary.relevance.coversFieldAtBoundLevels model errorField
      rule.partialErrorBoundLevels environment then
    pure .skipped
  else
    let errorPath ← rule.errorPathAt environment
    let outcome ←
      rule.evalOrdinaryPartialAdmittedAt preliminary references
        environment errorPath none (world := world) (registry := registry)
    pure (.evaluated environment outcome.outcome)

/-- Convenience once boundary that prepares the normalized call-local view only after the rule-wide filter skip. -/
def evalOrdinaryOncePartial
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model)
    (scope : ValidationRelevanceScope)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError
      PartialOnceRuleOutcome := do
  if rule.skipsPartialCall then return .skipped
  let preliminary ←
    checked.applyPartialGeneratedPreliminaryForScope scope
      |>.mapError .preliminary
  rule.evalOrdinaryOncePartialPrepared preliminary world registry

/-- Execute a checked partial ordinary rule over one normalized call-local preliminary view and the validation row domain. Filtered rules skip before row construction. Error-path relevance is compared over the whole error path, at the first row of every level the rule does not iterate, and never becomes document topology. -/
@[no_expose] def evalOrdinaryRepeatablePartialPrepared
    (rule : CheckedResolvedValidationRule model)
    (preliminary : CheckedPartialPreliminary model)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {})
    (references : Thunk (Except CheckedMessageCacheError MessageReferenceInputs) := preliminary.referenceInputs) :
    Except OrdinaryRepeatableRuleEvaluationError
      PartialRepeatableRuleOutcome := do
  if rule.skipsPartialCall then return .skipped
  if !rule.supportsOrdinaryRepeatablePartial then
    throw .unsupportedCondition
  let iterationScope ← match rule.iterationScope with
    | some iterationScope => pure iterationScope
    | none => throw .missingIterationScope
  let some errorDeclaration := rule.errorPlacement.fieldDeclaration? | throw .unsupportedCondition
  let errorField := errorDeclaration.id
  let checked := preliminary.index.base
  -- A partial call walks full validation's declared-capacity domain with the content gate
  -- overridden, so a relevant row the document lacks is evaluated (spec/10 §5): `[Qty] < 100`
  -- fires at each declared `Items` row of an empty document (generated-requiredness capture,
  -- partial channel, 2026-10-24).
  let environments ←
    checked.fullValidationRowEnvironments iterationScope (ungated := true)
      |>.mapError toOrdinaryRowEnvironmentError
  let environments ← rule.selectedRowEnvironments
    (fun _ => partialMessageReferenceInputs references) environments
  let boundLevels := rule.partialErrorBoundLevels
  let gateRow := rule.partialErrorGateRow
  let rows := environments.map fun environment =>
    (environment, preliminary.relevance.coversFieldAtBoundLevels model errorField boundLevels (gateRow environment))
  let admittedEnvironments := rows.filterMap fun (environment, admitted) =>
    if admitted then some environment else none
  let repetitionNotUniqueResults ←
    if admittedEnvironments.isEmpty then
      pure []
    else
      rule.repetitionNotUniqueResults checked preliminary.relevance
        admittedEnvironments
  let repetitionNotUniqueTable := RepetitionNotUniqueTable.of repetitionNotUniqueResults
  let failureErrorPath ← match preliminary.relevance.iteratorStart? model errorDeclaration.path
      boundLevels environments gateRow with
    | none => pure []
    | some first => rule.errorPathAt first
  let rec evaluate : List (Env × Bool) → Except OrdinaryRepeatableRuleEvaluationError
      (List (Env × PartialRuleOutcome))
    | [] => pure []
    | (environment, admitted) :: remaining => do
        if !admitted then
          pure ((environment, .skipped) :: (← evaluate remaining))
        else
          let result? := repetitionNotUniqueTable.find? environment
          let errorPath ← rule.errorPathAt environment
          match ← rule.evalOrdinaryPartialAdmittedAt preliminary references environment
              errorPath result? failureErrorPath world registry with
          | .next row outcome => pure ((row, .evaluated outcome) :: (← evaluate remaining))
          | .abort row outcome => pure [(row, .evaluated outcome)]
  pure (.evaluated (← evaluate rows))

/-- Convenience whole-rule boundary that prepares one normalized call-local view only after the rule-wide filter skip, then delegates every row to the prepared evaluator. -/
def evalOrdinaryRepeatablePartial
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model)
    (scope : ValidationRelevanceScope)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError
      PartialRepeatableRuleOutcome := do
  if rule.skipsPartialCall then return .skipped
  let preliminary ←
    checked.applyPartialGeneratedPreliminaryForScope scope
      |>.mapError .preliminary
  rule.evalOrdinaryRepeatablePartialPrepared preliminary world registry

/-- Once the call's preliminary is derived, the once entry equals its prepared form. -/
theorem evalOrdinaryOncePartial_eq_prepared (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model) (scope : ValidationRelevanceScope)
    (preliminary : CheckedPartialPreliminary model)
    (derived : checked.applyPartialGeneratedPreliminaryForScope scope = .ok preliminary)
    (world : Option World) (registry : CustomValidationRegistry model) :
    rule.evalOrdinaryOncePartial checked scope world registry =
      rule.evalOrdinaryOncePartialPrepared preliminary world registry := by
  unfold evalOrdinaryOncePartial
  cases h : rule.skipsPartialCall <;>
    simp [derived, bind, Except.bind, Except.mapError, evalOrdinaryOncePartialPrepared, h]

/-- Once the call's preliminary is derived, the row entry equals its prepared form. -/
theorem evalOrdinaryRepeatablePartial_eq_prepared (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model) (scope : ValidationRelevanceScope)
    (preliminary : CheckedPartialPreliminary model)
    (derived : checked.applyPartialGeneratedPreliminaryForScope scope = .ok preliminary)
    (world : Option World) (registry : CustomValidationRegistry model) :
    rule.evalOrdinaryRepeatablePartial checked scope world registry =
      rule.evalOrdinaryRepeatablePartialPrepared preliminary world registry := by
  unfold evalOrdinaryRepeatablePartial
  cases h : rule.skipsPartialCall <;>
    simp [derived, bind, Except.bind, Except.mapError, evalOrdinaryRepeatablePartialPrepared, h]

end CheckedResolvedValidationRule

end A12Kernel
