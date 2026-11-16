module

public import A12Kernel.Elaboration.StringContext
public import A12Kernel.Elaboration.ValidationCondition
public import A12Kernel.Elaboration.ValidationCondition.ErrorReferences
public import A12Kernel.Elaboration.ValidationCondition.ErrorSelection
public import A12Kernel.Elaboration.ValidationRule.AssemblyError
public import A12Kernel.Elaboration.ValidationRule.ErrorPlacement
public import A12Kernel.Elaboration.CheckedIndexPreliminary
public import A12Kernel.Elaboration.CheckedStarDocument
public import A12Kernel.Elaboration.CustomValidationInvocation
public import A12Kernel.Semantics.ValidationRule

@[expose] public section

/-! # Checked resolved validation rules and their execution

A checked rule pairs an existing checked flat or mixed condition with its resolved error entity, a field or a group, and its placement. This module owns full, partial, once and ordinary repeatable execution of such a rule; [assembly](../ValidationRule.lean) constructs it.
-/

namespace A12Kernel

/-- A checked mixed rule cannot be evaluated from a scalar context when its condition retains an addressed source. This is missing execution context, not a semantic validation result. -/
inductive ValidationEvaluationError where
  | addressedContextRequired
  deriving Repr, DecidableEq

/-- Structural failures from checked ordinary repeatable rule execution remain outside semantic UNKNOWN. -/
inductive OrdinaryRepeatableRuleEvaluationError where
  | missingIterationScope
  | incoherentIterationScope (scope : List RepeatableLevel)
  | unsupportedCondition
  | incoherentRow (row : RowAddr)
  | addressing (error : CheckedAddressingError)
  | conditionAddressing (error : CheckedAddressingError)
  | preliminary (error : CheckedIndexPreliminaryError)
  | messageCache (error : CheckedMessageCacheError)
  | messageReference (error : ReferenceProjectionError)
  deriving Repr, DecidableEq

/-- The checked ordinary rule's value-independent execution shape. A once plan pins every repeatable error-field level to row 1 without claiming that row exists in document topology. -/
inductive OrdinaryRuleIterationPlan where
  | scalar
  | once (errorScope : List RepeatableLevel)
  | rows (scope : List RepeatableLevel)
  deriving Repr, DecidableEq

/-- Partial execution distinguishes a whole-rule filtered skip from the ordered validation-row scan; each environment then keeps the iteration-bound error-path gate separate from every evaluated verdict. -/
inductive PartialRepeatableRuleOutcome where
  | skipped
  | evaluated (rows : List (Env × PartialRuleOutcome))
  deriving Repr, DecidableEq

/-- Preserve the observable distinction between no rule evaluation and one evaluated pinned instance; UNKNOWN remains inside the evaluated outcome. -/
inductive PartialOnceRuleOutcome where
  | skipped
  | evaluated (environment : Env) (outcome : FlatRuleOutcome)
  deriving Repr, DecidableEq

/-- The error path may extend the condition's iteration scope: its remaining coordinates stay at one (RuleIterationLimitCreator; retained iteration-domain GroupSeen controls). A mixed rule with no per-row scope may retain a repeatable error path for once evaluation; scalar flat-rule assembly keeps its nonrepeatable invariant. -/
def ruleErrorScopeCompatible (allowRepeatableOnce : Bool)
    (errorScope : List RepeatableLevel) :
    Option (List RepeatableLevel) → Bool
  | none => allowRepeatableOnce || errorScope.isEmpty
  | some scope => scope.isPrefixOf errorScope

/-- A complete resolved rule whose condition and explicit error entity are certified against the same validated model. The condition projection and reference traversal are parameters so flat and mixed rules share one metadata certificate. -/
structure CheckedResolvedRule (allowRepeatableOnce : Bool)
    (model : FlatModel)
    (CheckedCondition CoreCondition : Type)
    (coreOf : CheckedCondition → CoreCondition)
    (referencesEntity : CoreCondition → RuleErrorEntity → Bool)
    (iterationScopeOf : CoreCondition →
      Except ValidationCondition.RuleIterationScopeError
        (Option (List RepeatableLevel))) where
  condition : CheckedCondition
  errorEntity : RuleErrorEntity
  errorCode : String
  severity : ValidationSeverity
  messagePlan : MessageRenderPlan
  errorPlacement : RuleErrorPlacement
  errorPlacementOwned :
    model.ruleErrorPlacement errorEntity = .ok errorPlacement
  iterationScope : Option (List RepeatableLevel)
  iterationScopeOwned :
    iterationScopeOf (coreOf condition) = .ok iterationScope
  errorEntityScopeCompatible :
    ruleErrorScopeCompatible allowRepeatableOnce
      errorPlacement.repeatableScope iterationScope = true
  errorEntityReferenced :
    referencesEntity (coreOf condition) errorEntity = true

/-- The rule's reference gate for either entity kind. -/
def ValidationCondition.referencesErrorEntity (condition : ValidationCondition model) :
    RuleErrorEntity → Bool
  | .field field => condition.referencesErrorField field
  | .group target => condition.referencesGroupTarget target

/-- A flat condition references only fields, so a flat rule never reports on a group. -/
def FlatCondition.referencesErrorEntity (condition : FlatCondition) : RuleErrorEntity → Bool
  | .field field => condition.referencesField field
  | .group _ => false

abbrev CheckedResolvedFlatRule (model : FlatModel) :=
  CheckedResolvedRule false model (CheckedFlatCondition model) FlatCondition
    (fun condition => condition.core) FlatCondition.referencesErrorEntity
    (fun _ =>
      (.ok none :
        Except ValidationCondition.RuleIterationScopeError
          (Option (List RepeatableLevel))))

abbrev ResolvedValidationRule (model : FlatModel) :=
  ResolvedRule (ValidationCondition model)

abbrev CheckedResolvedValidationRule (model : FlatModel) :=
  CheckedResolvedRule true model (CheckedValidationCondition model)
    (ValidationCondition model)
    (fun condition => condition.core)
    (fun condition entity => condition.referencesErrorEntity entity)
    ValidationCondition.ordinaryIterationScope

namespace CheckedResolvedFlatRule

def core (rule : CheckedResolvedFlatRule model) : ResolvedFlatRule :=
  { condition := rule.condition.core
    errorEntity := rule.errorEntity
    errorCode := rule.errorCode
    severity := rule.severity
    messagePlan := rule.messagePlan }

def evalFull (rule : CheckedResolvedFlatRule model)
    (prepared : PreparedFlatStringContext model compilePattern)
    (locale : String) (raw : RawFlatContext) (hasContent : Bool) :
    FlatRuleOutcome :=
  ResolvedRule.evalFull rule.core
    ((prepared.checkContext locale raw).withWorld prepared.world) hasContent

end CheckedResolvedFlatRule

namespace ResolvedValidationRule

def emitEvaluationResult (rule : ResolvedValidationRule model)
    (result : Except ScalarTemporalEvaluationFault Verdict) : FlatRuleOutcome :=
  match result with
  | .ok verdict => rule.emit verdict
  | .error _ => rule.emitRuntimeFailureAt []

def evalFull (rule : ResolvedValidationRule model)
    (context : ValidationEvaluationContext)
    (hasContent : Bool) : FlatRuleOutcome :=
  if hasContent || rule.condition.canFireOnEmpty then
    rule.emitEvaluationResult (rule.condition.evalSelectedResult context)
  else .notFired

/-- Emit at one resolved error path after effectful addressed condition evaluation. Structural addressing failure remains an outer error and therefore cannot manufacture UNKNOWN or a message. -/
def evalAddressedFullAt (rule : ResolvedValidationRule model)
    (context : AddressedValidationEvaluationContext model)
    (hasContent : Bool) (errorPath : List Nat) :
    Except CheckedAddressingError FlatRuleOutcome := do
  if !hasContent && !rule.condition.canFireOnEmpty then return .notFired
  match rule.condition.evalAddressedWithRepetitionNotUniqueResult context none with
  | .ok verdict => pure (rule.emitAt errorPath verdict)
  | .error (.inl error) => throw error
  | .error (.inr _) => pure (rule.emitRuntimeFailureAt errorPath)

/-- The established addressed entry is the nonrepeatable error-path specialization. -/
def evalAddressedFull (rule : ResolvedValidationRule model)
    (context : AddressedValidationEvaluationContext model)
    (hasContent : Bool) : Except CheckedAddressingError FlatRuleOutcome :=
  rule.evalAddressedFullAt context hasContent []

end ResolvedValidationRule

namespace CheckedResolvedValidationRule

/-- The error field of a rule reporting on a field. Partial validation is defined for field targets
only, and a group target's custom condition fails when reached (`withCustomConditions`). -/
def errorField? (rule : CheckedResolvedValidationRule model) : Option FieldId :=
  match rule.errorEntity with
  | .field field => some field
  | .group _ => none

/-- The levels a row plan iterates: the condition's, less the error entity's unindexed level. A
field target has none, so its scope passes through unchanged, an empty one included. -/
def iteratedScope (rule : CheckedResolvedValidationRule model) :
    Option (List RepeatableLevel) :=
  rule.iterationScope.bind fun scope =>
    match rule.errorPlacement.unindexed with
    | [] => some scope
    | unindexed =>
        match scope.filter (!unindexed.contains ·) with
        | [] => none
        | iterated => some iterated

/-- Bind the condition's unindexed levels at their first row in one iterated environment. -/
def pinUnindexed (rule : CheckedResolvedValidationRule model) (environment : Env) : Env :=
  environment ++ ((rule.iterationScope.getD []).filter rule.errorPlacement.unindexed.contains).map
    (·, 1)

/-- Expose the explicit ordinary execution decision already certified by condition scope plus the error declaration. -/
def ordinaryIterationPlan
    (rule : CheckedResolvedValidationRule model) :
    OrdinaryRuleIterationPlan :=
  match rule.iteratedScope with
  | some scope => .rows scope
  | none =>
      if rule.errorPlacement.repeatableScope.isEmpty then
        .scalar
      else
        .once rule.errorPlacement.repeatableScope

/-- The partial rule-run gate compares only repetition levels actually selected by the checked iteration plan. Scalar and once plans bind none; a row plan binds its reference-derived scope. -/
def partialErrorBoundLevels
    (rule : CheckedResolvedValidationRule model) : List RepeatableLevel :=
  match rule.ordinaryIterationPlan with
  | .rows scope => scope
  | .scalar | .once _ => []

/-- Preserve the condition-bound coordinates and pin only the non-iterating error suffix to one.
The iteration-domain and peer iteration-group captures distinguish this from extending rule iteration. -/
def errorPathAt (rule : CheckedResolvedValidationRule model) (environment : Env) :
    Except OrdinaryRepeatableRuleEvaluationError (List Nat) := do
  let bound ← (environment.pathForScope (rule.iterationScope.getD [])).mapError
    (fun cause => .addressing (.environment cause))
  pure (bound ++ List.replicate (rule.errorPlacement.repeatableScope.length - bound.length) 1)

/-- Whether the complete checked rule contains a `Having` filter anywhere in its condition. A partial-validation compiler or executor must query this before relevance, iteration, or branch evaluation. -/
def hasHaving
    (rule : CheckedResolvedValidationRule model) : Bool :=
  rule.condition.hasHaving

/-- Whether a partial call skips the rule before any read: it reports no rule on a group
([KF603](../../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf603)), and KF603 does not measure a rule
reporting on the root, which is skipped alike as an assumption; and the observational admission
normal form skips every filtered rule. -/
def skipsPartialCall
    (rule : CheckedResolvedValidationRule model) : Bool :=
  rule.errorField?.isNone || rule.hasHaving

def requiresAddressedValidation
    (rule : CheckedResolvedValidationRule model) : Bool :=
  rule.condition.core.requiresAddressedValidation

def core (rule : CheckedResolvedValidationRule model) :
    ResolvedValidationRule model :=
  { condition := rule.condition.core
    errorEntity := rule.errorEntity
    errorCode := rule.errorCode
    severity := rule.severity
    messagePlan := rule.messagePlan }

def evalFull (rule : CheckedResolvedValidationRule model)
    (prepared : PreparedFlatStringContext model compilePattern)
    (locale : String) (raw : RawFlatContext) (groups : GroupPresenceContext)
    (hasContent : Bool) :
    Except ValidationEvaluationError FlatRuleOutcome :=
  if rule.requiresAddressedValidation then
    .error .addressedContextRequired
  else
    .ok (ResolvedValidationRule.evalFull rule.core
      { fields := (prepared.checkContext locale raw).withWorld prepared.world, groups }
      hasContent)

/-- Execute one checked nonrepeatable scalar rule under kernel 30.8.1 partial validation. The observational admission normal form makes every filtered rule skip, global fields augment the caller scope for the independent error-field gate, relevant rules bypass the full-validation content gate, and out-of-set leaf reads remain UNKNOWN inside the existing connective evaluator. An addressed condition uses `evalAddressedPartial` instead. Kernel dispatches by error field before entering the generated rule method; that unobservable internal order is not represented here. -/
def evalPartial (rule : CheckedResolvedValidationRule model)
    (prepared : PreparedFlatStringContext model compilePattern)
    (locale : String) (raw : RawFlatContext) (groups : GroupPresenceContext)
    (scope : ValidationRelevanceScope) :
    Except ValidationEvaluationError PartialRuleOutcome :=
  let effective := scope.withGlobals model
  let isRelevant : FlatRelevance := fun field =>
    effective.coversField model field []
  let filterPresence : FlatRuleFilterPresence :=
    if rule.hasHaving then .filtered else .unfiltered
  let errorRelevant := match rule.errorField? with
    | some errorField =>
        effective.coversFieldAtBoundLevels model errorField rule.partialErrorBoundLevels []
    | none => true
  -- A rule on a group skips as `skipsPartialCall` states.
  if rule.errorField?.isNone then
    .ok .skipped
  else if !filterPresence.admits fun _ => errorRelevant then
    .ok .skipped
  else if rule.requiresAddressedValidation then
    .error .addressedContextRequired
  else
    let context : ValidationEvaluationContext := {
      fields := (prepared.checkContext locale raw).withWorld prepared.world
      groups
      pass := .part }
    .ok (.evaluated
      (rule.core.emitEvaluationResult (rule.condition.core.evalSelectedResult context isRelevant)))

/-- Build the callback's four channels from the current checked view. Formal findings are never
filtered by callback-hidden dependencies; partial generated failures augment the base findings,
and unbound error coordinates remain unknown (spec/11 §14). -/
def withCustomConditions (rule : CheckedResolvedValidationRule model)
    (context : AddressedValidationEvaluationContext model)
    (relevance : CustomConditionRelevance ValidationRelevanceScope)
    (registry : CustomValidationRegistry model)
    (generatedFormalFailures : List CellAddr := []) : AddressedValidationEvaluationContext model :=
  let invoke := match rule.errorEntity, context.input with
    | .group _, _ => fun _ => .error .groupErrorEntity
    | .field _, .legacy _ _ => fun _ => .error .unavailableInvocation
    | .field errorField, .checked document | .field errorField, .partialView document _ =>
      let errorPointer : MessagePointer := {
        field := errorField
        coordinates := rule.errorPlacement.repeatableScope.map fun level =>
          (context.outer.uniqueRowAt? level).map MessageRepetitionCoordinate.concrete |>.getD .unknown }
      let invocation :=
        CustomValidationInvocation.ofDocument document relevance errorPointer generatedFormalFailures
      fun name => registry.evaluate name invocation
  { context with scalar := { context.scalar with customConditions := invoke } }

/-- Evaluate a model-certified addressed rule through the same checked core and message emitter. The caller must supply one coherent prepared scalar/repeatable view; SG1 remains responsible for constructing that view from a general document. -/
def evalAddressedFull (rule : CheckedResolvedValidationRule model)
    (context : AddressedValidationEvaluationContext model)
    (hasContent : Bool) (registry : CustomValidationRegistry model := {}) : Except CheckedAddressingError FlatRuleOutcome :=
  rule.core.evalAddressedFull (rule.withCustomConditions context .all registry) hasContent

private def toOrdinaryRowEnvironmentError :
    ActualRowEnvironmentError → OrdinaryRepeatableRuleEvaluationError
  | .missingScope => .missingIterationScope
  | .unknownLevel level => .incoherentIterationScope [level]
  | .incoherentScope supplied _ => .incoherentIterationScope supplied
  | .incoherentRow row => .incoherentRow row

private def ordinaryRepeatableFieldIds
    (rule : CheckedResolvedValidationRule model) : List FieldId :=
  (rule.condition.core.ordinaryRepeatableFields.map (·.id)).eraseDups

/-- Full once evaluation uses admitted value-content in the error field's root instance. Explicit repeated descendants also dispatch their containing root (iteration-domain root-gate grid, 2026-10-04). -/
def ordinaryOnceRootHasContent
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model) (environment : Env) :
    Except CheckedAddressingError Bool := do
  let root := rule.errorPlacement.groupPath.take 1
  let rootScope := model.repeatableScopeForGroupPath root
  let addressPrefix ←
    (environment.pathForScope rootScope).mapError .environment
  pure ((checked.validationDispatchedRoots root).contains (addressPrefix.headD 1))

/-- Construct the all-one environment of a checked once plan. Scalar and row-iteration plans remain explicit structural mismatches. -/
def onceEnvironment
    (rule : CheckedResolvedValidationRule model) :
    Except OrdinaryRepeatableRuleEvaluationError Env :=
  match rule.ordinaryIterationPlan with
  | .scalar => throw .missingIterationScope
  | .rows _ => throw .unsupportedCondition
  | .once scope => pure (scope.map fun level => (level, 1))

/-- Whether every leaf has an exact relevance-aware addressed interpretation. `false` is a structural execution error, not semantic UNKNOWN. -/
def supportsOrdinaryRepeatablePartial
    (rule : CheckedResolvedValidationRule model) : Bool :=
  rule.condition.core.allLeaves
    ValidationConditionLeaf.supportsAddressedPartial

/-- Partial operand walks can reach missing declared coordinates (KF527, spec/10 §5).
Read those slots without materializing rows, then apply the relevance-scoped generated findings.
`none` retains call-local silent unavailability rather than inventing a formal cause. -/
def partialValidationAddressedCell?
    (preliminary : CheckedPartialPreliminary model)
    (environment : Env) (field : FieldId) :
    Except CheckedAddressingError (Option CheckedCell) := do
  let addressed ←
    preliminary.index.base.addressedCellWithRead preliminary.index.base.readDeclared environment field
  if !preliminary.isAddressRelevant addressed.address ||
      preliminary.silentlyUnavailable.contains addressed.address then
    pure none
  else
    pure (some (preliminary.annotateAuthoredCell
      addressed.address addressed.cell))

private inductive OrdinaryRuleStep where
  | next (row : Env) (outcome : FlatRuleOutcome)
  | abort (row : Env) (outcome : FlatRuleOutcome)

private def OrdinaryRuleStep.outcome : OrdinaryRuleStep → FlatRuleOutcome
  | .next _ outcome | .abort _ outcome => outcome

/-- Error addressing uses the structural key even when another branch fires. Runtime failures
keep the iterator address because the generated catch bypasses reanchoring (spec/08 §4.3). -/
private def reanchorSelectedError (rule : CheckedResolvedValidationRule model)
    (environment : Env) (outcome : FlatRuleOutcome)
    (inputs : Unit → Except OrdinaryRepeatableRuleEvaluationError MessageReferenceInputs) :
    Except OrdinaryRepeatableRuleEvaluationError FlatRuleOutcome := do
  let .fired message := outcome | return outcome
  if message.origin == .runtimeFailure then return outcome
  let some errorField := rule.errorField? | return outcome
  let some (selection, group) := rule.condition.core.uniqueErrorSelection? errorField
      (rule.iterationScope.getD []) | return outcome
  let inputs ← inputs ()
  let (_, coordinate, _) ← inputs.resolveIndex group selection.indexDeclaration
    selection.key environment |>.mapError .messageReference
  let position := selection.indexDeclaration.repeatableScope.length - 1
  pure (.fired { message with errorAddress := { message.errorAddress with
    coordinates := message.errorAddress.coordinates.set position coordinate } })

private def fullMessageReferenceInputs (preliminary : CheckedIndexPreliminary model) :
    Except OrdinaryRepeatableRuleEvaluationError MessageReferenceInputs :=
  preliminary.messageReferenceInputs |>.mapError .messageCache

private def partialMessageReferenceInputs (preliminary : CheckedPartialPreliminary model) :
    Except OrdinaryRepeatableRuleEvaluationError MessageReferenceInputs :=
  preliminary.messageReferenceInputs |>.mapError .messageCache

/-- The error field's key selection that binds an iterated level (`levelBindingErrorSelection?`). -/
def boundErrorSelection? (rule : CheckedResolvedValidationRule model) :
    Option (SelectedErrorReference × RepeatableGroupDecl) := do
  let field ← rule.errorField?
  (rule.iterationScope.getD []).findSome? (rule.condition.core.levelBindingErrorSelection? field)

/-- Whether the environment lies inside the row the error field's key selection names, resolved as
its error address resolves (`reanchorSelectedError`). A rule whose selection binds no level has
every row. A key resolving to no row leaves the rule without an instance. The measured rules fire
nothing on a duplicated key whether it resolves to one of its rows or to none, so they do not
settle which the Kernel does
([below-key error scope](../../../docs/sources/model-structure-and-declaration-probes.md#src-below-key-error-scope)). -/
private def withinSelectedRow (rule : CheckedResolvedValidationRule model)
    (inputs : MessageReferenceInputs) (environment : Env) :
    Except OrdinaryRepeatableRuleEvaluationError Bool := do
  let some (selection, group) := rule.boundErrorSelection? | return true
  let (_, coordinate, _) ← inputs.resolveIndex group selection.indexDeclaration selection.key
    environment |>.mapError .messageReference
  pure ((environment.lookup group.level).any (coordinate == .concrete ·))

/-- The environments inside the selected row, without building message inputs for a rule that
needs none. -/
private def selectedRowEnvironments (rule : CheckedResolvedValidationRule model)
    (inputs : Unit → Except OrdinaryRepeatableRuleEvaluationError MessageReferenceInputs)
    (environments : List Env) : Except OrdinaryRepeatableRuleEvaluationError (List Env) := do
  if rule.boundErrorSelection?.isNone then return environments
  let inputs ← inputs ()
  environments.filterM (rule.withinSelectedRow inputs)

/-- Full validation's authored reads see the index defaults it staged before authored rules run
(spec/10 §5) and its generated index findings, through `computationInput`: an authored rule reads an
empty or duplicated key as unknown (runtime-open-cells-2026-10-28, `q-*`). An indexed consumer derives
its own preliminary from that view, which ignores the findings it reads back. The message cache stays
with the preliminary of the original document, which appends the defaults after the original
population (spec/08). -/
private def fullPreliminary (checked : CheckedDocument model) :
    Except OrdinaryRepeatableRuleEvaluationError (CheckedIndexPreliminary model) :=
  checked.applyFullIndexPreliminary |>.mapError .preliminary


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
    (preliminary.groupPresenceInput groupPath current false).mapError .group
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
        (fun _ => partialMessageReferenceInputs preliminary)
      pure (.next environment outcome)
  | .error (.inl error) => throw error
  | .error (.inr (.addressing error)) =>
      if ValidationCondition.caughtByRule error then
        pure (.abort environment (rule.core.emitRuntimeFailureAt failureErrorPath))
      else throw (.conditionAddressing error)
  | .error (.inr _) => pure (.abort environment (rule.core.emitRuntimeFailureAt failureErrorPath))

/-- Execute one checked nonrepeatable addressed rule against the normalized partial document view. The scalar iteration plan fixes the empty environment and root error path; filtering and error-field relevance still gate execution before addressed leaf reads, while unsupported shapes and addressing failures remain structural errors outside semantic UNKNOWN. -/
@[no_expose] def evalAddressedPartial
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model)
    (scope : ValidationRelevanceScope)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError PartialRuleOutcome := do
  if rule.skipsPartialCall then return .skipped
  let some errorField := rule.errorField? | return .skipped
  match rule.ordinaryIterationPlan with
  | .once _ | .rows _ => throw .unsupportedCondition
  | .scalar =>
      if !rule.supportsOrdinaryRepeatablePartial then
        throw .unsupportedCondition
      let preliminary ←
        checked.applyPartialGeneratedPreliminaryForScope scope
          |>.mapError .preliminary
      if !preliminary.relevance.coversFieldAtBoundLevels model
          errorField rule.partialErrorBoundLevels [] then
        pure .skipped
      else
        pure (.evaluated
          (← rule.evalOrdinaryPartialAdmittedAt preliminary [] [] none (world := world) (registry := registry)).outcome)

/-- Prepare each branch-independent RNU relation once per existing bound prefix. Partial scope excludes incomplete composite keys before reads; full scope retains every topology row. The checked source and rule must agree on the complete deepest-row iteration scope. -/
private def repetitionNotUniqueResults
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model)
    (scope : ValidationRelevanceScope) (environments : List Env)
    (fullDomain : Bool := false) :
    Except OrdinaryRepeatableRuleEvaluationError
      (List RepetitionNotUniqueResult) :=
  match rule.condition.core.repetitionNotUniqueSource? with
  | none => pure []
  | some source =>
      let sourceScope := source.topology.path.axes.map (·.level)
      if rule.iterationScope != some sourceScope then
        throw .unsupportedCondition
      else do
        let outerEnvironments ← environments.mapM fun environment =>
          (source.topology.path.boundEnvironment environment)
            |>.mapError fun error =>
              .conditionAddressing (.addressing error)
        let scopedResults ← outerEnvironments.eraseDups.mapM fun outer =>
          (source.evaluateChecked checked outer scope fullDomain)
            |>.mapError .conditionAddressing
        pure scopedResults.flatten

/-- Evaluate one validation-produced ordinary environment against an already-normalized partial preliminary view. An error path not relevant at the plan's bound levels skips before addressed reads; an admitted row maps only nonrelevant supported leaves to semantic UNKNOWN. -/
@[no_expose] def evalOrdinaryRepeatablePartialAtPrepared
    (rule : CheckedResolvedValidationRule model)
    (preliminary : CheckedPartialPreliminary model)
    (environment : Env)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError
      (Env × PartialRuleOutcome) := do
  if !rule.supportsOrdinaryRepeatablePartial then
    throw .unsupportedCondition
  let checked := preliminary.index.base
  let some errorField := rule.errorField? | throw .unsupportedCondition
  if !preliminary.relevance.coversFieldAtBoundLevels model errorField
      rule.partialErrorBoundLevels environment then
    pure (environment, .skipped)
  -- Outside the selected row the rule has no instance.
  else if (← rule.selectedRowEnvironments
      (fun _ => partialMessageReferenceInputs preliminary) [environment]).isEmpty then
    pure (environment, .skipped)
  else
    let repetitionNotUniqueResults ←
      rule.repetitionNotUniqueResults checked preliminary.relevance [environment]
    let result? :=
      repetitionNotUniqueResults.find? fun result =>
        result.row == environment
    let errorPath ← rule.errorPathAt environment
    let outcome ←
      rule.evalOrdinaryPartialAdmittedAt preliminary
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

/-- The addressed context of one full instance, with the rule's custom-condition callbacks. -/
private def fullAddressedContext (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model) (environment : Env) (world : Option World)
    (registry : CustomValidationRegistry model) : AddressedValidationEvaluationContext model :=
  rule.withCustomConditions {
    scalar := { fields := { checked.flatContext with world }, groups := GroupPresenceContext.unavailable }
    outer := environment
    input := .checked checked
    unindexed := rule.errorPlacement.unindexed } .all registry

private def evalOrdinaryRepeatableAt
    (rule : CheckedResolvedValidationRule model)
    (input : FullValidationInput model) (environment : Env)
    (failureErrorPath : List Nat)
    (repetitionNotUniqueResult? : Option RepetitionNotUniqueResult := none)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError OrdinaryRuleStep := do
  let checked := input.document
  let _ ← rule.ordinaryRepeatableFieldIds.mapM fun field =>
    (checked.fullValidationAddressedCell environment field)
      |>.mapError .addressing
  let errorPath ← rule.errorPathAt environment
  let context := rule.fullAddressedContext checked environment world registry
  match rule.condition.core.evalAddressedWithRepetitionNotUniqueResult
      context repetitionNotUniqueResult? with
  | .ok verdict => do
      let outcome ← rule.reanchorSelectedError environment (rule.core.emitAt errorPath verdict)
        (fun _ => fullMessageReferenceInputs input.preliminary)
      pure (.next environment outcome)
  | .error (.inl error) => throw (.conditionAddressing error)
  | .error (.inr (.addressing error)) =>
      if ValidationCondition.caughtByRule error then
        pure (.abort environment (rule.core.emitRuntimeFailureAt failureErrorPath))
      else throw (.conditionAddressing error)
  | .error (.inr .calendarUnavailable) | .error (.inr .indexedOperandNotSupported) => throw (.conditionAddressing .temporalUnavailable)
  | .error (.inr .temporalValueFailure) | .error (.inr .componentNumberInvalid) | .error (.inr .powerScaleRange) =>
      pure (.abort environment (rule.core.emitRuntimeFailureAt failureErrorPath))

/-- `fullRowsAndRepetitionResults` over full validation's inputs built beforehand, for a caller running or
projecting many rules over one document. -/
@[no_expose] def fullRowsAndRepetitionResultsFrom
    (rule : CheckedResolvedValidationRule model)
    (input : FullValidationInput model) :
    Except OrdinaryRepeatableRuleEvaluationError (List Env × List RepetitionNotUniqueResult) := do
  let checked := input.document
  let scope ← match rule.iteratedScope with
    | some scope => pure scope
    | none => throw .missingIterationScope
  let environments ←
    checked.fullValidationRowEnvironments scope rule.condition.core.canFireOnEmpty
      |>.mapError toOrdinaryRowEnvironmentError
  let environments ← rule.selectedRowEnvironments (fun _ => fullMessageReferenceInputs input.preliminary)
    (environments.map rule.pinUnindexed)
  pure (environments, ← rule.repetitionNotUniqueResults checked .full environments true)

/-- Full validation's row domain and the `RepetitionNotUnique` results its rows are evaluated
against. A fired message's references read the duplicate cluster from the same results. -/
@[no_expose] def fullRowsAndRepetitionResults
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model) :
    Except OrdinaryRepeatableRuleEvaluationError (List Env × List RepetitionNotUniqueResult) := do
  rule.fullRowsAndRepetitionResultsFrom (FullValidationInput.ofPreliminary (← fullPreliminary checked))

/-- `evalOrdinaryRepeatableFull` over full validation's inputs built once for the document. -/
@[no_expose] def evalOrdinaryRepeatableFullWith
    (rule : CheckedResolvedValidationRule model)
    (input : FullValidationInput model) (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError
      (List (Env × FlatRuleOutcome)) := do
  if !rule.condition.core.supportsOrdinaryIteration then
    throw .unsupportedCondition
  let (environments, repetitionNotUniqueResults) ← rule.fullRowsAndRepetitionResultsFrom input
  -- The generated rule handler surrounds the whole loop (CodeGenRuleDefinition.st), so a
  -- reached runtime failure keeps earlier messages and terminates before later row reads.
  -- Its error address uses EbenenIterator.get(), which restarts at the first environment.
  let failureErrorPath ← match environments with
    | [] => pure []
    | first :: _ =>
        rule.errorPathAt first
  let rec evaluate : List Env → Except OrdinaryRepeatableRuleEvaluationError
      (List (Env × FlatRuleOutcome))
    | [] => pure []
    | environment :: remaining => do
        let result? := (repetitionNotUniqueResults.find? (·.row == environment)).orElse fun _ =>
          rule.condition.core.repetitionNotUniqueSource?.map fun _ =>
            { row := environment, verdict := .notFired, cluster := [] }
        match ← rule.evalOrdinaryRepeatableAt input environment failureErrorPath result? world registry with
        | .next row outcome => pure ((row, outcome) :: (← evaluate remaining))
        | .abort row outcome => pure [(row, outcome)]
  evaluate environments

/-- Execute a checked ordinary nonparallel repeatable rule over the validation row domain. The root dispatcher and declared-capacity/occupied-prefix iterator own the domain (iteration grid, 2026-10-04). Repeated operands use the validation-only addressed view; the error address defaults its unbound suffix without reading or materializing that target. A runtime-aborted pair retains the failing environment, while its message points to the iterator’s first error address. -/
@[no_expose] def evalOrdinaryRepeatableFull
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model) (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError
      (List (Env × FlatRuleOutcome)) := do
  if !rule.condition.core.supportsOrdinaryIteration then
    throw .unsupportedCondition
  rule.evalOrdinaryRepeatableFullWith (FullValidationInput.ofPreliminary (← fullPreliminary checked)) world registry

/-- `evalOrdinaryOnceFull` over full validation's inputs built once for the document. -/
@[no_expose] def evalOrdinaryOnceFullWith
    (rule : CheckedResolvedValidationRule model)
    (input : FullValidationInput model) (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError
      (Env × FlatRuleOutcome) := do
  if !rule.condition.core.supportsOrdinaryIteration then
    throw .unsupportedCondition
  let checked := input.document
  let environment ← rule.onceEnvironment
  -- A once rule whose error field lies in a repeatable root group runs with no content gate: the
  -- Kernel fires `Sum(/Rep*/P) < 5` declared on a `max 3` root once, at its first row, over a blank
  -- document ([checkpoint](../../../docs/sources/group-list-and-capacity-probes.md#src-rule-bucket-empty-gate)).
  -- Under a nonrepeatable root the gate stays.
  let repeatableRoot := match rule.errorPlacement.groupPath with
    | root :: _ => !(model.repeatableScopeForGroupPath [root]).isEmpty
    | [] => false
  let hasContent ←
    (rule.ordinaryOnceRootHasContent checked environment)
      |>.mapError .addressing
  let hasContent := hasContent || repeatableRoot
  let errorPath ← rule.errorPathAt environment
  let context := rule.fullAddressedContext checked environment world registry
  let outcome ←
    (rule.core.evalAddressedFullAt context hasContent errorPath)
      |>.mapError .conditionAddressing
  let outcome ← rule.reanchorSelectedError environment outcome
    (fun _ => fullMessageReferenceInputs input.preliminary)
  pure (environment, outcome)

/-- Execute the distinct no-per-row-reference rule shape exactly once. Every repeatable error level is pinned to row 1, but target addressing is derived from the checked declaration and never read or inserted as document topology. Full validation retains the root admitted-content gate before addressed condition reads unless the error entity lies in a repeatable root group. -/
@[no_expose] def evalOrdinaryOnceFull
    (rule : CheckedResolvedValidationRule model)
    (checked : CheckedDocument model) (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
    Except OrdinaryRepeatableRuleEvaluationError
      (Env × FlatRuleOutcome) := do
  if !rule.condition.core.supportsOrdinaryIteration then
    throw .unsupportedCondition
  rule.evalOrdinaryOnceFullWith (FullValidationInput.ofPreliminary (← fullPreliminary checked)) world registry

/-- Execute the once plan against an already-normalized partial preliminary view. A filtered rule skips before plan construction, an error path absent from the relevant set skips before condition reads, and an admitted path bypasses the full root-content gate. A once plan binds no repeatable level for this gate even though its message pointer defaults to the all-one environment. Relevance never creates the target row. -/
@[no_expose] def evalOrdinaryOncePartialPrepared
    (rule : CheckedResolvedValidationRule model)
    (preliminary : CheckedPartialPreliminary model)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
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
      rule.evalOrdinaryPartialAdmittedAt preliminary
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

/-- Execute a checked partial ordinary rule over one normalized call-local preliminary view and the validation row domain. Filtered rules skip before row construction. Error-path relevance is compared at the reference-derived levels bound by iteration, with deeper levels ignored, and never becomes document topology. -/
@[no_expose] def evalOrdinaryRepeatablePartialPrepared
    (rule : CheckedResolvedValidationRule model)
    (preliminary : CheckedPartialPreliminary model)
    (world : Option World := none)
    (registry : CustomValidationRegistry model := {}) :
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
    (fun _ => partialMessageReferenceInputs preliminary) environments
  let boundLevels := rule.partialErrorBoundLevels
  let rows := environments.map fun environment =>
    (environment, preliminary.relevance.coversFieldAtBoundLevels model errorField boundLevels environment)
  let admittedEnvironments := rows.filterMap fun (environment, admitted) =>
    if admitted then some environment else none
  let repetitionNotUniqueResults ←
    if admittedEnvironments.isEmpty then
      pure []
    else
      rule.repetitionNotUniqueResults checked preliminary.relevance
        admittedEnvironments
  let failureErrorPath ← match preliminary.relevance.iteratorStart? model errorDeclaration.path
      boundLevels environments with
    | none => pure []
    | some first => rule.errorPathAt first
  let rec evaluate : List (Env × Bool) → Except OrdinaryRepeatableRuleEvaluationError
      (List (Env × PartialRuleOutcome))
    | [] => pure []
    | (environment, admitted) :: remaining => do
        if !admitted then
          pure ((environment, .skipped) :: (← evaluate remaining))
        else
          let result? := repetitionNotUniqueResults.find? (·.row == environment)
          let errorPath ← rule.errorPathAt environment
          match ← rule.evalOrdinaryPartialAdmittedAt preliminary environment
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

end CheckedResolvedValidationRule

end A12Kernel
