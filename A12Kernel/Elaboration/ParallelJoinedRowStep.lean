module

public import A12Kernel.Elaboration.ParallelNumericDirectRun
public import A12Kernel.Elaboration.RowComputationTable

public section

/-! # Key-joined String, temporal and Enumeration targets

A computation into a String, temporal or Enumeration field of an indexed repeatable group may read the partner row
its key matches in a parallel group, as a joined Number computation does (spec/09 §5). Each target row
is evaluated once with that partner row bound beside it: a copy of a partner field takes the partner's
value, and an unmatched key or an empty partner field clears the target
([joined-carrier checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-joined-carrier-admission),
rows `t01`–`t03`).

The operation is certified against the instance view of the target's joined groups, where each joined
group is a fixed group, so the ordinary String and temporal elaborators accept a partner field as a
fixed read. It evaluates over one context that reads each partner field at the partner row and every
other field at the target row. Guards are the joined Number carrier's guards, and the target rows,
their keys and their partner rows come from the same key joins.

An invalid-index or over-limit row clears without a guard or operand read, the joined Number
carrier's disposition, measured for String, Date and Enumeration targets on duplicated and empty
keys and on a row beyond capacity
([joined-computation checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-k22-joined-computations)).
An invalid-index row is also poisoned for later readers, as the Number carrier's is (measured on Number
targets, a12-dmkits `fecf8552`, `JoinedInstanceSkipDependentDiffTest`). A String or Enumeration copy
and a Date shift of a skipped target clear, as an empty read would, so their poison is not separated
(runtime-open-cells-2026-10-28). A row over capacity stays a clean clear.
An Enumeration copy reads the partner's stored token as the fixed Enumeration carrier reads a field; into
a target nested below an unjoined repeatable group it is the addressed carrier's source, read through the
instance's context.

Separate declarations into one joined target form one first-selected table in declaration order. A
declaration that reads no partner field joins it as a `bound` operation and never stores a value:
leading the table it clears every row whatever its guards
([cross-declaration checkpoint](../../docs/sources/model-structure-and-declaration-probes.md#src-k22-cross-declaration)),
and behind a joined lead the scan passes over it unread
([declaration-order checkpoint](../../docs/sources/group-count-topology.md#src-k22-joined-declaration-order)).
Its reads stay in the dependency inventory. Two joined declarations over the same joined groups
concatenate their alternatives.
-/

namespace A12Kernel

/-- The reads of a separate declaration a joined table never evaluates, retained for scheduling. -/
structure ComputationReadFootprint where
  references : FieldId → Bool
  requiresProducer : (FieldId → ResolvedGroupReference → Bool) → FieldId → Bool
  protectionConditions : List (Option ComputationProtectionView)

/-- A String, temporal or Enumeration operation certified against an instance view. Both evaluate over one
supplied read context, which is what lets a joined instance place each read. -/
inductive ParallelJoinedRowOperation (view : FlatModel) where
  | string (operation : CheckedRowStringExpression view)
  | temporal (operation : CheckedTemporalExpressionComputation view)
  | enumeration (operation : CheckedEnumerationComputationOperation view)
  /-- An Enumeration copy into a target whose scope continues above its joined group, which the
  instance view keeps repeatable. -/
  | rowEnumeration (operation : CheckedAddressedEnumerationComputation view)
  /-- An Enumeration target computed from a String expression whose preamble lifted the domain check. -/
  | enumerationText (operation : CheckedSuppressedEnumerationStringExpression view)
  | bound (target : FieldId) (family : DocumentTargetFamily) (reads : ComputationReadFootprint)

namespace ParallelJoinedRowOperation

def target : ParallelJoinedRowOperation view → FieldId
  | .string operation => operation.targetField
  | .temporal operation => operation.target
  | .enumeration operation => operation.target.field
  | .rowEnumeration operation => operation.target.field
  | .enumerationText operation => operation.target.id
  | .bound target _ _ => target

def family : ParallelJoinedRowOperation view → DocumentTargetFamily
  | .string _ => .string
  | .temporal operation => operation.family
  | .enumeration _ | .rowEnumeration _ | .enumerationText _ => .enumeration
  | .bound _ family _ => family

/-- Field identities are the model's, since the instance view keeps every field. -/
def referencesWith (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    ParallelJoinedRowOperation view → Bool
  | .string operation => operation.expression.referencesField field
  | .temporal operation => operation.expression.referencesWith field filterReads
  | .enumeration operation => operation.source.referencesField field
  | .rowEnumeration operation => operation.source.referencesField field
  | .enumerationText operation => operation.referencesField field
  | .bound _ _ reads => reads.references field

def requiresProducer (target field : FieldId) (producerProtected : FieldId → ResolvedGroupReference → Bool) :
    ParallelJoinedRowOperation view → Bool
  | .bound _ _ reads => reads.requiresProducer producerProtected field
  | operation => operation.referencesWith field (·.requiresProducer target field (producerProtected field))

/-- The fields `referencesWith` reads whatever the filters read; a bound declaration keeps only its tests. -/
def fieldIds? : ParallelJoinedRowOperation view → Option (List FieldId)
  | .string operation => some operation.expression.fieldIds
  | .temporal operation => operation.expression.fieldIds?
  | .enumeration operation => some operation.source.fieldIds
  | .rowEnumeration operation => some operation.source.fieldIds
  | .enumerationText operation => some operation.expression.fieldIds
  | .bound .. => none

theorem referencesWith_eq_fieldIds {operation : ParallelJoinedRowOperation view} {ids : List FieldId}
    (listed : operation.fieldIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    operation.referencesWith field filterReads = ids.contains field := by
  cases operation <;> simp only [fieldIds?, Option.some.injEq, reduceCtorEq] at listed
  case temporal operation => exact operation.expression.referencesWith_eq_fieldIds listed field filterReads
  all_goals subst listed
  case string operation => exact operation.expression.referencesField_eq_fieldIds field
  case enumeration operation => exact operation.source.referencesField_eq_fieldIds field
  case rowEnumeration operation => exact operation.source.referencesField_eq_fieldIds field
  case enumerationText operation => exact operation.referencesField_eq_fieldIds field

theorem requiresProducer_eq_fieldIds {operation : ParallelJoinedRowOperation view} {ids : List FieldId}
    (listed : operation.fieldIds? = some ids) (target field : FieldId)
    (producerProtected : FieldId → ResolvedGroupReference → Bool) :
    operation.requiresProducer target field producerProtected = ids.contains field := by
  cases operation
  case bound => simp [fieldIds?] at listed
  all_goals exact referencesWith_eq_fieldIds listed field (·.requiresProducer target field (producerProtected field))

def evaluateIn (matchers : StringTargetMatchers) (context : ScalarComputationContext) :
    ParallelJoinedRowOperation view → Except RowComputationTableFault (DocumentTargetOutcome × CheckedCell)
  | .string operation => do
      let some matcher := matchers operation.targetField
        | throw (.targetPatternUnavailable operation.targetField)
      operation.evaluateIn matcher context context
  | .temporal operation => operation.run context |>.mapError .readBack
  | .enumeration operation =>
      let outcome := (operation.source.evaluate { read := context.read }).asExactStringTargetOutcome
      pure (.enumeration outcome, DocumentComputationReadBack.enumeration operation.target.projection outcome)
  | .rowEnumeration operation =>
      let outcome := (operation.evaluateIn context.read).asExactStringTargetOutcome
      pure (.enumeration outcome, DocumentComputationReadBack.enumeration operation.target.projection outcome)
  | .enumerationText operation => do
      let outcome ← (operation.evaluateIn context).mapError .stringExpression
      pure (.enumeration outcome, DocumentComputationReadBack.enumeration operation.projection outcome)
  -- Never selected: `execute` scans only the joined alternatives.
  | .bound _ family _ => pure (family.noValue, DocumentComputationReadBack.empty)

end ParallelJoinedRowOperation

abbrev ParallelJoinedRowAlternative (model view : FlatModel) :=
  ComputationAlternative (ParallelJoinedRowOperation view) (ParallelNumericGuard model)

/-- A checked first-selected table of joined String or temporal alternatives into one target. Every
read outside the target row has a key join to its group, the first of which owns the target rows. -/
structure CheckedParallelJoinedRowStep (model : FlatModel) where
  private mk ::
  joined : List GroupPath
  /-- The instance view the alternatives are certified against, held once. Typed by its definition, every
  read of an alternative rebuilt the view, a copy of the model's fields, so each model field a plan or a
  document tested against a joined step cost a model (a joined Number and Date copy per block planned in
  50.4G instructions at 32 blocks and 513G at 64, 2026-11-28). -/
  view : FlatModel
  isView : view = model.parallelInstanceView joined
  primary : CheckedParallelTargetJoin model
  additional : List (CheckedParallelTargetJoin model)
  family : DocumentTargetFamily
  alternatives : List (ParallelJoinedRowAlternative model view)
  sameTarget : alternatives.all (·.operation.target == primary.targetField) = true
  sameFamily : alternatives.all (·.operation.family == family) = true
  targetsCoherent : additional.all (·.targetDeclaration == primary.targetDeclaration) = true
  excludesTarget : alternatives.all (fun alternative =>
    !alternative.operation.referencesWith primary.targetField (·.forbidsTarget primary.targetField) &&
      !alternative.precondition.any (·.forbidsTarget primary.targetField)) = true
  guardsAdmitted : alternatives.all (fun alternative =>
    parallelNumericDirectGuardAdmitted (primary :: additional) alternative.precondition) = true
  scopesAvailable : (primary :: additional).all (·.scopeAvailable) = true

inductive ParallelJoinedRowStepError where
  | empty
  | noJoinedRead
  | route (error : ParallelComputationPlanError)
  | targetMismatch
  | familyMismatch
  | targetReference
  | guardNotJoined
  | operandFrameOutsideTarget
  deriving Repr, DecidableEq

inductive ParallelJoinedRowStepFault where
  | preliminary (cause : CheckedIndexPreliminaryError)
  | execution (cause : CheckedIsolatedParallelNumericDirectRun.ExecutionError)
  | guard (cause : CheckedComputationConditionError)
  | operation (cause : RowComputationTableFault)
  deriving Repr, DecidableEq

namespace CheckedParallelJoinedRowStep

def targetField (step : CheckedParallelJoinedRowStep model) : FieldId := step.primary.targetField

def joins (step : CheckedParallelJoinedRowStep model) : List (CheckedParallelTargetJoin model) :=
  step.primary :: step.additional

/-- Whether a declaration reading no partner field comes first, which clears every target row. -/
def leadsUnjoined (step : CheckedParallelJoinedRowStep model) : Bool :=
  match step.alternatives with
  | { operation := .bound .., .. } :: _ => true
  | _ => false

/-- The joined alternatives in declaration order, the ones a scan behind a joined lead selects from. -/
def joinedAlternatives (step : CheckedParallelJoinedRowStep model) : List (ParallelJoinedRowAlternative model step.view) :=
  step.alternatives.filter fun alternative => match alternative.operation with
    | .bound .. => false
    | _ => true

/-- Index columns participate statically even when a guard prevents every read (spec/07 §2). -/
def referencesIndexField (step : CheckedParallelJoinedRowStep model) (field : FieldId) : Bool :=
  step.joins.any fun join =>
    join.groups.leftIndexDeclaration.id == field || join.groups.rightIndexDeclaration.id == field

def referencesField (step : CheckedParallelJoinedRowStep model) (field : FieldId) : Bool :=
  step.alternatives.any (fun alternative =>
    alternative.precondition.any (·.referencesField field) ||
      alternative.operation.referencesWith field (·.referencesField field)) ||
    step.referencesIndexField field

def requiresProducer (step : CheckedParallelJoinedRowStep model)
    (producerProtected : FieldId → ResolvedGroupReference → Bool) (field : FieldId) : Bool :=
  step.alternatives.any (fun alternative =>
    alternative.precondition.any (·.requiresProducer step.targetField field (producerProtected field)) ||
      alternative.operation.requiresProducer step.targetField field producerProtected) ||
    step.referencesIndexField field

/-- Both index columns of every key join. -/
def indexFieldIds (step : CheckedParallelJoinedRowStep model) : List FieldId :=
  step.joins.flatMap fun join => [join.groups.leftIndexDeclaration.id, join.groups.rightIndexDeclaration.id]

theorem referencesIndexField_eq_indexFieldIds (step : CheckedParallelJoinedRowStep model) (field : FieldId) :
    step.referencesIndexField field = step.indexFieldIds.contains field :=
  any_pair_beq_eq_contains_flatMap ..

/-- One alternative's reads: its guard's, then its operation's, each listing them with `listGuard`. -/
private def alternativeIdsWith? {view : FlatModel} (listGuard : ParallelNumericGuard model → Option (List FieldId))
    (alternative : ParallelJoinedRowAlternative model view) : Option (List FieldId) := do
  let guarded ← optionFieldIdsWith? listGuard alternative.precondition
  pure (guarded ++ (← alternative.operation.fieldIds?))

private theorem alternative_eq_ids {view : FlatModel} {guardReads : ParallelNumericGuard model → Bool}
    {operationReads : ParallelJoinedRowOperation view → Bool}
    {listGuard : ParallelNumericGuard model → Option (List FieldId)} (field : FieldId)
    (guardAgree : ∀ guard ids, listGuard guard = some ids → guardReads guard = ids.contains field)
    (operationAgree : ∀ operation ids, operation.fieldIds? = some ids → operationReads operation = ids.contains field)
    {alternative : ParallelJoinedRowAlternative model view} {ids : List FieldId}
    (listed : alternativeIdsWith? listGuard alternative = some ids) :
    (alternative.precondition.any guardReads || operationReads alternative.operation) = ids.contains field := by
  unfold alternativeIdsWith? at listed
  cases guarded : optionFieldIdsWith? listGuard alternative.precondition with
  | none => simp [guarded, bind, Option.bind] at listed
  | some guardIds =>
      cases operation : alternative.operation.fieldIds? with
      | none => simp [guarded, operation, bind, Option.bind] at listed
      | some operationIds =>
          simp [guarded, operation, bind, Option.bind, pure] at listed
          subst listed
          rw [List.contains_append, any_eq_optionFieldIdsWith_at field guardAgree guarded,
            operationAgree _ _ operation]

/-- The fields `referencesField` reads, where every guard and operation lists its own. -/
def fieldIds? (step : CheckedParallelJoinedRowStep model) : Option (List FieldId) := do
  let read ← fieldIdsOfAll? (alternativeIdsWith? ParallelNumericGuard.fieldIds?) step.alternatives
  pure (read ++ step.indexFieldIds)

theorem referencesField_eq_fieldIds (step : CheckedParallelJoinedRowStep model) {ids : List FieldId}
    (listed : step.fieldIds? = some ids) (field : FieldId) : step.referencesField field = ids.contains field := by
  unfold fieldIds? at listed
  cases read : fieldIdsOfAll? (alternativeIdsWith? ParallelNumericGuard.fieldIds?) step.alternatives with
  | none => simp [read, bind, Option.bind] at listed
  | some readIds =>
      simp [read, bind, Option.bind, pure] at listed
      subst listed
      unfold referencesField
      rw [List.contains_append, step.referencesIndexField_eq_indexFieldIds,
        any_eq_of_fieldIdsOfAll?_at field (fun _ _ alternativeListed =>
          alternative_eq_ids field (fun guard ids guardListed => ParallelNumericGuard.fieldIds?_agree guard ids guardListed field)
            (fun _ _ operationListed => ParallelJoinedRowOperation.referencesWith_eq_fieldIds operationListed field _)
            alternativeListed) read]

/-- The producers `requiresProducer` requires under every protection, where every guard and operation
lists them. -/
def producerIds? (step : CheckedParallelJoinedRowStep model) : Option (List FieldId) := do
  let read ← fieldIdsOfAll? (alternativeIdsWith? ParallelNumericGuard.producerIds?) step.alternatives
  pure (read ++ step.indexFieldIds)

theorem requiresProducer_eq_producerIds (step : CheckedParallelJoinedRowStep model) {ids : List FieldId}
    (listed : step.producerIds? = some ids) (producerProtected : FieldId → ResolvedGroupReference → Bool)
    (field : FieldId) : step.requiresProducer producerProtected field = ids.contains field := by
  unfold producerIds? at listed
  cases read : fieldIdsOfAll? (alternativeIdsWith? ParallelNumericGuard.producerIds?) step.alternatives with
  | none => simp [read, bind, Option.bind] at listed
  | some readIds =>
      simp [read, bind, Option.bind, pure] at listed
      subst listed
      unfold requiresProducer
      rw [List.contains_append, step.referencesIndexField_eq_indexFieldIds,
        any_eq_of_fieldIdsOfAll?_at field (fun _ _ alternativeListed =>
          alternative_eq_ids field
            (fun _ _ guardListed => ParallelNumericGuard.requiresProducer_eq_producerIds guardListed _ _ _)
            (fun _ _ operationListed => ParallelJoinedRowOperation.requiresProducer_eq_fieldIds operationListed _ _ _)
            alternativeListed) read]

def protectionConditions (step : CheckedParallelJoinedRowStep model) : List (Option ComputationProtectionView) :=
  step.alternatives.flatMap fun alternative => match alternative.operation with
    | .bound _ _ reads => reads.protectionConditions
    | _ => [alternative.precondition.map (·.protectionView)]

/-- The reads of one joined instance: a field of a joined partner group at the row `partners` binds
for it, read empty when it binds none or binds an uninstantiated free row (`freeRowReadAt`), and every
other field at the target row. -/
def instanceContext (step : CheckedParallelJoinedRowStep model) (document : CheckedDocument model)
    (world : World) (partners : List (GroupPath × Env)) (target : Env) : ScalarComputationContext :=
  let base := (document.indexedComputationContextAt target).withWorld world
  let placed := fun field => match model.lookupUniqueId field with
    | .ok declaration => (step.joins.find? (·.groups.rightGroup.path.isPrefixOf declaration.groupPath)).map
        fun join => partners.lookup join.groups.rightGroup.path
    | .error _ => none
  { base with
    read := fun field => match placed field with
      | some (some partner) => document.freeRowReadAt partner field
      | some none => DocumentComputationReadBack.empty
      | none => base.read field
    storedText := fun field => match placed field with
      | some (some partner) => (document.computationContextAt partner).storedText field
      | some none => none
      | none => base.storedText field
    numberText := fun field => match placed field with
      | some (some partner) => (document.computationContextAt partner).numberText field
      | some none => none
      | none => base.numberText field }

/-- The fields whose index preliminary the step derives; only membership matters, so a listed step names
its reads without testing every model field per document. -/
def selectedFields (step : CheckedParallelJoinedRowStep model) : List FieldId :=
  step.fieldIds?.getD (model.fields.filterMap fun declaration =>
    if step.referencesField declaration.id then some declaration.id else none)

/-- Run every target row the primary join enumerates over `preliminary`, the index preliminary of
`selectedFields`, reading `document`, which carries the plan's completed targets. -/
def executeWith (step : CheckedParallelJoinedRowStep model) (world : World) (matchers : StringTargetMatchers)
    (preliminary : CheckedIndexPreliminary model) (document : CheckedDocument model)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except ParallelJoinedRowStepFault (List (CellAddr × DocumentTargetOutcome × CheckedCell)) := do
  let targets ← (CheckedIsolatedParallelNumericDirectRun.targetCoverage step.primary step.additional
    preliminary).mapError .execution
  -- Every target row asks its join columns, which the rows under one parent share (2026-11-27).
  let held := HeldIndexColumns.hold preliminary
    (step.primary.groups.leftGroup :: step.joins.map (·.groups.rightGroup)) (targets.map (·.environment))
  targets.mapM fun target => do
    if target.overLimit then
      return (target.address, step.family.noValue, DocumentComputationReadBack.empty)
    -- An index-invalid skip poisons the target for later readers (a12-dmkits `fecf8552`,
    -- `JoinedInstanceSkipDependentDiffTest`); an over-capacity skip stays a clean clear.
    if target.indexInvalid then
      return (target.address, step.family.poison .computedDependency, DocumentComputationReadBack.poison)
    let key ← (CheckedIsolatedParallelNumericDirectRun.joinTargetKeyFor step.primary preliminary
      target.environment target.address held).mapError .execution
    let partners ← (CheckedIsolatedParallelNumericDirectRun.partnerEnvironments step.joins preliminary
      target.environment key held).mapError .execution
    let context := step.instanceContext document world partners target.environment
    let guardContext : ParallelNumericGuardContext := {
      joinedRead := context.read, ordinary := document.parallelGuardContextAtWith selected target.environment
      partnerAt := fun group => (partners.lookup group).map (document.parallelGuardContextAtWith selected) }
    if step.leadsUnjoined then
      return (target.address, step.family.noValue, DocumentComputationReadBack.empty)
    match ComputationAlternative.selectFirstWith (·.eval guardContext) step.joinedAlternatives with
    | .error error =>
        if error.isValueFailure then
          pure (target.address, .valueError step.family, DocumentComputationReadBack.poison)
        else throw (.guard error)
    | .ok .noMatch => pure (target.address, step.family.noValue, DocumentComputationReadBack.empty)
    | .ok (.poison cause) => pure (target.address, step.family.poison cause, DocumentComputationReadBack.poison)
    | .ok (.selected operation) => do
        let (outcome, cell) ← (operation.evaluateIn matchers context).mapError .operation
        pure (target.address, outcome, cell)

/-- `executeWith` over a derived preliminary, whose failure is the step's. -/
def executeFrom (step : CheckedParallelJoinedRowStep model) (world : World) (matchers : StringTargetMatchers)
    (derived : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)) (document : CheckedDocument model)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except ParallelJoinedRowStepFault (List (CellAddr × DocumentTargetOutcome × CheckedCell)) := do
  let preliminary ← derived.mapError .preliminary
  step.executeWith world matchers preliminary document selected

def execute (step : CheckedParallelJoinedRowStep model) (world : World) (matchers : StringTargetMatchers)
    (document : CheckedDocument model) :
    Except ParallelJoinedRowStepFault (List (CellAddr × DocumentTargetOutcome × CheckedCell)) :=
  step.executeFrom world matchers (document.applySelectedFullIndexPreliminary step.selectedFields) document

/-- Recheck every invariant of a recombined table; `none` when one fails. -/
private def recertify? (joined : List GroupPath) (view : FlatModel) (isView : view = model.parallelInstanceView joined)
    (primary : CheckedParallelTargetJoin model) (additional : List (CheckedParallelTargetJoin model))
    (family : DocumentTargetFamily) (alternatives : List (ParallelJoinedRowAlternative model view)) :
    Option (CheckedParallelJoinedRowStep model) :=
  if sameTarget : alternatives.all (·.operation.target == primary.targetField) = true then
  if sameFamily : alternatives.all (·.operation.family == family) = true then
  if targetsCoherent : additional.all (·.targetDeclaration == primary.targetDeclaration) = true then
  if excludesTarget : alternatives.all (fun alternative =>
      !alternative.operation.referencesWith primary.targetField (·.forbidsTarget primary.targetField) &&
        !alternative.precondition.any (·.forbidsTarget primary.targetField)) = true then
  if guardsAdmitted : alternatives.all (fun alternative =>
      parallelNumericDirectGuardAdmitted (primary :: additional) alternative.precondition) = true then
  if scopesAvailable : (primary :: additional).all (·.scopeAvailable) = true then
    some { joined, view, isView, primary, additional, family, alternatives, sameTarget, sameFamily,
           targetsCoherent, excludesTarget, guardsAdmitted, scopesAvailable }
  else none else none else none else none else none else none

/-- Place a separate declaration that reads no partner field before or after the table's
alternatives: placed first it clears every row, placed later the scan passes over it. -/
def withBound (step : CheckedParallelJoinedRowStep model) (reads : ComputationReadFootprint)
    (before : Bool) : Option (CheckedParallelJoinedRowStep model) :=
  let alternative : ParallelJoinedRowAlternative model step.view :=
    { precondition := none, operation := .bound step.targetField step.family reads }
  recertify? step.joined step.view step.isView step.primary step.additional step.family
    (if before then alternative :: step.alternatives else step.alternatives ++ [alternative])

/-- Concatenate a later joined declaration over the same joined groups; its key joins to groups
the earlier one does not join are added after the earlier ones. -/
def appendSameTarget? (left right : CheckedParallelJoinedRowStep model) :
    Option (CheckedParallelJoinedRowStep model) :=
  if same : right.joined = left.joined then
    let joins := right.joins.foldl (fun joins join =>
      if joins.any (·.groups.rightGroup.path == join.groups.rightGroup.path) then joins else joins ++ [join])
      left.joins
    have sameView : right.view = left.view := by rw [right.isView, left.isView, same]
    match joins with
    | primary :: additional =>
        recertify? left.joined left.view left.isView primary additional left.family
          (left.alternatives ++ sameView ▸ right.alternatives)
    | [] => none
  else none

end CheckedParallelJoinedRowStep

/-- Certify joined alternatives into `targetField`, certified against `view`, the instance view of `joined`.
Each field an operation or a view guard part reads beyond the target row draws one key join to its group; a
group already joined adds none. -/
def checkParallelJoinedRowStep (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath) (targetField : FieldId)
    (joined : List GroupPath) (view : FlatModel) (isView : view = model.parallelInstanceView joined)
    (alternatives : List (ParallelJoinedRowAlternative model view)) :
    Except ParallelJoinedRowStepError (CheckedParallelJoinedRowStep model) := do
  let some first := alternatives.head? | throw .empty
  let family := first.operation.family
  let targetDeclaration ← (model.lookupUniqueId targetField).mapError (.route ∘ .targetResolve)
  let reads := model.fields.filter fun declaration =>
    !declaration.repeatableScope.isPrefixOf targetDeclaration.repeatableScope &&
      alternatives.any fun alternative =>
        alternative.operation.referencesWith declaration.id (·.referencesField declaration.id) ||
          alternative.precondition.any (·.readsField declaration.id)
  let joins ← reads.foldlM (fun (joins : List (CheckedParallelTargetJoin model)) declaration => do
    if joins.any (·.admitsGuardField declaration.id) then pure joins else
      let reference : SurfaceFieldPath :=
        { base := .absolute, groups := declaration.groupPath, field := declaration.name }
      let join ← (checkParallelTargetJoin model declaringGroup targetField reference).mapError .route
      pure (joins ++ [join])) []
  let primary :: additional := joins | throw .noJoinedRead
  if sameTarget : alternatives.all (·.operation.target == primary.targetField) = true then
    if sameFamily : alternatives.all (·.operation.family == family) = true then
      if targetsCoherent : additional.all (·.targetDeclaration == primary.targetDeclaration) = true then
        if excludesTarget : alternatives.all (fun alternative =>
            !alternative.operation.referencesWith primary.targetField (·.forbidsTarget primary.targetField) &&
              !alternative.precondition.any (·.forbidsTarget primary.targetField)) = true then
          if guardsAdmitted : alternatives.all (fun alternative =>
              parallelNumericDirectGuardAdmitted (primary :: additional) alternative.precondition) = true then
            if scopesAvailable : (primary :: additional).all (·.scopeAvailable) = true then
              pure { joined, view, isView, primary, additional, family, alternatives, sameTarget, sameFamily,
                     targetsCoherent, excludesTarget, guardsAdmitted, scopesAvailable }
            else throw .operandFrameOutsideTarget
          else throw .guardNotJoined
        else throw .targetReference
      else throw .targetMismatch
    else throw .familyMismatch
  else throw .targetMismatch

end A12Kernel
