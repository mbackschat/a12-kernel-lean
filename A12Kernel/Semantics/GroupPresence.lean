module

public import A12Kernel.Document
public import A12Kernel.Semantics.Condition
public import A12Kernel.Semantics.Observation
public import A12Kernel.Semantics.NumericFillability
public import A12Kernel.Semantics.ValidationFillQuantifier

@[expose] public section

/-! # Resolved group presence in both evaluation arms

This capsule begins after model paths, concrete group instances, descendant scope, and
partial-validation coverage have been resolved. It derives one group's validation-stage
product state from checked descendant cells plus separately resolved repeat-row content
and structural errors, and it owns the separate computation-arm presence projection that
reads the same descendant cells with the opposite answer on formal invalidity. It does not
traverse `Document` or infer group relevance.
-/

namespace A12Kernel

/-- How much of one concrete group instance is visible to the validation call. -/
inductive GroupRelevance where
  | noneRelevant
  | partlyRelevant
  | fullyRelevant
  deriving Repr, DecidableEq

/-- The independent dimensions consumed by every validation group-presence operator. -/
structure GroupPresenceState where
  content : Bool
  erroneous : Bool
  relevance : GroupRelevance
  deriving Repr, DecidableEq

/-- A resolved group slice. `hasInstantiatedRow` includes the concrete group row itself
    when repeatable and any instantiated repeatable descendant row that supplies content
    to an ancestor. `structuralError` is an independent caller-supplied group error;
    capacity-rejected descendants do not supply it (spec/10 §5). -/
structure ResolvedGroupPresenceInput where
  descendantCells : List CheckedCell
  hasInstantiatedRow : Bool
  structuralError : Bool
  /-- A call-local unavailable descendant may make the group erroneous without manufacturing a formal finding. -/
  silentError : Bool := false
  relevance : GroupRelevance
  deriving Repr, DecidableEq

/-- Only duplicate-index marking preserves a previously admitted scalar value. Other
    findings reject that scalar as a source of group content. Row content is independent. -/
def FormalCause.preservesGroupAdmission : FormalCause → Bool
  | .duplicateIndex => true
  | _ => false

def CheckedCell.admitsGroupContent (cell : CheckedCell) : Bool :=
  cell.parsed.isSome && cell.findings.all FormalCause.preservesGroupAdmission

def CheckedCell.hasGroupError (cell : CheckedCell) : Bool :=
  !cell.findings.isEmpty

/-- Fold already checked descendants and structural row facts into the product state. -/
def ResolvedGroupPresenceInput.derive (input : ResolvedGroupPresenceInput) : GroupPresenceState :=
  { content := input.hasInstantiatedRow || input.descendantCells.any CheckedCell.admitsGroupContent
    erroneous := input.structuralError || input.silentError ||
      input.descendantCells.any CheckedCell.hasGroupError
    relevance := input.relevance }

def GroupPresenceState.definitelyFilled (state : GroupPresenceState) : Bool :=
  !(state.relevance == .noneRelevant) && state.content

def GroupPresenceState.definitelyEmpty (state : GroupPresenceState) : Bool :=
  state.relevance == .fullyRelevant && !state.content && !state.erroneous

/-- `GroupFilled`: any visible admitted content decides positively; visible absence is
    false even when an independent formal error prevents proving `GroupNotFilled`. -/
def GroupPresenceState.groupFilled (state : GroupPresenceState) : Verdict :=
  if state.relevance == .noneRelevant then .unknown
  else if state.content then .fired .value
  else .notFired

/-- `GroupNotFilled`: admitted content decides the negative predicate false through the
    shared positive-presence projection; absence is positive only under full, clean coverage. -/
def GroupPresenceState.groupNotFilled (state : GroupPresenceState) : Verdict :=
  if state.definitelyFilled then .notFired
  else if state.erroneous || state.relevance == .noneRelevant then .unknown
  else if state.relevance == .fullyRelevant then .fired .omission
  else .unknown

/-- The two scalar group-presence predicates share one checked-condition leaf family. -/
inductive GroupPresenceOperator where
  | filled
  | notFilled
  deriving Repr, DecidableEq

def GroupPresenceOperator.canFireOnEmpty : GroupPresenceOperator → Bool
  | .filled => false
  | .notFilled => true

def GroupPresenceOperator.eval (operator : GroupPresenceOperator)
    (state : GroupPresenceState) : Verdict :=
  match operator with
  | .filled => state.groupFilled
  | .notFilled => state.groupNotFilled

/-- Parent-filled requiredness uses the same positive admitted-content projection. -/
def GroupPresenceState.activatesRelativeRequiredness (state : GroupPresenceState) : Bool :=
  state.definitelyFilled

/-- The five group-list predicates admitted by the resolved validation capsule. -/
inductive GroupFillQuantifier where
  | allGroupsFilled
  | noGroupFilled
  | atLeastOneGroupFilled
  | notAllGroupsFilled
  | groupsNotCollectivelyFilled
  deriving Repr, DecidableEq

def GroupFillQuantifier.requiresMultipleOperands : GroupFillQuantifier → Bool
  | .allGroupsFilled | .notAllGroupsFilled | .groupsNotCollectivelyFilled => true
  | .noGroupFilled | .atLeastOneGroupFilled => false

def GroupFillQuantifier.canFireOnEmpty : GroupFillQuantifier → Bool
  | .noGroupFilled | .notAllGroupsFilled => true
  | .allGroupsFilled | .atLeastOneGroupFilled
  | .groupsNotCollectivelyFilled => false

/-- One resolved operand of a group-list predicate after either a field observation or a group product state has supplied its presence classification. -/
inductive GroupListPresenceState where
  | filled
  | empty
  | unavailable
  deriving Repr, DecidableEq

namespace CellObservation

/-- A field operand contributes to the same three buckets as a group operand. Formal unavailability is neither filled nor empty. -/
def asGroupListPresence : CellObservation → GroupListPresenceState
  | .empty => .empty
  | .value _ => .filled
  | .unknown _ | .poison _ => .unavailable

/-- Computation-phase presence of one descendant cell. Malformed stored input supplies
    content without a value read; a failed computed dependency supplies none. The latter
    distinction is measured by the direct and ancestor counts at the
    [cascade checkpoint](../../docs/sources/computation-scheduling-probes.md#src-group-presence-computation-guards).
    Validation keeps both unavailable in `asGroupListPresence`. Required findings remain
    outside the computation read.

    The `.unknown` branch is unreachable from `observeCell .computation`; it follows the
    same cause-sensitive projection to keep this function total. -/
def presentForComputation : CellObservation → Bool
  | .empty => false
  | .value _ => true
  | .unknown .computedDependency | .poison .computedDependency => false
  | .unknown _ => true
  | .poison _ => true

end CellObservation

def GroupPresenceState.asGroupListPresence
    (state : GroupPresenceState) : GroupListPresenceState :=
  if state.definitelyFilled then .filled
  else if state.definitelyEmpty then .empty
  else .unavailable

/-- The **numeric count's** own operand projection, which is stricter than the predicates'
    on exactly one dimension: partial coverage.

    `GroupFilled` and the group-list quantifiers decide a partly covered group from the
    content they can see, so a covered filled cell makes the group filled however its
    uncovered siblings read. The count does not: every field of an operand group must be in
    the relevant set, or the count is undecided. One coverage separates them — a group's
    filled cell relevant and its empty sibling not — where the Kernel fires `GroupFilled`
    and `AtLeastOneGroupFilled` and leaves `NumberOfFilledGroups` silent
    ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-partial-coverage-group-operands)). Do not
    collapse the two projections; the divergence is measured, not conservatism. -/
def GroupPresenceState.asFilledGroupCountPresence
    (state : GroupPresenceState) : GroupListPresenceState :=
  if state.relevance == .fullyRelevant then state.asGroupListPresence else .unavailable

/-- Extensional group-list classification. Unavailable field or group operands are neither filled nor empty. -/
structure GroupListPresenceTally where
  filled : Nat
  empty : Nat
  unavailable : Nat
  deriving Repr, DecidableEq

namespace GroupListPresenceTally

def filledOnly (count : Nat) : GroupListPresenceTally := { filled := count, empty := 0, unavailable := 0 }

def add (left right : GroupListPresenceTally) : GroupListPresenceTally :=
  { filled := left.filled + right.filled
    empty := left.empty + right.empty
    unavailable := left.unavailable + right.unavailable }

def ofStates :
    List GroupListPresenceState → GroupListPresenceTally
  | [] => { filled := 0, empty := 0, unavailable := 0 }
  | state :: rest =>
      let tally := ofStates rest
      match state with
      | .filled => { tally with filled := tally.filled + 1 }
      | .empty => { tally with empty := tally.empty + 1 }
      | .unavailable => { tally with unavailable := tally.unavailable + 1 }

def ofGroupStates (states : List GroupPresenceState) :
    GroupListPresenceTally :=
  ofStates (states.map GroupPresenceState.asGroupListPresence)

end GroupListPresenceTally

/-- Evaluate the shared group-presence tally. Resolved fixed lists and starred structural row counts supply different classifications to this one operator table. -/
def GroupFillQuantifier.evalTally (operator : GroupFillQuantifier)
    (tally : GroupListPresenceTally) : ValidationFillOutcome :=
  match operator with
  | .allGroupsFilled =>
      if tally.empty == 0 && tally.unavailable == 0 then .fired .value else .falseOrUnknown
  | .noGroupFilled =>
      if tally.filled == 0 && tally.unavailable == 0 then .fired .omission else .falseOrUnknown
  | .atLeastOneGroupFilled =>
      if 0 < tally.filled then .fired .value else .falseOrUnknown
  | .notAllGroupsFilled =>
      if 0 < tally.empty then .fired .omission else .falseOrUnknown
  | .groupsNotCollectivelyFilled =>
      if 0 < tally.filled && 0 < tally.empty then .fired .omission else .falseOrUnknown

/-- Group-list validation retains the same collapsed non-fire observable as field-list validation. Independent filled or empty witnesses may decide despite unavailable peers. -/
def GroupFillQuantifier.evalPresence (operator : GroupFillQuantifier)
    (states : List GroupListPresenceState) : ValidationFillOutcome :=
  operator.evalTally (GroupListPresenceTally.ofStates states)

/-- Preserve the established group-only resolved entry point as a specialization of the field/group presence classifier. -/
def GroupFillQuantifier.evalValidation (operator : GroupFillQuantifier)
    (states : List GroupPresenceState) : ValidationFillOutcome :=
  operator.evalPresence (states.map GroupPresenceState.asGroupListPresence)

/-- Group-list expansion preserves each operand's positive and negative presence reads and their authored short-circuit order (`ExpandService.expandAndCreate`, spec/09). -/
def GroupFillQuantifier.conditionTree (operator : GroupFillQuantifier)
    (first : ConditionTree Leaf × ConditionTree Leaf)
    (rest : List (ConditionTree Leaf × ConditionTree Leaf)) : ConditionTree Leaf :=
  let positives (join : ConditionTree Leaf → ConditionTree Leaf → ConditionTree Leaf) :=
    rest.foldl (fun accumulated next => join accumulated next.1) first.1
  let negatives (join : ConditionTree Leaf → ConditionTree Leaf → ConditionTree Leaf) :=
    rest.foldl (fun accumulated next => join accumulated next.2) first.2
  match operator with
  | .allGroupsFilled => positives .and
  | .noGroupFilled => negatives .and
  | .atLeastOneGroupFilled => positives .or
  | .notAllGroupsFilled => negatives .or
  | .groupsNotCollectivelyFilled => .and (positives .or) (negatives .or)

/-- The **validation** arm's multi-group numeric count: a value, or `unknown` when any operand is
    undecided, since unlike the group-list predicates it cannot skip one. Which states decide an
    operand differs by pass, as `numberOfFilledGroups` and `numberOfFilledGroupsPartial` state. The
    computation arm has no such state and is counted separately below. -/
inductive FilledGroupCount where
  | value (count : Nat)
  | unknown
  deriving Repr, DecidableEq

namespace FilledGroupCount

/-- Pair an available group count with its movement against the declared entity extent. Unused
    declared entities make the count grow-only; exhausting the extent makes it fixed independently
    of descendant cell content. Cause-free group-state unavailability remains absent. -/
def availableWithFillability? (result : FilledGroupCount)
    (declaredExtent : Nat) : Option (Nat × NumericFillability) :=
  match result with
  | .unknown => none
  | .value count =>
      some (count,
        if count < declaredExtent then .growOnly else .fixed)

end FilledGroupCount

/-- `NumberOfFilledGroups` over resolved fixed groups: one decided presence per operand, summed,
    with an undecided operand taking the whole count rather than contributing zero.

    Each operand is read through `asGroupListPresence`, the same decided-presence projection the
    group-list predicates use, so this count cannot answer more strictly than `AllGroupsFilled` over
    the same states. That matters because it was once its own re-derivation and disagreed: a formal
    error blocks only the *negative* answer, so a group whose content is already admitted stays
    filled however its other descendants failed, and only a group with no admitted content is left
    undecided by one. Measured on both codegen strategies at the [unavailability
    checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-group-count-unavailability). -/
def numberOfFilledGroups (states : List GroupPresenceState) : FilledGroupCount :=
  if states.any (fun state => state.asFilledGroupCountPresence == .unavailable) then .unknown
  else .value (states.countP fun state => state.asFilledGroupCountPresence == .filled)

/-- Whether partial validation decides a counted group's first instance: wholly covered **and** free
    of errors. This is the one rule on which the two passes count differently. Full validation lets
    an error block only the negative answer, as `numberOfFilledGroups` does, while under partial
    validation a fixed group carrying a malformed covered cell beside admitted content leaves the
    count undecidable
    ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-24b-kf464-partial-group-count)). -/
def GroupPresenceState.decidesPartialCount (state : GroupPresenceState) : Bool :=
  state.relevance == .fullyRelevant && !state.erroneous

/-- The fixed-only count under partial validation, each group being its own first instance. -/
def numberOfFilledGroupsPartial (states : List GroupPresenceState) : FilledGroupCount :=
  if states.all GroupPresenceState.decidesPartialCount then .value (states.countP (·.content))
  else .unknown

/-- One validation-arm operand of a filled-group count whose list may carry a star. A fixed member
    keeps its resolved presence state, whose unavailability or nonrelevance makes the whole count
    unknown exactly as in the fixed-only list. A starred member contributes an in-capacity
    instantiated **row count**, which is structural and so is always available.

    That a starred member contributes rows rather than filled rows is measured at the [list-extent
    checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-group-count-list-extent): an instantiated but wholly empty
    row still counts, under an operator named `NumberOfFilledGroups`. It is the same quantity the
    sole-star validation carrier already computes, so the two cannot disagree. -/
inductive ValidationGroupCountOperand where
  | fixed (state : GroupPresenceState)
  | starredRows (rows : Nat)
  deriving Repr, DecidableEq

/-- What one validation operand adds once the count is known to be available. -/
def ValidationGroupCountOperand.contribution : ValidationGroupCountOperand → Nat
  | .fixed state => if state.asFilledGroupCountPresence == .filled then 1 else 0
  | .starredRows rows => rows

/-- Whether one operand makes the whole count unavailable. Only a fixed member can, and only when
    its own presence is undecided — the shared fixed-only condition, not a second copy of it. A
    starred member's rows are structural, and an invalid cell inside a row leaves both the row and
    the count untouched. -/
def ValidationGroupCountOperand.unavailable : ValidationGroupCountOperand → Bool
  | .fixed state => state.asFilledGroupCountPresence == .unavailable
  | .starredRows _ => false

/-- The validation-arm `NumberOfFilledGroups` over an operand list that may carry a star. One
    unavailable fixed member makes the whole count unknown, exactly as in the fixed-only list;
    otherwise contributions add, so a fixed member's zero-or-one and a starred member's row count
    stand in one list without either reinterpreting the other. -/
def numberOfFilledGroupsForValidationOperands
    (operands : List ValidationGroupCountOperand) : FilledGroupCount :=
  if operands.any ValidationGroupCountOperand.unavailable then
    .unknown
  else
    .value (operands.foldl (init := 0) fun total operand =>
      total + operand.contribution)

/-- One group's computation-phase presence, decided by its own descendant reads rather than
    by a separately supplied state, so it cannot disagree with the cells the computation
    itself reads. -/
def groupPresentForComputation (cells : List CellObservation) : Bool :=
  cells.any CellObservation.presentForComputation

/-- The two computation group predicates share the count's content projection. Unlike
field-presence reads, neither predicate propagates poison; the retained computation group grid
separates malformed stored input from a failed computed dependency. -/
def GroupPresenceOperator.evalComputation (operator : GroupPresenceOperator)
    (cells : List CellObservation) (rowInstantiated : Bool) : ComputationConditionResult :=
  let present := groupPresentForComputation cells || rowInstantiated
  let holds := match operator with
    | .filled => present
    | .notFilled => !present
  if holds then .holds else .notTrue

/-- One model-resolved group instance: fields outside deeper repeated rows and row levels
at or below the group. The caller supplies an instantiated outer scope, or the empty scope
for a fixed root instance; row content uses physical topology. -/
structure ResolvedComputationGroupSource where
  scope : List RepeatableLevel
  fields : List FieldId
  rowLevels : List RepeatableLevel
  deriving Repr, DecidableEq

/-- Read the same content slice for a group predicate and a numeric group count. Descendant row
identity includes the enclosing coordinates; presence does not use a starred in-capacity extent. -/
def ResolvedComputationGroupSource.readWith (source : ResolvedComputationGroupSource)
    (document : Document) (readCell : Env → FieldId → Except Error CheckedCell)
    (bindingError : EnvBindingError → Error) (outer : Env) :
    Except Error (List CellObservation × Bool) := do
  let addressPrefix ← (outer.pathForScope source.scope).mapError bindingError
  let cells ← source.fields.mapM fun field => observeCell .computation <$> readCell outer field
  pure (cells, document.instantiatedRows.any fun row =>
    source.rowLevels.contains row.group && addressPrefix.isPrefixOf row.path)

/-- `readWith` testing each of the source's levels through the document's row table: a group predicate
or count read per row environment scanned every row of the document (performance sweep, 2026-11-16), and
then every row of its levels, the parents squared (cold review of P4, 2026-11-17). -/
def ResolvedComputationGroupSource.readWithFast (source : ResolvedComputationGroupSource)
    (document : Document) (readCell : Env → FieldId → Except Error CheckedCell)
    (bindingError : EnvBindingError → Error) (outer : Env) :
    Except Error (List CellObservation × Bool) := do
  let addressPrefix ← (outer.pathForScope source.scope).mapError bindingError
  let cells ← source.fields.mapM fun field => observeCell .computation <$> readCell outer field
  pure (cells, source.rowLevels.any fun level => document.hasRowWithPrefix level addressPrefix)

@[csimp] theorem ResolvedComputationGroupSource.readWith_eq_fast : @readWith = @readWithFast := by
  funext Error source document readCell bindingError outer
  simp only [readWith, readWithFast, Document.hasRowWithPrefix, Document.any_rowsAtLevel]

/-- Pure overlays specialize the same topology-and-content read used by checked addressed filters. -/
def ResolvedComputationGroupSource.read (source : ResolvedComputationGroupSource)
    (document : Document) (readCell : Env → FieldId → CheckedCell) (outer : Env) :
    Except EnvBindingError (List CellObservation × Bool) :=
  source.readWith document (fun env field => pure (readCell env field)) id outer

/-- Evaluate either group predicate without erasing a missing or inconsistent outer binding. -/
def ResolvedComputationGroupSource.eval (source : ResolvedComputationGroupSource)
    (operator : GroupPresenceOperator) (document : Document)
    (readCell : Env → FieldId → CheckedCell) (outer : Env) :
    Except EnvBindingError ComputationConditionResult := do
  let (cells, rows) ← source.read document readCell outer
  pure (operator.evalComputation cells rows)

/-- Whether one group instance's computation-phase reads show no instantiated descendant row, no
    value, and at least one formal failure: the malformed-only group that validation leaves
    undecided ([spec/02 A.4.8](../../spec/02-logic-and-formal-errors.md#a48-numberoffilledgroups)) while `groupPresentForComputation`
    counts it as present. It sees only what a computation read carries, so a validation-only finding
    such as a required empty cell, and relevance, are outside it. -/
def groupPresenceUndecided (cells : List CellObservation) (rowInstantiated : Bool) : Bool :=
  !rowInstantiated && !(cells.any (·.asGroupListPresence == .filled)) &&
    cells.any (·.asGroupListPresence == .unavailable)

/-- The plain multi-group numeric count in the computation arm. Deliberately **not** a
    `FilledGroupCount`: unlike the validation projection above it cannot answer unknown,
    because an ordinary malformed stored descendant counts as content instead of making
    the count unavailable. Only a group with no compute-present descendant is skipped.

    The two projections must stay separate rather than share a phase flag. This one consumes
    descendant reads only; it does not consume the validation state's repeat-row, structural,
    or relevance dimensions, none of which the retained observation covers. The proved
    relation between the arms is confined to descendant content: see the monotonicity and
    clean-agreement laws in the trusted proof root. -/
def numberOfFilledGroupsForComputation (groups : List (List CellObservation)) : Nat :=
  groups.countP groupPresentForComputation

/-- One operand's reading inside a computation-arm `NumberOfFilledGroups` list.

    The two forms are not two spellings of one *question*, though they share one result domain.
    A `fixed` operand contributes an indicator of its subtree's content. A `starredRows` operand
    contributes a **cardinality** — its group's instantiated row count — which no presence
    predicate can express, and it never reads a cell, so a row carrying nothing still counts.
    The fold over them stays uniform, so a consumer needs one traversal with a form-dependent
    contribution rather than a result type per form.

    A fixed operand's content has **two constituents and either suffices**: an admitted
    descendant cell anywhere in its subtree, or an instantiated row in a repeatable descendant
    ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-repeatable-descendant-group-count)). The second is
    carried separately because row instantiation is not expressible as a cell read at any width,
    which is exactly why a caller with no row topology must refuse the shape rather than answer
    it as absent. A caller whose operand owns no repeatable descendant passes `false`.

    `starredRows` takes the **in-capacity** instantiated row count, and excluding an over-limit row
    is the caller's; this arm's exclusion is measured separately from validation's
    ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-starred-group-count-computation)).

    `instances` is a fixed group below a starred level: one `fixed` reading per in-capacity
    environment of its starred ancestry, so it counts the instances holding content rather than the
    ancestor rows ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-ancestor-starred-group-count-computation)). -/
inductive GroupCountOperandReading where
  | fixed (cells : List CellObservation) (rowInstantiated : Bool)
  | starredRows (rows : Nat)
  | instances (readings : List (List CellObservation × Bool))
  deriving Repr, DecidableEq

/-- What one fixed group instance adds: one exactly when it holds content. -/
def groupInstanceContribution (cells : List CellObservation) (rowInstantiated : Bool) : Nat :=
  if groupPresentForComputation cells || rowInstantiated then 1 else 0

/-- What one operand adds to the count. -/
def GroupCountOperandReading.contribution : GroupCountOperandReading → Nat
  | .fixed cells rowInstantiated => groupInstanceContribution cells rowInstantiated
  | .starredRows rows => rows
  | .instances readings =>
      (readings.map fun reading => groupInstanceContribution reading.1 reading.2).sum

/-- The computation-arm `NumberOfFilledGroups` over a mixed operand list. Contributions add,
    which is what lets a fixed operand's zero-or-one and a starred operand's row count stand in
    one list without either reinterpreting the other.

    Measured at the [starred group-count
    checkpoint](../../docs/sources/group-and-iteration-probes.md#src-starred-group-count-computation): three instantiated
    empty rows count three, and emptying a fixed operand beside them drops the total by exactly
    one. `numberOfFilledGroupsForComputationOperands_fixed` states that the fixed-only list is
    the established plain multi-group count, so this generalizes that clause rather than
    competing with it. -/
def numberOfFilledGroupsForComputationOperands :
    List GroupCountOperandReading → Nat
  | [] => 0
  | operand :: rest =>
      operand.contribution + numberOfFilledGroupsForComputationOperands rest

end A12Kernel
