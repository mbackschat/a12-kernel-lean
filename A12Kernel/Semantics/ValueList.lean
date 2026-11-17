module

public import A12Kernel.Semantics.NumericComparison
public import A12Kernel.Semantics.FullDate

@[expose] public section

/-! # A12Kernel.Semantics.ValueList — resolved value-list quantifiers

This capsule starts after both operands have been expanded per cell and filtered by any `Having` clause. It models only the Number and canonical stored-token kinds selected for this resolved capsule. The three operators remain separate because their UNKNOWN and polarity clauses are intentionally asymmetric.
-/

namespace A12Kernel

/-- The three comparable runtime domains admitted by this resolved capsule. String and Enumeration values share the token domain only after a checked layer has established their comparability and canonicalized the stored value.

The `date` domain is **not** the token domain reused for temporal text. The two neighbouring temporal operators compare different things over the same entity lists — `FieldValuesNotUnique` compares the operand's exact stored text, which the token atom holds exactly, while `NumberOfDifferentValues` compares the decoded date ([`spec/07`](../../spec/07-repetition-and-iteration.md)) — so collapsing them would make a leniently spelled duplicate distinct for the second operator. -/
inductive ValueListKind where
  | number
  | token
  | date
  /-- A date with **no year available anywhere**: a yearless declared format in a model that declares
      no Base Year. Its own arm rather than a `date` completed against an invented year, because two
      such values must compare on the calendar position they actually spell. -/
  | yearlessDate
  /-- A clock reading, from a declared set naming time components and no date ones. A TIME and a
      DATETIME declared the degenerate `HH:mm:ss` both land here: the identity follows the declared
      component set across the kind boundary, measured. -/
  | timeOfDay
  /-- A complete moment, from a declared set naming both date and time components. -/
  | instant
  deriving Repr, DecidableEq

/-- Partial all-rows aggregate evaluation distinguishes the kernel's rule-level filtered skip, a relevance failure, and an evaluated numeric result. Nonrelevance is not forged into a formal cell cause. -/
inductive PartialValidationAggregateResult where
  | skippedHaving
  | nonRelevant
  | evaluated (operand : NumericOperand)
  deriving Repr, DecidableEq

/-- Type-indexed atoms make a mixed Number/token value list unrepresentable at this boundary. -/
abbrev ValueListAtom : ValueListKind → Type
  | .number => Rat
  | .token => String
  | .date => FullDate
  | .yearlessDate => MonthDayValue
  | .timeOfDay => TimeOfDay
  | .instant => Instant

/-- One expanded operand cell after validation-phase observation. Empty is not substituted, and UNKNOWN remains distinct from an absent cell. -/
inductive ValueListCell (kind : ValueListKind) where
  | present (value : ValueListAtom kind)
  | empty
  | unknown (cause : FormalCause)

/-- One already-expanded and already-filtered authored operand. An uninstantiated declared tail is tracked separately because it contributes no cell but can still make a firing omission-typed. Partial nonrelevance stays on this exact operand so an ordered consumer can distinguish an earlier decision from a later unavailable extent. -/
structure ResolvedValueListSide (kind : ValueListKind) where
  cells : List (ValueListCell kind)
  hasUninstantiatedTail : Bool
  hasHaving : Bool
  hasNonRelevant : Bool := false
  /-- Empty structural branches before the first physical cell, retained for ordered consumers (spec/03 FirstFilledValue). -/
  hasEmptyPrefix : Bool := false

namespace ResolvedValueListSide

/-- The neutral accumulator for an authored-order operand scan: no cells, no declared tail, no filter, and relevant. Every ordered consumer starts here, so the value is owned once rather than restated per consumer. -/
def empty {kind : ValueListKind} : ResolvedValueListSide kind :=
  { cells := [], hasUninstantiatedTail := false, hasHaving := false }

end ResolvedValueListSide

namespace ValueListCell

def isEmpty : ValueListCell kind → Bool
  | .empty => true
  | _ => false

def isUnknown : ValueListCell kind → Bool
  | .unknown _ => true
  | _ => false

/-- Scan already-classified cells from left to right, skipping empty cells and stopping at the first unavailable cell. The caller supplies the accumulator meaning; use this only for consumers whose own semantics have exactly this branch structure. -/
def scanPresent (step : state → ValueListAtom kind → state) :
    List (ValueListCell kind) → state → Except FormalCause state
  | [], accumulator => .ok accumulator
  | .empty :: cells, accumulator => scanPresent step cells accumulator
  | .unknown cause :: _, _ => .error cause
  | .present value :: cells, accumulator =>
      scanPresent step cells (step accumulator value)

end ValueListCell

namespace ValueListAtom

/-- Number membership uses the ordinary scale-19 comparison boundary; canonical tokens use exact equality. -/
def equal : {kind : ValueListKind} →
    ValueListAtom kind → ValueListAtom kind → Bool
  | .number, left, right => NumericComparisonOp.equal.holds left right
  | .token, left, right => left == right
  -- Decoded identity, so two admitted spellings of one calendar day are one value. `FullDate`
  -- carries a proof field, and its `DecidableEq` compares the civil date the proof is about.
  | .date, left, right => left == right
  -- The calendar position a yearless value spells, compared exactly. No year is available to
  -- complete either side, so month-day equality *is* the identity here rather than a projection of
  -- one.
  | .yearlessDate, left, right => left == right
  -- The decoded clock reading, compared exactly. `TimeOfDay` carries a range proof and its
  -- `DecidableEq` compares the components the proof is about, as `FullDate`'s does.
  | .timeOfDay, left, right => left == right
  -- Exact instants retain the overlap distinction needed by in-flight consumers. For cell-sourced
  -- values whose labels the zone attains, `concreteProfile_resolveLocal_injective` establishes
  -- agreement with label equality; a stored spring-gap label and the label after the gap share one
  -- instant and fold together here
  -- ([temporal distinct count](../../docs/implementation/strings-and-enumerations.md#cap-temporal-distinct-count)).
  | .instant, left, right => left == right

end ValueListAtom

namespace ResolvedValueListSide

/-- Concatenate two already-resolved occurrences while preserving every source's tail and filter uncertainty. Authored operand order remains cell order. -/
def append (left right : ResolvedValueListSide kind) :
    ResolvedValueListSide kind :=
  { cells := left.cells ++ right.cells
    hasUninstantiatedTail :=
      left.hasUninstantiatedTail || right.hasUninstantiatedTail
    hasHaving := left.hasHaving || right.hasHaving
    hasNonRelevant := left.hasNonRelevant || right.hasNonRelevant
    hasEmptyPrefix := left.hasEmptyPrefix || (left.cells.isEmpty && right.hasEmptyPrefix) }

/-- Check whether every reached cell is available, stopping at the first formal cause. -/
def available (side : ResolvedValueListSide kind) : Except FormalCause Unit :=
  ValueListCell.scanPresent (fun _ _ => ()) side.cells ()

def hasEmpty (side : ResolvedValueListSide kind) : Bool :=
  side.cells.any ValueListCell.isEmpty

def hasUnknown (side : ResolvedValueListSide kind) : Bool :=
  side.cells.any ValueListCell.isUnknown

def hasPresent (side : ResolvedValueListSide kind) : Bool :=
  side.cells.any fun cell =>
    match cell with
    | .present _ => true
    | .empty | .unknown _ => false

/-- Whether later instantiation or filling can add a value to this resolved operand side. -/
def hasMissingPotential (side : ResolvedValueListSide kind) : Bool :=
  side.hasEmpty || side.hasUninstantiatedTail

def contains (side : ResolvedValueListSide kind)
    (candidate : ValueListAtom kind) : Bool :=
  side.cells.any fun cell =>
    match cell with
    | .present member => ValueListAtom.equal candidate member
    | .empty | .unknown _ => false

def anyMatches (fields values : ResolvedValueListSide kind) : Bool :=
  fields.cells.any fun cell =>
    match cell with
    | .present value => values.contains value
    | .empty | .unknown _ => false

def anyOutside (fields values : ResolvedValueListSide kind) : Bool :=
  fields.cells.any fun cell =>
    match cell with
    | .present value => !values.contains value
    | .empty | .unknown _ => false

def presentValues (side : ResolvedValueListSide kind) :
    List (ValueListAtom kind) :=
  side.cells.filterMap fun
    | .present value => some value
    | .empty | .unknown _ => none

end ResolvedValueListSide

/-- Resolve authored operands lazily, retaining consumer metadata beside the common availability view. A terminal result or unavailable side prevents resolution of later operands. -/
def scanResolvedValueListOperandsBy {operand side state terminal error : Type}
    {kind : ValueListKind}
    (values : side → ResolvedValueListSide kind)
    (resolve : operand → Except error (Sum side terminal))
    (onUnavailable : FormalCause → terminal)
    (append : state → operand → side → state) :
    List operand → state → Except error (Sum state terminal)
  | [], accumulated => pure (.inl accumulated)
  | operand :: remaining, accumulated => do
      match ← resolve operand with
      | .inr result => pure (.inr result)
      | .inl side =>
          match (values side).available with
          | .error cause => pure (.inr (onUnavailable cause))
          | .ok () =>
              scanResolvedValueListOperandsBy values resolve onUnavailable append remaining
                (append accumulated operand side)

/-- The metadata-free instance of the common authored-order scan. -/
def scanResolvedValueListOperands {operand state terminal error : Type}
    {kind : ValueListKind}
    (resolve : operand → Except error (Sum (ResolvedValueListSide kind) terminal))
    (onUnavailable : FormalCause → terminal)
    (append : state → operand → ResolvedValueListSide kind → state) :
    List operand → state → Except error (Sum state terminal) :=
  scanResolvedValueListOperandsBy id resolve onUnavailable append

/-- Concatenate every authored operand's cells in authored order, tagging each cell with its own operand's filter state.

This is the deliberate opposite of `scanResolvedValueListOperands` on one axis: it applies **no** availability gate, so a formally unavailable cell stays in the stream and the consuming operator decides for itself whether to skip it or go non-evaluable. Use it only for an operator whose kernel counterpart owns its own loop rather than the shared all-cells combiner, which yields its non-relevant value for such a cell wherever in the selection that cell sits. That combiner's gate is what this collector deliberately omits; **where** the combiner stops is a source-level reading with no runtime witness, so no clause may depend on it ([`spec/02`](../../spec/02-logic-and-formal-errors.md)).

Resolution is eager. Use this collector only when the consuming route requires every operand: addressed filters can fail structurally, so prefix consumers must scan incrementally. -/
def collectTaggedValueListCells {operand error : Type} {kind : ValueListKind}
    (resolve : operand → Except error (ResolvedValueListSide kind)) :
    List operand → Except error (List (ValueListCell kind × Bool))
  | [] => pure []
  | operand :: remaining => do
      let side ← resolve operand
      let rest ← collectTaggedValueListCells resolve remaining
      pure (side.cells.map (·, side.hasHaving) ++ rest)

/-- Compatibility view for established single-operand partial routes. New ordered routes retain nonrelevance on each `ResolvedValueListSide`; this wrapper remains the pre-existing scalar/one-star API until those callers are widened. -/
structure ResolvedValueListQuantifierSide (kind : ValueListKind) where
  side : ResolvedValueListSide kind
  hasNonRelevant : Bool := false

namespace ResolvedValueListQuantifierSide

def ofResolved (side : ResolvedValueListSide kind) :
    ResolvedValueListQuantifierSide kind :=
  { side }

def hasUnknown (side : ResolvedValueListQuantifierSide kind) : Bool :=
  side.side.hasUnknown || side.hasNonRelevant

def hasPresent (side : ResolvedValueListQuantifierSide kind) : Bool :=
  side.side.hasPresent

def anyMatches (fields values : ResolvedValueListQuantifierSide kind) : Bool :=
  fields.side.anyMatches values.side

def anyOutside (fields values : ResolvedValueListQuantifierSide kind) : Bool :=
  fields.side.anyOutside values.side

@[simp]
theorem ofResolved_side (side : ResolvedValueListSide kind) :
    (ofResolved side).side = side := by
  rfl

@[simp]
theorem ofResolved_hasNonRelevant (side : ResolvedValueListSide kind) :
    (ofResolved side).hasNonRelevant = false := by
  rfl

@[simp]
theorem ofResolved_hasUnknown (side : ResolvedValueListSide kind) :
    (ofResolved side).hasUnknown = side.hasUnknown := by
  simp [ofResolved, hasUnknown]

@[simp]
theorem ofResolved_hasPresent (side : ResolvedValueListSide kind) :
    (ofResolved side).hasPresent = side.hasPresent := by
  rfl

@[simp]
theorem ofResolved_anyMatches (fields values : ResolvedValueListSide kind) :
    (ofResolved fields).anyMatches (ofResolved values) =
      fields.anyMatches values := by
  rfl

@[simp]
theorem ofResolved_anyOutside (fields values : ResolvedValueListSide kind) :
    (ofResolved fields).anyOutside (ofResolved values) =
      fields.anyOutside values := by
  rfl

end ResolvedValueListQuantifierSide

/-- Shared `AtLeastOne` core: empty, formally unavailable, and nonrelevant cells on both sides are absent from the present-value search. -/
def evalClassifiedValueListAtLeastOne
    (fields values : ResolvedValueListQuantifierSide kind) : Verdict :=
  if fields.anyMatches values then
    .fired (if fields.side.hasHaving || values.side.hasHaving then .omission else .value)
  else
    .notFired

/-- The observable stop of the fields-side `No` scan. A match and an unavailable cell are distinct terminals; exhaustion retains omission polarity. -/
inductive ValueListNoFieldsResult where
  | matched
  | unknown
  | exhausted (omission : Bool)

def valueListMembersContain (members : List (ValueListAtom kind))
    (candidate : ValueListAtom kind) : Bool :=
  members.any (ValueListAtom.equal candidate)

/-- Scan fields-side `No` cells in encounter order. A match wins over every later cell; an unavailable cell wins over every later match. -/
def scanValueListNoCells (members : List (ValueListAtom kind)) :
    List (ValueListCell kind) → Bool → ValueListNoFieldsResult
  | [], omission => .exhausted omission
  | .present value :: remaining, omission =>
      if valueListMembersContain members value then
        .matched
      else
        scanValueListNoCells members remaining omission
  | .empty :: remaining, _ =>
      scanValueListNoCells members remaining true
  | .unknown _ :: _, _ => .unknown

/-- Shared `No` core: the values side is poison-checked before fields, while a fields-side match terminates before a later formal failure. Partial extent/nonrelevance remains a side-wide prerequisite because the older classified side does not retain its cell position. -/
def evalClassifiedValueListNo
    (fields values : ResolvedValueListQuantifierSide kind) : Verdict :=
  if values.hasUnknown || fields.hasNonRelevant then
    .unknown
  else
    match scanValueListNoCells values.side.presentValues fields.side.cells
        (fields.side.hasHaving || values.side.hasHaving ||
          fields.side.hasUninstantiatedTail ||
          values.side.hasMissingPotential) with
    | .matched => .notFired
    | .unknown => .unknown
    | .exhausted omission =>
        .fired (if omission then .omission else .value)

/-- Shared `NotAll` core: fields-side unavailability is skipped, values-side unavailability poisons after a present subject exists. -/
def evalClassifiedValueListNotAll
    (fields values : ResolvedValueListQuantifierSide kind) : Verdict :=
  if !fields.hasPresent then
    .notFired
  else if values.hasUnknown then
    .unknown
  else if fields.anyOutside values then
    .fired
      (if fields.side.hasHaving || values.side.hasHaving ||
          values.side.hasMissingPotential then
        .omission
      else
        .value)
  else
    .notFired

/-- Scalar `NotIncluded` over a String or Enumeration subject against field members ([spec/06
B.4](../../spec/06-strings-and-enumerations.md#b4-scalar-membership-is-a-singleton-specialization-not-boolean-negation-)).
A present member equal to the subject leaves it unfired wherever that member stands. Otherwise the first
member that is not present decides: an empty one fires it as an omission and an unavailable one makes it
UNKNOWN, so an unavailable member after an empty one is never reached. `none` is a member the partial call
leaves uncovered. A Number subject keeps `NotAll`'s rule, under which any unavailable member makes the
result UNKNOWN. That a match after an unavailable member leaves it unfired rather than UNKNOWN is not
message-observable: validation reports neither. -/
def evalTokenNotIncluded (subject : ResolvedValueListQuantifierSide .token)
    (members : List (Option (ValueListCell .token))) : Verdict :=
  let matched (value : ValueListAtom .token) : Bool :=
    members.any fun
      | some (.present member) => ValueListAtom.equal value member
      | _ => false
  if !subject.hasPresent then
    .notFired
  else if subject.side.cells.any (fun | .present value => matched value | _ => false) then
    .notFired
  else
    match members.find? (fun | some (.present _) => false | _ => true) with
    | some (some .empty) => .fired .omission
    | some _ => .unknown
    | none => .fired .value

/-- `AtLeastOne` over an ordinary resolved side is the full-relevance specialization of the shared classified core. -/
def evalValueListAtLeastOne
    (fields values : ResolvedValueListSide kind) : Verdict :=
  evalClassifiedValueListAtLeastOne (.ofResolved fields) (.ofResolved values)

/-- `No` over an ordinary resolved side is the full-relevance specialization of the shared classified core. -/
def evalValueListNo
    (fields values : ResolvedValueListSide kind) : Verdict :=
  evalClassifiedValueListNo (.ofResolved fields) (.ofResolved values)

/-- `NotAll` over an ordinary resolved side is the full-relevance specialization of the shared classified core. -/
def evalValueListNotAll
    (fields values : ResolvedValueListSide kind) : Verdict :=
  evalClassifiedValueListNotAll (.ofResolved fields) (.ofResolved values)

inductive ValueListQuantifier where
  | atLeastOne
  | no
  | notAll
  deriving Repr, DecidableEq

/-- Resolve both authored sides in the same operator-specific order as the ordered evaluator. Thunks preserve the structural short circuit: a failure on the first side prevents resolving the second. -/
def ValueListQuantifier.resolveSidesOrdered
    {fields values error : Type}
    (quantifier : ValueListQuantifier)
    (resolveFields : Unit → Except error fields)
    (resolveValues : Unit → Except error values) :
    Except error (fields × values) :=
  match quantifier with
  | .notAll => do
      let fields ← resolveFields ()
      let values ← resolveValues ()
      pure (fields, values)
  | .atLeastOne | .no => do
      let values ← resolveValues ()
      let fields ← resolveFields ()
      pure (fields, values)

-- The closed core-IL experiment temporarily exposed these family helpers. All are private again
-- except `scanValueListAtLeastOneFields`, whose exported family theorem
-- `scanAtLeastOne_nil_members` requires a referent outside this module. `evalOrdered` remains the
-- intended evaluator entry.
private def collectAtLeastOneValueListMembers :
    List (ResolvedValueListSide kind) → List (ValueListAtom kind) × Bool
  | [] => ([], false)
  | side :: remaining =>
      let (members, filteredPresent) :=
        collectAtLeastOneValueListMembers remaining
      (side.presentValues ++ members,
        (side.hasHaving && side.hasPresent) || filteredPresent)

private inductive PoisoningValueListMembers (kind : ValueListKind) where
  | unknown
  | known (members : List (ValueListAtom kind)) (omission : Bool)

private def collectPoisoningValueListMembers :
    List (ResolvedValueListSide kind) → PoisoningValueListMembers kind
  | [] => .known [] false
  | side :: remaining =>
      if side.hasUnknown || side.hasNonRelevant then
        .unknown
      else
        match collectPoisoningValueListMembers remaining with
        | .unknown => .unknown
        | .known members omission =>
            .known (side.presentValues ++ members)
              (side.hasHaving || side.hasMissingPotential || omission)

def scanValueListAtLeastOneFields
    (members : List (ValueListAtom kind)) (filteredPresent : Bool) :
    List (ResolvedValueListSide kind) → Verdict
  | [] => .notFired
  | side :: remaining =>
      if side.presentValues.any (valueListMembersContain members) then
        .fired (if side.hasHaving || filteredPresent then .omission else .value)
      else
        scanValueListAtLeastOneFields members filteredPresent remaining

private def scanValueListNoFields
    (members : List (ValueListAtom kind)) :
    List (ResolvedValueListSide kind) → Bool → Verdict
  | [], omission => .fired (if omission then .omission else .value)
  | side :: remaining, omission =>
      if side.hasNonRelevant then
        .unknown
      else
        match scanValueListNoCells members side.cells
            (omission || side.hasHaving || side.hasUninstantiatedTail) with
        | .matched => .notFired
        | .unknown => .unknown
        | .exhausted nextOmission =>
            scanValueListNoFields members remaining nextOmission

private def orderedValueListFieldsHavePresent :
    List (ResolvedValueListSide kind) → Bool
  | [] => false
  | side :: remaining =>
      side.hasPresent || orderedValueListFieldsHavePresent remaining

private def scanValueListNotAllFields
    (members : List (ValueListAtom kind)) (valuesOmission : Bool) :
    List (ResolvedValueListSide kind) → Verdict
  | [] => .notFired
  | side :: remaining =>
      if side.presentValues.any fun value =>
          !valueListMembersContain members value then
        .fired (if valuesOmission || side.hasHaving then .omission else .value)
      else
        scanValueListNotAllFields members valuesOmission remaining

/-- Evaluate full-validation value-list operands without erasing authored operand boundaries. Values are resolved before fields for `AtLeastOne` and `No`; `NotAll` first checks for any present field, then resolves values, then restarts its fields scan. Filter polarity follows the matching/outside fields operand, while `AtLeastOne` retains a values-side filter only when that operand selected a present member. -/
@[no_expose] def ValueListQuantifier.evalOrdered (quantifier : ValueListQuantifier)
    (fields values : List (ResolvedValueListSide kind)) : Verdict :=
  match quantifier with
  | .atLeastOne =>
      let (members, filteredPresent) :=
        collectAtLeastOneValueListMembers values
      if members.isEmpty then
        .notFired
      else
        scanValueListAtLeastOneFields members filteredPresent fields
  | .no =>
      match collectPoisoningValueListMembers values with
      | .unknown => .unknown
      | .known members omission =>
          scanValueListNoFields members fields omission
  | .notAll =>
      if orderedValueListFieldsHavePresent fields then
        match collectPoisoningValueListMembers values with
        | .unknown => .unknown
        | .known members omission =>
            scanValueListNotAllFields members omission fields
      else
        .notFired

/-- Operand uncertainty precedes its cells, while filter polarity belongs to each reached
cell. This stream retains empty filtered operands without making AtLeastOne omission-typed. -/
inductive ValidationValueListEvent (kind : ValueListKind) where
  | operand (omission : Bool)
  | cell (filtered : Bool) (value : ValueListCell kind)

/-- A restartable membership side. Each invocation owns its iterator, so NotAll can perform
its presence pass before collection and then restart the outside-value search (spec/06 §B.3). -/
abbrev ValidationValueListScanner (kind : ValueListKind) (error : Type) :=
  (State Result : Type) → (State → ValidationValueListEvent kind → State ⊕ Result) →
    State → Except error (State ⊕ Result)

def scanValidationValueListCells
    (consume : State → ValidationValueListEvent kind → State ⊕ Result) (filtered : Bool) :
    List (ValueListCell kind) → State → State ⊕ Result
  | [], state => .inl state
  | cell :: rest, state => match consume state (.cell filtered cell) with
      | .inl next => scanValidationValueListCells consume filtered rest next
      | .inr result => .inr result

/-- Fully relevant materialized operands retain tail uncertainty without forcing later operands.
Partial relevance is owned by evalOrdered; this adapter is for full-validation streams. -/
def ResolvedValueListSide.scanValidationMembership (side : ResolvedValueListSide kind)
    (consume : State → ValidationValueListEvent kind → State ⊕ Result) (state : State) : State ⊕ Result :=
  match consume state (.operand (side.hasHaving || side.hasUninstantiatedTail)) with
  | .inl next => scanValidationValueListCells consume side.hasHaving side.cells next
  | .inr result => .inr result

def scanValidationValueListOperands
    (scan : operand → State → Except error (State ⊕ Result)) :
    List operand → State → Except error (State ⊕ Result)
  | [], state => pure (.inl state)
  | operand :: rest, state => do
      match ← scan operand state with
      | .inl next => scanValidationValueListOperands scan rest next
      | .inr result => pure (.inr result)

private def collectValidationMembers (quantifier : ValueListQuantifier)
    (state : List (ValueListAtom kind) × Bool) :
    ValidationValueListEvent kind → (List (ValueListAtom kind) × Bool) ⊕ Unit
  | .operand omission => .inl (state.1, state.2 || (quantifier != .atLeastOne && omission))
  | .cell filtered (.present value) => .inl (value :: state.1, state.2 || filtered)
  | .cell _ .empty => .inl (state.1, state.2 || quantifier != .atLeastOne)
  | .cell _ (.unknown _) => if quantifier == .atLeastOne then .inl state else .inr ()

private def validationMemberPresence (_ : Unit) : ValidationValueListEvent kind → Unit ⊕ Unit
  | .cell _ (.present _) => .inr ()
  | _ => .inl ()

private def searchValidationMembers (quantifier : ValueListQuantifier)
    (members : List (ValueListAtom kind)) (omission : Bool) :
    ValidationValueListEvent kind → Bool ⊕ Verdict
  | .operand uncertain => .inl (omission || (quantifier == .no && uncertain))
  | .cell _ .empty => .inl (omission || quantifier == .no)
  | .cell _ (.unknown _) => if quantifier == .no then .inr .unknown else .inl omission
  | .cell filtered (.present value) =>
      let contained := valueListMembersContain members value
      match quantifier with
      | .no => if contained then .inr .notFired else .inl omission
      | .atLeastOne | .notAll =>
          if contained == (quantifier == .atLeastOne) then
            .inr (.fired (if omission || filtered then .omission else .value))
          else .inl omission

/-- Full-validation membership executes only reached phases and prefixes. Filter failures
remain structural; unavailable payloads follow each operator's own skip/UNKNOWN rule. -/
@[no_expose] def ValueListQuantifier.evalValidationUsing (quantifier : ValueListQuantifier)
    (fields values : ValidationValueListScanner kind error) : Except error Verdict := do
  if quantifier == .notAll then
    match ← fields Unit Unit validationMemberPresence () with
    | .inl _ => return .notFired
    | .inr _ => pure ()
  match ← values _ Unit (collectValidationMembers quantifier) ([], false) with
  | .inr _ => pure .unknown
  | .inl (members, omission) =>
      if quantifier == .atLeastOne && members.isEmpty then return .notFired
      match ← fields Bool Verdict (searchValidationMembers quantifier members) omission with
      | .inr result => pure result
      | .inl finalOmission => pure (if quantifier == .no then
          .fired (if finalOmission then .omission else .value) else .notFired)

/-- The scalar membership pair specializes the resolved list quantifiers without introducing boolean negation. -/
inductive ValueListMembershipOp where
  | included
  | notIncluded
  deriving Repr, DecidableEq

/-- Literal-only scalar Included is one-field `AtLeastOne`; NotIncluded is one-field `NotAll`, preserving the shared empty/UNKNOWN no-fire behavior. -/
def ValueListMembershipOp.quantifier : ValueListMembershipOp → ValueListQuantifier
  | .included => .atLeastOne
  | .notIncluded => .notAll

/-- Only `No` can fire when expansion yields no present field cells. -/
def ValueListQuantifier.canFireOnEmpty : ValueListQuantifier → Bool
  | .no => true
  | .atLeastOne | .notAll => false

/-- Compatibility dispatch for one classified operand per side. Wider multi-operand routes use `evalOrdered` directly so operand-local nonrelevance is not flattened into this single-side view. -/
def ValueListQuantifier.evalClassified (quantifier : ValueListQuantifier)
    (fields values : ResolvedValueListQuantifierSide kind) : Verdict :=
  match quantifier with
  | .atLeastOne => evalClassifiedValueListAtLeastOne fields values
  | .no => evalClassifiedValueListNo fields values
  | .notAll => evalClassifiedValueListNotAll fields values

/-- Closed dispatch over one resolved operand per side. -/
def ValueListQuantifier.eval (quantifier : ValueListQuantifier)
    (fields values : ResolvedValueListSide kind) : Verdict :=
  quantifier.evalClassified (.ofResolved fields) (.ofResolved values)

end A12Kernel
