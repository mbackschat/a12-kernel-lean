module

public import A12Kernel.Semantics.ValueList

@[expose] public section

/-! # Resolved Number aggregates

This capsule starts after one Number field-list or star has been expanded, filtered, and classified. `Sum`, `MinValue`, `MaxValue`, and Number-valued `NumberOfDifferentValues` scan every selected cell, drop empty values from their folds, and retain aggregate-specific missingness for directional validation polarity. `Sum` additionally applies precision-50 arithmetic in encounter order, while distinct count reuses scale-19 Number equality. `SumOfProducts` consumes a separately checked shared-topology stream of row pairs, substitutes empty Number cells with declaration-sensitive zero operands, and stages each multiplication and addition through the same arithmetic core. Path expansion, filtering, and partial relevance remain outside this boundary.
-/

namespace A12Kernel

namespace NumericExtremumOp

/-- Add one present value to the optional aggregate-extremum accumulator. -/
def aggregateStep (op : NumericExtremumOp) : Option Rat → Rat → Option Rat
  | none, amount => some amount
  | some selected, amount => some (op.selectAmount selected amount)

/-- Scan an already-selected Number stream in order. Empty cells do not compete; the first unavailable selected cell stops the scan; present values use the shared exact selector without a synthetic zero seed. -/
def scanAggregateCells (op : NumericExtremumOp) :
    List (ValueListCell .number) → Option Rat → Except FormalCause (Option Rat)
  | cells, selected =>
      ValueListCell.scanPresent (kind := .number) op.aggregateStep cells selected

/-- Once at least one value has entered an incomplete aggregate fold, a future value may only raise `MaxValue` or lower `MinValue`. The all-empty zero identity is handled separately. -/
def presentAggregateFillability : NumericExtremumOp → NumericFillability
  | .minimum => .shrinkOnly
  | .maximum => .growOnly

end NumericExtremumOp

/-- Add one present value to an encounter-ordered Number sum. `none` means no value has entered yet, not that the current total is zero; the first present value is still added to zero through the precision-50 arithmetic boundary. -/
def numericSumStep : Option Rat → Rat → Option Rat
  | none, amount => some (NumericArithmeticOp.add.eval 0 amount)
  | some total, amount => some (NumericArithmeticOp.add.eval total amount)

/-- Scan one resolved Number aggregate side as a precision-50 encounter-ordered sum. -/
def scanNumericSumCells (cells : List (ValueListCell .number)) :
    Except FormalCause (Option Rat) :=
  ValueListCell.scanPresent (kind := .number) numericSumStep cells none

/-- One selected Sum cell with the signedness of its own declaration. The cell remains
    in encounter order; signedness matters only when this source is empty. -/
structure ResolvedNumericSumCell where
  cell : ValueListCell .number
  declarationSigned : Bool

/-- A resolved Sum side that retains every selected source's missing direction.
    Uninstantiated declarations contribute no cell but retain their own signedness. -/
structure ResolvedNumericSumSide where
  cells : List ResolvedNumericSumCell
  uninstantiatedSignedness : List Bool
  hasHaving : Bool

namespace ResolvedNumericSumSide

def valueCells (side : ResolvedNumericSumSide) : List (ValueListCell .number) :=
  side.cells.map (·.cell)

def hasEmpty (side : ResolvedNumericSumSide) : Bool :=
  side.cells.any fun source => source.cell.isEmpty

def hasMissingPotential (side : ResolvedNumericSumSide) : Bool :=
  side.hasEmpty || !side.uninstantiatedSignedness.isEmpty

/-- Whether any missing source can contribute a negative value after filling. -/
def hasSignedMissing (side : ResolvedNumericSumSide) : Bool :=
  side.cells.any (fun source => source.cell.isEmpty && source.declarationSigned) ||
    side.uninstantiatedSignedness.any id

end ResolvedNumericSumSide

/-- Evaluate resolved Number `Sum` while retaining signedness per selected or
    uninstantiated declaration. Present declarations do not affect missing directions. -/
def evalDeclaredNumericSumAggregate (side : ResolvedNumericSumSide) : NumericOperand :=
  match scanNumericSumCells side.valueCells with
  | .error cause => .unknown cause
  | .ok total =>
      let amount := total.getD 0
      let fillability :=
        if side.hasHaving then
          NumericFillability.both
        else if side.hasMissingPotential then
          match total with
          | none => NumericFillability.both
          | some _ => NumericFillability.emptyNumber side.hasSignedMissing
        else
          NumericFillability.fixed
      .value amount fillability

/-- Embed the former one-signedness profile into the per-declaration representation. -/
def ResolvedValueListSide.toNumericSumSide (side : ResolvedValueListSide .number)
    (fieldSigned : Bool) : ResolvedNumericSumSide :=
  { cells := side.cells.map fun cell => { cell, declarationSigned := fieldSigned }
    uninstantiatedSignedness := if side.hasUninstantiatedTail then [fieldSigned] else []
    hasHaving := side.hasHaving }

/-- Evaluate resolved Number `MinValue`/`MaxValue` as a validation operand. A resolved `Having` marker makes every available result both-directionally fillable. Without one, an incomplete fold with a present value uses the selector direction, while an all-empty authored selection yields the kernel's conservative both-directionally fillable zero. The no-cell/no-marker state is fixed zero; a keyed lower star whose key no row carries reaches it, unmeasured (`KeyedStarNumberAggregate`). -/
def evalNumericExtremumAggregate (op : NumericExtremumOp)
    (side : ResolvedValueListSide .number) : NumericOperand :=
  match op.scanAggregateCells side.cells none with
  | .error cause => .unknown cause
  | .ok selected =>
      let amount := selected.getD 0
      let fillability :=
        if side.hasHaving then
          NumericFillability.both
        else if side.hasMissingPotential then
          match selected with
          | none => NumericFillability.both
          | some _ => op.presentAggregateFillability
        else
          NumericFillability.fixed
      .value amount fillability

/-- Compatibility projection for one declaration-signedness profile. -/
def evalNumericSumAggregate (fieldSigned : Bool)
    (side : ResolvedValueListSide .number) : NumericOperand :=
  evalDeclaredNumericSumAggregate (side.toNumericSumSide fieldSigned)

/-- Insert one comparable atom into the already-seen representatives exactly when no kind-specific equal representative exists. Representative order is internal and does not affect the count. -/
def insertDistinctValue {kind : ValueListKind}
    (seen : List (ValueListAtom kind)) (value : ValueListAtom kind) :
    List (ValueListAtom kind) :=
  if seen.any fun candidate =>
      ValueListAtom.equal candidate value then
    seen
  else
    value :: seen

/-- Scan one homogeneous comparable side, skipping empty cells and stopping at the first formal unavailability. -/
def scanDistinctCells {kind : ValueListKind}
    (cells : List (ValueListCell kind)) :
    Except FormalCause (List (ValueListAtom kind)) :=
  ValueListCell.scanPresent insertDistinctValue cells []

/-- The uniqueness prefix retains comparison identities and whether a compared value came from a filter. Empty and unavailable cells leave both unchanged (spec/07 §5). -/
structure ValuesNotUniqueScanState (kind : ValueListKind) where
  seen : List (ValueListAtom kind) := []
  filterReached : Bool := false

/-- Decide at the first duplicate, before any later operand is resolved. -/
def ValuesNotUniqueScanState.step (state : ValuesNotUniqueScanState kind)
    (filtered : Bool) : ValueListCell kind → ValuesNotUniqueScanState kind ⊕ Polarity
  | .present value =>
      let reached := state.filterReached || filtered
      if state.seen.any fun candidate => ValueListAtom.equal candidate value then
        .inr (if reached then .omission else .value)
      else .inl { seen := insertDistinctValue state.seen value, filterReached := reached }
  | .empty | .unknown _ => .inl state

/-- Consume an already materialized operand with the same prefix transition as an incremental star. -/
def scanValidationUniquenessCells (filtered : Bool) :
    List (ValueListCell kind) → ValuesNotUniqueScanState kind → ValuesNotUniqueScanState kind ⊕ Polarity
  | [], state => .inl state
  | cell :: rest, state => match state.step filtered cell with
      | .inl next => scanValidationUniquenessCells filtered rest next
      | .inr polarity => .inr polarity

/-- Later authored operands are resolved only while the uniqueness prefix has no duplicate. -/
def scanValidationUniquenessOperands
    (scan : Operand → ValuesNotUniqueScanState kind → Except Error (ValuesNotUniqueScanState kind ⊕ Polarity)) :
    List Operand → ValuesNotUniqueScanState kind → Except Error (Option Polarity)
  | [], _ => pure none
  | operand :: rest, state => do
      match ← scan operand state with
      | .inl next => scanValidationUniquenessOperands scan rest next
      | .inr polarity => pure (some polarity)

/-- Validation uniqueness has only firing and non-firing results; structural failures remain in `Except`. -/
def evaluateValidationUniqueness
    (scan : Operand → ValuesNotUniqueScanState kind → Except Error (ValuesNotUniqueScanState kind ⊕ Polarity))
    (operands : List Operand) : Except Error Verdict := do
  let result ← scanValidationUniquenessOperands scan operands {}
  pure (match result with | none => .notFired | some polarity => .fired polarity)

/-- One ordered `FieldValuesNotUnique` scan over authored operand order, each cell tagged with
    whether its own operand carries a filter. Truth and polarity are decided together because the
    engine answers at the duplicate it finds, so the polarity depends on how far the scan got.

    **Only a compared value participates.** An empty cell is skipped, and a formally unavailable cell
    is skipped *exactly like an empty*: it neither suppresses the predicate nor contributes a
    comparable value. Two equal unavailable values are therefore not a duplicate, while a duplicate on
    either side of one still fires. This is the measured behavior, not the general formal-error
    suppression that referencing rules otherwise obey, and it is why this operator's own result
    carries no UNKNOWN at all — relevance and addressing failures remain their owners' concern.

    **The filter flag is positional, not static.** It moves only when a filtered operand yields a
    compared value, and the scan answers at the first duplicate, so a filter authored *after* that
    duplicate is never seen, and a filtered operand contributing nothing but empty or unavailable
    cells never moves it. Mere specifiedness is not enough. A reached filter retypes a firing to
    omission because it selects *which* values are compared, so filling a filter operand can remove a
    currently duplicated value.

    Two nearest wrong accounts: a static "some operand is filtered" test, which agrees on a single
    operand and on uniformly filtered or unfiltered lists and disagrees exactly when a filter follows
    the duplicate; and the `hasMissingPotential` escalation used by the value-list quantifiers beside
    this operator, which no skipped empty or uninstantiated declared tail triggers here because either
    can only *add* a later duplicate, never clear the present one.

    Membership stays on the shared comparable primitives: Number atoms compare through the ordinary
    scale-19 boundary, canonical tokens exactly. -/
def scanValuesNotUnique {kind : ValueListKind}
    (seen : List (ValueListAtom kind)) (filterReached : Bool) :
    List (ValueListCell kind × Bool) → Verdict
  | [] => .notFired
  | (cell, filtered) :: remaining =>
      match (ValuesNotUniqueScanState.mk seen filterReached).step filtered cell with
      | .inl next => scanValuesNotUnique next.seen next.filterReached remaining
      | .inr polarity => .fired polarity

/-- Evaluate one `FieldValuesNotUnique` operand list from the neutral scan state. -/
def evalValuesNotUniqueVerdict {kind : ValueListKind}
    (tagged : List (ValueListCell kind × Bool)) : Verdict :=
  scanValuesNotUnique [] false tagged

/-- Evaluate Number-valued `NumberOfDifferentValues` over one statically homogeneous comparable family. Only distinct filled values count. Missing cells or a declared tail can only increase the current count; a reached filter can also remove currently selected values and is therefore both-directionally fillable. -/
def evalDistinctCountAggregate
    (side : ResolvedValueListSide kind) : NumericOperand :=
  match scanDistinctCells side.cells with
  | .error cause => .unknown cause
  | .ok seen =>
      let fillability :=
        if side.hasHaving then
          NumericFillability.both
        else if side.hasMissingPotential then
          NumericFillability.growOnly
        else
          NumericFillability.fixed
      .value seen.length fillability

/-- Compatibility name for the Number specialization. -/
abbrev insertDistinctNumericValue (seen : List Rat) (value : Rat) : List Rat :=
  insertDistinctValue (kind := .number) seen value

/-- Compatibility name for the Number specialization. -/
abbrev scanDistinctNumericCells (cells : List (ValueListCell .number)) :
    Except FormalCause (List Rat) :=
  scanDistinctCells (kind := .number) cells

/-- Compatibility name for the Number specialization. -/
abbrev evalNumericDistinctCountAggregate
    (side : ResolvedValueListSide .number) : NumericOperand :=
  evalDistinctCountAggregate side

/-- One reached `NumberOfValueInFields` cell together with whether a `Having` selected it. The per-cell bit is essential: only a matching selected value may later disappear and shrink the count; a selected non-match can only become an additional match. -/
structure ResolvedValueCountCell (kind : ValueListKind) where
  cell : ValueListCell kind
  selectedByHaving : Bool

/-- The already-expanded input to `NumberOfValueInFields`. A reached filter and an omitted tail may add a match even when no currently selected cell matches. -/
structure ResolvedValueCountSide (kind : ValueListKind) where
  cells : List (ResolvedValueCountCell kind)
  hasUninstantiatedTail : Bool
  hasHaving : Bool

namespace ResolvedValueCountSide

def empty : ResolvedValueCountSide kind :=
  { cells := [], hasUninstantiatedTail := false, hasHaving := false }

/-- Append one independently resolved authored slot. Every cell selected by that slot's filter retains its provenance; plain cells remain unfiltered. -/
def appendResolved (accumulated : ResolvedValueCountSide kind)
    (side : ResolvedValueListSide kind) : ResolvedValueCountSide kind :=
  { cells := accumulated.cells ++ side.cells.map fun cell =>
      { cell, selectedByHaving := side.hasHaving }
    hasUninstantiatedTail :=
      accumulated.hasUninstantiatedTail || side.hasUninstantiatedTail
    hasHaving := accumulated.hasHaving || side.hasHaving }

end ResolvedValueCountSide

/-- Internal fold facts that determine the current count and its directional movement. Kept explicit so proofs and Explain consumers can distinguish empty growth from filtered-match shrinkage. -/
structure ValueCountScanState where
  count : Nat := 0
  hasEmpty : Bool := false
  hasMatchingFilteredValue : Bool := false

/-- Scan value-count cells in encounter order, stopping at the first formal cause. -/
def scanValueCountCells (expected : ValueListAtom kind) :
    List (ResolvedValueCountCell kind) → ValueCountScanState →
      Except FormalCause ValueCountScanState
  | [], state => pure state
  | source :: remaining, state =>
      match source.cell with
      | .unknown cause => throw cause
      | .empty =>
          scanValueCountCells expected remaining
            { state with hasEmpty := true }
      | .present value =>
          if ValueListAtom.equal value expected then
            scanValueCountCells expected remaining {
              count := state.count + 1
              hasEmpty := state.hasEmpty
              hasMatchingFilteredValue :=
                state.hasMatchingFilteredValue || source.selectedByHaving }
          else
            scanValueCountCells expected remaining state

/-- Count exactly the filled cells equal to the authored constant. Empty cells never substitute a value, the first formal unavailability owns the result, and filter-sensitive movement distinguishes a selected match from a selected non-match. -/
def evalValueCountAggregate (expected : ValueListAtom kind)
    (side : ResolvedValueCountSide kind) : NumericOperand :=
  match scanValueCountCells expected side.cells {} with
  | .error cause => .unknown cause
  | .ok state =>
      .value state.count {
        canGrow :=
          state.hasEmpty || side.hasUninstantiatedTail || side.hasHaving
        canShrink := state.hasMatchingFilteredValue }

/-- Resolve authored value-count operands in order, stop at the first unavailable cell or terminal result, and otherwise evaluate the accumulated count side. -/
def evalResolvedValueCountOperands
    (expected : ValueListAtom kind) (operands : List operand)
    (resolve : operand →
      Except error
        (Sum (ResolvedValueListSide kind) NumericOperand)) :
    Except error NumericOperand := do
  match ← scanResolvedValueListOperands
      (state := ResolvedValueCountSide kind) (terminal := NumericOperand)
      resolve
      (fun cause => .unknown cause)
      (fun accumulated _ side => accumulated.appendResolved side)
      operands .empty with
  | .inl side => pure (evalValueCountAggregate expected side)
  | .inr result => pure result

/-- Partial value counts reuse the same authored-order fold across Number and token carriers.
Rule-wide filter skipping and nonrelevance stay outside the formal cell domain (spec/10 §5). -/
def evalPartialResolvedValueCountOperands {kind : ValueListKind} (expected : ValueListAtom kind)
    (operands : List α) (hasHaving : Bool)
    (resolve : α → Except error (Sum (ResolvedValueListSide kind) PartialValidationAggregateResult)) :
    Except error PartialValidationAggregateResult := do
  if hasHaving then return .skippedHaving
  match ← scanResolvedValueListOperands
      (state := ResolvedValueCountSide kind) (terminal := PartialValidationAggregateResult)
      resolve (fun cause => .evaluated (.unknown cause))
      (fun accumulated _ side => accumulated.appendResolved side) operands .empty with
  | .inl side => pure (.evaluated (evalValueCountAggregate expected side))
  | .inr result => pure result

/-- One row-aligned pair consumed by `SumOfProducts`. Empty cells remain explicit so each declaration can supply its own numeric missing direction before multiplication. -/
structure ResolvedNumericProductRow where
  left : ValueListCell .number
  right : ValueListCell .number

/-- The resolved `SumOfProducts` input. Its rows already share one canonical topology; the tail records an omitted row at any reopened level. -/
structure ResolvedNumericProductSide where
  rows : List ResolvedNumericProductRow
  leftSigned : Bool
  rightSigned : Bool
  hasUninstantiatedTail : Bool

def numericProductCell
    (signed : Bool) : ValueListCell .number →
      Except FormalCause (Rat × NumericFillability)
  | .present amount => pure (amount, .fixed)
  | .empty => pure (0, .emptyNumber signed)
  | .unknown cause => throw cause

def numericProductStep
    (total left right : Rat × NumericFillability) :
      Rat × NumericFillability :=
  let productAmount := NumericArithmeticOp.multiply.eval left.1 right.1
  let productFill := NumericArithmeticOp.multiply.fillability
    left.1 left.2 right.1 right.2
  (NumericArithmeticOp.add.eval total.1 productAmount,
    NumericArithmeticOp.add.fillability total.1 total.2
      productAmount productFill)

def scanNumericProductRowsFrom (side : ResolvedNumericProductSide) :
    List ResolvedNumericProductRow → Rat × NumericFillability →
      Except FormalCause (Rat × NumericFillability)
  | [], total => pure total
  | row :: remaining, total => do
      let left ← numericProductCell side.leftSigned row.left
      let right ← numericProductCell side.rightSigned row.right
      scanNumericProductRowsFrom side remaining
        (numericProductStep total left right)

/-- Scan row pairs in canonical order. Each multiplication and following addition crosses the existing precision-50 boundary; the left cell is reached before the right cell. -/
def scanNumericProductRows (side : ResolvedNumericProductSide) :
    Except FormalCause (Rat × NumericFillability) :=
  scanNumericProductRowsFrom side side.rows (0, .fixed)

/-- Evaluate row-aligned `SumOfProducts`. Empty cells substitute numeric zero with declaration-owned fillability, a first unavailable reached cell suppresses the result, and any omitted declared row makes a successful result movable in both directions. -/
def evalNumericProductAggregate
    (side : ResolvedNumericProductSide) : NumericOperand :=
  match scanNumericProductRows side with
  | .error cause => .unknown cause
  | .ok (amount, fillability) =>
      .value amount (if side.hasUninstantiatedTail then .both else fillability)

/-- Independently selected product lists pair by position, but both complete lists must be
formally available, including an unpaired tail (spec/07 §3.8, keyed products). -/
def evalIndependentNumericProductAggregate (left right : ResolvedValueListSide .number)
    (leftSigned rightSigned : Bool) : NumericOperand :=
  match left.available, right.available with
  | .error cause, _ | _, .error cause => .unknown cause
  | .ok (), .ok () => evalNumericProductAggregate {
      rows := (left.cells.zip right.cells).map fun (left, right) => { left, right }
      leftSigned, rightSigned
      hasUninstantiatedTail := left.hasUninstantiatedTail || right.hasUninstantiatedTail }

/-- The Number-valued field-list aggregate operations whose resolved folds share one classified-cell owner. -/
inductive NumericAggregateOp where
  | sum
  | minimum
  | maximum
  | distinctCount
  deriving Repr, DecidableEq

private def appendNumericSumSide
    (left right : ResolvedNumericSumSide) : ResolvedNumericSumSide :=
  { cells := left.cells ++ right.cells
    uninstantiatedSignedness :=
      left.uninstantiatedSignedness ++ right.uninstantiatedSignedness
    hasHaving := left.hasHaving || right.hasHaving }

structure ResolvedNumberEntityAggregateSides where
  values : ResolvedValueListSide .number := {
    cells := [], hasUninstantiatedTail := false, hasHaving := false }
  sum : ResolvedNumericSumSide := {
    cells := [], uninstantiatedSignedness := [], hasHaving := false }

namespace ResolvedNumberEntityAggregateSides

@[no_expose] def appendResolved (left right : ResolvedNumberEntityAggregateSides) :
    ResolvedNumberEntityAggregateSides :=
  { values := left.values.append right.values
    sum := appendNumericSumSide left.sum right.sum }

def append (accumulated : ResolvedNumberEntityAggregateSides)
    (declarationSigned : Bool) (side : ResolvedValueListSide .number) :
    ResolvedNumberEntityAggregateSides :=
  accumulated.appendResolved { values := side, sum := side.toNumericSumSide declarationSigned }

def evaluate (accumulated : ResolvedNumberEntityAggregateSides)
    (op : NumericAggregateOp) : NumericOperand :=
  match op with
  | .sum => evalDeclaredNumericSumAggregate accumulated.sum
  | .minimum => evalNumericExtremumAggregate .minimum accumulated.values
  | .maximum => evalNumericExtremumAggregate .maximum accumulated.values
  | .distinctCount => evalNumericDistinctCountAggregate accumulated.values

end ResolvedNumberEntityAggregateSides

end A12Kernel
