module

public import A12Kernel.Semantics.NumericAggregate
public import A12Kernel.Proofs.ValueList
public import A12Kernel.Proofs.NumericFillability
import all A12Kernel.Semantics.NumericAggregate
import all A12Kernel.Proofs.ValueList
import all A12Kernel.Proofs.NumericFillability

@[expose] public section

/-! # Resolved Number aggregate laws

These laws characterize one already-expanded and already-filtered Number selection. They do not prove star/path expansion, `Having` evaluation, partial relevance, computation behavior, or external kernel correspondence.
-/

namespace A12Kernel

/-- A formally unavailable cell behaves **exactly** like an empty one: the ordered scan skips both
    without consulting them. This is the definitional statement of the correction a12-dmkits
    `ddaf2e13` measured, and it is what makes two equal unavailable values not a duplicate while a
    duplicate on either side of one still fires. -/
theorem scanValuesNotUnique_unavailable_like_empty {kind : ValueListKind}
    (seen : List (ValueListAtom kind)) (filterReached : Bool)
    (cause : FormalCause) (unavailableFiltered emptyFiltered : Bool)
    (remaining : List (ValueListCell kind × Bool)) :
    scanValuesNotUnique seen filterReached
        ((.unknown cause, unavailableFiltered) :: remaining) =
      scanValuesNotUnique seen filterReached ((.empty, emptyFiltered) :: remaining) :=
  rfl

/-- The operator's own result carries no UNKNOWN. Nothing it can read suppresses it, so a caller that
    sees UNKNOWN from this family learned it from relevance or addressing, never from the comparison.
    This replaces the former suppression law, which the same revision disproved. -/
theorem scanValuesNotUnique_never_unknown {kind : ValueListKind}
    (tagged : List (ValueListCell kind × Bool)) :
    ∀ (seen : List (ValueListAtom kind)) (filterReached : Bool),
      scanValuesNotUnique seen filterReached tagged ≠ .unknown := by
  induction tagged with
  | nil => intro seen filterReached; simp [scanValuesNotUnique]
  | cons head remaining inductionHypothesis =>
      intro seen filterReached
      obtain ⟨cell, filtered⟩ := head
      cases cell with
      | present value =>
          simp only [scanValuesNotUnique, ValuesNotUniqueScanState.step]
          split
          · exact inductionHypothesis _ _
          · simp
      | empty =>
          simp only [scanValuesNotUnique, ValuesNotUniqueScanState.step]
          exact inductionHypothesis _ _
      | unknown cause =>
          simp only [scanValuesNotUnique, ValuesNotUniqueScanState.step]
          exact inductionHypothesis _ _

theorem evalValuesNotUniqueVerdict_never_unknown {kind : ValueListKind}
    (tagged : List (ValueListCell kind × Bool)) :
    evalValuesNotUniqueVerdict tagged ≠ .unknown :=
  scanValuesNotUnique_never_unknown tagged [] false

/-- The same guarantee at the **consumer** boundary, for any resolver whatever. A checked route that
    collects its operands without an availability gate and then answers with the uniqueness verdict
    cannot return UNKNOWN, so a suppressing gate reintroduced anywhere on that path becomes a proof
    failure rather than a silent regression. -/
theorem collectTaggedValueListCells_valuesNotUnique_never_unknown
    {operand error : Type} {kind : ValueListKind}
    (resolve : operand → Except error (ResolvedValueListSide kind))
    (operands : List operand) :
    (collectTaggedValueListCells resolve operands >>= fun tagged =>
      pure (evalValuesNotUniqueVerdict tagged)) ≠ .ok .unknown := by
  cases hCollected : collectTaggedValueListCells resolve operands with
  | error _ => simp [Functor.map, Except.map]
  | ok tagged =>
      simp only [bind, Except.bind, pure, Except.pure, ne_eq, Except.ok.injEq]
      exact evalValuesNotUniqueVerdict_never_unknown tagged

/-- The incremental checked routes cannot manufacture semantic UNKNOWN; failures from operand resolution remain structural. -/
theorem evaluateValidationUniqueness_never_unknown
    {operand error : Type} {kind : ValueListKind}
    (scan : operand → ValuesNotUniqueScanState kind → Except error (ValuesNotUniqueScanState kind ⊕ Polarity))
    (operands : List operand) :
    evaluateValidationUniqueness scan operands ≠ .ok .unknown := by
  unfold evaluateValidationUniqueness
  cases resolved : scanValidationUniquenessOperands scan operands {} with
  | error cause => simp [bind, Except.bind]
  | ok result => cases result <;> simp [bind, Except.bind, pure, Except.pure]

/-- A deciding authored operand hides later resolvers, regardless of the effects those resolvers would produce. -/
theorem scanValidationUniquenessOperands_terminalPrefix
    (scan : operand → ValuesNotUniqueScanState kind → Except error (ValuesNotUniqueScanState kind ⊕ Polarity))
    (first : operand) (remaining : List operand) (state : ValuesNotUniqueScanState kind)
    (polarity : Polarity) (terminal : scan first state = .ok (.inr polarity)) :
    scanValidationUniquenessOperands scan (first :: remaining) state = .ok (some polarity) := by
  simp [scanValidationUniquenessOperands, terminal, bind, Except.bind, pure, Except.pure]

/-- A uniformly unfiltered list can never reach a filter, so its firing is value-typed whatever its
    cells are. -/
theorem scanValuesNotUnique_unfiltered_never_omission {kind : ValueListKind}
    (cells : List (ValueListCell kind)) :
    ∀ (seen : List (ValueListAtom kind)),
      scanValuesNotUnique seen false (cells.map (·, false)) ≠ .fired .omission := by
  induction cells with
  | nil => intro seen; simp [scanValuesNotUnique]
  | cons cell remaining inductionHypothesis =>
      intro seen
      cases cell with
      | present value =>
          by_cases duplicate : (seen.any fun candidate => ValueListAtom.equal candidate value) = true
          · simp [scanValuesNotUnique, ValuesNotUniqueScanState.step, duplicate]
          · simpa [scanValuesNotUnique, ValuesNotUniqueScanState.step, duplicate] using
              inductionHypothesis (insertDistinctValue seen value)
      | empty => simpa [scanValuesNotUnique, ValuesNotUniqueScanState.step] using inductionHypothesis seen
      | unknown _ => simpa [scanValuesNotUnique, ValuesNotUniqueScanState.step] using inductionHypothesis seen

/-- A uniformly filtered list is the mirror end: every compared value marks the filter before the
    duplicate check reads it, so its firing is omission-typed. Together with the law above this bounds
    the positional correction — the positional and the older static account agree at both uniform ends
    and differ only where a filter follows the duplicate. -/
theorem scanValuesNotUnique_allFiltered_never_value {kind : ValueListKind}
    (cells : List (ValueListCell kind)) :
    ∀ (seen : List (ValueListAtom kind)) (filterReached : Bool),
      scanValuesNotUnique seen filterReached (cells.map (·, true)) ≠ .fired .value := by
  induction cells with
  | nil => intro seen filterReached; simp [scanValuesNotUnique]
  | cons cell remaining inductionHypothesis =>
      intro seen filterReached
      cases cell with
      | present value =>
          by_cases duplicate : (seen.any fun candidate => ValueListAtom.equal candidate value) = true
          · simp [scanValuesNotUnique, ValuesNotUniqueScanState.step, duplicate]
          · simpa [scanValuesNotUnique, ValuesNotUniqueScanState.step, duplicate] using
              inductionHypothesis (insertDistinctValue seen value) true
      | empty => simpa [scanValuesNotUnique, ValuesNotUniqueScanState.step] using inductionHypothesis seen filterReached
      | unknown _ => simpa [scanValuesNotUnique, ValuesNotUniqueScanState.step] using inductionHypothesis seen filterReached

/-- Every authored all-empty Number aggregate identity is zero and both-directionally fillable. This is the kernel's conservative classification even when the selected field is unsigned. -/
theorem numericExtremumAggregate_allEmpty
    (op : NumericExtremumOp)
    (cells : List (ValueListCell .number))
    (hasUninstantiatedTail hasHaving : Bool)
    (allEmpty : cells.all ValueListCell.isEmpty = true)
    (hasMissingOrHaving :
      ((cells.any ValueListCell.isEmpty || hasUninstantiatedTail) || hasHaving) = true) :
    evalNumericExtremumAggregate op
      { cells, hasUninstantiatedTail, hasHaving } =
        .value 0 .both := by
  unfold evalNumericExtremumAggregate
  have scanEmpty := valueListCell_scanPresent_allEmpty
    op.aggregateStep cells none allEmpty
  rw [show op.scanAggregateCells cells none = .ok none by
    simpa [NumericExtremumOp.scanAggregateCells] using scanEmpty]
  cases hasHaving with
  | false =>
      have missingPotential :
          (ResolvedValueListSide.hasMissingPotential
            { cells := cells
              hasUninstantiatedTail := hasUninstantiatedTail
              hasHaving := false }) = true := by
        simpa [ResolvedValueListSide.hasMissingPotential,
          ResolvedValueListSide.hasEmpty] using hasMissingOrHaving
      simp [missingPotential]
  | true => simp

/-- With one present value and no missingness metadata, both aggregate selectors are fixed. -/
theorem numericExtremumAggregate_singleton_fixed
    (op : NumericExtremumOp) (amount : Rat) :
    evalNumericExtremumAggregate op
      { cells := [.present amount]
        hasUninstantiatedTail := false
        hasHaving := false } =
      .value amount .fixed := by
  cases op <;> rfl

/-- An uninstantiated tail preserves a singleton amount but changes its metadata to the operator's aggregate direction. -/
theorem numericExtremumAggregate_singleton_tail
    (op : NumericExtremumOp) (amount : Rat) :
    evalNumericExtremumAggregate op
      { cells := [.present amount]
        hasUninstantiatedTail := true
        hasHaving := false } =
      .value amount op.presentAggregateFillability := by
  cases op <;> rfl

/-- Equal selected amounts do not imply equal aggregate semantics: an uninstantiated tail changes every singleton result away from fixed. -/
theorem numericExtremumAggregate_tail_metadata_separator
    (op : NumericExtremumOp) (amount : Rat) :
    evalNumericExtremumAggregate op
      { cells := [.present amount]
        hasUninstantiatedTail := false
        hasHaving := false } ≠
    evalNumericExtremumAggregate op
      { cells := [.present amount]
        hasUninstantiatedTail := true
        hasHaving := false } := by
  cases op <;> simp [numericExtremumAggregate_singleton_fixed,
    numericExtremumAggregate_singleton_tail,
    NumericExtremumOp.presentAggregateFillability,
    NumericFillability.fixed, NumericFillability.growOnly,
    NumericFillability.shrinkOnly]

/-- A resolved `Having` marker leaves a singleton amount unchanged and makes its validation movement conservative in both directions. -/
theorem numericExtremumAggregate_singleton_having
    (op : NumericExtremumOp) (amount : Rat)
    (hasUninstantiatedTail : Bool) :
    evalNumericExtremumAggregate op
      { cells := [.present amount]
        hasUninstantiatedTail
        hasHaving := true } =
      .value amount .both := by
  cases op <;> cases hasUninstantiatedTail <;> rfl

/-- Every authored all-empty Number sum is zero and both-directionally fillable, independently of declaration signedness. -/
theorem numericSumAggregate_allEmpty
    (fieldSigned : Bool)
    (cells : List (ValueListCell .number))
    (hasUninstantiatedTail hasHaving : Bool)
    (allEmpty : cells.all ValueListCell.isEmpty = true)
    (hasMissingOrHaving :
      ((cells.any ValueListCell.isEmpty || hasUninstantiatedTail) || hasHaving) = true) :
    evalNumericSumAggregate fieldSigned
      { cells, hasUninstantiatedTail, hasHaving } =
        .value 0 .both := by
  unfold evalNumericSumAggregate evalDeclaredNumericSumAggregate
    ResolvedValueListSide.toNumericSumSide ResolvedNumericSumSide.valueCells
    scanNumericSumCells
  simp only [List.map_map, Function.comp_def, List.map_id']
  rw [valueListCell_scanPresent_allEmpty numericSumStep cells none allEmpty]
  cases hasHaving with
  | false =>
      have missingPotential :
          (ResolvedValueListSide.hasMissingPotential
            { cells := cells
              hasUninstantiatedTail := hasUninstantiatedTail
              hasHaving := false }) = true := by
        simpa [ResolvedValueListSide.hasMissingPotential,
          ResolvedValueListSide.hasEmpty] using hasMissingOrHaving
      have declaredMissingPotential :
          (ResolvedNumericSumSide.hasMissingPotential
            { cells := cells.map fun cell => { cell, declarationSigned := fieldSigned }
              uninstantiatedSignedness :=
                if hasUninstantiatedTail then [fieldSigned] else []
              hasHaving := false }) = true := by
        simpa [ResolvedNumericSumSide.hasMissingPotential,
          ResolvedNumericSumSide.hasEmpty,
          ResolvedValueListSide.hasMissingPotential,
          ResolvedValueListSide.hasEmpty] using missingPotential
      simp [declaredMissingPotential]
  | true => simp

/-- A complete singleton sum is fixed, but its first value still passes through precision-50 addition from zero. -/
theorem numericSumAggregate_singleton_fixed
    (fieldSigned : Bool) (amount : Rat) :
    evalNumericSumAggregate fieldSigned
      { cells := [.present amount]
        hasUninstantiatedTail := false
        hasHaving := false } =
      .value (NumericArithmeticOp.add.eval 0 amount) .fixed := by
  rfl

/-- Missing potential after a present sum uses that missing declaration's signedness. -/
theorem numericSumAggregate_singleton_tail
    (fieldSigned : Bool) (amount : Rat) :
    evalNumericSumAggregate fieldSigned
      { cells := [.present amount]
        hasUninstantiatedTail := true
        hasHaving := false } =
      .value (NumericArithmeticOp.add.eval 0 amount)
        (NumericFillability.emptyNumber fieldSigned) := by
  cases fieldSigned <;> rfl

/-- Equal totals do not erase the unsigned-versus-signed missing-direction distinction. -/
theorem numericSumAggregate_tail_signedness_separator (amount : Rat) :
    evalNumericSumAggregate false
      { cells := [.present amount]
        hasUninstantiatedTail := true
        hasHaving := false } ≠
    evalNumericSumAggregate true
      { cells := [.present amount]
        hasUninstantiatedTail := true
        hasHaving := false } := by
  simp [numericSumAggregate_singleton_tail, NumericFillability.emptyNumber]

/-- A resolved `Having` marker makes every available singleton sum both-directionally fillable. -/
theorem numericSumAggregate_singleton_having
    (fieldSigned hasUninstantiatedTail : Bool) (amount : Rat) :
    evalNumericSumAggregate fieldSigned
      { cells := [.present amount]
        hasUninstantiatedTail
        hasHaving := true } =
      .value (NumericArithmeticOp.add.eval 0 amount) .both := by
  cases fieldSigned <;> cases hasUninstantiatedTail <;> rfl

/-- After a present value, an explicit empty source contributes its own declaration's
    direction; the present source's signedness is irrelevant. -/
theorem declaredNumericSum_explicitMissing
    (presentSigned missingSigned : Bool) (amount : Rat) :
    evalDeclaredNumericSumAggregate
      { cells :=
          [{ cell := .present amount, declarationSigned := presentSigned },
           { cell := .empty, declarationSigned := missingSigned }]
        uninstantiatedSignedness := []
        hasHaving := false } =
      .value (NumericArithmeticOp.add.eval 0 amount)
        (NumericFillability.emptyNumber missingSigned) := by
  cases presentSigned <;> cases missingSigned <;> rfl

/-- Uninstantiated declarations retain the same per-source direction as explicit empties. -/
theorem declaredNumericSum_uninstantiatedMissing
    (presentSigned missingSigned : Bool) (amount : Rat) :
    evalDeclaredNumericSumAggregate
      { cells := [{ cell := .present amount, declarationSigned := presentSigned }]
        uninstantiatedSignedness := [missingSigned]
        hasHaving := false } =
      .value (NumericArithmeticOp.add.eval 0 amount)
        (NumericFillability.emptyNumber missingSigned) := by
  cases presentSigned <;> cases missingSigned <;> rfl

/-- The former homogeneous API is exactly the constant-signedness embedding. -/
theorem numericSumAggregate_homogeneousEmbedding
    (fieldSigned : Bool) (side : ResolvedValueListSide .number) :
    evalNumericSumAggregate fieldSigned side =
      evalDeclaredNumericSumAggregate (side.toNumericSumSide fieldSigned) := rfl

/-- The first unavailable cell after a known prefix determines the internal suppression cause independently of every suffix cell and metadata flag. -/
theorem numericSumAggregate_firstUnknown
    (fieldSigned hasUninstantiatedTail hasHaving : Bool)
    (before after : List (ValueListCell .number))
    (cause : FormalCause)
    (beforeKnown : before.any ValueListCell.isUnknown = false) :
    evalNumericSumAggregate fieldSigned
      { cells := before ++ .unknown cause :: after
        hasUninstantiatedTail
        hasHaving } = .unknown cause := by
  unfold evalNumericSumAggregate evalDeclaredNumericSumAggregate
    ResolvedValueListSide.toNumericSumSide ResolvedNumericSumSide.valueCells
    scanNumericSumCells
  simp only [List.map_map, Function.comp_def, List.map_id']
  rw [valueListCell_scanPresent_firstUnknown
    numericSumStep before after none cause beforeKnown]

/-- A complete singleton distinct count is the fixed integral value one. -/
theorem numericDistinctCount_singleton_fixed (amount : Rat) :
    evalNumericDistinctCountAggregate
      { cells := [.present amount]
        hasUninstantiatedTail := false
        hasHaving := false } =
      .value 1 .fixed := by
  rfl

/-- A second value equal at the shared scale-19 boundary does not increase the distinct count. -/
theorem numericDistinctCount_equal_pair
    (left right : Rat)
    (equal : ValueListAtom.equal (kind := .number) left right = true) :
    evalNumericDistinctCountAggregate
      { cells := [.present left, .present right]
        hasUninstantiatedTail := false
        hasHaving := false } =
      .value 1 .fixed := by
  simp [evalDistinctCountAggregate, scanDistinctCells,
    ValueListCell.scanPresent, insertDistinctValue, equal,
    ResolvedValueListSide.hasMissingPotential,
    ResolvedValueListSide.hasEmpty, ValueListCell.isEmpty]

/-- An all-empty selected count has the grow-only zero identity whenever the checked source proves an explicit or declared missing cell. -/
theorem numericDistinctCount_allEmpty
    (cells : List (ValueListCell .number))
    (hasUninstantiatedTail : Bool)
    (allEmpty : cells.all ValueListCell.isEmpty = true)
    (missing :
      ResolvedValueListSide.hasMissingPotential
        { cells, hasUninstantiatedTail, hasHaving := false } = true) :
    evalNumericDistinctCountAggregate
      { cells, hasUninstantiatedTail, hasHaving := false } =
      .value 0 .growOnly := by
  change evalDistinctCountAggregate
      { cells, hasUninstantiatedTail, hasHaving := false } =
    .value 0 .growOnly
  unfold evalDistinctCountAggregate scanDistinctCells
  rw [valueListCell_scanPresent_allEmpty
    (insertDistinctValue (kind := .number)) cells [] allEmpty]
  simp [missing]

/-- A reached filter makes an available distinct count both-directionally fillable independently of tail state. -/
theorem numericDistinctCount_having
    (cells : List (ValueListCell .number))
    (seen : List Rat)
    (hasUninstantiatedTail : Bool)
    (scanned : scanDistinctNumericCells cells = .ok seen) :
    evalNumericDistinctCountAggregate
      { cells, hasUninstantiatedTail, hasHaving := true } =
      .value seen.length .both := by
  change scanDistinctCells (kind := .number) cells = .ok seen at scanned
  simp [evalDistinctCountAggregate, scanned]

/-- The first unavailable selected cell determines distinct-count suppression independently of every suffix cell and missingness flag. -/
theorem numericDistinctCount_firstUnknown
    (before after : List (ValueListCell .number))
    (cause : FormalCause)
    (hasUninstantiatedTail hasHaving : Bool)
    (beforeKnown : before.any ValueListCell.isUnknown = false) :
    evalNumericDistinctCountAggregate
      { cells := before ++ .unknown cause :: after
        hasUninstantiatedTail
        hasHaving } = .unknown cause := by
  change evalDistinctCountAggregate
      { cells := before ++ .unknown cause :: after
        hasUninstantiatedTail
        hasHaving } = .unknown cause
  unfold evalDistinctCountAggregate scanDistinctCells
  rw [valueListCell_scanPresent_firstUnknown
    (insertDistinctValue (kind := .number))
    before after [] cause beforeKnown]

/-- One filled numeric field equal to the authored constant contributes exactly one fixed count. -/
theorem numericValueCount_singleton_match_fixed (expected : Rat) :
    evalValueCountAggregate (kind := .number) expected {
      cells := [{
        cell := .present expected
        selectedByHaving := false }]
      hasUninstantiatedTail := false
      hasHaving := false } =
    .value 1 .fixed := by
  simp [evalValueCountAggregate, scanValueCountCells,
    ValueListAtom.equal, NumericComparisonOp.holds,
    pure, Except.pure, NumericFillability.fixed]

/-- A declared-but-uninstantiated tail preserves a singleton match while changing its count from
    fixed to grow-only, independently of the value-list atom kind. -/
theorem valueCount_singleton_match_tail (expected : ValueListAtom kind) :
    evalValueCountAggregate expected {
      cells := [{
        cell := .present expected
        selectedByHaving := false }]
      hasUninstantiatedTail := true
      hasHaving := false } =
    .value 1 .growOnly := by
  cases kind <;> simp [evalValueCountAggregate, scanValueCountCells,
    ValueListAtom.equal, NumericComparisonOp.holds, pure, Except.pure,
    NumericFillability.growOnly]

/-- An empty Number field is not substituted with numeric zero; it contributes only future growth. -/
theorem numericValueCount_empty_zero :
    evalValueCountAggregate (kind := .number) 0 {
      cells := [{
        cell := .empty
        selectedByHaving := false }]
      hasUninstantiatedTail := false
      hasHaving := false } =
    .value 0 .growOnly := by
  rfl

/-- A filtered current match may disappear as well as gain peers, so its successful count is both-directionally fillable. -/
theorem numericValueCount_filtered_match (expected : Rat) :
    evalValueCountAggregate (kind := .number) expected {
      cells := [{
        cell := .present expected
        selectedByHaving := true }]
      hasUninstantiatedTail := false
      hasHaving := true } =
    .value 1 .both := by
  simp [evalValueCountAggregate, scanValueCountCells,
    ValueListAtom.equal, NumericComparisonOp.holds,
    pure, Except.pure, NumericFillability.both]

/-- A filtered non-match cannot remove the current zero count; it only preserves the possibility of a later match. -/
theorem valueCount_filtered_nonmatch
    (expected actual : ValueListAtom kind)
    (different : ValueListAtom.equal actual expected = false) :
    evalValueCountAggregate expected {
      cells := [{
        cell := .present actual
        selectedByHaving := true }]
      hasUninstantiatedTail := false
      hasHaving := true } =
    .value 0 .growOnly := by
  simp [evalValueCountAggregate, scanValueCountCells, different,
    pure, Except.pure, NumericFillability.growOnly]

/-- A leading formal failure owns the value-count result independently of every later cell and missingness marker. -/
theorem valueCount_leadingUnknown
    (expected : ValueListAtom kind) (cause : FormalCause)
    (remaining : List (ResolvedValueCountCell kind))
    (hasUninstantiatedTail hasHaving selectedByHaving : Bool) :
    evalValueCountAggregate expected {
      cells := {
        cell := .unknown cause
        selectedByHaving } :: remaining
      hasUninstantiatedTail
      hasHaving } =
    .unknown cause := by
  rfl

/-- One complete present pair is exactly one staged multiplication followed by the fold's zero-seeded addition, with no missing direction. -/
theorem numericProductAggregate_singleton_present (left right : Rat) :
    evalNumericProductAggregate {
      rows := [{ left := .present left, right := .present right }]
      leftSigned := false
      rightSigned := false
      hasUninstantiatedTail := false } =
    .value (NumericArithmeticOp.add.eval 0
      (NumericArithmeticOp.multiply.eval left right)) .fixed := by
  simp [evalNumericProductAggregate, scanNumericProductRows,
    scanNumericProductRowsFrom, numericProductCell, numericProductStep,
    numericArithmetic_fixed_fillability, pure, bind, Except.pure, Except.bind]

/-- An unavailable left cell suppresses its row before the right cell and every later row, retaining the exact first cause. -/
theorem numericProductAggregate_leftUnknown
    (cause : FormalCause) (right : ValueListCell .number)
    (remaining : List ResolvedNumericProductRow)
    (leftSigned rightSigned hasUninstantiatedTail : Bool) :
    evalNumericProductAggregate {
      rows := { left := .unknown cause, right } :: remaining
      leftSigned
      rightSigned
      hasUninstantiatedTail } = .unknown cause := by
  rfl

/-- A declared omitted row dominates the successful pair fold's arithmetic direction without changing its amount. -/
theorem numericProductAggregate_singleton_tail
    (left right : Rat) (leftSigned rightSigned : Bool) :
    evalNumericProductAggregate {
      rows := [{ left := .present left, right := .present right }]
      leftSigned
      rightSigned
      hasUninstantiatedTail := true } =
    .value (NumericArithmeticOp.add.eval 0
      (NumericArithmeticOp.multiply.eval left right)) .both := by
  cases leftSigned <;> cases rightSigned <;> rfl

/-- Formal checking consumes the entire left list even when the right list is shorter. -/
theorem independentNumericProduct_left_unavailable
    (left right : ResolvedValueListSide .number) (leftSigned rightSigned : Bool)
    (cause : FormalCause) (unavailable : left.available = .error cause) :
    evalIndependentNumericProductAggregate left right leftSigned rightSigned = .unknown cause := by
  simp [evalIndependentNumericProductAggregate, unavailable]

/-- A known left list cannot hide a formal failure anywhere in the right list. The availability
hypothesis is the generic full-stream scan, not a predicate on the zipped prefix. -/
theorem independentNumericProduct_right_unavailable
    (left right : ResolvedValueListSide .number) (leftSigned rightSigned : Bool)
    (cause : FormalCause) (leftKnown : left.available = .ok ())
    (unavailable : right.available = .error cause) :
    evalIndependentNumericProductAggregate left right leftSigned rightSigned = .unknown cause := by
  simp [evalIndependentNumericProductAggregate, leftKnown, unavailable]

end A12Kernel
