module

public import A12Kernel.Proofs.DateComparison
public import A12Kernel.Semantics.DateAggregate
import all A12Kernel.Proofs.DateComparison
import all A12Kernel.Semantics.DateAggregate

@[expose] public section

/-! # Resolved stored-Date extremum laws -/

namespace A12Kernel

/-- A temporal extremum over no resolved operands has no synthetic identity value. -/
theorem temporalExtremum_empty (select : α → α → α)
    (hasUninstantiatedTail hasHaving : Bool) :
    evalTemporalExtremumAggregate select {
      operands := []
      hasUninstantiatedTail
      hasHaving
    } = .notEvaluated := by
  rfl

/-- A reached formally unavailable temporal operand aborts before every suffix. -/
theorem temporalExtremum_unknown_head (select : α → α → α)
    (cause : FormalCause) (operands : List (SimpleComparisonOperand α))
    (hasUninstantiatedTail hasHaving : Bool) :
    evalTemporalExtremumAggregate select {
      operands := .unknown cause :: operands
      hasUninstantiatedTail
      hasHaving
    } = .unknown cause := by
  rfl

/-- One fixed temporal value with no structural missing source remains fixed. -/
theorem temporalExtremum_fixed_singleton (select : α → α → α)
    (value : α) :
    evalTemporalExtremumAggregate select {
      operands := [.value value true]
      hasUninstantiatedTail := false
      hasHaving := false
    } = .value value true := by
  rfl

/-- An empty temporal operand is skipped from selection but makes a later selected value symmetrically missing. -/
theorem temporalExtremum_empty_prefix_marks_missing
    (select : α → α → α) (value : α) :
    evalTemporalExtremumAggregate select {
      operands := [.notEvaluated, .value value true]
      hasUninstantiatedTail := false
      hasHaving := false
    } = .value value false := by
  rfl

/-- A selector-neutral payload and a missing input are independent: selection drops the payload,
but preserves exactly the two authored provenance flags (calendar review-control matrix, 2026-10-04). -/
theorem temporalExtremum_neutral_prefix
    (select : α → α → α) (neutral value : α) (neutralGiven valueGiven : Bool)
    (selects : select neutral value = value) :
    evalTemporalExtremumAggregate select {
      operands := [.value neutral neutralGiven, .value value valueGiven]
      hasUninstantiatedTail := false, hasHaving := false
    } = .value value (neutralGiven && valueGiven) := by
  simp [evalTemporalExtremumAggregate, scanTemporalExtremumOperands, selects]

/-- On a strict chronological pair, minimum selects the earlier Date and maximum the later Date. -/
theorem dateExtremum_select_of_before (left right : FullDate)
    (before : left.before right = true) :
    TemporalExtremumOp.minimum.select left right = left ∧
      TemporalExtremumOp.maximum.select left right = right := by
  have reverse : right.before left = false := by
    simpa [TemporalComparisonOp.holds, TemporalComparisonOp.holdsOrdered] using
      dateComparison_before_excludes_after left right before
  simp [TemporalExtremumOp.select, before, reverse]

/-- Selection never manufactures a Date outside its two inputs. -/
theorem dateExtremum_select_eq_left_or_right (op : TemporalExtremumOp)
    (left right : FullDate) :
    op.select left right = left ∨ op.select left right = right := by
  cases op <;> simp only [TemporalExtremumOp.select] <;>
    split <;> simp_all

/-- A Date extremum over no resolved operands has no synthetic identity value. -/
theorem dateExtremum_empty (op : TemporalExtremumOp)
    (hasUninstantiatedTail hasHaving : Bool) :
    evalDateExtremumAggregate op {
      operands := []
      hasUninstantiatedTail
      hasHaving
    } = .notEvaluated := by
  exact temporalExtremum_empty op.select hasUninstantiatedTail hasHaving

/-- A reached formally unavailable operand aborts before every suffix. -/
theorem dateExtremum_unknown_head (op : TemporalExtremumOp)
    (cause : FormalCause) (operands : List (SimpleComparisonOperand FullDate))
    (hasUninstantiatedTail hasHaving : Bool) :
    evalDateExtremumAggregate op {
      operands := .unknown cause :: operands
      hasUninstantiatedTail
      hasHaving
    } = .unknown cause := by
  exact temporalExtremum_unknown_head op.select cause operands
    hasUninstantiatedTail hasHaving

/-- One fixed value with no missing structural source remains fixed for either selector. -/
theorem dateExtremum_fixed_singleton (op : TemporalExtremumOp)
    (value : FullDate) :
    evalDateExtremumAggregate op {
      operands := [.value value true]
      hasUninstantiatedTail := false
      hasHaving := false
    } = .value value true := by
  exact temporalExtremum_fixed_singleton op.select value

/-- An empty operand is skipped from selection but makes a later selected value symmetrically missing. -/
theorem dateExtremum_empty_prefix_marks_missing (op : TemporalExtremumOp)
    (value : FullDate) :
    evalDateExtremumAggregate op {
      operands := [.notEvaluated, .value value true]
      hasUninstantiatedTail := false
      hasHaving := false
    } = .value value false := by
  exact temporalExtremum_empty_prefix_marks_missing op.select value

/-- Omitted-tail missingness reaches the established Date comparison polarity without another truth evaluator. -/
theorem dateExtremum_tail_comparison_firing (op : TemporalExtremumOp)
    (comparison : TemporalComparisonOp) (selected expected : FullDate)
    (holds : comparison.holds selected expected = true) :
    comparison.eval
        (evalDateExtremumAggregate op {
          operands := [.value selected true]
          hasUninstantiatedTail := true
          hasHaving := false
        })
        (.value expected true) = .fired .omission := by
  simpa [evalDateExtremumAggregate, evalTemporalExtremumAggregate,
    scanDateExtremumOperands, scanTemporalExtremumOperands] using
    dateComparison_eval_missing_firing comparison selected expected false true
      (by decide) holds

/-! ## The cell projection

`asDateExtremumOperand` is the step that lets a document reach the fold, and its whole risk is
collapsing one input class into another: a cell the theory cannot read must never arrive as an
absent one, because absence is skipped while unavailability aborts. -/

/-- **Only an absent cell is skipped.** Stated as an equivalence rather than as a list of arms, so a
later payload case cannot quietly join the skipped class. -/
theorem asDateExtremumOperand_notEvaluated_iff_empty
    (observation : CellObservation) :
    observation.asDateExtremumOperand = .notEvaluated ↔ observation = .empty := by
  constructor
  · intro projected
    cases observation with
    | empty => rfl
    | value payload =>
        cases payload with
        | temporal value =>
            cases value with
            | date dateValue =>
                simp only [CellObservation.asDateExtremumOperand] at projected
                split at projected <;> cases projected
            | _ => cases projected
        | _ => cases projected
    | unknown _ => cases projected
    | poison _ => cases projected
  · intro isEmpty
    subst isEmpty
    rfl

/-- A formal cause reaches the fold **verbatim** in either phase, rather than being renamed to the
malformed cause the payload arms use. The fold aborts on the first such operand, so this is the cause
a consumer sees for the whole aggregate. -/
theorem asDateExtremumOperand_preserves_cause (cause : FormalCause) :
    (CellObservation.unknown (α := Value) cause).asDateExtremumOperand =
        .unknown cause ∧
      (CellObservation.poison (α := Value) cause).asDateExtremumOperand =
        .unknown cause := by
  exact ⟨rfl, rfl⟩

end A12Kernel
