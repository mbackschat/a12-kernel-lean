module

public import A12Kernel.Semantics.FullDate
public import A12Kernel.Semantics.ScalarEquality
public import A12Kernel.Semantics.DateTimeComparison

@[expose] public section

/-! # Resolved temporal comparison operations and full-Date comparison

This capsule evaluates the shared six ordinary temporal comparison operators after both operands have been classified as admitted full Dates, no value, or formally unavailable. It compares present values by calendar identity and chronology rather than stored text, and it retains symmetric missing provenance for validation polarity. Typed validation observations delegate to that same classified path; literal typing, parsing, raw-cell checking, and declaration/path lowering remain outside.
-/

namespace A12Kernel

/-- Evaluate one comparison over any temporal domain that has decidable equality and a strict
before relation. The four order forms are derived from `before` alone, so no domain restates
them and none can disagree about the closed forms. -/
def TemporalComparisonOp.holdsOrdered {α} [DecidableEq α] (op : TemporalComparisonOp)
    (before : α → α → Bool) (left right : α) : Bool :=
  match op with
  | .equal => left == right
  | .notEqual => left != right
  | .before => before left right
  | .beforeOrEqual => !before right left
  | .after => before right left
  | .afterOrEqual => !before left right

/-- Evaluate one comparison over two present full-Date values. -/
def TemporalComparisonOp.holds (op : TemporalComparisonOp)
    (left right : FullDate) : Bool :=
  op.holdsOrdered FullDate.before left right

/-- Evaluate one comparison over two yearless month/day labels, without manufacturing a year.
The order is the calendar order inside any single year, which is total on the label pair. -/
def TemporalComparisonOp.holdsMonthDay (op : TemporalComparisonOp)
    (left right : MonthDayValue) : Bool :=
  op.holdsOrdered MonthDayValue.before left right

/-- Evaluate two classified Date operands through the shared symmetric scalar projection. -/
def TemporalComparisonOp.eval (op : TemporalComparisonOp)
    (leftOperand rightOperand : SimpleComparisonOperand FullDate) : Verdict :=
  evalSymmetricComparison op.holds leftOperand rightOperand

/-- Evaluate two typed full-Date validation observations through the already-classified comparison path. -/
def TemporalComparisonOp.evalObserved (op : TemporalComparisonOp)
    (left right : CellObservation FullDate) : Verdict :=
  op.eval left.asValidationSimpleOperand right.asValidationSimpleOperand

end A12Kernel
