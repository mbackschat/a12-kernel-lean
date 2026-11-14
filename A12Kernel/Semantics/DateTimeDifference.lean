module

public import A12Kernel.Semantics.DateTime
public import A12Kernel.Semantics.NumericComparison

@[expose] public section

/-! # A12Kernel.Semantics.DateTimeDifference — resolved sub-day instant differences

This capsule implements the post-resolution core of [`spec/05-dates-and-time.md` §2](../../spec/05-dates-and-time.md#2-addition-and-difference-are-asymmetric-and-calendar-corrected). Both operands are already exact instants. It computes `second − first` in authored argument order and divides by the selected positive unit with truncation toward zero.

Parsing, zone resolution, empty and malformed operands, static operator admission, numeric result storage, validation polarity, and the Date/DateTime `DifferenceInDays` model-zone calendar-step rule remain separate.
-/

namespace A12Kernel

namespace DateTimeSubdayUnit

/-- Static DateTime-format admission requires a date half and the selected time component.

    **There is no companion kind gate.** The Kernel reads the declared format here and never the
    declared kind, so a DATE- or TIME-declared field whose format is a complete instant is admitted,
    while a DATE_TIME-declared field whose format is a bare clock is refused `MVK_INVALID_TIME`
    ([checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-temporal-difference-gates-read-the-format)).
    Every checked owner previously carried a `kind == .dateTime` conjunct beside this call; those
    refused the first case, so this component test is now the whole gate. -/
def admittedBy (unit : DateTimeSubdayUnit)
    (components : TemporalComponents) : Bool :=
  components.hasDate &&
    match unit with
    | .hours => components.hour
    | .minutes => components.minute
    | .seconds => components.second

/-- Both DateTime formats must support the selected unit and agree on explicit year presence. `BaseYear` is not a legal sub-day operand. -/
def compatible (unit : DateTimeSubdayUnit)
    (left right : TemporalComponents) : Bool :=
  unit.admittedBy left && unit.admittedBy right &&
    left.year == right.year

end DateTimeSubdayUnit

namespace Instant

/-- Return the exact epoch-millisecond delta divided by the selected unit, using `Int.tdiv` so negative fractional results truncate toward zero. -/
def difference (first : Instant) (unit : DateTimeSubdayUnit)
    (second : Instant) : Int :=
  (second.epochMillis - first.epochMillis).tdiv unit.unitMillis

end Instant

/-- One runtime sub-day difference operand after phase observation. Static admission checks temporal formats; runtime values retain exact DateTime instants regardless of the declared temporal kind. -/
inductive DateTimeDifferenceOperand where
  | empty
  | value (instant : Instant)
  | unavailable (cause : FormalCause)
  deriving Repr, DecidableEq

namespace DateTimeDifferenceOperand

/-- Project only an exact DateTime instant; a forged Date, Time, or non-temporal payload remains a formal kind failure. -/
def ofObservation : CellObservation Value → DateTimeDifferenceOperand
  | .empty => .empty
  | .value (.temporal (.dateTime instant _ _)) => .value instant
  | .value _ => .unavailable .malformed
  | .unknown cause | .poison cause => .unavailable cause

/-- Formal unavailability dominates empty substitution. Either missing operand then yields symmetric zero; two present values reuse the exact millisecond difference core. -/
def evaluate (unit : DateTimeSubdayUnit)
    (left right : DateTimeDifferenceOperand) : NumericOperand :=
  match left, right with
  | .unavailable cause, _ => .unknown cause
  | _, .unavailable cause => .unknown cause
  | .empty, _ | _, .empty => .value 0 .both
  | .value first, .value second =>
      .value (first.difference unit second) .fixed

end DateTimeDifferenceOperand

end A12Kernel
