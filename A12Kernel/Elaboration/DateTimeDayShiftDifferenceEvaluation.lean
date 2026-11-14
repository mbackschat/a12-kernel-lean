module

public import A12Kernel.Semantics.ScalarTemporalDifference
public import A12Kernel.Elaboration.DateTimeDayShiftEvaluation

@[expose] public section

/-! # Checked DateTime day-shift differences

This capsule combines one checked field-backed or dynamic-`Now`
`AddDays(DateTime, Number)` result with one direct DateTime in `DifferenceInDays`, in
either authored operand position. The shift retains its exact instant and omission
provenance; the direct operand reuses the same checked complete-DateTime/profile
certificate. The existing concrete-profile calendar-day core owns the count.

Other recursive forms, Date operands, other zones, repeatable placement, and numeric
target storage remain outside. The dynamic carrier remains distinct because it consumes
an explicit execution `World`.
-/

namespace A12Kernel

/-- Structural failure in one bounded DateTime shift/difference composition. -/
inductive DateTimeDayShiftDifferenceFault where
  | shift (error : DateTimeDayShiftFault)
  | document (error : CheckedDocumentError)
  | operationUnavailable (position : ShiftDifferencePosition)
  deriving Repr, DecidableEq

/-- One checked DateTime day shift combined with one direct DateTime in authored order. -/
structure CheckedDateTimeDayShiftDifference (model : FlatModel) where
  shift : CheckedDateTimeDayShift model
  other : CheckedDateTimeSource model
  position : ShiftDifferencePosition

/-- One checked dynamic `Now` day shift combined with one direct DateTime in authored
    order. -/
structure CheckedNowDateTimeDayShiftDifference (model : FlatModel) where
  shift : CheckedNowDateTimeDayShift model
  other : CheckedDateTimeSource model
  position : ShiftDifferencePosition

/-- Check one direct DateTime day shift and its other direct DateTime difference operand. -/
def elaborateDateTimeDayShiftDifference
    (model : FlatModel) (sourceField : FieldId)
    (amount : CheckedTemporalShiftAmount model)
    (otherField : FieldId) (position : ShiftDifferencePosition) :
    Except ValueAsDateTimeExtractionElabError
      (CheckedDateTimeDayShiftDifference model) := do
  let shift ← elaborateDateTimeDayShift model sourceField amount
  let other ← elaborateDateTimeSource model otherField
  pure { shift, other, position }

/-- Check one dynamic `Now` day shift and its other direct DateTime difference operand
    without sampling the execution world. -/
def elaborateNowDateTimeDayShiftDifference
    (model : FlatModel) (amount : CheckedTemporalShiftAmount model)
    (otherField : FieldId) (position : ShiftDifferencePosition) :
    Except ValueAsDateTimeExtractionElabError
      (CheckedNowDateTimeDayShiftDifference model) := do
  let shift ← elaborateNowDateTimeDayShift model amount
  let other ← elaborateDateTimeSource model otherField
  pure { shift, other, position }

namespace ValueAsDateTimeResult

/-- Project an exact DateTime shift result into the existing calendar-day operand.
    Cause-free non-relevance is outside this direct source route and remains a
    structural unsupported-calendar state if a forged result reaches it. -/
def calendarDayDifferenceOperand :
    ValueAsDateTimeResult → CalendarDayDifferenceOperand
  | .noValue _ => .empty
  | .value localDateTime instant _ => .value (.ofLocal localDateTime) instant
  | .nonRelevant => .unsupportedCalendar
  | .unavailable cause => .unavailable cause

/-- Evaluate one shifted result and direct DateTime operand through the shared
    concrete-profile calendar-day core. `none` retains structural profile
    insufficiency outside the numeric result domain. -/
def evaluateCalendarDayDifference?
    (shiftResult : ValueAsDateTimeResult)
    (profile : ModelZone.ConcreteProfile)
    (other : CalendarDayDifferenceOperand)
    (position : ShiftDifferencePosition) : Option NumericOperand :=
  let shiftOperand := shiftResult.calendarDayDifferenceOperand
  let evaluated :=
    match position with
    | .first =>
        CalendarDayDifferenceOperand.evaluate profile shiftOperand other
    | .second =>
        CalendarDayDifferenceOperand.evaluate profile other shiftOperand
  match evaluated with
  | .error _ => none
  | .ok (.unknown cause) => some (.unknown cause)
  | .ok (.value amount fillability) =>
      some (.value amount
        (if shiftResult.shiftNotGiven then .both else fillability))

end ValueAsDateTimeResult

namespace CheckedDateTimeSource

/-- Read one direct checked DateTime as the other calendar-day operand. -/
def readCalendarDayOperand (checked : CheckedDateTimeSource model)
    (phase : Phase) (input : CheckedDocument model) :
    Except CheckedDocumentError CalendarDayDifferenceOperand := do
  let cell ← input.read { field := checked.source.id, path := [] }
  pure (CalendarDayDifferenceOperand.ofObservation (observeCell phase cell))

end CheckedDateTimeSource

namespace CheckedDateTimeDayShiftDifference

private def finish
    (checked : CheckedDateTimeDayShiftDifference model)
    (shiftResult : ValueAsDateTimeResult)
    (other : CalendarDayDifferenceOperand) :
    Except DateTimeDayShiftDifferenceFault NumericOperand :=
  match shiftResult.evaluateCalendarDayDifference?
      checked.shift.profile other checked.position with
  | some result => .ok result
  | none => .error (.operationUnavailable checked.position)

/-- Evaluate the shift and direct DateTime in authored order. Computation stops at a first formal
    cause; validation and empty/no-value reach the later operand (spec/05 §2). -/
@[no_expose] def evaluate (checked : CheckedDateTimeDayShiftDifference model)
    (phase : Phase) (input : CheckedDocument model) :
    Except DateTimeDayShiftDifferenceFault NumericOperand :=
  do
    match checked.position with
    | .first =>
        let pair ← readTemporalPairWith phase ((checked.shift.evaluate phase input).mapError .shift)
          (fun result => match result with | .unavailable cause => some cause | _ => none)
          (fun () => (checked.other.readCalendarDayOperand phase input).mapError .document)
        match pair with
        | .error cause => pure (.unknown cause)
        | .ok (shiftResult, other) => checked.finish shiftResult other
    | .second =>
        let pair ← readTemporalPairWith phase ((checked.other.readCalendarDayOperand phase input).mapError .document)
          (fun result => match result with | .unavailable cause => some cause | _ => none)
          (fun () => (checked.shift.evaluate phase input).mapError .shift)
        match pair with
        | .error cause => pure (.unknown cause)
        | .ok (other, shiftResult) => checked.finish shiftResult other

end CheckedDateTimeDayShiftDifference

namespace CheckedNowDateTimeDayShiftDifference

private def finish
    (checked : CheckedNowDateTimeDayShiftDifference model)
    (shiftResult : ValueAsDateTimeResult)
    (other : CalendarDayDifferenceOperand) :
    Except DateTimeDayShiftDifferenceFault NumericOperand :=
  match shiftResult.evaluateCalendarDayDifference?
      checked.shift.profile other checked.position with
  | some result => .ok result
  | none => .error (.operationUnavailable checked.position)

/-- Evaluate the direct operand and dynamic day shift in authored order against the
    world supplied to this call. Only computation short-circuits on a first formal cause (spec/05 §2). -/
@[no_expose] def evaluate (checked : CheckedNowDateTimeDayShiftDifference model)
    (phase : Phase) (world : World) (input : CheckedDocument model) :
    Except DateTimeDayShiftDifferenceFault NumericOperand :=
  do
    match checked.position with
    | .first =>
        let pair ← readTemporalPairWith phase ((checked.shift.evaluate phase world input).mapError .shift)
          (fun result => match result with | .unavailable cause => some cause | _ => none)
          (fun () => (checked.other.readCalendarDayOperand phase input).mapError .document)
        match pair with
        | .error cause => pure (.unknown cause)
        | .ok (shiftResult, other) => checked.finish shiftResult other
    | .second =>
        let pair ← readTemporalPairWith phase ((checked.other.readCalendarDayOperand phase input).mapError .document)
          (fun result => match result with | .unavailable cause => some cause | _ => none)
          (fun () => (checked.shift.evaluate phase world input).mapError .shift)
        match pair with
        | .error cause => pure (.unknown cause)
        | .ok (other, shiftResult) => checked.finish shiftResult other

end CheckedNowDateTimeDayShiftDifference

end A12Kernel
