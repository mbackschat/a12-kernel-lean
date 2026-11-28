module

public import A12Kernel.Elaboration.DocumentComputationStep
import all A12Kernel.Elaboration.DocumentComputationStep

public section

/-! # DateTime shifts and conversions as whole-document steps

The field-backed DateTime day, sub-day and mixed shifts and the `TimeFromDateTime` and `DateFromDateTime`
conversions, each one constructor of
[`CheckedDocumentComputationStep`](DocumentComputationStep.lean) reading its source field directly, so their
keyed-read preliminaries go unused. -/

namespace A12Kernel

namespace CheckedDocumentComputationStep

/-- A field-backed DateTime day shift. -/
def ofDateTimeDayShift (operation : CheckedDateTimeDayShiftComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.checked.target.id
  family := .dateTime
  operationReferencesWith field _ :=
    operation.shift.source.id == field || operation.shift.amount.referencesField field
  excludesTarget := by
    simp [operation.sourceDistinct, operation.amountExcludesTarget]
  operationFieldIds? := (operation.shift.source.id :: ·) <$> operation.shift.amount.fieldIds?
  operationFieldIds?_agree := fun _ listed field _ => by
    cases amount : operation.shift.amount.fieldIds? with
    | none => simp [amount] at listed
    | some amountIds =>
        simp only [amount, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at listed
        subst listed
        simp [CheckedTemporalShiftAmount.referencesField_eq_fieldIds amount field, FieldId.beq_eq_decide_symm]
  runSelected _ _ document _ := do
    let outcome ← (operation.evaluateOutcome document).mapError .dateTimeDayShift
    let cell ← DocumentComputationReadBack.dateTime model operation.target.checked.target.id outcome
    pure (.dateTime outcome, cell)

/-- A field-backed DateTime sub-day shift. -/
def ofDateTimeSubdayShift (operation : CheckedDateTimeSubdayShiftComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.checked.target.id
  family := .dateTime
  operationReferencesWith field _ :=
    operation.shift.source.id == field || operation.shift.amount.referencesField field
  excludesTarget := by
    simp [operation.sourceDistinct, operation.amountExcludesTarget]
  operationFieldIds? := (operation.shift.source.id :: ·) <$> operation.shift.amount.fieldIds?
  operationFieldIds?_agree := fun _ listed field _ => by
    cases amount : operation.shift.amount.fieldIds? with
    | none => simp [amount] at listed
    | some amountIds =>
        simp only [amount, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at listed
        subst listed
        simp [CheckedTemporalShiftAmount.referencesField_eq_fieldIds amount field, FieldId.beq_eq_decide_symm]
  runSelected _ _ document _ := do
    let outcome ← (operation.evaluateOutcome document).mapError .dateTimeSubdayShift
    let cell ← DocumentComputationReadBack.dateTime model operation.target.checked.target.id outcome
    pure (.dateTime outcome, cell)

/-- `TimeFromDateTime` over a field. -/
def ofTimeFromDateTime (operation : CheckedTimeFromDateTimeComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.checked.target.id
  family := .time
  operationReferencesWith field _ := operation.source.source.id == field
  excludesTarget := by simp [operation.sourceDistinct]
  operationFieldIds? := some [operation.source.source.id]
  operationFieldIds?_agree := fun _ listed field _ => by cases listed; simp [FieldId.beq_eq_decide_symm]
  runSelected _ _ document _ := do
    let outcome ← (operation.evaluateOutcome document).mapError .timeFromDateTime
    let cell ← DocumentComputationReadBack.time model operation.target.checked.target.id outcome
    pure (.time outcome, cell)

/-- `DateFromDateTime` over a field. -/
def ofDateFromDateTime (operation : CheckedDateFromDateTimeComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.checked.target.id
  family := .fullDate
  operationReferencesWith field _ := operation.source.source.id == field
  excludesTarget := by simp [operation.sourceDistinct]
  operationFieldIds? := some [operation.source.source.id]
  operationFieldIds?_agree := fun _ listed field _ => by cases listed; simp [FieldId.beq_eq_decide_symm]
  runSelected _ _ document _ := do
    let outcome ← (operation.evaluateOutcome document).mapError .dateFromDateTime
    let cell ← DocumentComputationReadBack.fullDate model operation.target.checked.target.id outcome
    pure (.fullDate outcome, cell)

/-- A field-backed calendar-day shift followed by a sub-day shift. -/
def ofDateTimeDayThenSubdayShift (operation : CheckedDateTimeDayThenSubdayShiftComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.checked.target.id
  family := .dateTime
  operationReferencesWith field _ := operation.shift.source.id == field ||
    operation.shift.amount.referencesField field || operation.nextAmount.referencesField field
  excludesTarget := by
    have amounts := operation.amountsExcludeTarget
    simp only [Bool.or_eq_false_iff] at amounts
    simp [operation.sourceDistinct, amounts.1, amounts.2]
  operationFieldIds? := do
    pure (operation.shift.source.id :: (← operation.shift.amount.fieldIds?) ++ (← operation.nextAmount.fieldIds?))
  operationFieldIds?_agree := fun _ listed field _ => by
    cases first : operation.shift.amount.fieldIds? with
    | none => simp [first, bind, Option.bind] at listed
    | some firstIds =>
        cases next : operation.nextAmount.fieldIds? with
        | none => simp [first, next, bind, Option.bind] at listed
        | some nextIds =>
            simp [first, next, bind, Option.bind, pure] at listed
            subst listed
            simp [CheckedTemporalShiftAmount.referencesField_eq_fieldIds first field,
              CheckedTemporalShiftAmount.referencesField_eq_fieldIds next field, FieldId.beq_eq_decide_symm,
              Bool.or_assoc]
  runSelected _ _ document _ := do
    let outcome ← (operation.evaluateOutcome document).mapError .dateTimeDayThenSubdayShift
    let cell ← DocumentComputationReadBack.dateTime model operation.target.checked.target.id outcome
    pure (.dateTime outcome, cell)

/-- A field-backed sub-day shift followed by a calendar-day shift. -/
def ofDateTimeSubdayThenDayShift (operation : CheckedDateTimeSubdayThenDayShiftComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.checked.target.id
  family := .dateTime
  operationReferencesWith field _ := operation.shift.source.id == field ||
    operation.shift.amount.referencesField field || operation.nextAmount.referencesField field
  excludesTarget := by
    have amounts := operation.amountsExcludeTarget
    simp only [Bool.or_eq_false_iff] at amounts
    simp [operation.sourceDistinct, amounts.1, amounts.2]
  operationFieldIds? := do
    pure (operation.shift.source.id :: (← operation.shift.amount.fieldIds?) ++ (← operation.nextAmount.fieldIds?))
  operationFieldIds?_agree := fun _ listed field _ => by
    cases first : operation.shift.amount.fieldIds? with
    | none => simp [first, bind, Option.bind] at listed
    | some firstIds =>
        cases next : operation.nextAmount.fieldIds? with
        | none => simp [first, next, bind, Option.bind] at listed
        | some nextIds =>
            simp [first, next, bind, Option.bind, pure] at listed
            subst listed
            simp [CheckedTemporalShiftAmount.referencesField_eq_fieldIds first field,
              CheckedTemporalShiftAmount.referencesField_eq_fieldIds next field, FieldId.beq_eq_decide_symm,
              Bool.or_assoc]
  runSelected _ _ document _ := do
    let outcome ← (operation.evaluateOutcome document).mapError .dateTimeSubdayThenDayShift
    let cell ← DocumentComputationReadBack.dateTime model operation.target.checked.target.id outcome
    pure (.dateTime outcome, cell)

end CheckedDocumentComputationStep

end A12Kernel
