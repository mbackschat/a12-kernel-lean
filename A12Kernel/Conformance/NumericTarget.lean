module

public import A12Kernel.Semantics.NumericTarget
public meta import A12Kernel.Semantics.NumericTarget

@[expose] public section

/-! # Numeric target and delta locks -/

namespace A12Kernel.Conformance.NumericTarget

open A12Kernel

private def target
    (maximumFractionalDigits minimumFractionalDigits : Nat)
    (signed : Bool := true)
    (admitted : minimumFractionalDigits ≤ maximumFractionalDigits := by decide) :
    NumericTargetPolicy where
  info := { scale := maximumFractionalDigits, signed }
  minFractionalDigits := minimumFractionalDigits
  minLeMax := admitted

private def stored (unscaled : Int) (scale : Nat) : StoredNumber :=
  { unscaled, scale }

private def flexibleScaleTwo : NumericTargetPolicy := target 2 0

private def scaleTwo : NumericTargetPolicy := target 2 2

private def constrainedTarget : NumericTargetPolicy :=
  { target 2 2 with
    maxIntegerDigits := some 3
    zeroAllowed := false
    minStoredLength := some 4
    maxStoredLength := some 7
    minimum := some (-100)
    maximum := some 100 }

/- Scale-19 store pre-rounding is observable in the retained attempted form. -/
example : (target 19 0).check (.value (1 / 3)) =
    .supported (.rejected
      (stored 3333333333333333333 19)
      .totalDigitsTooLong) := by
  native_decide

/- Pre-rounding happens before fit routing: below-half becomes zero, while a positive tie becomes scale 19 and no longer fits scale 0. -/
example : (target 0 0).check (.value (4 / (10 ^ 20 : Rat))) =
    .supported (.accepted (stored 0 0)) := by
  native_decide

example : (target 0 0).check (.value (5 / (10 ^ 20 : Rat))) =
    .unsupported (.fractionalScaleDoesNotFit 19 0) := by
  native_decide

/- A fitting over-long value is retained in full rather than shortened to pass the target check. -/
example : flexibleScaleTwo.check (.value (35402723184747801 / 100)) =
    .supported (.rejected
      (stored 35402723184747801 2)
      .totalDigitsTooLong) := by
  native_decide

/- Exactly 15 stored digits fit the universal limit. -/
example : (target 0 0).check (.value 123456789012345) =
    .supported (.accepted (stored 123456789012345 0)) := by
  native_decide

/- Total-digit overflow precedes unsigned-target rejection when both apply. -/
example : (target 0 0 false).check (.value (-1234567890123456)) =
    .supported (.rejected
      (stored (-1234567890123456) 0)
      .totalDigitsTooLong) := by
  native_decide

/- A within-limit negative attempt reaches the unsigned-target check. -/
example : (target 0 0 false).check (.value (-1)) =
    .supported (.rejected (stored (-1) 0) .negativeNotAllowed) := by
  native_decide

/- The fitting-only constraint suffix follows the kernel format check order. -/
example :
    ({ constrainedTarget with maxIntegerDigits := some 2 }).check
        (.value (12345 / 100)) =
      .supported (.rejected (stored 12345 2) .integerDigitsTooLong) := by
  native_decide

example : constrainedTarget.check (.value 0) =
    .supported (.rejected (stored 0 2) .zeroNotAllowed) := by
  native_decide

example :
    ({ constrainedTarget with minStoredLength := some 5 }).check (.value 1) =
      .supported (.rejected (stored 100 2) .storedTextTooShort) := by
  native_decide

example :
    ({ constrainedTarget with maxStoredLength := some 4 }).check (.value (-1)) =
      .supported (.rejected (stored (-100) 2) .storedTextTooLong) := by
  native_decide

example :
    ({ constrainedTarget with minimum := some 2 }).check (.value 1) =
      .supported (.rejected (stored 100 2) .belowMinimum) := by
  native_decide

example : constrainedTarget.check (.value 101) =
    .supported (.rejected (stored 10100 2) .aboveMaximum) := by
  native_decide

/- Inclusive range and exact rendered-length boundaries are admitted. -/
example : constrainedTarget.check (.value 100) =
    .supported (.accepted (stored 10000 2)) := by
  native_decide

/- Earlier fitting constraints win when the same attempt also violates a later range bound. -/
example :
    ({ constrainedTarget with
      maxIntegerDigits := some 2
      maximum := some 50 }).check (.value 123) =
      .supported (.rejected (stored 12300 2) .integerDigitsTooLong) := by
  native_decide

example :
    ({ constrainedTarget with
      minStoredLength := some 5
      minimum := some 2 }).check (.value 1) =
      .supported (.rejected (stored 100 2) .storedTextTooShort) := by
  native_decide

/- A fitting nonnegative value is accepted even when the target is unsigned. -/
example : (target 2 2 false).check (.value (3 / 2)) =
    .supported (.accepted (stored 150 2)) := by
  native_decide

/- Without explicit warning suppression, the no-fit surface remains fail-closed. -/
example : flexibleScaleTwo.check (.value (24723 / 10000)) =
    .unsupported (.fractionalScaleDoesNotFit 4 2) := by
  native_decide

/- Explicit warning suppression reaches the no-fit branch, retains a short canonical attempt, and reports it as an unconditional error. -/
example :
    flexibleScaleTwo.checkWithScaleWarningSuppressed (.value (24723 / 10000)) =
      .supported (.rejected (stored 24723 4) .suppressedScaleMismatch) := by
  native_decide

/- A no-fit decimal-place failure precedes the fitting-only branch, witnessed here by an active integer-digit-capacity failure. -/
example :
    ({ target 2 0 with
      maxIntegerDigits := some 0 }).checkWithScaleWarningSuppressed
        (.value (1 / 1000)) =
      .supported (.rejected (stored 1 3) .suppressedScaleMismatch) := by
  native_decide

/- A long no-fit value is bounded to 16 significant digits rather than rounded to the target's fractional scale. -/
example :
    flexibleScaleTwo.checkWithScaleWarningSuppressed
        (.value (1234567890123456789 / 10000)) =
      .supported (.rejected
        (stored 1234567890123457 1) .totalDigitsTooLong) := by
  native_decide

/- Length bounding consumes the scale-19 pre-rounded value; directly rounding the raw rational to the derived scale would produce the lower neighbor. -/
example :
    flexibleScaleTwo.checkWithScaleWarningSuppressed
        (.value (100000000000000049995 / (10 ^ 20 : Rat))) =
      .supported (.rejected
        (stored 1000000000000001 15) .totalDigitsTooLong) := by
  native_decide

/- When the integer part itself exceeds the renderer's budget, the reduced digit check supplies the more specific target cause. -/
example :
    (target 0 0).checkWithScaleWarningSuppressed
        (.value (123456789012345671 / 10)) =
      .supported (.rejected
        (stored 12345678901234567 0) .totalDigitsTooLong) := by
  native_decide

/- Reduced signedness checking likewise takes precedence over the unconditional scale-mismatch cause. -/
example :
    (target 0 0 false).checkWithScaleWarningSuppressed (.value (-11 / 10)) =
      .supported (.rejected (stored (-11) 1) .negativeNotAllowed) := by
  native_decide

/- Arithmetic invalidity creates a target invalidity with no attempted stored value. -/
example : scaleTwo.check .domainFailure =
    .supported (.invalidNoValue .calculationValue) := by
  rfl

/- A read poison remains distinct from the target's own calculation invalidity. -/
example : scaleTwo.check (.poison .malformed) =
    .supported (.inheritedPoison .malformed) := by
  rfl

/- Accepted delta equality is stored-form equality: 7 versus 7.00 is a change. -/
example :
    (NumericTargetOutcome.accepted (stored 700 2)).projectDelta .empty =
        some (.value (stored 700 2)) ∧
      (NumericTargetOutcome.accepted (stored 700 2)).projectDelta
        (.filled (.decimal (stored 700 2))) = none ∧
      (NumericTargetOutcome.accepted (stored 700 2)).projectDelta
        (.filled (.decimal (stored 7 0))) =
          some (.value (stored 700 2)) := by
  native_decide

/- Target rejection reports unconditionally and keeps its exact attempt. -/
example :
    (NumericTargetOutcome.rejected (stored 35402723184747801 2)
      .totalDigitsTooLong).projectDelta .empty =
        some (.errored (stored 35402723184747801 2)
          .totalDigitsTooLong) := by
  rfl

/- Clean no-result, domain invalidity, and inherited poison share an immediate delta shape without sharing semantics. -/
example :
    NumericTargetOutcome.noValue.projectDelta .empty = none ∧
      (NumericTargetOutcome.invalidNoValue .calculationValue).projectDelta
        .empty = none ∧
      (NumericTargetOutcome.inheritedPoison .malformed).projectDelta
        .empty = none ∧
      NumericTargetOutcome.noValue.projectDelta
        (.filled (.decimal (stored 7 0))) =
        some .cleared ∧
      (NumericTargetOutcome.invalidNoValue .calculationValue).projectDelta
        (.filled (.decimal (stored 7 0))) = some .cleared ∧
      (NumericTargetOutcome.inheritedPoison .malformed).projectDelta
        (.filled (.decimal (stored 7 0))) = some .cleared := by
  decide

example : flexibleScaleTwo.checkBanded .roundUp (.value (125 / 100)) =
      .supported (.accepted (stored 2 0)) ∧
    flexibleScaleTwo.checkBanded .roundUp (.value (-125 / 100)) =
      .supported (.accepted (stored (-1) 0)) ∧
    flexibleScaleTwo.checkBanded .roundDown (.value (175 / 100)) =
      .supported (.accepted (stored 1 0)) ∧
    flexibleScaleTwo.checkBanded .roundDown (.value (-125 / 100)) =
      .supported (.accepted (stored (-2) 0)) := by native_decide

example : flexibleScaleTwo.checkBanded .exact (.value (1255 / 1000)) =
      .supported (.accepted (stored 125 2)) ∧
    flexibleScaleTwo.checkBanded .exact (.value (-1255 / 1000)) =
      .supported (.accepted (stored (-126) 2)) ∧
    flexibleScaleTwo.check (.value (1255 / 1000)) =
      .unsupported (.fractionalScaleDoesNotFit 3 2) := by native_decide

example : [ComputationRoundingMode.exact, .roundUp, .roundDown].all (fun mode =>
    flexibleScaleTwo.checkBanded mode (.value 0) == .supported (.accepted (stored 0 0)) &&
    flexibleScaleTwo.checkBanded mode .domainFailure == .supported (.invalidNoValue .calculationValue) &&
    flexibleScaleTwo.checkBanded mode (.poison .malformed) == .supported (.inheritedPoison .malformed)) = true := by native_decide

example : constrainedTarget.checkBanded .roundDown (.value (1 / 2)) =
    .supported (.rejected (stored 0 2) .zeroNotAllowed) ∧
    ({ flexibleScaleTwo with maxIntegerDigits := some 1 }).checkBanded .roundUp (.value (999 / 100)) =
    .supported (.rejected (stored 10 0) .integerDigitsTooLong) := by native_decide

example :
    let epsilon : Rat := 1 / (10 ^ 20 : Rat)
    flexibleScaleTwo.checkBanded .roundDown (.value (1 - epsilon)) =
      .supported (.accepted (stored 1 0)) ∧
    flexibleScaleTwo.checkBanded .roundUp (.value (1 + epsilon)) =
      .supported (.accepted (stored 1 0)) ∧
    flexibleScaleTwo.checkBanded .exact (.value (1 - epsilon)) =
      .supported (.accepted (stored 1 0)) ∧
    flexibleScaleTwo.checkBanded .exact (.value (-1 - epsilon)) =
      .supported (.accepted (stored (-1) 0)) := by native_decide

end A12Kernel.Conformance.NumericTarget
