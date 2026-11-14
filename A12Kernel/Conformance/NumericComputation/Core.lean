module

public import A12Kernel.Conformance.NumericComputation.Support
public meta import A12Kernel.Conformance.NumericComputation.Support
import all A12Kernel.Elaboration.NumericComputation.Evaluation
import all A12Kernel.Semantics.Observation

@[expose] public section

/-! # Numeric-computation core locks -/

namespace A12Kernel.Conformance.NumericComputation.Core

open A12Kernel
open A12Kernel.Conformance.NumericComputation.Support

/-- The fixture's repeatable `Rows`, read from the nonrepeatable root, which declares no index and
    holds the target, so `Rows` lies below the target's group. -/
private def unboundRows : UnboundOperandLevel :=
  { level := 10, placement := .contained, parallel := false, indexKeyed := false }

private def targetDiagnosticOf
    (error? : Option NumericComputationElabError) :
    Option KernelStaticDiagnostic :=
  error?.bind NumericComputationElabError.targetDiagnostic?

private def crossGroupTarget : FlatFieldDecl :=
  { id := 100, groupPath := ["Store"], name := "StockLevel",
    policy := { kind := .number numberInfo } }

private def rulesMarker : FlatFieldDecl :=
  { id := 101, groupPath := ["Rules"], name := "Marker",
    policy := { kind := .number numberInfo } }

private def crossGroupModel : FlatModel :=
  { fields := [crossGroupTarget, rulesMarker] }

private def crossGroupConstantPlacementAndResult? :
    Option (GroupPath × FieldId × NumericComputationResult) := do
  let operation ←
    (elaborateNumericComputationOperation crossGroupModel ["Rules"]
      crossGroupTarget.id (.literal { value := -1, authoredScale := 0 })).toOption
  let result ← (operation.evaluate context).toOption
  pure (operation.declaringGroup, operation.core.target.id, result)

/- Checked computation-operation authoring resolves the shared numeric tree and rejects a nested direct reference to its own target. -/
example :
    checkedErrorOf
      (.binary .add (surfaceField ["Root"] "Source")
        (.group (.binary .multiply
          (surfaceField ["Root"] "Target")
          (.literal { value := 2, authoredScale := 0 })))) =
        some (.targetSelfReference targetId) ∧
      checkedErrorOf (.abs (surfaceField ["Root"] "Target")) =
        some (.targetSelfReference targetId) ∧
      checkedErrorOf
        (.round .halfUp omittedRoundingPlaces
          (.binary .add (surfaceField ["Root"] "Target")
            (.literal { value := 1, authoredScale := 0 }))) =
        some (.targetSelfReference targetId) ∧
      checkedErrorOf
        (.binary .multiply
          (.round .halfUp omittedRoundingPlaces
            (surfaceField ["Root"] "Target"))
          (.literal { value := 2, authoredScale := 0 })) =
        some (.targetSelfReference targetId) := by
  native_decide

/- The measured arithmetic forms reach scale comparison before the target-reference refusal. The
same-scale field form is a separate positive branch from the literal mismatch and suppression
branches. -/
example :
    let targetField := surfaceField ["Root"] "Target"
    let sourceField := surfaceField ["Root"] "Source"
    let scaleOne : AuthoredNumericExpr SurfaceNumericAtom :=
      .literal { value := 3 / 2, authoredScale := 1 }
    let scaleZero : AuthoredNumericExpr SurfaceNumericAtom :=
      .literal { value := 2, authoredScale := 0 }
    let multiply := AuthoredNumericExpr.binary .multiply targetField scaleOne
    let matchedMultiply :=
      AuthoredNumericExpr.binary .multiply targetField scaleZero
    let addLiteral := AuthoredNumericExpr.binary .add targetField scaleOne
    let addField := AuthoredNumericExpr.binary .add targetField sourceField
    checkedErrorOf multiply =
        some (.operationScaleMismatch 0
          (NumericScaleSummary.binary .multiply
            (NumericScaleSummary.field 0)
            (NumericScaleSummary.constant 1))) ∧
      checkedErrorOf multiply (suppressExactScaleWarning := true) =
        some (.targetSelfReference targetId) ∧
      checkedErrorOf matchedMultiply =
        some (.targetSelfReference targetId) ∧
      checkedErrorOf addLiteral =
        some (.operationScaleMismatch 0
          (NumericScaleSummary.binary .add
            (NumericScaleSummary.field 0)
            (NumericScaleSummary.constant 1))) ∧
      checkedErrorOf addLiteral (suppressExactScaleWarning := true) =
        some (.targetSelfReference targetId) ∧
      checkedErrorOf addField =
        some (.targetSelfReference targetId) ∧
      targetDiagnosticOf (checkedErrorOf multiply) =
        some .invalidCompareDecimalPlaces ∧
      targetDiagnosticOf
          (checkedErrorOf multiply (suppressExactScaleWarning := true)) =
        some .errorReferenceToCalculatedField ∧
      targetDiagnosticOf (checkedErrorOf matchedMultiply) =
        some .errorReferenceToCalculatedField ∧
      targetDiagnosticOf (checkedErrorOf addLiteral) =
        some .invalidCompareDecimalPlaces ∧
      targetDiagnosticOf
          (checkedErrorOf addLiteral (suppressExactScaleWarning := true)) =
        some .errorReferenceToCalculatedField ∧
      targetDiagnosticOf (checkedErrorOf addField) =
        some .errorReferenceToCalculatedField := by
  native_decide

/- The gate order does not depend on the operator or on which side reads the
target: subtraction, a right-positioned target, and a differently scaled field
operand all reach the scale comparison first. Suppressing that code re-exposes
the reference underneath it, which is what makes this an order and not a
coincidence. -/
example :
    let targetField := surfaceField ["Root"] "Target"
    let sourceField := surfaceField ["Root"] "Source"
    let scaleOne : AuthoredNumericExpr SurfaceNumericAtom :=
      .literal { value := 3 / 2, authoredScale := 1 }
    let subtractLiteral :=
      AuthoredNumericExpr.binary .subtract targetField scaleOne
    let reverseMultiply :=
      AuthoredNumericExpr.binary .multiply scaleOne targetField
    let reverseAddField :=
      AuthoredNumericExpr.binary .add sourceField targetField
    let scaleOneSource : FlatFieldDecl := {
      numberDeclaration 30 "ScaleOneSource" with
      policy := { kind := .number { scale := 1, signed := true } } }
    let scaleOneModel : FlatModel := {
      model with fields := scaleOneSource :: model.fields }
    let widerScaleField :=
      AuthoredNumericExpr.binary .add targetField
        (surfaceField ["Root"] "ScaleOneSource")
    targetDiagnosticOf (checkedErrorOf subtractLiteral) =
        some .invalidCompareDecimalPlaces ∧
      targetDiagnosticOf
          (checkedErrorOf subtractLiteral (suppressExactScaleWarning := true)) =
        some .errorReferenceToCalculatedField ∧
      targetDiagnosticOf (checkedErrorOf reverseMultiply) =
        some .invalidCompareDecimalPlaces ∧
      targetDiagnosticOf
          (checkedErrorOf reverseMultiply (suppressExactScaleWarning := true)) =
        some .errorReferenceToCalculatedField ∧
      checkedErrorOf reverseAddField =
        some (.targetSelfReference targetId) ∧
      targetDiagnosticOf (checkedErrorOfIn scaleOneModel widerScaleField) =
        some .invalidCompareDecimalPlaces ∧
      targetDiagnosticOf
          (checkedErrorOfIn scaleOneModel widerScaleField
            (suppressExactScaleWarning := true)) =
        some .errorReferenceToCalculatedField := by
  native_decide

/- The target read is judged last on every shape, once every atom has resolved and been
kind-checked and the authoring and scale gates have passed. A per-row read measurably answers ahead
of it in either operand order
([checkpoint](../../../docs/sources/group-list-and-capacity-probes.md#src-computation-star-binding-gate)),
so a later operand's repeatable or wrongly kinded read reports its own refusal first; that
consequence for a kind refusal is this account's, not a measured row. A top-level division and the
braced two-division product reach the scale class, a braced product and a read on both sides the
reference class, as the Kernel answers them
([checkpoint](../../../docs/sources/computation-scheduling-probes.md#src-join-operators-and-guards)). -/
example :
    let targetField := surfaceField ["Root"] "Target"
    let wrongField := surfaceField ["Root"] "Wrong"
    let targetThenWrong := AuthoredNumericExpr.binary .add targetField wrongField
    let groupedTargetThenWrong :=
      AuthoredNumericExpr.group (.binary .add targetField wrongField)
    let targetThenRepeatable :=
      AuthoredNumericExpr.binary .add targetField
        (surfaceField ["Root", "Rows"] "Repeated")
    let sameTarget := AuthoredNumericExpr.binary .add targetField targetField
    let twoDivisions :=
      AuthoredNumericExpr.binary .multiply
        (.group (.binary .divide targetField
          (.literal { value := 2, authoredScale := 0 })))
        (.group (.binary .divide (.literal { value := 3, authoredScale := 0 })
          (.literal { value := 4, authoredScale := 0 })))
    let stringLengthTarget : AuthoredNumericExpr SurfaceNumericAtom :=
      .atom (.stringLength (surfacePath ["Root"] "Target"))
    let topLevelDivision :=
      AuthoredNumericExpr.binary .divide targetField
        (.literal { value := 2, authoredScale := 0 })
    let groupedTargetTimesLiteral :=
      AuthoredNumericExpr.group (.binary .multiply targetField
        (.literal { value := 2, authoredScale := 0 }))
    targetDiagnosticOf (checkedErrorOf topLevelDivision) = some .invalidCompareDecimalPlaces ∧
      targetDiagnosticOf (checkedErrorOf twoDivisions) = some .invalidCompareDecimalPlaces ∧
      checkedErrorOf groupedTargetTimesLiteral = some (.targetSelfReference targetId) ∧
      checkedErrorOf sameTarget = some (.targetSelfReference targetId) ∧
      targetDiagnosticOf (checkedErrorOf groupedTargetTimesLiteral) =
        some .errorReferenceToCalculatedField ∧
      targetDiagnosticOf (checkedErrorOf sameTarget) = some .errorReferenceToCalculatedField ∧
      checkedErrorOf targetThenWrong = some (.operationNode (some .noStringOrNumberForAdd)) ∧
      checkedErrorOf groupedTargetThenWrong = some (.operationNode (some .noStringOrNumberForAdd)) ∧
      checkedErrorOf targetThenRepeatable =
        some (.resolve (.unboundOperandLevel ["Root", "Rows", "Repeated"] unboundRows)) ∧
      checkedErrorOf stringLengthTarget =
        some (.lengthOperandNotEvaluatedString ["Root", "Target"]) := by
  native_decide

/- Target policy is attached once: a different scale/signedness summary is rejected before evaluation. -/
example :
    let wrongPolicy : NumericTargetPolicy :=
      { info := { scale := 1, signed := true }
        minFractionalDigits := 0
        minLeMax := by decide }
    targetPolicyAttachErrorOf wrongPolicy =
      some (.targetPolicyMismatch numberInfo wrongPolicy.info) := by
  native_decide

/- Evaluation consumes the retained complete policy rather than accepting a new caller-selected one. -/
example :
    let zeroForbidden := { targetPolicy with zeroAllowed := false }
    checkedTargetResultOf (.literal { value := 0, authoredScale := 0 })
      false zeroForbidden =
        some (.supported (.rejected
          { unscaled := 0, scale := 0 } .zeroNotAllowed)) := by
  native_decide

/- The ordinary checked target route constructs and retains the target policy from the validated declaration; no caller policy argument can override the zero constraint. -/
example :
    checkedDeclaredTargetResultOf
        (.literal { value := 0, authoredScale := 0 }) =
      some (.supported (.rejected
        { unscaled := 0, scale := 0 } .zeroNotAllowed)) ∧
    checkedDeclaredTargetResultOf
        (.literal { value := 3, authoredScale := 0 }) =
      some (.supported (.accepted { unscaled := 3, scale := 0 })) := by
  native_decide

/- A second declaration-owned constraint class is integrated through the same construction: minimum scale controls stored identity and the inclusive maximum remains the later target check. -/
example :
    checkedBoundedScaleTwoTargetResultOf 5 =
        some (.supported (.accepted { unscaled := 500, scale := 2 })) ∧
      checkedBoundedScaleTwoTargetResultOf 6 =
        some (.supported (.rejected
          { unscaled := 600, scale := 2 } .aboveMaximum)) := by
  native_decide

/- Number target constraints cannot be attached to another kind. -/
example :
    let nonNumber := { wrong with
      numericTargetConstraints := { zeroAllowed := false } }
    errorOf
      ({ model with fields := model.fields.map fun (declaration : FlatFieldDecl) =>
        if declaration.id == wrongId then nonNumber else declaration }).validate =
      some (.numericTargetConstraintsRequireNumber nonNumber.path) := by
  native_decide

/- Required fractional digits cannot exceed the existing Number scale. -/
example :
    let excessiveMinimum := { target with
      numericTargetConstraints := { minFractionalDigits := 1 } }
    errorOf
      ({ model with fields := model.fields.map fun (declaration : FlatFieldDecl) =>
        if declaration.id == targetId then excessiveMinimum else declaration }).validate =
      some (.numericMinimumFractionalDigitsExceedMaximum
        excessiveMinimum.path 1 0) := by
  native_decide

/- The inverted interval reports a Kernel class; the scale cap beside it does not. Projecting *both*
is what makes this a lock on `diagnostic?` reading the refusal rather than on validation having
failed — the cap refusal is an MVK-less model check (see the `fieldScaleCap` case below), so a
single coded row would not separate the two. -/
example :
    let excessiveMinimum := { target with
      numericTargetConstraints := { minFractionalDigits := 1 } }
    let aboveCap := { target with
      policy := { target.policy with kind := .number { scale := 15, signed := true } } }
    let diagnosticOf := fun (replacement : FlatFieldDecl) =>
      (errorOf ({ model with
        fields := model.fields.map fun (declaration : FlatFieldDecl) =>
          if declaration.id == targetId then replacement else declaration }).validate).bind
        ResolveError.diagnostic?
    diagnosticOf excessiveMinimum = some .fractDigitsInvalid ∧
    diagnosticOf aboveCap = none ∧
    KernelStaticDiagnostic.fractDigitsInvalid.kernelCode = "MVK_FRACT_DIGITS_INVALID" := by
  native_decide

/- `fieldScaleCap`: 14 is declarable and 15 is not. The pair is the separator — a bound stated
only as "at most 14" without the accepted side cannot distinguish this from an off-by-one, and
the kernel's refusal here carries no MVK code. Distinct from `maxRoundingPlaces`, which bounds a
rounding argument at the same number on a different axis (`spec/04`). -/
example :
    let atCap := { target with
      policy := { target.policy with kind := .number { scale := 14, signed := true } } }
    let aboveCap := { target with
      policy := { target.policy with kind := .number { scale := 15, signed := true } } }
    errorOf
      ({ model with fields := model.fields.map fun (declaration : FlatFieldDecl) =>
        if declaration.id == targetId then atCap else declaration }).validate = none ∧
    errorOf
      ({ model with fields := model.fields.map fun (declaration : FlatFieldDecl) =>
        if declaration.id == targetId then aboveCap else declaration }).validate =
      some (.numericFractionalDigitsAboveCap aboveCap.path 15 14) := by
  native_decide

/- A present effective integer-digit capacity is positive. -/
example :
    let zeroCapacity := { target with
      numericTargetConstraints := { maxIntegerDigits := some 0 } }
    errorOf
      ({ model with fields := model.fields.map fun (declaration : FlatFieldDecl) =>
        if declaration.id == targetId then zeroCapacity else declaration }).validate =
      some (.numericMaximumIntegerDigitsZero zeroCapacity.path) := by
  native_decide

/- The one legal warning suppression bypasses only the result-scale gate and selects the no-fit target branch carried by the checked operation. -/
example :
    let scaleOne :=
      AuthoredNumericExpr.literal
        (Atom := SurfaceNumericAtom) { value := 11 / 10, authoredScale := 1 }
    checkedErrorOf scaleOne =
        some (.operationScaleMismatch 0 (NumericScaleSummary.constant 1)) ∧
      checkedErrorOf scaleOne (suppressExactScaleWarning := true) = none ∧
      checkedTargetResultOf scaleOne true =
        some (.supported (.rejected
          { unscaled := 11, scale := 1 } .suppressedScaleMismatch)) := by
  native_decide

/- Every reached scale mismatch and target reference project to their measured Kernel classes, and so
does the class of the operation's first failing node. The shared authoring check's result, which that
node check always answers ahead of, and an expression outside the fragment stay unmapped. -/
example :
    let scaleOne :=
      AuthoredNumericExpr.literal
        (Atom := SurfaceNumericAtom) { value := 11 / 10, authoredScale := 1 }
    targetDiagnosticOf (checkedErrorOf scaleOne) =
        some .invalidCompareDecimalPlaces ∧
      targetDiagnosticOf
        (checkedErrorOf scaleOne (suppressExactScaleWarning := true)) = none ∧
      NumericComputationElabError.targetDiagnostic?
        (.targetSelfReference targetId) =
          some .errorReferenceToCalculatedField ∧
      NumericComputationElabError.targetDiagnostic?
        (.operationNode (some .tooManyDivisionsInRegion)) = some .tooManyDivisionsInRegion ∧
      NumericComputationElabError.targetDiagnostic? (.authoring .tooManyDivisions) = none ∧
      NumericComputationElabError.targetDiagnostic? .unsupportedExpression = none ∧
      KernelStaticDiagnostic.kernelCode .invalidCompareDecimalPlaces =
        "MVK_INVALID_COMPARE_DEC_PLACES" ∧
      KernelStaticDiagnostic.kernelCode .errorReferenceToCalculatedField =
        "MVK_ERROR_REFERENCE_TO_CALCULATED_FIELD" := by
  native_decide

/- Suppression does not bypass the independent plain-authoring rejection. -/
example :
    let twoDivisions :=
      AuthoredNumericExpr.binary .multiply
        (.binary .divide (surfaceField ["Root"] "Source")
          (.literal { value := 2, authoredScale := 0 }))
        (.binary .divide (.literal { value := 3, authoredScale := 0 })
          (.literal { value := 4, authoredScale := 0 }))
    checkedErrorOf twoDivisions (suppressExactScaleWarning := true) =
      some (.operationNode (some .tooManyDivisionsInRegion)) := by
  native_decide

/- A checked operation reuses the existing numeric evaluator; unlike a validation comparison, a constant-only computation is legal. -/
example :
    checkedResultOf
        (.binary .add (surfaceField ["Root"] "Source")
          (.literal { value := 2, authoredScale := 0 }))
        (context (checkedNumber (.parsed (.num 3)))) = some (.value 5) ∧
      checkedResultOf (.literal { value := 7, authoredScale := 0 }) =
        some (.value 7) := by
  native_decide

/- The measured cross-group Number constant retains definition placement independently of the fixed
target that owns its one runtime instance. Runtime evaluation remains the established constant value. -/
example :
    crossGroupConstantPlacementAndResult? =
      some (["Rules"], crossGroupTarget.id, .value (-1)) := by
  native_decide

example :
    noBaseYearErrorOf surfaceBaseYear = some .baseYearNotDeclared ∧
    checkedResultOf surfaceBaseYear = some (.value 2020) ∧
    checkedResultOf (.binary .add surfaceBaseYear
      (surfaceField ["Root"] "Source"))
      (context (checkedNumber (.parsed (.num 1)))) = some (.value 2021) ∧
    checkedErrorOf (.binary .add surfaceBaseYear
      (.literal { value := 0, authoredScale := 2 })) =
        some (.operationScaleMismatch 0
          ((NumericScaleSummary.field 0).union
            (NumericScaleSummary.constant 2))) := by
  native_decide

example :
    let directYear := surfaceBaseYearDatePart .direct .year
    let finishDay := surfaceBaseYearDatePart (.range .finish) .day
    let finishQuarter := surfaceBaseYearDatePart (.range .finish) .quarter
    noBaseYearErrorOf finishDay = some .baseYearNotDeclared ∧
      checkedResultOf directYear = some (.value 2020) ∧
      checkedResultOf finishDay = some (.value 31) ∧
      checkedResultOf finishQuarter = some (.value 4) ∧
      checkedResultOf (.abs finishDay) = some (.value 31) ∧
      checkedResultOf (.round .halfUp omittedRoundingPlaces finishDay) =
        some (.value 31) ∧
      checkedResultOf (.binary .add finishDay
        (surfaceField ["Root"] "Source"))
        (context (checkedNumber (.parsed (.num 1)))) = some (.value 32) ∧
      checkedResultOf (.abs surfaceBaseYear) = some (.value 2020) ∧
      checkedResultOf
        (.round .floor omittedRoundingPlaces (.group surfaceBaseYear)) =
          some (.value 2020) := by
  native_decide

/- Direct functions are the smallest specialization of the complete numeric-operation route shared with numeric validation. -/
example :
    let sourceField := surfaceField ["Root"] "Source"
    let input := context (checkedNumber (.parsed (.num (5 / 2))))
    checkedResultOf (.round .halfUp omittedRoundingPlaces sourceField) input =
        some (.value 3) ∧
      checkedResultOf (.abs sourceField)
        (context (checkedNumber (.parsed (.num (-5))))) = some (.value 5) ∧
      checkedResultOf
        (AuthoredNumericExpr.extremumList .maximum sourceField
          [.literal { value := 4, authoredScale := 0 }]) input =
        some (.value 4) := by
  native_decide

/- Checked computation retains each operand-list call boundary while admitting complete numeric operands and surrounding arithmetic. -/
example :
    let sourceField := surfaceField ["Root"] "Source"
    let input := context (checkedNumber (.parsed (.num 5)))
    checkedResultOf
        (AuthoredNumericExpr.extremumList .minimum
          (AuthoredNumericExpr.extremumList .maximum sourceField
            [.literal { value := 1, authoredScale := 0 }])
          [.literal { value := 2, authoredScale := 0 }]) input =
        some (.value 2) ∧
      checkedResultOf
        (AuthoredNumericExpr.extremumList .minimum
          (.binary .add sourceField
            (.literal { value := 1, authoredScale := 0 }))
          [.group (.literal { value := 2, authoredScale := 0 })]) input =
        some (.value 2) ∧
      checkedResultOf
        (.binary .add
          (AuthoredNumericExpr.extremumList .minimum sourceField
            [.literal { value := 2, authoredScale := 0 }])
          (.literal { value := 1, authoredScale := 0 })) input =
        some (.value 3) := by
  native_decide

/- Each checked Min/Max call still rejects a second immediate constant, while unary wrappers compose in authored order around the completed call. -/
example :
    let sourceField := surfaceField ["Root"] "Source"
    checkedErrorOf
        (AuthoredNumericExpr.extremumList .minimum sourceField
          [.literal { value := 1, authoredScale := 0 },
            .literal { value := 2, authoredScale := 0 }]) =
          some .unsupportedExpression ∧
      checkedErrorOf
        (.round .halfUp omittedRoundingPlaces
          (.binary .add sourceField
            (.literal { value := 1, authoredScale := 0 }))) =
          none ∧
      checkedResultOf
        (.round .halfUp omittedRoundingPlaces
          (.binary .add sourceField
            (.literal { value := 1, authoredScale := 0 })))
        (context (checkedNumber (.parsed (.num 2)))) = some (.value 3) ∧
      checkedResultOf
        (.abs (.binary .subtract sourceField
          (surfaceField ["Root"] "Later")))
        (context (checkedNumber (.parsed (.num 2)))
          (checkedNumber (.parsed (.num 5)))) = some (.value 3) ∧
      checkedResultOf
        (.round .halfUp omittedRoundingPlaces
          (.binary .divide sourceField
            (.literal { value := 0, authoredScale := 0 }))) =
          some .domainFailure ∧
      checkedResultOf
        (.binary .add
          (.round .halfUp omittedRoundingPlaces
            (.binary .divide sourceField
              (.literal { value := 0, authoredScale := 0 })))
          (.literal { value := 1, authoredScale := 0 })) =
          some .domainFailure ∧
      checkedResultOf
        (.round .floor omittedRoundingPlaces (.abs sourceField))
        (context (checkedNumber (.parsed (.num ((-14 : Rat) / 10))))) =
          some (.value 1) ∧
      checkedResultOf
        (.abs (.round .floor omittedRoundingPlaces sourceField))
        (context (checkedNumber (.parsed (.num ((-14 : Rat) / 10))))) =
          some (.value 2) ∧
      checkedResultOf
        (.abs (AuthoredNumericExpr.extremumList .minimum sourceField
          [surfaceField ["Root"] "Later"]))
        (context (checkedNumber (.parsed (.num (-3))))
          (checkedNumber (.parsed (.num 2)))) = some (.value 3) := by
  native_decide

/- A String copied whole meets the generated comparison; nested in an expression it meets the
   operation's typing, whose `Abs` demands a Number. -/
example :
    checkedErrorOf (surfaceField ["Root"] "Wrong") =
        some (.copyComparison target.path wrong.path .text) ∧
      checkedErrorOf (.abs (surfaceField ["Root"] "Wrong")) =
        some (.operationNode (some .noNumber)) ∧
      checkedErrorOf (surfaceField ["Root", "Rows"] "Repeated") =
        some (.resolve (.unboundOperandLevel repeated.path unboundRows)) ∧
      checkedErrorOf (.literal { value := 1, authoredScale := 0 }) wrongId =
        some (.targetNotNumber wrongId) := by
  native_decide

/- **A computation operand's name failure is the shared resolver's, so its class is too**, and the
   operation's own projection delegates to that resolver for an operand: an unknown root segment, an
   unknown name below a known root, an unknown bare name, and a parent walk past the root
   ([checkpoint](../../../docs/sources/path-resolution-class-probes.md#src-resolver-failure-classes-every-carrier)).
   A walk landing exactly on the model root continues as the absolute spelling, so `..Source` draws the
   root class like `/Source` (kernel 31.3.1, KF679). -/
example :
    let key? (operand : SurfaceFieldPath) : Option KernelStaticDiagnostic :=
      match checkedErrorOf (.binary .add (.atom (.field operand))
          (.literal { value := 1, authoredScale := 0 })) with
      | some error@(.resolve _) => error.diagnostic?
      | _ => none
    key? (surfacePath ["Root"] "Nope") = some .invalidEntity ∧
      key? (surfacePath ["Nope"] "Source") = some .invalidRootGroup ∧
      key? { base := .relative 0, groups := [], field := "Nope" } = some .invalidEntity ∧
      key? { base := .relative 1, groups := [], field := "Source" } = some .invalidRootGroup ∧
      key? { base := .relative 2, groups := [], field := "Source" } =
        some .tooManyParentGroups := by
  native_decide

/- Authoring and result-scale checks precede runtime evaluation and retain their distinct rejection classes. -/
example :
    let twoDivisions :=
      AuthoredNumericExpr.binary .multiply
        (.binary .divide (surfaceField ["Root"] "Source")
          (.literal { value := 2, authoredScale := 0 }))
        (.binary .divide (.literal { value := 3, authoredScale := 0 })
          (.literal { value := 4, authoredScale := 0 }))
    checkedErrorOf twoDivisions = some (.operationNode (some .tooManyDivisionsInRegion)) ∧
      checkedErrorOf (.literal { value := 1, authoredScale := 1 }) =
        some (.operationScaleMismatch 0 (NumericScaleSummary.constant 1)) := by
  native_decide

/- Empty Number is a real computation value, not clean no-selection. -/
example : resultOf (field source) = some (.value 0) := by
  rfl

example : resultOf (binary .add (field source) (literal 2)) =
    some (.value 2) := by
  native_decide

example : resultOf (field source)
    (context ((checkedNumber .empty).withFinding .required)) =
      some (.value 0) := by
  rfl


end A12Kernel.Conformance.NumericComputation.Core
