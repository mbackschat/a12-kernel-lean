module

public import A12Kernel.Elaboration.NumericExpression
import all A12Kernel.Elaboration.NumericExpression
import all A12Kernel.Semantics.NumericExpression

@[expose] public section

/-! # Numeric-expression lowering laws -/

namespace A12Kernel

theorem authoredNumericSummary_group
    (atomSummary : Atom → NumericScaleSummary)
    (body : AuthoredNumericExpr Atom) :
    (AuthoredNumericExpr.group body).summary? atomSummary =
      body.summary? atomSummary := by
  rfl

theorem authoredNumericGroup_not_simple_constant
    (body : AuthoredNumericExpr Atom) :
    (AuthoredNumericExpr.group body).isSimpleNonnegativeConstant = false := by
  rfl

theorem authoredNumericLower_group
    (body : AuthoredNumericExpr Atom) :
    (AuthoredNumericExpr.group body).lowerForEvaluation =
    body.lowerForEvaluation := by
  rfl

/-- A singleton source Min/Max list retains its authored call boundary while introducing no synthetic numeric seed. -/
theorem authoredNumericExtremumList_singleton
    (op : NumericExtremumOp) (operand : AuthoredNumericExpr Atom) :
    AuthoredNumericExpr.extremumList op operand [] =
      .extremumCall op operand := by
  rfl

/-- Absolute value preserves the complete authored numeric scale summary. -/
theorem authoredNumericSummary_abs
    (atomSummary : Atom → NumericScaleSummary)
    (body : AuthoredNumericExpr Atom) :
    (AuthoredNumericExpr.abs body).summary? atomSummary =
      body.summary? atomSummary := by
  rfl

theorem authoredNumericLower_abs
    (body : AuthoredNumericExpr Atom) :
    (AuthoredNumericExpr.abs body).lowerForEvaluation =
      .abs body.lowerForEvaluation := by
  rfl

theorem lowerMultiply_two_divisions
    (leftNumerator leftDenominator rightNumerator rightDenominator :
      LoweredNumericExpr Atom) :
    LoweredNumericExpr.lowerMultiply
      (.binary .divide leftNumerator leftDenominator)
      (.binary .divide rightNumerator rightDenominator) =
        .binary .divide
          (.binary .multiply leftNumerator rightNumerator)
          (.binary .multiply leftDenominator rightDenominator) := by
  rfl

theorem lowerMultiply_left_division
    (numerator denominator right : LoweredNumericExpr Atom)
    (rightNotDivision : right.rootDivision? = none) :
    LoweredNumericExpr.lowerMultiply
      (.binary .divide numerator denominator) right =
        .binary .divide (.binary .multiply right numerator) denominator := by
  unfold LoweredNumericExpr.lowerMultiply
  rw [rightNotDivision]
  rfl

theorem lowerMultiply_right_division
    (left numerator denominator : LoweredNumericExpr Atom)
    (leftNotDivision : left.rootDivision? = none) :
    LoweredNumericExpr.lowerMultiply left
      (.binary .divide numerator denominator) =
        .binary .divide (.binary .multiply left numerator) denominator := by
  unfold LoweredNumericExpr.lowerMultiply
  rw [leftNotDivision]
  rfl

theorem lowerMultiply_without_divisions
    (left right : LoweredNumericExpr Atom)
    (leftNotDivision : left.rootDivision? = none)
    (rightNotDivision : right.rootDivision? = none) :
    LoweredNumericExpr.lowerMultiply left right =
      .binary .multiply left right := by
  unfold LoweredNumericExpr.lowerMultiply
  rw [leftNotDivision, rightNotDivision]

/-- A numerator division extracted into a newly constructed product is deliberately not revisited during the same pass. -/
theorem lowerMultiply_nested_numerator_once
    (factor numerator nestedDenominator denominator : LoweredNumericExpr Atom)
    (factorNotDivision : factor.rootDivision? = none) :
    LoweredNumericExpr.lowerMultiply factor
      (.binary .divide
        (.binary .divide numerator nestedDenominator)
        denominator) =
      .binary .divide
        (.binary .multiply factor
          (.binary .divide numerator nestedDenominator))
        denominator := by
  unfold LoweredNumericExpr.lowerMultiply
  rw [factorNotDivision]
  rfl

theorem authoredNumericEval_uses_lowered_tree
    (expression : AuthoredNumericExpr Atom)
    (read : Atom → NumericArithmeticResult) :
    expression.evalValue read =
      expression.lowerForEvaluation.evalValue read := by
  rfl

theorem numericAuthoring_single_division
    (left right : Atom) :
    (.binary .divide (.atom left) (.atom right) :
      AuthoredNumericExpr Atom).authoringCheck = .accepted := by
  rfl

theorem numericAuthoring_addition_separates_divisions
    (a b c d : Atom) :
    (.binary .add
      (.binary .divide (.atom a) (.atom b))
      (.binary .divide (.atom c) (.atom d)) :
      AuthoredNumericExpr Atom).authoringCheck = .accepted := by
  rfl

theorem numericAuthoring_group_separates_inner_and_outer_divisions
    (a b c : Atom) :
    (.binary .divide
      (.group (.binary .divide (.atom a) (.atom b)))
      (.atom c) : AuthoredNumericExpr Atom).authoringCheck = .accepted := by
  rfl

theorem numericAuthoring_group_preserves_inner_division_violation
    (a b c : Atom) :
    (.group (.binary .divide
      (.binary .divide (.atom a) (.atom b))
      (.atom c)) : AuthoredNumericExpr Atom).authoringCheck =
        .tooManyDivisions := by
  rfl

theorem numericAuthoring_rejects_direct_left_power
    (a b c : Atom) :
    (.power (.power (.atom a) (.atom b)) (.atom c) :
      AuthoredNumericExpr Atom).authoringCheck = .directLeftNestedPower := by
  rfl

theorem numericAuthoring_group_allows_left_power
    (a b c : Atom) :
    (.power (.group (.power (.atom a) (.atom b))) (.atom c) :
      AuthoredNumericExpr Atom).authoringCheck = .accepted := by
  rfl

/-- The generic tree can represent a direct-right power that the concrete left-associative parser cannot produce without grouping. The authoring check deliberately does not invent a symmetric kernel restriction. -/
theorem numericAuthoring_right_power_requires_parser_shape_boundary
    (a b c : Atom) :
    (.power (.atom a) (.power (.atom b) (.atom c)) :
      AuthoredNumericExpr Atom).authoringCheck = .accepted := by
  rfl

theorem numericAuthoring_round_is_outside_fragment
    (mode : DecimalRoundingMode) (places : RoundingPlaces)
    (body : AuthoredNumericExpr Atom) :
    (AuthoredNumericExpr.round mode places body).authoringCheck =
      NumericAuthoringCheck.outsideFragment := by
  rfl

theorem numericAuthoring_abs_is_outside_fragment
    (body : AuthoredNumericExpr Atom) :
    (AuthoredNumericExpr.abs body).authoringCheck =
      NumericAuthoringCheck.outsideFragment := by
  rfl

/-- Every admitted operand-list-extremum call belongs to the shared checked numeric-operation fragment. -/
theorem numericOperation_extremumCall_admitted
    (expression : AuthoredNumericExpr Atom)
    (direct : expression.isExtremumCall = true) :
    expression.isAdmittedNumericOperation = true := by
  induction expression with
  | group body ih => exact ih direct
  | extremumCall op body ih =>
      simpa [AuthoredNumericExpr.isAdmittedNumericOperation,
        AuthoredNumericExpr.isNumericOperation,
        AuthoredNumericExpr.isExtremumCall,
        AuthoredNumericExpr.extremumCallConstantUse?] using direct
  | atom | literal | binary | power | abs | extremum | round =>
      simp [AuthoredNumericExpr.isExtremumCall] at direct

/-- A Min/Max call is no checked node itself: at the root its two single-division operands pass, while
under an addition they share the operator's division walk and are refused, and a brace in an earlier
operand ends that walk before a later operand's division is counted. -/
theorem numericOperation_extremumCall_shares_enclosing_division_walk
    (op : NumericExtremumOp) (a b c d : Atom) :
    (.extremumCall op (.extremum op (.binary .divide (.atom a) (.atom b))
        (.binary .divide (.atom c) (.atom d))) :
      AuthoredNumericExpr Atom).numericOperationAuthoringCheck = .accepted ∧
    (.binary .add (.atom a) (.extremumCall op (.extremum op (.binary .divide (.atom a) (.atom b))
        (.binary .divide (.atom c) (.atom d)))) :
      AuthoredNumericExpr Atom).numericOperationAuthoringCheck = .tooManyDivisions ∧
    (.binary .divide (.atom a) (.extremumCall op (.extremum op (.group (.atom b))
        (.binary .divide (.atom c) (.atom d)))) :
      AuthoredNumericExpr Atom).numericOperationAuthoringCheck = .accepted ∧
    (.binary .divide (.atom a) (.extremumCall op (.extremum op (.binary .divide (.atom c) (.atom d))
        (.group (.atom b)))) :
      AuthoredNumericExpr Atom).numericOperationAuthoringCheck = .tooManyDivisions := by
  cases op <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A root rounding node is no checked node, so it answers exactly as its body does. -/
theorem numericOperation_round_body_authoringCheck
    (mode : DecimalRoundingMode) (places : RoundingPlaces)
    (body : AuthoredNumericExpr Atom) :
    (AuthoredNumericExpr.round mode places body).numericOperationAuthoringCheck =
      body.numericOperationAuthoringCheck := by
  simp [AuthoredNumericExpr.numericOperationAuthoringCheck, AuthoredNumericExpr.authoringResult,
    AuthoredNumericExpr.anyNode, AuthoredNumericExpr.divisionGateRefuses,
    AuthoredNumericExpr.directLeftNestedPowerAt]

/-- A root absolute-value node is no checked node, so it answers exactly as its body does. -/
theorem numericOperation_abs_body_authoringCheck
    (body : AuthoredNumericExpr Atom) :
    (AuthoredNumericExpr.abs body).numericOperationAuthoringCheck =
      body.numericOperationAuthoringCheck := by
  simp [AuthoredNumericExpr.numericOperationAuthoringCheck, AuthoredNumericExpr.authoringResult,
    AuthoredNumericExpr.anyNode, AuthoredNumericExpr.divisionGateRefuses,
    AuthoredNumericExpr.directLeftNestedPowerAt]

end A12Kernel
