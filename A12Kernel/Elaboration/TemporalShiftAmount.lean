module

public import A12Kernel.Semantics.ScalarTemporalValue
public import A12Kernel.Semantics.DateShift
public import A12Kernel.Elaboration.CheckedDocument
public import A12Kernel.Elaboration.NumericValidation.Expression

@[expose] public section

/-! # Checked temporal shift amounts

This module owns the numeric operand boundary shared by checked Date and DateTime shifts.
It admits authored literals, ordinary nonrepeatable Number fields, and checked numeric
expressions over direct Number fields. Scalar consumers retain the ordinary same-group
boundary; addressed consumers may bind direct fields at the expression group or an outer
scope. Evaluation retains directional fillability, exact formal causes, arithmetic domain
failure, and structural document failure; temporal consumers decide how those distinctions
affect their own result domains.
-/

namespace A12Kernel

/-- Authored position of a checked shift result in one bounded binary difference. -/
inductive ShiftDifferencePosition where
  | first
  | second
  deriving Repr, DecidableEq

/-- Whether one resolved declaration is an ordinary nonrepeatable Number source admitted as a temporal shift amount. -/
def FlatModel.admitsTemporalShiftAmountSource
    (model : FlatModel) (source : FlatNumberField) : Bool :=
  match model.lookupUniqueId source.id with
  | .error _ => false
  | .ok declaration =>
      declaration.repeatableScope.isEmpty &&
        declaration.toNumberField? == some source

/-- Whether every atom in one checked numeric operation is an ordinary Number field. This retains the audited phase-sensitive read class without introducing a temporal expression tree. -/
def NumericValidationExpression.usesOnlyDirectNumberFields
    (expression : NumericValidationExpression) : Bool :=
  AuthoredNumericExpr.allAtoms (fun
    | .field _ => true
    | _ => false) expression

/-- One statically checked temporal shift amount. Expressions reuse the shared numeric carrier, including its retained scalar or addressed scope, and certify that every atom has the direct-Number interpretation audited for this consumer boundary. -/
inductive CheckedTemporalShiftAmount (model : FlatModel) where
  | literal (amount : Rat)
  | field (source : FlatNumberField)
      (sourceAdmitted :
        model.admitsTemporalShiftAmountSource source = true)
  | expression (checked : CheckedNumericValidationExpression model)
      (usesOnlyDirectNumberFields :
        NumericValidationExpression.usesOnlyDirectNumberFields
          checked.core = true)

namespace CheckedTemporalShiftAmount

/-- Whether this checked amount reads one Number field. Expression amounts include every checked direct-Number atom. -/
def referencesField (amount : CheckedTemporalShiftAmount model)
    (field : FieldId) : Bool :=
  match amount with
  | .literal _ => false
  | .field source _ => source.id == field
  | .expression checked _ =>
      checked.core.anyAtom (·.referencesField model field)

/-- The fields `referencesField` reads, where every expression atom lists its own. -/
def fieldIds? : CheckedTemporalShiftAmount model → Option (List FieldId)
  | .literal _ => some []
  | .field source _ => some [source.id]
  | .expression checked _ => fieldIdsOfAll? NumericValidationAtom.fieldIds? checked.core.atoms

theorem referencesField_eq_fieldIds {amount : CheckedTemporalShiftAmount model} {ids : List FieldId}
    (listed : amount.fieldIds? = some ids) (field : FieldId) :
    amount.referencesField field = ids.contains field := by
  cases amount with
  | literal => simp only [fieldIds?, Option.some.injEq] at listed; subst listed; rfl
  | field source _ =>
      simp only [fieldIds?, Option.some.injEq] at listed; subst listed
      simp [referencesField, FieldId.beq_eq_decide_symm]
  | expression checked _ =>
      simp only [fieldIds?] at listed
      simp only [referencesField]
      rw [AuthoredNumericExpr.anyAtom_eq_any_atoms]
      exact any_eq_of_fieldIdsOfAll? (NumericValidationAtom.fieldIds?_agree model) listed field

/-- Retain every direct Number atom in exact authored tree order, including duplicates. -/
private def directNumberFieldDependencies :
    NumericValidationExpression → List FieldId
  | .atom (.field source) => [source.id]
  | .atom _ | .literal _ => []
  | .group body | .abs body | .extremumCall _ body | .round _ _ body =>
      directNumberFieldDependencies body
  | .binary _ left right | .power left right | .extremum _ left right =>
      directNumberFieldDependencies left ++ directNumberFieldDependencies right

/-- Exact authored-order field dependencies of this checked amount. The expression constructor's certificate makes every omitted atom arm unreachable. -/
@[no_expose] def fieldDependencies : CheckedTemporalShiftAmount model → List FieldId
  | .literal _ => []
  | .field source _ => [source.id]
  | .expression checked _ => directNumberFieldDependencies checked.core

/-- Evaluate a scalar checked amount after its temporal source has been reached. Document failure stays structural; numeric missingness, formal causes, and arithmetic domain failure remain in the shared numeric result. -/
def read (amount : CheckedTemporalShiftAmount model)
    (phase : Phase) (input : CheckedDocument model) :
    Except CheckedDocumentError
      (Except NumericValidationUnavailable NumericArithmeticOutcome) :=
  match amount with
  | .literal value => pure (.ok (.value value .fixed))
  | .field source _ => do
      let cell ← input.read {
        field := source.id
        path := []
      }
      pure ((observeCell phase cell).asDirectNumericComparisonOperand source.info
        |>.toValidationArithmetic)
  | .expression checked _ =>
      pure (checked.evalWith fun
        | .field source =>
            (input.flatContext.resolveNumberComparisonOperandAt phase source)
              |>.toValidationArithmetic
        | _ => .error .groupState)

/-- Evaluate one checked amount at an exact repeatable environment. Nonrepeatable fields use the supplied scalar view, while expression fields resolve at their own model-certified scope. -/
def readAddressed (amount : CheckedTemporalShiftAmount model)
    (phase : Phase) (context : AddressedValidationEvaluationContext model) :
    Except CheckedAddressingError
      (Except NumericValidationUnavailable NumericArithmeticOutcome) :=
  match amount with
  | .literal value => pure (.ok (.value value .fixed))
  | .field source _ =>
      pure ((context.scalar.fields.resolveNumberComparisonOperandAt phase source)
        |>.toValidationArithmetic)
  | .expression checked _ =>
      checked.evalAddressedDirectNumbersAt phase context

end CheckedTemporalShiftAmount

/-- Static refusal while resolving one checked direct-Number temporal shift amount. -/
inductive TemporalShiftAmountElabError where
  | field (error : ResolveError)
  | fieldNotNumber (field : FieldId)
  | expression (error : NumericValidationElabError)
  | expressionNotDirectNumber
  | incoherentCore
  deriving Repr, DecidableEq

/-- Resolve one ordinary nonrepeatable Number field as a temporal shift amount. -/
def elaborateTemporalFieldShiftAmount
    (model : FlatModel) (amountField : FieldId) :
    Except TemporalShiftAmountElabError
      (CheckedTemporalShiftAmount model) := do
  let declaration ←
    model.resolveNonrepeatableDeclarationById amountField |>.mapError .field
  let source ← match declaration.toNumberField? with
    | some source => pure source
    | none => throw (.fieldNotNumber amountField)
  if hAdmitted :
      model.admitsTemporalShiftAmountSource source = true then
    pure (.field source hAdmitted)
  else
    throw .incoherentCore

/-- Resolve one checked same-group numeric operation and retain only the direct Number-field atom subset audited for temporal shifting. -/
def elaborateTemporalExpressionShiftAmount
    (model : FlatModel) (rowGroup : GroupPath)
    (surface : AuthoredNumericExpr SurfaceNumericAtom) :
    Except TemporalShiftAmountElabError
      (CheckedTemporalShiftAmount model) := do
  let checked ← elaborateNumericValidationExpression model rowGroup surface
    |>.mapError .expression
  if hDirect :
      NumericValidationExpression.usesOnlyDirectNumberFields
        checked.core = true then
    pure (.expression checked hDirect)
  else
    throw .expressionNotDirectNumber

/-- Resolve one checked numeric operation at a repeatable authoring group and retain only direct Number atoms for temporal shifting. -/
def elaborateRepeatableTemporalExpressionShiftAmount
    (model : FlatModel) (rowGroup : GroupPath)
    (surface : AuthoredNumericExpr SurfaceNumericAtom) (declaringGroup : GroupPath := rowGroup) :
    Except TemporalShiftAmountElabError
      (CheckedTemporalShiftAmount model) := do
  let checked ← elaborateRepeatableNumericValidationExpression model rowGroup surface declaringGroup
    |>.mapError .expression
  if hDirect :
      NumericValidationExpression.usesOnlyDirectNumberFields
        checked.core = true then
    pure (.expression checked hDirect)
  else
    throw .expressionNotDirectNumber

end A12Kernel
