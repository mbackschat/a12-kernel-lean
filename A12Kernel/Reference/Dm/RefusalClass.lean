module

public import A12Kernel.Reference.Dm.LowerCore
public import A12Kernel.Elaboration.FieldEntityAdmission
public import A12Kernel.Elaboration.NumberEntityList
public import A12Kernel.Elaboration.FieldFillList
public import A12Kernel.Elaboration.FilledFieldGroupCount
public import A12Kernel.Elaboration.NumericValidation.EntityComparison
public import A12Kernel.Elaboration.ValidationCondition.Assembly
public import A12Kernel.Elaboration.ValidationRule.AssemblyError
public import A12Kernel.Elaboration.NumericComputation.Table
public import A12Kernel.Elaboration.StringFirstFilledComputation
public import A12Kernel.Elaboration.AddressedEnumerationFirstFilledComputation
public import A12Kernel.Elaboration.StringExpression
public import A12Kernel.Elaboration.SuppressedEnumerationStringExpression
public import A12Kernel.Elaboration.SuppressedEnumerationFirstFilledComputation
public import A12Kernel.Elaboration.ScalarCopyComputation
public import A12Kernel.Elaboration.CustomFirstFilledComputation

@[expose] public section

/-! # The Kernel class of a reader refusal

The reader reports an elaboration error with the class its owning projection settles. A wrapping error
reports only the class of a wrapped cause that already has one: a resolver miss, a group operand or an
entity list's shape, each projected where the cause is defined and measured to draw the same class on
every carrier ([resolver checkpoint](../../../docs/sources/path-resolution-class-probes.md#src-resolver-failure-classes-every-carrier)).
Every other arm reports none, so a refusal never borrows a class its own carrier was not measured on.
-/

namespace A12Kernel.Dm

instance : StaticClassified ResolveError := ⟨ResolveError.diagnostic?⟩
instance : StaticClassified FlatRuleAssemblyError := ⟨FlatRuleAssemblyError.diagnostic?⟩
instance : StaticClassified FixedGroupReferenceError := ⟨FixedGroupReferenceError.diagnostic?⟩
instance : StaticClassified FieldEntityShapeElabError := ⟨FieldEntityShapeElabError.diagnostic?⟩

instance : StaticClassified NumericValidationElabError := ⟨fun
  | .resolve error => error.diagnostic?
  | .groupReference error => error.diagnostic?
  | _ => none⟩

instance : StaticClassified NumberEntityElabError := ⟨fun
  | .shape error => error.diagnostic?
  | _ => none⟩

instance : StaticClassified FilledFieldCountGroupElabError := ⟨fun
  | .shape error => error.diagnostic?
  | _ => none⟩

instance : StaticClassified FieldFillListElabError := ⟨fun
  | .shape error => error.diagnostic?
  | .group (.shape error) => error.diagnostic?
  | _ => none⟩

instance : StaticClassified EntityNumericComparisonElabError := ⟨fun
  | .ordinary (.resolve error) => error.diagnostic?
  | .ordinary (.groupReference error) => error.diagnostic?
  | .numberSource (.shape error) => error.diagnostic?
  | .fieldFillSource (.shape error) => error.diagnostic?
  | .fieldFillSource (.group (.shape error)) => error.diagnostic?
  | .productSource error => error.diagnostic?
  | .sumOfTermsSource error => error.diagnostic?
  | _ => none⟩

/-- A Number computation's refusal, through the table's own projection, which classes only causes
whose carrier was measured (`NumericComputationTableElabError.diagnostic?`). -/
instance : StaticClassified NumericComputationTableElabError := ⟨NumericComputationTableElabError.diagnostic?⟩

instance : StaticClassified StringFirstFilledComputationElabError :=
  ⟨StringFirstFilledComputationElabError.diagnostic?⟩
instance : StaticClassified EnumerationFirstFilledComputationElabError :=
  ⟨EnumerationFirstFilledComputationElabError.targetDiagnostic?⟩

/-- An Enumeration computation's source read reports its resolver class, as a Number computation's
does: a group, a raw String and a partial Date source each draw the class the Kernel reports for that
source into a Number target (rule-check rows `c12`, `c13`, `y2` and `y7` of the
[field-value-read grids](../../../evidence/kernel-30.8.1/captures/field-value-read-predictions/)). -/
instance : StaticClassified EnumerationComputationElabError := ⟨fun
  | .source (.resolve error) => error.diagnostic?
  | _ => none⟩

/-! A row target its own operation reads draws the calculated-field class on every row carrier, as
it does on a fixed target: a direct String, Enumeration, Date Range and stored-pair first-filled
self-read are rows `ua5`, `ua6`, `ua11`, `ua12` and `uf13`–`uf15` of the
[row-target batch](../../../evidence/kernel-30.8.1/captures/k22-static-s3-2026-10-24/). A category
self-read into a repeatable target is not among them and keeps no class. -/

instance : StaticClassified AddressedEnumerationComputationElabError := ⟨fun
  | .ordinary (.source (.resolve error)) => error.diagnostic?
  | .ordinary (.targetSelfReferenceAtDirectField _) => some .errorReferenceToCalculatedField
  | _ => none⟩

instance : StaticClassified SuppressedEnumerationStringExpressionElabError := ⟨fun
  | .target cause => StaticClassified.diagnostic? cause
  | .expression (.resolve error) => error.diagnostic?
  | .targetSelfReference _ => some .errorReferenceToCalculatedField
  | _ => none⟩

instance : StaticClassified SuppressedEnumerationFirstFilledElabError := ⟨fun
  | .target cause => StaticClassified.diagnostic? cause
  | .targetSelfReference _ => some .errorReferenceToCalculatedField
  | _ => none⟩

instance : StaticClassified AddressedEnumerationFirstFilledComputationElabError := ⟨fun
  | .source cause => cause.targetDiagnostic?
  | .targetSelfReferenceAtPlainRead _ => some .errorReferenceToCalculatedField
  | _ => none⟩

instance : StaticClassified RowStringExpressionElabError := ⟨fun
  | .expression (.resolve error) => error.diagnostic?
  | .selfReference => some .errorReferenceToCalculatedField
  | _ => none⟩

/-- A String or Custom target its operation reads, whose class the generated comparison does not
supply for a Custom target (row `vb10` of the
[fourth batch](../../../evidence/kernel-30.8.1/captures/k22-static-s4-2026-10-24/)). -/
instance : StaticClassified StringComputationElabError := ⟨fun
  | .targetSelfReference _ => some .errorReferenceToCalculatedField
  | _ => none⟩

/-- A Custom first-filled list naming its own fixed or repeatable target (rows `c14` and `c27` of the
[Custom first-filled batch](../../../evidence/kernel-30.8.1/captures/k22-static-s4-2026-10-24/custom-first-filled/)). -/
instance : StaticClassified CustomFirstFilledComputationElabError := ⟨fun
  | .targetSelfReference _ => some .errorReferenceToCalculatedField
  | _ => none⟩

instance : StaticClassified ScalarCopyElabError := ⟨fun
  | .targetReference => some .errorReferenceToCalculatedField
  | _ => none⟩

instance : StaticClassified ValidationConditionAssemblyError := ⟨fun
  | .fieldReference error => error.diagnostic?
  | .groupReference error => error.diagnostic?
  -- Raised only by the three quantifiers needing two operands (spec/02; semantic-index entry row
  -- `vAllGroupsFilledAlias`).
  | .groupListNeedsMultipleOperands => some .paramSizeInvalid2
  | _ => none⟩

end A12Kernel.Dm
