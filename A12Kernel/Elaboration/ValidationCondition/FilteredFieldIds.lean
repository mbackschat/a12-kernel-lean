module

public import A12Kernel.Elaboration.FirstFilledComparison
public import A12Kernel.Elaboration.ValueListCondition
public import A12Kernel.Elaboration.ValuesNotUniqueCondition
public import A12Kernel.Elaboration.TokenEntityFieldIds
public import A12Kernel.Elaboration.TemporalExpression
import all A12Kernel.Elaboration.FirstFilledComparison
import all A12Kernel.Elaboration.ValueListCondition
import all A12Kernel.Elaboration.ValuesNotUniqueCondition
import all A12Kernel.Elaboration.TemporalExpression

public section

/-! # The fields a filtered condition lists, per filter list

A first-filled comparison, a value list and a uniqueness test read their filters as a caller asks: validation
every read, a computation guard's plan the producers. Each lists its reads with a filter's reads named by the
caller's per-filter list, so validation lists every read and a guard its producers from one listing; a guard
listing none made planning test every model field against its step (scaling guard, 2026-11-29). -/

namespace A12Kernel

variable {model : FlatModel}

namespace CheckedFirstFilledComparison

/-- The fields a first-filled comparison operand reads, each filter's reads listed by `havingIds?`. -/
def operandFieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedFirstFilledComparisonOperand model → Option (List FieldId)
  | .firstFilled source => source.source.fieldIdsWith? havingIds?
  | .field declaration _ => some [declaration.id]
  | .indexed source _ => some source.fieldIds
  | .boolean _ => some []
  | .temporal expression => expression.core.filteredIds? havingIds?
  | .extremum _ members _ => fieldIdsOfAll? (fun
      | .firstFilled source => source.source.fieldIdsWith? havingIds?
      | .temporal expression => expression.core.filteredIds? havingIds?) members

theorem operandReferencesField_eq_fieldIdsWith {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {operand : CheckedFirstFilledComparisonOperand model} {ids : List FieldId}
    (listed : operandFieldIdsWith? havingIds? operand = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    operand.referencesField field filterReads = ids.contains field := by
  cases operand with
  | firstFilled source => exact source.source.referencesField_eq_fieldIdsWith havingIds? listed field filterReads havingAgree
  | field declaration _ =>
      simp only [operandFieldIdsWith?, Option.some.injEq] at listed; subst listed; rfl
  | indexed source _ =>
      simp only [operandFieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact source.referencesField_eq_fieldIds field
  | boolean _ => simp only [operandFieldIdsWith?, Option.some.injEq] at listed; subst listed; rfl
  | temporal expression =>
      simp only [CheckedFirstFilledComparisonOperand.referencesField, CheckedScalarTemporalExpression.referencesWith]
      exact ScalarTemporalExpression.referencesWith_eq_filteredIds listed field _ havingAgree
  | extremum _ members _ =>
      refine any_eq_of_fieldIdsOfAll?_at field (fun member memberIds memberListed => ?_) listed
      cases member with
      | firstFilled source =>
          exact source.source.referencesField_eq_fieldIdsWith havingIds? memberListed field filterReads havingAgree
      | temporal expression =>
          simp only [CheckedFirstFilledExtremumMember.referencesField, CheckedScalarTemporalExpression.referencesWith]
          exact ScalarTemporalExpression.referencesWith_eq_filteredIds memberListed field _ havingAgree

/-- The fields a first-filled comparison reads, each filter's reads listed by `havingIds?`. -/
def fieldIdsWith? (comparison : CheckedFirstFilledComparison model)
    (havingIds? : CorrelatedHaving → Option (List FieldId)) : Option (List FieldId) := do
  pure ((← operandFieldIdsWith? havingIds? comparison.left) ++ (← operandFieldIdsWith? havingIds? comparison.right))

theorem referencesField_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {comparison : CheckedFirstFilledComparison model} {ids : List FieldId}
    (listed : comparison.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    comparison.referencesField field filterReads = ids.contains field := by
  unfold fieldIdsWith? at listed
  cases left : operandFieldIdsWith? havingIds? comparison.left with
  | none => simp [left] at listed
  | some leftIds =>
      cases right : operandFieldIdsWith? havingIds? comparison.right with
      | none => simp [left, right] at listed
      | some rightIds =>
          simp only [left, right, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at listed
          subst listed
          simp only [referencesField, List.contains_append]
          rw [operandReferencesField_eq_fieldIdsWith left field filterReads havingAgree,
            operandReferencesField_eq_fieldIdsWith right field filterReads havingAgree]

end CheckedFirstFilledComparison

namespace CheckedValueListCondition

/-- The fields a value-list condition reads, each filter's reads listed by `havingIds?`. -/
def fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedValueListCondition model → Option (List FieldId)
  | .number source => do pure ((← source.fields.fieldIdsWith? havingIds?) ++ (← source.values.fieldIdsWith? havingIds?))
  | .token source => do pure ((← source.fields.fieldIdsWith? havingIds?) ++ (← source.values.fieldIdsWith? havingIds?))
  | .literals source => source.fields.fieldIdsWith? havingIds?

theorem referencesField_eq_fieldIdsWith {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {source : CheckedValueListCondition model} {ids : List FieldId}
    (listed : source.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    source.referencesField field filterReads = ids.contains field := by
  cases source with
  | literals source =>
      exact CheckedTokenEntitySource.referencesField_eq_fieldIdsWith havingIds? listed field filterReads havingAgree
  | number source =>
      cases fieldsListed : source.fields.fieldIdsWith? havingIds? <;>
        cases valuesListed : source.values.fieldIdsWith? havingIds? <;>
        simp only [fieldIdsWith?, fieldsListed, valuesListed, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
          Option.pure_def, Option.some.injEq, reduceCtorEq] at listed
      subst listed
      simp only [referencesField, List.contains_append]
      rw [source.fields.referencesField_eq_fieldIdsWith havingIds? fieldsListed field filterReads havingAgree,
        source.values.referencesField_eq_fieldIdsWith havingIds? valuesListed field filterReads havingAgree]
  | token source =>
      cases fieldsListed : source.fields.fieldIdsWith? havingIds? <;>
        cases valuesListed : source.values.fieldIdsWith? havingIds? <;>
        simp only [fieldIdsWith?, fieldsListed, valuesListed, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
          Option.pure_def, Option.some.injEq, reduceCtorEq] at listed
      subst listed
      simp only [referencesField, List.contains_append]
      rw [CheckedTokenEntitySource.referencesField_eq_fieldIdsWith havingIds? fieldsListed field filterReads havingAgree,
        CheckedTokenEntitySource.referencesField_eq_fieldIdsWith havingIds? valuesListed field filterReads havingAgree]

end CheckedValueListCondition

namespace CheckedValuesNotUniqueCondition

/-- The fields a uniqueness condition reads, each filter's reads listed by `havingIds?`. -/
def fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedValuesNotUniqueCondition model → Option (List FieldId)
  | .number source => source.fieldIdsWith? havingIds?
  | .token source => source.source.fieldIdsWith? havingIds?
  | .temporal source => fieldIdsOfAll? (CheckedTemporalUniquenessOperand.fieldIdsWith? havingIds?) source.operands

theorem referencesField_eq_fieldIdsWith {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {source : CheckedValuesNotUniqueCondition model} {ids : List FieldId}
    (listed : source.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    source.referencesField field filterReads = ids.contains field := by
  cases source with
  | number source => exact source.referencesField_eq_fieldIdsWith havingIds? listed field filterReads havingAgree
  | token source =>
      exact CheckedTokenEntitySource.referencesField_eq_fieldIdsWith havingIds? listed field filterReads havingAgree
  | temporal source =>
      refine any_eq_of_fieldIdsOfAll?_at field (fun operand _ operandListed => ?_) listed
      rw [← CheckedTemporalUniquenessOperand.referencesField_eq_fieldIdsWith operandListed field filterReads havingAgree]
      cases operand <;> rfl

end CheckedValuesNotUniqueCondition

end A12Kernel
