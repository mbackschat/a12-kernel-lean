module

public import A12Kernel.Elaboration.TemporalExpression
import all A12Kernel.Elaboration.TemporalExpression

public section

/-! # The fields a temporal comparison lists

Full validation counts each rule's roots per document, scanning every model field for a rule whose leaves do
not list their reads; a generated temporal comparison per block made validation grow with the rules times the
fields (scaling guard, 2026-11-28). A comparison lists its reads where both sides' sources list theirs. -/

namespace A12Kernel

namespace CheckedScalarTemporalComparison

variable {model : FlatModel}

/-- The fields `referencesWith` reads whatever the filters read, where both sides list theirs; unlike
`fieldIds`, it includes the fields a side's sources read besides their values. -/
def fieldIds? (comparison : CheckedScalarTemporalComparison model) : Option (List FieldId) := do
  pure ((← comparison.left.fieldIds?) ++ (← comparison.right.fieldIds?))

theorem referencesWith_eq_fieldIds {comparison : CheckedScalarTemporalComparison model} {ids : List FieldId}
    (listed : comparison.fieldIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    comparison.referencesWith field filterReads = ids.contains field := by
  unfold fieldIds? at listed
  cases left : comparison.left.fieldIds? with
  | none => simp [left, bind, Option.bind] at listed
  | some leftIds =>
      cases right : comparison.right.fieldIds? with
      | none => simp [left, right, bind, Option.bind] at listed
      | some rightIds =>
          simp [left, right, bind, Option.bind, pure] at listed
          subst listed
          rw [referencesWith, List.contains_append,
            CheckedScalarTemporalExpression.referencesWith_eq_fieldIds left,
            CheckedScalarTemporalExpression.referencesWith_eq_fieldIds right]

theorem referencesField_eq_fieldIds {comparison : CheckedScalarTemporalComparison model} {ids : List FieldId}
    (listed : comparison.fieldIds? = some ids) (field : FieldId) :
    comparison.referencesField field = ids.contains field :=
  comparison.referencesWith_eq_fieldIds listed field _

end CheckedScalarTemporalComparison

end A12Kernel
