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

/-- The fields `referencesWith` reads, where both sides list theirs, each filter's reads listed by
`havingIds?` (`ScalarTemporalExpression.filteredIds?`); unlike `fieldIds`, it includes the fields a side's
sources read besides their values. A side listing none made full validation scan every field per block's
rule again (scaling guard, 2026-11-29). -/
def fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId))
    (comparison : CheckedScalarTemporalComparison model) : Option (List FieldId) := do
  pure ((← comparison.left.core.filteredIds? havingIds?) ++ (← comparison.right.core.filteredIds? havingIds?))

theorem referencesWith_eq_fieldIdsWith {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {comparison : CheckedScalarTemporalComparison model} {ids : List FieldId}
    (listed : comparison.fieldIdsWith? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    comparison.referencesWith field filterReads = ids.contains field := by
  unfold fieldIdsWith? at listed
  cases left : comparison.left.core.filteredIds? havingIds? with
  | none => simp [left, bind, Option.bind] at listed
  | some leftIds =>
      cases right : comparison.right.core.filteredIds? havingIds? with
      | none => simp [left, right, bind, Option.bind] at listed
      | some rightIds =>
          simp [left, right, bind, Option.bind, pure] at listed
          subst listed
          rw [referencesWith, List.contains_append]
          simp only [CheckedScalarTemporalExpression.referencesWith]
          rw [ScalarTemporalExpression.referencesWith_eq_filteredIds left field filterReads filterAgree,
            ScalarTemporalExpression.referencesWith_eq_filteredIds right field filterReads filterAgree]

/-- The fields `referencesField` reads, every filter's reads included, a group read's members among them. -/
def fieldIds? (comparison : CheckedScalarTemporalComparison model) : Option (List FieldId) :=
  comparison.fieldIdsWith? fun having => some having.fieldIds

theorem referencesField_eq_fieldIds {comparison : CheckedScalarTemporalComparison model} {ids : List FieldId}
    (listed : comparison.fieldIds? = some ids) (field : FieldId) :
    comparison.referencesField field = ids.contains field :=
  comparison.referencesWith_eq_fieldIdsWith listed field _ fun _ _ filterListed => by cases filterListed; rfl

end CheckedScalarTemporalComparison

end A12Kernel
