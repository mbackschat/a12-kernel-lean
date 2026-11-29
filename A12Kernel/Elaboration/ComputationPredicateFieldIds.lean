module

public import A12Kernel.Elaboration.ComputationPredicate
public import A12Kernel.Elaboration.TemporalComparisonFieldIds
import all A12Kernel.Elaboration.ComputationPredicate

@[expose] public section

/-! # The fields a computation predicate lists

A guard whose predicate lists none made a plan test every model field and producer against its step, so
planning grew with the steps times the fields (scaling guard, 2026-11-29). A predicate lists its reads where
its sources list theirs, each filter's reads by the caller's per-filter list. -/

namespace A12Kernel

namespace CheckedComputationPredicate

/-- The fields the predicate reads, `referencesWith`'s support, its filters' reads listed by
`havingIds?`, for the predicates that list them. -/
def fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedComputationPredicate model → Option (List FieldId)
  | .fieldFill _ source => source.fieldIdsWith? havingIds?
  | .scalarNumberLiterals _ source _ => some [source.field.id]
  | .typeValidity _ source _ => some [source.source]
  | .pattern source => some source.source.fieldIds
  | .indexedPattern source => some source.selection.fieldIds
  | .indexedTypeValidity _ source _ => some source.selection.fieldIds
  | .indexedFieldPresence _ source => some source.fieldIds
  | .stringExpression source => some (source.left.fieldIds ++ source.right.fieldIds)
  | .dateValidity _ source => source.scalarCore.filteredIds? havingIds?
  | .temporal source => source.fieldIdsWith? havingIds?
  | _ => none

theorem referencesWith_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {predicate : CheckedComputationPredicate model} {ids : List FieldId}
    (listed : predicate.fieldIdsWith? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    predicate.referencesWith field filterReads = ids.contains field := by
  cases predicate with
  | fieldFill _ source =>
      exact source.referencesField_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | scalarNumberLiterals _ source _ | typeValidity _ source _ =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      simp [referencesWith, FieldId.beq_eq_decide_symm]
  | pattern source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact source.source.referencesField_eq_fieldIds field
  | indexedPattern source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact source.selection.referencesField_eq_fieldIds field
  | indexedTypeValidity _ source _ =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact source.selection.referencesField_eq_fieldIds field
  | indexedFieldPresence _ source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact source.referencesField_eq_fieldIds field
  | stringExpression source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact source.referencesField_eq_fieldIds field
  | dateValidity _ source =>
      exact ScalarTemporalExpression.referencesWith_eq_filteredIds listed field filterReads havingAgree
  | temporal source =>
      exact CheckedScalarTemporalComparison.referencesWith_eq_fieldIdsWith listed field filterReads havingAgree
  | _ => simp [fieldIdsWith?] at listed

/-- The fields the predicate reads, `referencesField`'s support, every filter read included. -/
def fieldIds? : CheckedComputationPredicate model → Option (List FieldId) :=
  fieldIdsWith? fun having => some having.fieldIds

theorem fieldIds?_agree : FieldIdsAgree (referencesField (model := model)) fieldIds? := fun _ _ listed field =>
  referencesWith_eq_fieldIdsWith _ listed field _ fun _ _ filterListed => by cases filterListed; rfl

/-- The producers the predicate requires, `requiresProducer`'s support, where its filters read no group. -/
def producerIds? : CheckedComputationPredicate model → Option (List FieldId) :=
  fieldIdsWith? CorrelatedHaving.producerIds?

theorem requiresProducer_eq_producerIds {predicate : CheckedComputationPredicate model} {ids : List FieldId}
    (listed : predicate.producerIds? = some ids) (consumer producer : FieldId)
    (protectedGroup : ResolvedGroupReference → Bool) :
    predicate.requiresProducer consumer producer protectedGroup = ids.contains producer := by
  have general := referencesWith_eq_fieldIdsWith _ listed producer
    (fun having => having.requiresProducer consumer producer protectedGroup)
    fun having _ filterListed => having.requiresProducer_eq_producerIds filterListed consumer producer protectedGroup
  cases predicate
  case keyedGroupPresence => simp [producerIds?, fieldIdsWith?] at listed
  all_goals exact general

end CheckedComputationPredicate

end A12Kernel
