module

public import A12Kernel.Elaboration.ComputationPredicate
public import A12Kernel.Elaboration.TemporalComparisonFieldIds
public import A12Kernel.Elaboration.TokenEntityFieldIds
public import A12Kernel.Elaboration.ValidationCondition.FieldIds
import all A12Kernel.Elaboration.ComputationPredicate
import all A12Kernel.Elaboration.ComputationOverlap
import all A12Kernel.Elaboration.ScalarFieldComparison
import all A12Kernel.Elaboration.DateRangePredicate
import all A12Kernel.Elaboration.KeyedEntityExtent

@[expose] public section

/-! # The fields a computation predicate lists

A guard whose predicate lists none made a plan test every model field and producer against its step, so
planning grew with the steps times the fields (scaling guard, 2026-11-29). A predicate lists its reads where
its sources list theirs, each filter's reads by the caller's per-filter list. -/

namespace A12Kernel

/-- The fields an overlap reads: its operands' and its filters', each filter's reads listed by `havingIds?`. -/
def CheckedComputationOverlap.fieldIdsWith? (source : CheckedComputationOverlap model)
    (havingIds? : CorrelatedHaving → Option (List FieldId)) : Option (List FieldId) :=
  (source.shape.operands.flatMap (fun operand => match operand with
    | .indexed selected _ => selected.fieldIds
    | .keyed selected _ => selected.fieldIds
    | operand => operand.expansionDeclarations.map (·.id)) ++ ·) <$>
    fieldIdsOfAll? havingIds? source.toValidation.filters

theorem CheckedComputationOverlap.referencesField_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {source : CheckedComputationOverlap model} {ids : List FieldId}
    (listed : source.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    source.referencesField field filterReads = ids.contains field := by
  unfold fieldIdsWith? at listed
  cases filtersListed : fieldIdsOfAll? havingIds? source.toValidation.filters with
  | none => simp [filtersListed] at listed
  | some filterIds =>
      simp only [filtersListed, Functor.map, Option.map_some, Option.some.injEq] at listed
      subst listed
      rw [referencesField, List.contains_append, any_eq_of_fieldIdsOfAll?_at field havingAgree filtersListed,
        ← any_contains_eq_flatMap]
      congr 1
      congr 1; funext operand
      cases operand with
      | indexed selected _ => exact selected.referencesField_eq_fieldIds field
      | keyed selected _ => exact selected.referencesField_eq_fieldIds field
      | _ => exact any_beq_eq_contains_map _ _ field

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
  | .tokenComparison source => source.fieldIdsWith? havingIds?
  | .selectedComparison source => source.fieldIdsWith? havingIds?
  | .valueList source | .scalarValueList _ source => source.fieldIdsWith? havingIds?
  | .uniqueness source => source.fieldIdsWith? havingIds?
  | .overlap source => source.fieldIdsWith? havingIds?
  | .fieldComparison source => some (source.fields.map (·.id))
  | .dateRangeComparison source => some source.toValidation.fieldIds
  | .keyedGroupPresence _ source _ => some source.fieldIds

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
  | tokenComparison source =>
      exact CheckedTokenComparison.referencesField_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | selectedComparison source =>
      exact CheckedFirstFilledComparison.referencesField_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | valueList source | scalarValueList _ source =>
      exact CheckedValueListCondition.referencesField_eq_fieldIdsWith listed field _ havingAgree
  | uniqueness source =>
      exact CheckedValuesNotUniqueCondition.referencesField_eq_fieldIdsWith listed field _ havingAgree
  | overlap source =>
      exact CheckedComputationOverlap.referencesField_eq_fieldIdsWith havingIds? listed field
        (fun having _ => filterReads having) havingAgree
  | fieldComparison source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact any_beq_eq_contains_map _ _ field
  | dateRangeComparison source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact source.toValidation.referencesField_eq_fieldIds field
  | keyedGroupPresence _ source _ =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact source.referencesField_eq_fieldIds field

/-- The fields the predicate reads, `referencesField`'s support, every filter read included. -/
def fieldIds? : CheckedComputationPredicate model → Option (List FieldId) :=
  fieldIdsWith? fun having => some having.fieldIds

theorem fieldIds?_agree : FieldIdsAgree (referencesField (model := model)) fieldIds? := fun _ _ listed field =>
  referencesWith_eq_fieldIdsWith _ listed field _ fun _ _ filterListed => by cases filterListed; rfl

/-- The producers the predicate requires, `requiresProducer`'s support, where its filters read no group; a
keyed group presence requires its members as their protection decides, so it lists none. -/
def producerIds? : CheckedComputationPredicate model → Option (List FieldId)
  | .keyedGroupPresence .. => none
  | predicate => predicate.fieldIdsWith? CorrelatedHaving.producerIds?

theorem requiresProducer_eq_producerIds {predicate : CheckedComputationPredicate model} {ids : List FieldId}
    (listed : predicate.producerIds? = some ids) (consumer producer : FieldId)
    (protectedGroup : ResolvedGroupReference → Bool) :
    predicate.requiresProducer consumer producer protectedGroup = ids.contains producer := by
  cases predicate
  case keyedGroupPresence => simp [producerIds?] at listed
  all_goals
    simp only [producerIds?] at listed
    exact referencesWith_eq_fieldIdsWith _ listed producer
      (fun having => having.requiresProducer consumer producer protectedGroup)
      fun having _ filterListed => having.requiresProducer_eq_producerIds filterListed consumer producer protectedGroup

/-- Fields that include every producer the predicate requires under any protection: a keyed group presence's
group members and index reads, the fields it reads, whether its protection requires them or not. -/
def producerCandidates? : CheckedComputationPredicate model → Option (List FieldId)
  | .keyedGroupPresence _ source _ => some source.fieldIds
  | predicate => predicate.producerIds?

theorem contains_of_requiresProducer {predicate : CheckedComputationPredicate model} {ids : List FieldId}
    (listed : predicate.producerCandidates? = some ids) (consumer producer : FieldId)
    (protectedGroup : ResolvedGroupReference → Bool)
    (required : predicate.requiresProducer consumer producer protectedGroup = true) : ids.contains producer = true := by
  cases predicate
  case keyedGroupPresence operator source kind =>
    simp only [producerCandidates?, Option.some.injEq] at listed; subst listed
    rw [← source.referencesField_eq_fieldIds]
    unfold CheckedKeyedEntityExtent.referencesField
    simp only [requiresProducer, Bool.or_eq_true] at required
    rw [Bool.or_eq_true]
    refine required.elim Or.inr fun grouped => Or.inl ?_
    have member := ComputationConditionOf.contains_of_requiresProducerWith (atomIds? := fun _ => none)
      (predicateIds? := fun _ => none) (fun _ _ unlisted => by cases unlisted) (fun source => nomatch source)
      (keyedGroupDependencyCondition operator source kind) rfl consumer producer protectedGroup grouped
    rw [← any_beq_eq_contains_map] at member
    exact member
  all_goals
    simp only [producerCandidates?] at listed
    exact (requiresProducer_eq_producerIds listed consumer producer protectedGroup).symm.trans required

end CheckedComputationPredicate

end A12Kernel
