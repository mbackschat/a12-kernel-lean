module

public import A12Kernel.Elaboration.TokenEntityList
public import A12Kernel.Elaboration.TokenComparison
public import A12Kernel.Semantics.FieldIdsOf
import all A12Kernel.Elaboration.TokenEntityList
import all A12Kernel.Elaboration.SelectedTokenEntity
import all A12Kernel.Elaboration.TokenComparison

public section

/-! # The fields a token list lists

A token list's slots list their reads, a filtered star's filter through a caller's per-filter list, so a String
`FirstFilledValue` and a token count in a shift amount answer a plan's read and producer tests from one list
rather than one model field at a time (scaling guard, 2026-11-29). -/

namespace A12Kernel

variable {model : FlatModel}

/-- The fields a token slot reads whatever its filter reads, unless it is a filtered star. -/
def CheckedTokenEntityOperand.unfilteredFieldIds? : CheckedTokenEntityOperand model → Option (List FieldId)
  | .field source => some [source.operand.field.id]
  | .selected source => some (selectionFieldIds source.source)
  | .star source => if source.filter.isNone then some [source.operand.field.id] else none
  | .group source => some (source.slots.map (·.declaration.id))

theorem CheckedTokenEntityOperand.referencesField_eq_unfilteredFieldIds {operand : CheckedTokenEntityOperand model}
    {ids : List FieldId} (listed : operand.unfilteredFieldIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool) : operand.referencesField field filterReads = ids.contains field := by
  cases operand with
  | field source =>
      simp only [unfilteredFieldIds?, Option.some.injEq] at listed; subst listed
      simp [referencesField, FieldId.beq_eq_decide_symm]
  | selected source =>
      simp only [unfilteredFieldIds?, Option.some.injEq] at listed; subst listed
      exact referencesField_eq_selectionFieldIds source.source field
  | star source =>
      simp only [unfilteredFieldIds?] at listed
      cases filtered : source.filter with
      | none =>
          simp only [filtered, Option.isNone_none, ↓reduceIte, Option.some.injEq] at listed; subst listed
          simp [referencesField, filtered, FieldId.beq_eq_decide_symm]
      | some _ => simp [filtered] at listed
  | group source =>
      simp only [unfilteredFieldIds?, Option.some.injEq] at listed; subst listed
      simp only [referencesField, CheckedTokenEntityGroup.referencesField]
      exact any_beq_eq_contains_map _ _ field

/-- The fields a token list reads whatever its filters read, where no slot is a filtered star. -/
def CheckedTokenEntitySource.unfilteredFieldIds? (source : CheckedTokenEntitySource model) : Option (List FieldId) :=
  fieldIdsOfAll? CheckedTokenEntityOperand.unfilteredFieldIds? source.operands

theorem CheckedTokenEntitySource.referencesField_eq_unfilteredFieldIds {source : CheckedTokenEntitySource model}
    {ids : List FieldId} (listed : source.unfilteredFieldIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool) : source.referencesField field filterReads = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field
    (fun _ _ operandListed => CheckedTokenEntityOperand.referencesField_eq_unfilteredFieldIds operandListed field
      filterReads) listed

/-- The fields a token slot reads, a filtered star's filter reads listed by `havingIds?`. -/
def CheckedTokenEntityOperand.fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedTokenEntityOperand model → Option (List FieldId)
  | .star source => match source.filter with
    | none => some [source.operand.field.id]
    | some having => (source.operand.field.id :: ·) <$> havingIds? having.condition
  | operand => operand.unfilteredFieldIds?

theorem CheckedTokenEntityOperand.referencesField_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {operand : CheckedTokenEntityOperand model} {ids : List FieldId} (listed : operand.fieldIdsWith? havingIds? = some ids)
    (field : FieldId) (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    operand.referencesField field filterReads = ids.contains field := by
  cases operand
  case star source =>
    simp only [fieldIdsWith?] at listed
    cases filtered : source.filter with
    | none =>
        simp only [filtered, Option.some.injEq] at listed; subst listed
        simp [referencesField, filtered, FieldId.beq_eq_decide_symm]
    | some having =>
        simp only [filtered] at listed
        cases filterIds : havingIds? having.condition with
        | none => simp [filterIds] at listed
        | some filterListed =>
            simp only [filterIds, Option.map_some, Option.some.injEq, Functor.map] at listed
            subst listed
            simp only [referencesField, filtered, havingAgree _ _ filterIds, List.contains_cons]
            simp [FieldId.beq_eq_decide_symm, eq_comm]
  all_goals exact referencesField_eq_unfilteredFieldIds (by simpa only [fieldIdsWith?] using listed) field filterReads

/-- The fields a token list reads, its filters' reads listed by `havingIds?`. -/
def CheckedTokenEntitySource.fieldIdsWith? (source : CheckedTokenEntitySource model)
    (havingIds? : CorrelatedHaving → Option (List FieldId)) : Option (List FieldId) :=
  fieldIdsOfAll? (CheckedTokenEntityOperand.fieldIdsWith? havingIds?) source.operands

theorem CheckedTokenEntitySource.referencesField_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {source : CheckedTokenEntitySource model} {ids : List FieldId} (listed : source.fieldIdsWith? havingIds? = some ids)
    (field : FieldId) (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    source.referencesField field filterReads = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field
    (fun _ _ operandListed => CheckedTokenEntityOperand.referencesField_eq_fieldIdsWith havingIds? operandListed field
      filterReads havingAgree) listed

/-- The fields a token comparison reads: its direct fields and its sources' reads, each filter's reads listed by
`havingIds?`. -/
def CheckedTokenComparison.fieldIdsWith? (comparison : CheckedTokenComparison model)
    (havingIds? : CorrelatedHaving → Option (List FieldId)) : Option (List FieldId) :=
  (((comparison.left.fields ++ comparison.right.fields).map (·.declaration.id)) ++ ·) <$>
    fieldIdsOfAll? (CheckedTokenEntitySource.fieldIdsWith? · havingIds?) comparison.sources

theorem CheckedTokenComparison.referencesField_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {comparison : CheckedTokenComparison model} {ids : List FieldId}
    (listed : comparison.fieldIdsWith? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    comparison.referencesField field filterReads = ids.contains field := by
  unfold fieldIdsWith? at listed
  cases sourcesListed : fieldIdsOfAll? (CheckedTokenEntitySource.fieldIdsWith? · havingIds?) comparison.sources with
  | none => simp [sourcesListed] at listed
  | some sourceIds =>
      simp only [sourcesListed, Functor.map, Option.map_some, Option.some.injEq] at listed
      subst listed
      simp only [CheckedTokenComparison.referencesField, List.contains_append]
      rw [any_beq_eq_contains_map _ (fun field : CheckedTokenField model => field.declaration.id) field,
        any_eq_of_fieldIdsOfAll?_at field (fun _ _ sourceListed =>
          CheckedTokenEntitySource.referencesField_eq_fieldIdsWith havingIds? sourceListed field filterReads havingAgree)
          sourcesListed]

end A12Kernel
