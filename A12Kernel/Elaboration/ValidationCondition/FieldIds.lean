module

public import A12Kernel.Elaboration.ValidationCondition.Core
public import A12Kernel.Elaboration.Flat.FieldsAmong
public import A12Kernel.Semantics.FieldIdsOf
public import A12Kernel.Elaboration.TemporalComparisonFieldIds
public import A12Kernel.Elaboration.TokenEntityFieldIds
public import A12Kernel.Elaboration.ValidationCondition.FilteredFieldIds
import all A12Kernel.Elaboration.ValidationCondition.Core
import all A12Kernel.Elaboration.StringExpression
import all A12Kernel.Elaboration.TokenEntityList
import all A12Kernel.Elaboration.TokenEntityGroup
import all A12Kernel.Elaboration.TokenComparison
import all A12Kernel.Elaboration.FirstFilledComparison
import all A12Kernel.Elaboration.SelectedTokenEntity
import all A12Kernel.Elaboration.TemporalValuesNotUnique
import all A12Kernel.Elaboration.ValuesNotUniqueCondition
import all A12Kernel.Elaboration.ValueListCondition
import all A12Kernel.Elaboration.IteratedDateRangeCondition
import all A12Kernel.Elaboration.SumOfTerms.Core
import all A12Kernel.Elaboration.NumericAggregate.Products
import all A12Kernel.Elaboration.StarGroup
import all A12Kernel.Elaboration.IndexedStringNumeric
import all A12Kernel.Elaboration.TokenValueCount
import all A12Kernel.Elaboration.NumericValidation.Ordered
import all A12Kernel.Elaboration.TemporalNumericExpression

@[expose] public section

/-! # The fields a validation condition reads, listed

Full validation asks per rule and per document whether the rule's condition reads more than one root,
and an addressed flat leaf asks which of its fields are repeatable and which it reads in its row; each
tested every field of the model against the condition, which grew validation with the model's size
squared (scaling guard, 2026-11-16). `ValidationCondition.fieldIds?` lists the fields a condition reads
where every leaf's family lists its own, `none` otherwise, and the fast forms below read the listed
fields from the model's tables, falling back to the scan only on `none`; each `@[csimp]` theorem makes the
fast form the compiled one while proofs keep the scan ([LF228](../../../docs/LEAN-FINDINGS.md)). -/

namespace A12Kernel

/-- The fields a group reference reads, those of its subtree, found through the model's tables; a field whose
id the model does not declare uniquely is no read (`referencesField`). -/
def ResolvedGroupReference.fieldIds (reference : ResolvedGroupReference) (model : FlatModel) : List FieldId :=
  ((model.subtreeFieldsAt reference.path).map (·.id)).filter (reference.referencesField model)

private theorem lookupUniqueId_mem {model : FlatModel} {id : FieldId} {declaration : FlatFieldDecl}
    (found : model.lookupUniqueId id = .ok declaration) : declaration ∈ model.fields ∧ declaration.id = id := by
  unfold FlatModel.lookupUniqueId at found
  split at found
  · cases found
  · next only =>
      cases found
      have member : declaration ∈ model.fields.filter (·.id == id) := by rw [only]; exact List.mem_singleton_self _
      rw [List.mem_filter, beq_iff_eq] at member
      exact member
  · cases found

theorem ResolvedGroupReference.referencesField_eq_fieldIds (reference : ResolvedGroupReference) (model : FlatModel)
    (field : FieldId) : reference.referencesField model field = (reference.fieldIds model).contains field := by
  unfold fieldIds
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter, List.mem_map, FlatModel.subtreeFieldsAt_eq]
  constructor
  · intro reads
    refine ⟨?_, reads⟩
    unfold referencesField at reads
    split at reads
    · next declaration found =>
        obtain ⟨member, same⟩ := lookupUniqueId_mem found
        exact ⟨declaration, List.mem_filter.mpr ⟨member, reads⟩, same⟩
    · cases reads
  · exact fun ⟨_, reads⟩ => reads

/-- The fields a numeric validation atom reads, a group count's subtrees listed through the model's tables. -/
def NumericValidationAtom.fieldIdsIn? (model : FlatModel) : NumericValidationAtom → Option (List FieldId)
  | .filledGroupCount groups => some (groups.flatMap (·.fieldIds model))
  | atom => atom.fieldIds?

theorem NumericValidationAtom.fieldIdsIn?_agree (model : FlatModel) :
    FieldIdsAgree (NumericValidationAtom.referencesField model) (NumericValidationAtom.fieldIdsIn? model) := by
  intro atom ids listed field
  cases atom
  case filledGroupCount groups =>
    simp only [fieldIdsIn?, Option.some.injEq] at listed; subst listed
    simp only [referencesField, ResolvedGroupReference.referencesField_eq_fieldIds]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.contains_iff_mem, List.mem_flatMap]
  all_goals simp only [fieldIdsIn?] at listed; exact NumericValidationAtom.fieldIds?_agree model _ ids listed field

/-- The fields a token slot reads, every filter read included. -/
def CheckedTokenEntityOperand.fieldIds? : CheckedTokenEntityOperand model → Option (List FieldId) :=
  CheckedTokenEntityOperand.fieldIdsWith? fun having => some having.fieldIds

theorem CheckedTokenEntityOperand.fieldIds?_agree :
    FieldIdsAgree (fun (operand : CheckedTokenEntityOperand model) field => operand.referencesField field)
      CheckedTokenEntityOperand.fieldIds? := fun _ _ listed field =>
  CheckedTokenEntityOperand.referencesField_eq_fieldIdsWith _ listed field _ fun _ _ filterListed => by
    cases filterListed; rfl

/-- The fields a token list reads, when every slot lists its own. -/
def CheckedTokenEntitySource.fieldIds? (source : CheckedTokenEntitySource model) : Option (List FieldId) :=
  source.fieldIdsWith? fun having => some having.fieldIds

theorem CheckedTokenEntitySource.fieldIds?_agree :
    FieldIdsAgree (fun (source : CheckedTokenEntitySource model) field => source.referencesField field)
      CheckedTokenEntitySource.fieldIds? := fun _ _ listed field =>
  CheckedTokenEntitySource.referencesField_eq_fieldIdsWith _ listed field _ fun _ _ filterListed => by
    cases filterListed; rfl

theorem CheckedTokenEntitySource.referencesField_eq_fieldIds {source : CheckedTokenEntitySource model}
    {ids : List FieldId} (listed : source.fieldIds? = some ids) (field : FieldId) :
    source.referencesField field = ids.contains field :=
  CheckedTokenEntitySource.fieldIds?_agree source ids listed field

/-- The fields a token comparison reads: its direct fields and its sources' reads. -/
def CheckedTokenComparison.fieldIds? (comparison : CheckedTokenComparison model) : Option (List FieldId) :=
  comparison.fieldIdsWith? fun having => some having.fieldIds

theorem CheckedTokenComparison.fieldIds?_agree :
    FieldIdsAgree (fun (comparison : CheckedTokenComparison model) field => comparison.referencesField field)
      CheckedTokenComparison.fieldIds? := fun _ _ listed field =>
  CheckedTokenComparison.referencesField_eq_fieldIdsWith _ listed field _ fun _ _ filterListed => by
    cases filterListed; rfl

/-- The fields a group-list operand reads: a group's or starred group's whole subtree, a field or keyed read's own. -/
def ResolvedGroupListOperand.fieldIds (operand : ResolvedGroupListOperand model) : List FieldId :=
  match operand with
  | .indexed source => source.fieldIds
  | .keyed source => source.fieldIds
  | .field declaration => [declaration.id]
  | .group reference => reference.fieldIds model
  | .starredGroup source => ({ path := source.group.path, origin := .path } : ResolvedGroupReference).fieldIds model
  | .starredGroupPresence source => ({ path := source.groupPath, origin := .path } : ResolvedGroupReference).fieldIds model

theorem ResolvedGroupListOperand.referencesField_eq_fieldIds (operand : ResolvedGroupListOperand model)
    (field : FieldId) : operand.referencesField field = operand.fieldIds.contains field := by
  cases operand with
  | indexed source => exact source.referencesField_eq_fieldIds field
  | keyed source => exact source.referencesField_eq_fieldIds field
  | field declaration =>
      simp only [referencesField, fieldIds, List.contains_cons, List.contains_nil, Bool.or_false]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
  | group reference => exact reference.referencesField_eq_fieldIds model field
  | starredGroup source =>
      exact ResolvedGroupReference.referencesField_eq_fieldIds { path := source.group.path, origin := .path } model field
  | starredGroupPresence source =>
      exact ResolvedGroupReference.referencesField_eq_fieldIds { path := source.groupPath, origin := .path } model field

namespace CheckedFirstFilledComparison

/-- The fields a first-filled comparison reads, every filter read included. -/
def fieldIds? (comparison : CheckedFirstFilledComparison model) : Option (List FieldId) :=
  comparison.fieldIdsWith? fun having => some having.fieldIds

theorem fieldIds?_agree :
    FieldIdsAgree (fun (comparison : CheckedFirstFilledComparison model) field => comparison.referencesField field)
      CheckedFirstFilledComparison.fieldIds? := fun _ _ listed field =>
  referencesField_eq_fieldIdsWith _ listed field _ fun _ _ filterListed => by cases filterListed; rfl

end CheckedFirstFilledComparison

namespace CheckedValuesNotUniqueCondition

/-- The fields a uniqueness condition reads, every filter read included. -/
def fieldIds? (source : CheckedValuesNotUniqueCondition model) : Option (List FieldId) :=
  source.fieldIdsWith? fun having => some having.fieldIds

theorem fieldIds?_agree :
    FieldIdsAgree (fun (source : CheckedValuesNotUniqueCondition model) field => source.referencesField field) fieldIds? :=
  fun _ _ listed field => referencesField_eq_fieldIdsWith listed field _ fun _ _ filterListed => by cases filterListed; rfl

end CheckedValuesNotUniqueCondition

namespace CheckedValueListCondition

/-- The fields a value-list condition reads, every filter read included. -/
def fieldIds? (source : CheckedValueListCondition model) : Option (List FieldId) :=
  source.fieldIdsWith? fun having => some having.fieldIds

theorem fieldIds?_agree :
    FieldIdsAgree (fun (source : CheckedValueListCondition model) field => source.referencesField field) fieldIds? :=
  fun _ _ listed field => referencesField_eq_fieldIdsWith listed field _ fun _ _ filterListed => by cases filterListed; rfl

end CheckedValueListCondition

/-- The fields a `SumOfTerms` operand reads: its group's subtree, its term's and, listed by `havingIds?`, its
filter's. -/
def CheckedSumOfTerms.fieldIdsWith? (checked : CheckedSumOfTerms model)
    (havingIds? : CorrelatedHaving → Option (List FieldId)) : Option (List FieldId) :=
  ((model.groupSubtreeFields checked.source.group.path).map (·.id) ++
      checked.term.atoms.flatMap (fun atom => atom.fieldOrigins.map Prod.snd) ++ ·) <$>
    optionFieldIdsWith? (havingIds? ·.condition) checked.filter

theorem CheckedSumOfTerms.referencesWith_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {checked : CheckedSumOfTerms model} {ids : List FieldId} (listed : checked.fieldIdsWith? havingIds? = some ids)
    (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    checked.referencesWith field filterReads = ids.contains field := by
  unfold fieldIdsWith? at listed
  cases filterListed : optionFieldIdsWith? (havingIds? ·.condition) checked.filter with
  | none => simp [filterListed] at listed
  | some filterIds =>
      simp only [filterListed, Functor.map, Option.map_some, Option.some.injEq] at listed
      subst listed
      rw [referencesWith, termReadsField, AuthoredNumericExpr.anyAtom_eq_any_atoms, List.contains_append,
        List.contains_append, any_beq_eq_contains_map,
        any_eq_optionFieldIdsWith_at field (fun having _ listed => havingAgree _ _ listed) filterListed,
        ← any_contains_eq_flatMap]
      congr 2
      congr 1; funext atom
      exact any_beq_eq_contains_map _ _ field

/-- The fields a product aggregate reads: both factors' fields, or both keyed selections' reads. -/
def CheckedNumericProductAggregate.fieldIds : CheckedNumericProductAggregate model → List FieldId
  | .row source => [source.left.field.id, source.right.field.id]
  | .selected source => source.left.source.fieldIds ++ source.right.source.fieldIds

theorem CheckedNumericProductAggregate.referencesField_eq_fieldIds (source : CheckedNumericProductAggregate model)
    (field : FieldId) : source.referencesField field = source.fieldIds.contains field := by
  cases source with
  | row source => simp [referencesField, fieldIds, FieldId.beq_eq_decide_symm]
  | selected source =>
      simp only [referencesField, fieldIds, List.contains_append, CheckedKeyedEntityExtent.referencesField_eq_fieldIds]

/-- The fields a group-count operand reads: its group's subtree, as a reference to that group reads it. -/
def CheckedGroupCountOperand.fieldIds (operand : CheckedGroupCountOperand model) (model' : FlatModel) : List FieldId :=
  ({ path := operand.groupPath, origin := .path } : ResolvedGroupReference).fieldIds model'

theorem CheckedGroupCountOperand.referencesField_eq_fieldIds (operand : CheckedGroupCountOperand model)
    (model' : FlatModel) (field : FieldId) :
    operand.referencesField model' field = (operand.fieldIds model').contains field := by
  rw [fieldIds, ← ResolvedGroupReference.referencesField_eq_fieldIds]
  cases operand <;> rfl

/-- The fields an ordered numeric validation atom reads, every filter read included; an ordinary atom lists a
group count's subtrees through the model's tables. -/
def OrderedNumericValidationAtom.fieldIds? : OrderedNumericValidationAtom model → Option (List FieldId)
  | .ordinary source => source.fieldIdsIn? model
  | .indexed source => some source.toCheckedSemanticIndexSource.fieldIds
  | .firstFilled source | .valueCount _ source | .aggregate _ source => source.fieldIds?
  | .filledFieldCount source => source.fieldIds?
  | .tokenDistinctCount source => source.fieldIds?
  | .indexedString source => some source.selection.fieldIds
  | .temporalExpression source => source.fieldIdsWith? fun having => some having.fieldIds
  | .tokenValueCount source => source.source.fieldIds?
  | .booleanValueCount source => source.fieldIdsWith? fun having => some having.fieldIds
  | .sumOfProducts source => some source.fieldIds
  | .sumOfTerms source => source.fieldIdsWith? fun having => some having.fieldIds
  | .filledGroupCountMixed operands => some (operands.flatMap (·.fieldIds model))
  | .temporalDistinctCount run => run.source.fieldIdsWith? fun having => some having.fieldIds

theorem OrderedNumericValidationAtom.fieldIds?_agree :
    FieldIdsAgree (OrderedNumericValidationAtom.referencesField (model := model))
      OrderedNumericValidationAtom.fieldIds? := by
  intro atom ids listed field
  cases atom <;> simp only [fieldIds?, reduceCtorEq] at listed <;> simp only [referencesField]
  case ordinary source => exact NumericValidationAtom.fieldIdsIn?_agree model source ids listed field
  case indexed source =>
    simp only [Option.some.injEq] at listed; subst listed
    exact source.toCheckedSemanticIndexSource.referencesField_eq_fieldIds field
  case tokenDistinctCount source => exact CheckedTokenEntitySource.referencesField_eq_fieldIds listed field
  case firstFilled source | valueCount source | aggregate source =>
    exact source.referencesField_eq_fieldIds listed field _ fun _ => rfl
  case filledFieldCount source => exact source.referencesField_eq_fieldIds listed field _ fun _ => rfl
  case indexedString source =>
    simp only [Option.some.injEq] at listed; subst listed
    exact source.selection.referencesField_eq_fieldIds field
  case temporalExpression source =>
    exact source.referencesWith_eq_fieldIdsWith _ listed field (·.referencesField field)
      fun _ _ filterListed => by cases filterListed; rfl
  case tokenValueCount source => exact CheckedTokenEntitySource.referencesField_eq_fieldIds listed field
  case booleanValueCount source =>
    exact CheckedBooleanValueCountSource.referencesField_eq_fieldIdsWith _ listed field _
      fun _ _ filterListed => by cases filterListed; rfl
  case sumOfProducts source =>
    simp only [Option.some.injEq] at listed; subst listed
    exact source.referencesField_eq_fieldIds field
  case sumOfTerms source =>
    exact source.referencesWith_eq_fieldIdsWith _ listed field (·.referencesField field)
      fun _ _ filterListed => by cases filterListed; rfl
  case filledGroupCountMixed operands =>
    simp only [Option.some.injEq] at listed; subst listed
    simp only [CheckedGroupCountOperand.referencesField_eq_fieldIds]
    exact any_contains_eq_flatMap _ _ field
  case temporalDistinctCount run =>
    exact CheckedTemporalDistinctCountSource.referencesField_eq_fieldIdsWith _ listed field _
      fun _ _ filterListed => by cases filterListed; rfl

/-- The fields an iterated date-range condition reads: its operands', an overlap's expansions included, its
filters' and its constructed endpoints'. -/
def IteratedDateRangeCondition.fieldIds (condition : IteratedDateRangeCondition model) : List FieldId :=
  (match condition.overlapShape? with
    | some shape => shape.operands.flatMap fun
        | .indexed source _ => source.fieldIds
        | .keyed source _ => source.fieldIds
        | operand => operand.expansionDeclarations.map (·.id)
    | none => condition.operandDeclarations.map (·.id)) ++
    condition.filters.flatMap (·.fieldIds) ++ condition.constructionEndpoints.flatMap (·.fieldIds)

theorem IteratedDateRangeCondition.referencesField_eq_fieldIds (condition : IteratedDateRangeCondition model)
    (field : FieldId) : condition.referencesField field = condition.fieldIds.contains field := by
  unfold referencesField fieldIds
  simp only [List.contains_append, CorrelatedHaving.referencesField, CheckedDateRangeEndpoint.referencesField_eq_fieldIds,
    any_contains_eq_flatMap]
  congr 2
  cases condition.overlapShape? with
  | none => exact any_beq_eq_contains_map _ _ field
  | some shape =>
      simp only
      rw [← any_contains_eq_flatMap]
      congr 1; funext operand
      cases operand with
      | indexed source _ => exact source.referencesField_eq_fieldIds field
      | keyed source _ => exact source.referencesField_eq_fieldIds field
      | _ => exact any_beq_eq_contains_map _ _ field

/-- The fields a `RepetitionNotUnique` source reads: its keys, and for an authored `@From` reference every field
under its group. -/
def CheckedRepetitionNotUniqueSource.fieldIds? (source : CheckedRepetitionNotUniqueSource model) :
    Option (List FieldId) :=
  match source.referenceOrigin with
  | .inferredDefault => some (source.keys.map (·.fieldId))
  | .authoredFrom => some (source.keys.map (·.fieldId) ++
      ({ path := source.referenceGroup.path, origin := .path } : ResolvedGroupReference).fieldIds model)

theorem CheckedRepetitionNotUniqueSource.referencesField_eq_fieldIds
    {source : CheckedRepetitionNotUniqueSource model} {ids : List FieldId} (listed : source.fieldIds? = some ids)
    (field : FieldId) : source.referencesField field = ids.contains field := by
  unfold fieldIds? at listed
  unfold referencesField
  split at listed
  · next origin =>
      simp only [Option.some.injEq] at listed
      subst listed
      simp only [origin, Bool.or_false]
      exact any_beq_eq_contains_map _ _ field
  · next origin =>
      simp only [Option.some.injEq] at listed
      subst listed
      simp only [origin, List.contains_append]
      rw [any_beq_eq_contains_map _ _ field, ResolvedGroupReference.referencesField_eq_fieldIds]

namespace ValidationConditionLeaf

/-- The fields the leaf reads, when its family's sources list theirs. -/
def fieldIds? : ValidationConditionLeaf model → Option (List FieldId)
  | .customCondition _ => some []
  | .constructedDateValidity _ source => some source.scalarFieldIds
  | .flat condition => some condition.referencedFields
  | .stringExpression comparison =>
      some ((comparison.left.declarations ++ comparison.right.declarations).map (·.id))
  | .repeatableFieldPresence _ declaration => some [declaration.id]
  | .guardedRootCurrentRepetition guard _ _ | .guardedRepeatableCurrentRepetition guard _ _ => some [guard.id]
  | .customFieldValidity leaf => some [leaf.operand.source]
  | .stringPattern leaf => some [leaf.condition.field.id]
  | .fieldFill _ source => source.fieldIds?
  | .numeric _ comparison =>
      fieldIdsOfAll? (NumericValidationAtom.fieldIdsIn? model) (comparison.left.atoms ++ comparison.right.atoms)
  | .orderedNumeric _ comparison =>
      fieldIdsOfAll? OrderedNumericValidationAtom.fieldIds? (comparison.left.atoms ++ comparison.right.atoms)
  | .scalarTemporal comparison => comparison.fieldIds?
  | .indexedCustomFieldValidity leaf => some leaf.source.selection.fieldIds
  | .indexedStringPattern leaf => some leaf.selection.fieldIds
  | .repetitionNotUnique source => source.fieldIds?
  | .groupPresence _ reference => some (reference.fieldIds model)
  | .tokenComparison comparison => comparison.fieldIds?
  | .firstFilledComparison comparison => comparison.fieldIds?
  | .groupList _ operands => some (operands.flatMap (·.fieldIds))
  | .keyedGroupPresence _ source => some source.fieldIds
  | .indexedFieldPresence _ source => some source.fieldIds
  | .valuesNotUnique source => source.fieldIds?
  | .valueList source => source.fieldIds?
  | .iteratedDateRange condition => some condition.fieldIds

theorem fieldIds?_agree : FieldIdsAgree (referencesField (model := model)) fieldIds? := by
  intro leaf ids listed field
  cases leaf <;> simp only [fieldIds?, Option.some.injEq] at listed
  case fieldFill source =>
    exact source.referencesField_eq_fieldIds listed field _ fun _ => rfl
  case numeric comparison =>
    simp only [referencesField, NumericComparison.referencesField, AuthoredNumericExpr.anyAtom_eq_any_atoms,
      ← List.any_append]
    exact any_eq_of_fieldIdsOfAll? (NumericValidationAtom.fieldIdsIn?_agree model) listed field
  case orderedNumeric comparison =>
    simp only [referencesField, OrderedNumericComparison.referencesField,
      AuthoredNumericExpr.anyAtom_eq_any_atoms, ← List.any_append]
    exact any_eq_of_fieldIdsOfAll? OrderedNumericValidationAtom.fieldIds?_agree listed field
  case scalarTemporal comparison => exact comparison.referencesField_eq_fieldIds listed field
  case repetitionNotUnique source => exact source.referencesField_eq_fieldIds listed field
  case tokenComparison comparison => exact CheckedTokenComparison.fieldIds?_agree comparison ids listed field
  case groupPresence reference => subst listed; exact reference.referencesField_eq_fieldIds model field
  case firstFilledComparison comparison =>
    exact CheckedFirstFilledComparison.fieldIds?_agree comparison ids listed field
  case groupList operands =>
    subst listed
    simp only [referencesField, ResolvedGroupListOperand.referencesField_eq_fieldIds]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.contains_iff_mem, List.mem_flatMap]
  case keyedGroupPresence source => subst listed; exact source.referencesField_eq_fieldIds field
  case indexedFieldPresence source => subst listed; exact source.referencesField_eq_fieldIds field
  case valuesNotUnique source => exact CheckedValuesNotUniqueCondition.fieldIds?_agree source ids listed field
  case valueList source => exact CheckedValueListCondition.fieldIds?_agree source ids listed field
  case iteratedDateRange condition => subst listed; exact condition.referencesField_eq_fieldIds field
  all_goals subst listed
  case indexedCustomFieldValidity leaf => exact leaf.source.selection.referencesField_eq_fieldIds field
  case indexedStringPattern leaf => exact leaf.selection.referencesField_eq_fieldIds field
  case flat condition => exact FlatConditionLeaf.referencesField_eq condition field
  case constructedDateValidity => rfl
  case customCondition => rfl
  case stringExpression comparison =>
    simp only [referencesField, CheckedStringExpressionComparison.referencesField,
      CheckedBoundStringExpression.referencesField, List.map_append, List.contains_append]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, List.mem_map, beq_iff_eq]
  all_goals
    simp only [referencesField, CheckedStringPatternCondition.referencesField]
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, List.contains_cons, List.contains_nil, Bool.or_false]
    exact eq_comm

/-- `requiresAddressedValidation` with a flat leaf's repeatable reads found through the model's tables. -/
def requiresAddressedValidationFast (leaf : ValidationConditionLeaf model) : Bool :=
  match leaf with
  | .flat condition => (model.fieldsAmong condition.referencedFields).any (!·.repeatableScope.isEmpty)
  | leaf => leaf.requiresAddressedValidation

@[csimp] theorem requiresAddressedValidation_eq_fast :
    @requiresAddressedValidation = @requiresAddressedValidationFast := by
  funext model leaf
  cases leaf <;> try rfl
  case flat condition =>
    simp only [requiresAddressedValidation, requiresAddressedValidationFast, FlatModel.fieldsAmong_eq,
      List.any_filter, FlatConditionLeaf.referencesField_eq]

end ValidationConditionLeaf

/-- The fields an addressed flat leaf reads in its row, those `relevant` admits, in declaration order. -/
def FlatConditionLeaf.addressedReads (model : FlatModel) (condition : FlatConditionLeaf)
    (relevant : FieldId → Bool) : List FlatFieldDecl :=
  model.fields.filter fun field => condition.referencesField field.id && relevant field.id

/-- `FlatConditionLeaf.addressedReads` over the fields the leaf names, read from the model's tables. -/
def FlatConditionLeaf.addressedReadsFast (model : FlatModel) (condition : FlatConditionLeaf)
    (relevant : FieldId → Bool) : List FlatFieldDecl :=
  (model.fieldsAmong condition.referencedFields).filter (relevant ·.id)

@[csimp] theorem FlatConditionLeaf.addressedReads_eq_fast :
    @FlatConditionLeaf.addressedReads = @FlatConditionLeaf.addressedReadsFast := by
  funext model condition relevant
  simp only [addressedReads, addressedReadsFast, FlatModel.fieldsAmong_eq, List.filter_filter,
    FlatConditionLeaf.referencesField_eq, Bool.and_comm]

namespace ValidationCondition

/-- The fields the condition reads, when every leaf lists its own. -/
def fieldIds? (condition : ValidationCondition model) : Option (List FieldId) :=
  ConditionTree.fieldIdsWith? ValidationConditionLeaf.fieldIds? condition

theorem referencesField_eq_of_fieldIds? (field : FieldId) {condition : ValidationCondition model}
    {ids : List FieldId} (listed : fieldIds? condition = some ids) :
    condition.anyLeaf (·.referencesField field) = ids.contains field :=
  ConditionTree.anyLeaf_eq_fieldIdsWith_at field
    (fun leaf ids leafListed => ValidationConditionLeaf.fieldIds?_agree leaf ids leafListed field) listed

/-- `referencedRoots` with a listing condition's fields read from the model's tables. -/
def referencedRootsFast (condition : ValidationCondition model) : List String :=
  match fieldIds? condition with
  | some ids =>
      ((model.fieldsAmong ids).filterMap (·.groupPath.head?) ++
        (structuralGroups condition).filterMap List.head?).eraseDups
  | none => condition.referencedRoots

@[csimp] theorem referencedRoots_eq_fast : @referencedRoots = @referencedRootsFast := by
  funext model condition
  unfold referencedRootsFast
  split
  · next ids listed =>
      unfold referencedRoots
      rw [FlatModel.fieldsAmong_eq, List.filterMap_filter]
      simp only [referencesField, referencesField_eq_of_fieldIds? _ listed]
  · rfl

/-- `canFireOnEmpty` with its roots counted by `referencedRootsFast`, so that its compiled callers do not
reach the scan through `referencesMultipleRoots`, compiled before `referencedRoots_eq_fast`. -/
def canFireOnEmptyFast (condition : ValidationCondition model) : Bool :=
  condition.evalBool ValidationConditionLeaf.canFireOnEmpty ||
    condition.anyLeaf ValidationConditionLeaf.liftsEmptyGate || condition.referencedRootsFast.length > 1

@[csimp] theorem canFireOnEmpty_eq_fast : @canFireOnEmpty = @canFireOnEmptyFast := by
  funext model condition
  unfold canFireOnEmpty canFireOnEmptyFast referencesMultipleRoots
  rw [referencedRoots_eq_fast]

end ValidationCondition

/-- The model's fields `leaf` reads, in declaration order. -/
def ValidationConditionLeaf.readDeclarations (leaf : ValidationConditionLeaf model) : List FlatFieldDecl :=
  model.fields.filter (leaf.referencesField ·.id)

/-- `readDeclarations` over the fields a listing leaf names, read from the model's tables: a parallel rule
filtered every model field per ordinary leaf (scaling guard, 2026-11-29). -/
def ValidationConditionLeaf.readDeclarationsFast (leaf : ValidationConditionLeaf model) : List FlatFieldDecl :=
  match leaf.fieldIds? with
  | some ids => model.fieldsAmong ids
  | none => model.fields.filter (leaf.referencesField ·.id)

@[csimp] theorem ValidationConditionLeaf.readDeclarations_eq_fast :
    @ValidationConditionLeaf.readDeclarations = @ValidationConditionLeaf.readDeclarationsFast := by
  funext model leaf
  unfold readDeclarations readDeclarationsFast
  split
  · next ids listed =>
      rw [FlatModel.fieldsAmong_eq]
      exact List.filter_congr fun declaration _ => ValidationConditionLeaf.fieldIds?_agree leaf ids listed declaration.id
  · rfl

/-- The ids of the model's fields a flat condition reads, in declaration order. -/
def FlatConditionLeaf.readIds (model : FlatModel) (condition : FlatConditionLeaf) : List FieldId :=
  model.fields.filterMap fun declaration => if condition.referencesField declaration.id then some declaration.id else none

/-- `readIds` over the fields the condition names, read from the model's tables: a parallel rule scanned every
model field per flat leaf (scaling guard, 2026-11-29). -/
def FlatConditionLeaf.readIdsFast (model : FlatModel) (condition : FlatConditionLeaf) : List FieldId :=
  (model.fieldsAmong condition.referencedFields).map (·.id)

@[csimp] theorem FlatConditionLeaf.readIds_eq_fast : @FlatConditionLeaf.readIds = @FlatConditionLeaf.readIdsFast := by
  funext model condition
  unfold readIds readIdsFast
  rw [FlatModel.fieldsAmong_eq, ← List.filterMap_eq_filter, List.map_filterMap]
  congr 1
  funext declaration
  rw [FlatConditionLeaf.referencesField_eq]
  unfold Option.guard
  show _ = Option.map _ (if condition.referencedFields.contains declaration.id = true then _ else none)
  cases condition.referencedFields.contains declaration.id <;> rfl

end A12Kernel
