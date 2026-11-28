module

public import A12Kernel.Elaboration.ValidationCondition.Core
public import A12Kernel.Elaboration.Flat.FieldsAmong
public import A12Kernel.Semantics.FieldIdsOf
public import A12Kernel.Elaboration.TemporalComparisonFieldIds
import all A12Kernel.Elaboration.ValidationCondition.Core
import all A12Kernel.Elaboration.StringExpression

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

/-- The fields an ordered numeric validation atom reads, for ordinary atoms that list theirs and the
entity-list sources; `none` for the rest. -/
def OrderedNumericValidationAtom.fieldIds? : OrderedNumericValidationAtom model → Option (List FieldId)
  | .ordinary source => source.fieldIds?
  | .firstFilled source | .valueCount _ source | .aggregate _ source => source.fieldIds?
  | .filledFieldCount source => source.fieldIds?
  | _ => none

theorem OrderedNumericValidationAtom.fieldIds?_agree :
    FieldIdsAgree (OrderedNumericValidationAtom.referencesField (model := model))
      OrderedNumericValidationAtom.fieldIds? := by
  intro atom ids listed field
  cases atom <;> simp only [fieldIds?, reduceCtorEq] at listed <;> simp only [referencesField]
  case ordinary source => exact NumericValidationAtom.fieldIds?_agree model source ids listed field
  case firstFilled source | valueCount source | aggregate source =>
    exact source.referencesField_eq_fieldIds listed field _ fun _ => rfl
  case filledFieldCount source => exact source.referencesField_eq_fieldIds listed field _ fun _ => rfl

/-- The fields an inferred-default `RepetitionNotUnique` source reads, its keys; `none` for an authored `@From`
reference, which also reads every field under its group. -/
def CheckedRepetitionNotUniqueSource.fieldIds? (source : CheckedRepetitionNotUniqueSource model) :
    Option (List FieldId) :=
  match source.referenceOrigin with
  | .inferredDefault => some (source.keys.map (·.fieldId))
  | .authoredFrom => none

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
  · simp only [reduceCtorEq] at listed

namespace ValidationConditionLeaf

/-- The fields the leaf reads, for the families that list them; `none` for the rest. -/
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
      fieldIdsOfAll? NumericValidationAtom.fieldIds? (comparison.left.atoms ++ comparison.right.atoms)
  | .orderedNumeric _ comparison =>
      fieldIdsOfAll? OrderedNumericValidationAtom.fieldIds? (comparison.left.atoms ++ comparison.right.atoms)
  | .scalarTemporal comparison => comparison.fieldIds?
  | .indexedCustomFieldValidity leaf => some leaf.source.selection.fieldIds
  | .indexedStringPattern leaf => some leaf.selection.fieldIds
  | .repetitionNotUnique source => source.fieldIds?
  | _ => none

theorem fieldIds?_agree : FieldIdsAgree (referencesField (model := model)) fieldIds? := by
  intro leaf ids listed field
  cases leaf <;> simp only [fieldIds?, Option.some.injEq, reduceCtorEq] at listed
  case fieldFill source =>
    exact source.referencesField_eq_fieldIds listed field _ fun _ => rfl
  case numeric comparison =>
    simp only [referencesField, NumericComparison.referencesField, AuthoredNumericExpr.anyAtom_eq_any_atoms,
      ← List.any_append]
    exact any_eq_of_fieldIdsOfAll? (NumericValidationAtom.fieldIds?_agree model) listed field
  case orderedNumeric comparison =>
    simp only [referencesField, OrderedNumericComparison.referencesField,
      AuthoredNumericExpr.anyAtom_eq_any_atoms, ← List.any_append]
    exact any_eq_of_fieldIdsOfAll? OrderedNumericValidationAtom.fieldIds?_agree listed field
  case scalarTemporal comparison => exact comparison.referencesField_eq_fieldIds listed field
  case repetitionNotUnique source => exact source.referencesField_eq_fieldIds listed field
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
def fieldIds? : ValidationCondition model → Option (List FieldId)
  | .leaf leaf => leaf.fieldIds?
  | .and left right | .or left right =>
      match fieldIds? left, fieldIds? right with
      | some leftIds, some rightIds => some (leftIds ++ rightIds)
      | _, _ => none

theorem referencesField_eq_of_fieldIds? (field : FieldId) :
    ∀ {condition : ValidationCondition model} {ids : List FieldId}, fieldIds? condition = some ids →
      condition.anyLeaf (·.referencesField field) = ids.contains field
  | .leaf leaf, _, listed => ValidationConditionLeaf.fieldIds?_agree leaf _ listed field
  | .and left right, ids, listed | .or left right, ids, listed => by
      cases leftListed : fieldIds? left <;> cases rightListed : fieldIds? right <;>
        simp only [fieldIds?, leftListed, rightListed, reduceCtorEq, Option.some.injEq] at listed
      subst listed
      simp only [ConditionTree.anyLeaf, List.contains_append, referencesField_eq_of_fieldIds? field leftListed,
        referencesField_eq_of_fieldIds? field rightListed]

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

end A12Kernel
