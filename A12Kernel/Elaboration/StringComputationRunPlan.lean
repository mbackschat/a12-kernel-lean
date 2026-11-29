module

public import A12Kernel.Elaboration.ComputationRunPlan
public import A12Kernel.Elaboration.StringComputationTable

@[expose] public section

/-! # Checked nonrepeatable String computation run plans

This capsule certifies a finite supplied-order list of checked String tables. The low-level certifier requires unique targets. The authored-table entry point first flattens repeated targets into the first target occurrence while preserving every row's encounter order, then applies the same dependency check. A table runs after its required producers' consolidated tables; protected group reads can omit an ordering edge. Ordinary input reads are not part of the scheduling graph.
-/

namespace A12Kernel

namespace CheckedStringComputationAlternative

/-- Whether either side of one checked row reads the named field. An unguarded row contributes no condition dependency. -/
def referencesField (alternative : CheckedStringComputationAlternative model target)
    (field : FieldId) : Bool :=
  alternative.precondition.any (·.referencesField field) ||
    alternative.expression.core.referencesField field

/-- The fields the row reads, where its guard lists its own. -/
def fieldIds? (alternative : CheckedStringComputationAlternative model target) : Option (List FieldId) :=
  (· ++ alternative.expression.core.fields) <$> CheckedComputationCondition.optionalFieldIds? alternative.precondition

theorem referencesField_eq_fieldIds {alternative : CheckedStringComputationAlternative model target}
    {ids : List FieldId} (listed : alternative.fieldIds? = some ids) (field : FieldId) :
    alternative.referencesField field = ids.contains field := by
  unfold fieldIds? at listed
  cases guarded : CheckedComputationCondition.optionalFieldIds? alternative.precondition with
  | none => simp [guarded] at listed
  | some guardIds =>
      simp only [guarded, Functor.map, Option.map_some, Option.some.injEq] at listed
      subst listed
      rw [referencesField, List.contains_append, StringExpr.referencesField_eq_fields,
        CheckedComputationCondition.any_referencesField_eq_optionalFieldIds guarded field]

/-- The producers the row requires, where its guard lists its own: the expression requires each field it reads. -/
def producerIds? (alternative : CheckedStringComputationAlternative model target) : Option (List FieldId) :=
  (· ++ alternative.expression.core.fields) <$> CheckedComputationCondition.optionalProducerIds? alternative.precondition

end CheckedStringComputationAlternative

namespace CheckedStringComputationTable

/-- Whether any row reads the named field. -/
def referencesField (table : CheckedStringComputationTable model)
    (field : FieldId) : Bool :=
  table.selectableAlternatives.any (·.referencesField field)

def protectionConditions (table : CheckedStringComputationTable model) : List (Option (CheckedComputationCondition model)) :=
  table.selectableAlternatives.map (·.precondition)

/-- Complete operand inventory after the implicit-row guard decision. -/
def operandField (table : CheckedStringComputationTable model) (field : FieldId) : Bool :=
  computationOperandField model table.targetField table.referencesField table.protectionConditions
    field CheckedComputationPredicate.groupReference?

def requiresProducer (table : CheckedStringComputationTable model)
    (producerProtected : FieldId → ResolvedGroupReference → Bool) (field : FieldId) : Bool :=
  table.selectableAlternatives.any fun alternative =>
    alternative.precondition.any (·.requiresProducer table.targetField field (producerProtected field)) ||
      alternative.expression.core.referencesField field

/-- The fields the table reads, where every guard lists its own. -/
def fieldIds? (table : CheckedStringComputationTable model) : Option (List FieldId) :=
  fieldIdsOfAll? (·.fieldIds?) table.selectableAlternatives

theorem referencesField_eq_fieldIds (table : CheckedStringComputationTable model) {ids : List FieldId}
    (listed : table.fieldIds? = some ids) (field : FieldId) :
    table.referencesField field = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field
    (fun _ _ alternativeListed => CheckedStringComputationAlternative.referencesField_eq_fieldIds alternativeListed field)
    listed

/-- The producers the table requires under every protection, where every guard lists its own. -/
def producerIds? (table : CheckedStringComputationTable model) : Option (List FieldId) :=
  fieldIdsOfAll? (·.producerIds?) table.selectableAlternatives

theorem requiresProducer_eq_producerIds (table : CheckedStringComputationTable model) {ids : List FieldId}
    (listed : table.producerIds? = some ids) (producerProtected : FieldId → ResolvedGroupReference → Bool)
    (field : FieldId) :
    table.requiresProducer producerProtected field = ids.contains field := by
  unfold requiresProducer
  refine any_eq_of_fieldIdsOfAll?_at field (fun alternative _ alternativeListed => ?_) listed
  unfold CheckedStringComputationAlternative.producerIds? at alternativeListed
  cases guarded : CheckedComputationCondition.optionalProducerIds? alternative.precondition with
  | none => simp [guarded] at alternativeListed
  | some guardIds =>
      simp only [guarded, Functor.map, Option.map_some, Option.some.injEq] at alternativeListed
      subst alternativeListed
      rw [List.contains_append, StringExpr.referencesField_eq_fields,
        CheckedComputationCondition.any_requiresProducer_eq_optionalProducerIds guarded]

/-- Fields that include every producer the table requires under any protection, each guard listing its
candidates. -/
def producerCandidates? (table : CheckedStringComputationTable model) : Option (List FieldId) :=
  fieldIdsOfAll? (fun alternative => (· ++ alternative.expression.core.fields) <$>
    CheckedComputationCondition.optionalProducerCandidates? alternative.precondition) table.selectableAlternatives

theorem contains_of_requiresProducer (table : CheckedStringComputationTable model) {ids : List FieldId}
    (listed : table.producerCandidates? = some ids) (producerProtected : FieldId → ResolvedGroupReference → Bool)
    (field : FieldId) (required : table.requiresProducer producerProtected field = true) :
    ids.contains field = true := by
  unfold requiresProducer at required
  refine contains_of_any_fieldIdsOfAll?_at field (fun alternative _ alternativeListed read => ?_) listed required
  cases guarded : CheckedComputationCondition.optionalProducerCandidates? alternative.precondition with
  | none => simp [guarded] at alternativeListed
  | some guardIds =>
      simp only [guarded, Functor.map, Option.map_some, Option.some.injEq] at alternativeListed
      subst alternativeListed
      rw [List.contains_append, Bool.or_eq_true, ← StringExpr.referencesField_eq_fields]
      rw [Bool.or_eq_true] at read
      exact read.imp (CheckedComputationCondition.contains_of_any_requiresProducer guarded _ _ _) id

end CheckedStringComputationTable

inductive StringComputationRunPlanError where
  | empty
  | duplicateTarget (field : FieldId)
  | forwardDependency (consumer dependency : FieldId)
  deriving Repr, DecidableEq

namespace CheckedStringComputationTable

/-- Append every row from a later table for the same target and policy. The first table retains declaration certificates and owns the consolidated target position. -/
def appendSameTarget (left right : CheckedStringComputationTable model)
    (sameTarget : right.targetField = left.targetField)
    (_samePolicy : right.targetPolicy = left.targetPolicy) :
    CheckedStringComputationTable model :=
  let rightAlternatives :
      List (CheckedStringComputationAlternative model left.targetField) :=
    sameTarget ▸ right.selectableAlternatives
  {
    left with
    remaining := left.remaining ++ rightAlternatives
  }

end CheckedStringComputationTable

private theorem sameStringTarget_policy
    (left right : CheckedStringComputationTable model)
    (sameTarget : right.targetField = left.targetField) :
    right.targetPolicy = left.targetPolicy := by
  have leftAdmitted := left.targetAdmitted
  have rightAdmitted := right.targetAdmitted
  unfold FlatModel.admitsStringComputationTarget at leftAdmitted rightAdmitted
  rw [sameTarget] at rightAdmitted
  cases lookup : model.lookupUniqueId left.targetField with
  | error error =>
      simp [lookup] at leftAdmitted
  | ok declaration =>
      simp [lookup] at leftAdmitted rightAdmitted
      exact rightAdmitted.2.symm.trans leftAdmitted.2

/-- Insert one checked table into an encounter-ordered target grouping, appending rows when the target is already present. -/
@[no_expose] def insertStringComputationTable
    (incoming : CheckedStringComputationTable model) :
    List (CheckedStringComputationTable model) →
      List (CheckedStringComputationTable model)
  | [] => [incoming]
  | current :: remaining =>
      if hTarget : incoming.targetField = current.targetField then
        current.appendSameTarget incoming hTarget
          (sameStringTarget_policy current incoming hTarget) :: remaining
      else
        current :: insertStringComputationTable incoming remaining

/-- Left-to-right worker for same-target String table consolidation. -/
def flattenStringComputationTablesFrom :
    List (CheckedStringComputationTable model) →
      List (CheckedStringComputationTable model) →
        List (CheckedStringComputationTable model)
  | grouped, [] => grouped
  | grouped, table :: remaining =>
      flattenStringComputationTablesFrom
        (insertStringComputationTable table grouped) remaining

/-- Consolidate repeated String targets into their first occurrence. Tables and alternatives retain supplied encounter order; the checked model fixes one policy for every target. -/
def flattenStringComputationTables
    (tables : List (CheckedStringComputationTable model)) :
    List (CheckedStringComputationTable model) :=
  flattenStringComputationTablesFrom [] tables

/-- Specialize the shared supplied-order dependency check to checked String tables. -/
def stringComputationProducerProtection (tables : List (CheckedStringComputationTable model)) : FieldId → ResolvedGroupReference → Bool :=
  fun producer reference => computationProducerProtection model CheckedStringComputationTable.targetField
    CheckedStringComputationTable.protectionConditions tables producer reference CheckedComputationPredicate.groupReference?

def firstForwardStringDependency?
    (tables : List (CheckedStringComputationTable model)) :
    Option (FieldId × FieldId) :=
  firstForwardComputationDependency?
    (·.targetField) (fun table => table.requiresProducer (stringComputationProducerProtection tables)) tables

/-- A nonempty finite String run whose target is unique per step and whose computed dependencies precede every consumer. -/
structure CheckedStringComputationRun (model : FlatModel) where
  tables : List (CheckedStringComputationTable model)
  nonempty : tables ≠ []
  uniqueTargets : FieldId.firstDuplicate? (tables.map (·.targetField)) = none
  dependenciesOrdered : firstForwardStringDependency? tables = none

/-- Check the two static scheduling obligations for tables that have already been consolidated to one table per target. -/
def certifyUniqueStringComputationRun
    (tables : List (CheckedStringComputationTable model)) :
    Except StringComputationRunPlanError (CheckedStringComputationRun model) :=
  match tables with
  | [] => .error .empty
  | first :: remaining =>
      match hDuplicate :
          FieldId.firstDuplicate? ((first :: remaining).map (·.targetField)) with
      | some duplicate => .error (.duplicateTarget duplicate)
      | none =>
          match hForward : firstForwardStringDependency? (first :: remaining) with
          | some (consumer, dependency) =>
              .error (.forwardDependency consumer dependency)
          | none =>
              .ok {
                tables := first :: remaining
                nonempty := by simp
                uniqueTargets := hDuplicate
                dependenciesOrdered := hForward
              }

/-- Flatten authored same-target String computations before applying the unique-target dependency plan check. -/
def certifyStringComputationRun
    (tables : List (CheckedStringComputationTable model)) :
    Except StringComputationRunPlanError (CheckedStringComputationRun model) :=
  certifyUniqueStringComputationRun (flattenStringComputationTables tables)

end A12Kernel
