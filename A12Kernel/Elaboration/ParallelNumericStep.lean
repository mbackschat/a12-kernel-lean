module

public import A12Kernel.Elaboration.ParallelNumericMixedTable

@[expose] public section

/-! # Parallel Number steps in a mixed computation plan

The existing singleton and alternative table keep their evaluators. This boundary supplies their
complete dependency inventory and retains skipped target rows as clean clears for the shared overlay.
-/
namespace A12Kernel

inductive CheckedParallelNumericStep (model : FlatModel) where
  | single (operation : CheckedIsolatedParallelNumericDirectRun model)
  | alternatives (table : CheckedParallelNumericAlternativeTable model)
  | mixed (table : CheckedMixedParallelNumericTable model)

namespace ParallelNumericOperationAtom

/-- The fields the atom reads, `referencesField`'s support, where it lists them. -/
def fieldIds? : ParallelNumericOperationAtom model → Option (List FieldId)
  | .joined atom => atom.fieldIdsWith? fun source => some (source.fields.map (·.id))
  | .ordinary atom => atom.fieldIds?

theorem fieldIds?_agree :
    FieldIdsAgree (fun (atom : ParallelNumericOperationAtom model) field => atom.referencesField field) fieldIds? := by
  intro atom ids listed field
  cases atom with
  | joined atom =>
      exact ResolvedNumericAtom.referencesFieldWith_eq_fieldIds model field _ _
        (fun source _ sourceListed => by
          cases sourceListed; exact any_beq_eq_contains_map source.fields (·.id) field) listed
  | ordinary atom => exact CheckedNumericComputationAtom.fieldIds?_agree atom ids listed field

/-- The producers the atom requires under every protection, where it lists them; a joined atom requires
each field it reads. -/
def producerIds? : ParallelNumericOperationAtom model → Option (List FieldId)
  | .joined atom => atom.fieldIdsWith? fun source => some (source.fields.map (·.id))
  | .ordinary atom => atom.producerIds?

theorem requiresProducer_eq_producerIds {atom : ParallelNumericOperationAtom model} {ids : List FieldId}
    (listed : atom.producerIds? = some ids) (consumer producer : FieldId)
    (protectedGroup : ResolvedGroupReference → Bool) :
    atom.requiresProducer consumer producer protectedGroup = ids.contains producer := by
  cases atom with
  | joined atom => exact fieldIds?_agree (.joined atom) ids (by simpa only [producerIds?, fieldIds?] using listed) producer
  | ordinary atom => exact atom.requiresProducer_eq_producerIds listed consumer producer protectedGroup

end ParallelNumericOperationAtom

namespace CheckedIsolatedParallelNumericDirectRun

/-- Both index columns of every operand route. -/
def indexFieldIds (checked : CheckedIsolatedParallelNumericDirectRun model) : List FieldId :=
  checked.operandRoutes.flatMap fun route => [route.groups.leftIndexDeclaration.id, route.groups.rightIndexDeclaration.id]

theorem referencesIndexField_eq_indexFieldIds (checked : CheckedIsolatedParallelNumericDirectRun model)
    (field : FieldId) : checked.referencesIndexField field = checked.indexFieldIds.contains field :=
  any_pair_beq_eq_contains_flatMap ..

/-- The fields the expression reads, atom by atom, with `atomIds?` listing each atom. -/
def expressionIdsWith? (atomIds? : ParallelNumericOperationAtom model → Option (List FieldId))
    (checked : CheckedIsolatedParallelNumericDirectRun model) : Option (List FieldId) :=
  fieldIdsOfAll? atomIds? checked.expression.atoms

end CheckedIsolatedParallelNumericDirectRun

namespace CheckedParallelNumericMember

/-- The fields `referencesField` reads, where the member's guard and operation list them. -/
def fieldIds? : CheckedParallelNumericMember model target → Option (List FieldId)
  | .joined alternative => do
      let guarded ← optionFieldIdsWith? ParallelNumericGuard.fieldIds? alternative.operation.precondition
      let read ← alternative.operation.expressionIdsWith? ParallelNumericOperationAtom.fieldIds?
      pure (guarded ++ read ++ alternative.operation.indexFieldIds)
  | .bound _ alternative => do
      let guarded ← CheckedComputationCondition.optionalFieldIds? alternative.precondition
      pure (guarded ++ (← alternative.operation.fieldIds?))

theorem referencesField_eq_fieldIds {member : CheckedParallelNumericMember model target} {ids : List FieldId}
    (listed : member.fieldIds? = some ids) (field : FieldId) : member.referencesField field = ids.contains field := by
  cases member with
  | joined alternative =>
      unfold fieldIds? at listed
      cases guarded : optionFieldIdsWith? ParallelNumericGuard.fieldIds? alternative.operation.precondition with
      | none => simp [guarded, bind, Option.bind] at listed
      | some guardIds =>
          cases read : alternative.operation.expressionIdsWith? ParallelNumericOperationAtom.fieldIds? with
          | none => simp [guarded, read, bind, Option.bind] at listed
          | some readIds =>
              simp [guarded, read, bind, Option.bind, pure] at listed
              subst listed
              simp only [referencesField, CheckedIsolatedParallelNumericDirectRun.referencesField_eq_any]
              rw [List.contains_append, List.contains_append, ← Bool.or_assoc,
                any_eq_optionFieldIdsWith_at field
                  (fun guard ids guardListed => ParallelNumericGuard.fieldIds?_agree guard ids guardListed field) guarded,
                AuthoredNumericExpr.anyAtom_eq_any_atoms,
                any_eq_of_fieldIdsOfAll?_at field
                  (fun atom ids atomListed => ParallelNumericOperationAtom.fieldIds?_agree atom ids atomListed field) read,
                alternative.operation.referencesIndexField_eq_indexFieldIds]
  | bound _ alternative =>
      unfold fieldIds? at listed
      cases guarded : CheckedComputationCondition.optionalFieldIds? alternative.precondition with
      | none => simp [guarded, bind, Option.bind] at listed
      | some guardIds =>
          cases read : alternative.operation.fieldIds? with
          | none => simp [guarded, read, bind, Option.bind] at listed
          | some readIds =>
              simp [guarded, read, bind, Option.bind, pure] at listed
              subst listed
              simp only [referencesField]
              rw [List.contains_append,
                CheckedComputationCondition.any_referencesField_eq_optionalFieldIds guarded field,
                ← alternative.operation.referencesField_eq_fieldIds read field]
              rfl

/-- The producers `requiresProducer` requires under every protection, where the member's guard and
operation list them. -/
def producerIds? : CheckedParallelNumericMember model target → Option (List FieldId)
  | .joined alternative => do
      let read ← alternative.operation.expressionIdsWith? ParallelNumericOperationAtom.producerIds?
      let guarded ← optionFieldIdsWith? ParallelNumericGuard.producerIds? alternative.precondition
      pure (read ++ alternative.operation.indexFieldIds ++ guarded)
  | .bound _ alternative => do
      let read ← alternative.operation.producerIds?
      pure (read ++ (← CheckedComputationCondition.optionalProducerIds? alternative.precondition))

theorem requiresProducer_eq_producerIds {member : CheckedParallelNumericMember model target} {ids : List FieldId}
    (listed : member.producerIds? = some ids) (producerProtected : ResolvedGroupReference → Bool) (field : FieldId) :
    member.requiresProducer producerProtected field = ids.contains field := by
  cases member with
  | joined alternative =>
      unfold producerIds? at listed
      cases read : alternative.operation.expressionIdsWith? ParallelNumericOperationAtom.producerIds? with
      | none => simp [read, bind, Option.bind] at listed
      | some readIds =>
          cases guarded : optionFieldIdsWith? ParallelNumericGuard.producerIds? alternative.precondition with
          | none => simp [guarded, read, bind, Option.bind] at listed
          | some guardIds =>
              simp [guarded, read, bind, Option.bind, pure] at listed
              subst listed
              simp only [requiresProducer]
              rw [List.contains_append, List.contains_append,
                AuthoredNumericExpr.anyAtom_eq_any_atoms,
                any_eq_of_fieldIdsOfAll?_at field (fun _ _ atomListed =>
                  ParallelNumericOperationAtom.requiresProducer_eq_producerIds atomListed _ _ _) read,
                alternative.operation.referencesIndexField_eq_indexFieldIds,
                any_eq_optionFieldIdsWith_at field (fun _ _ guardListed =>
                  ParallelNumericGuard.requiresProducer_eq_producerIds guardListed _ _ _) guarded, Bool.or_assoc]
  | bound _ alternative =>
      unfold producerIds? at listed
      cases read : alternative.operation.producerIds? with
      | none => simp [read, bind, Option.bind] at listed
      | some readIds =>
          cases guarded : CheckedComputationCondition.optionalProducerIds? alternative.precondition with
          | none => simp [guarded, read, bind, Option.bind] at listed
          | some guardIds =>
              simp [guarded, read, bind, Option.bind, pure] at listed
              subst listed
              simp only [requiresProducer]
              rw [List.contains_append,
                CheckedComputationCondition.any_requiresProducer_eq_optionalProducerIds guarded _ _ _,
                ← alternative.operation.requiresProducer_eq_producerIds read _ _ _]
              rfl

end CheckedParallelNumericMember

inductive ParallelNumericStepFault where
  | preliminary (cause : CheckedIndexPreliminaryError)
  | execution (cause : CheckedIsolatedParallelNumericDirectRun.ExecutionError)
  deriving Repr, DecidableEq

namespace CheckedParallelNumericStep

def targetField : CheckedParallelNumericStep model → FieldId
  | .single operation => operation.route.targetField
  | .alternatives table => table.targetField
  | .mixed table => table.targetField

/-- Only joined members contribute index routes; complete member inventories are retained by
`asMixedTable` for guards and dependencies, including ordinary operations sharing the target. -/
def operations : CheckedParallelNumericStep model → List (CheckedIsolatedParallelNumericDirectRun model)
  | .single operation => [operation]
  | .alternatives table => table.alternatives.map (·.operation)
  | .mixed table => table.operations

def asMixedTable (step : CheckedParallelNumericStep model) : CheckedMixedParallelNumericTable model :=
  match step with
  | .single operation => {
      targetField := operation.route.targetField, primary := operation.route, primaryMatches := rfl
      members := [.joined {
        operation, precondition := operation.precondition,
        preconditionOwned := rfl, targetMatches := rfl }] }
  | .alternatives table => {
      targetField := table.targetField, primary := table.first.operation.route
      primaryMatches := table.first.targetMatches, members := table.alternatives.map .joined }
  | .mixed table => table

/-- Separate declarations retain their already-admitted singleton guards, including absence;
the mandatory-guard rule applies within one authored multi-row declaration (spec/09 §1.1). -/
def appendSameTarget (left right : CheckedParallelNumericStep model)
    (sameTarget : right.targetField = left.targetField) : CheckedParallelNumericStep model :=
  let leftTable := left.asMixedTable
  let rightTable := right.asMixedTable
  have leftTarget : leftTable.targetField = left.targetField := by cases left <;> rfl
  have rightTarget : rightTable.targetField = right.targetField := by cases right <;> rfl
  let rightMembers := (rightTarget.trans (sameTarget.trans leftTarget.symm)) ▸ rightTable.members
  .mixed { leftTable with members := leftTable.members ++ rightMembers }

/-- Retain an ordinary table's checked operations and guards when another declaration supplies
its target's joined coverage, as members that end the scan without a value. No source expression
is reconstructed or re-elaborated. -/
def withBoundTable (joined : CheckedParallelNumericStep model)
    (bound : CheckedNumericComputationTable model)
    (sameTarget : bound.targetField = joined.targetField) (before : Bool) : CheckedParallelNumericStep model :=
  let table := joined.asMixedTable
  have target : table.targetField = joined.targetField := by cases joined <;> rfl
  let members := (sameTarget.trans target.symm) ▸
    (bound.checkedAlternatives.map (CheckedParallelNumericMember.bound bound.targetPolicy))
  .mixed { table with members := if before then members ++ table.members else table.members ++ members }

def primary : CheckedParallelNumericStep model → CheckedParallelNumericTargetRoute model
  | .single operation => operation.route
  | .alternatives table => table.first.operation.route
  | .mixed table => table.primary

def operandRoutes : CheckedParallelNumericStep model → List (CheckedParallelNumericTargetRoute model)
  | .single operation => operation.operandRoutes
  | .alternatives table => table.operandRoutes
  | .mixed table => table.operandRoutes

def protectionConditions (step : CheckedParallelNumericStep model) : List (Option ComputationProtectionView) :=
  step.asMixedTable.members.map (·.protectionView)

/-- Index columns participate statically even when a guard prevents the numeric read (spec/07 §2). -/
def referencesField (step : CheckedParallelNumericStep model) (field : FieldId) : Bool :=
  step.asMixedTable.members.any (·.referencesField field)

def requiresProducer (step : CheckedParallelNumericStep model)
    (producerProtected : FieldId → ResolvedGroupReference → Bool) (field : FieldId) : Bool :=
  step.asMixedTable.members.any (·.requiresProducer (producerProtected field) field)

/-- The fields `referencesField` reads, where every member lists its own. -/
def fieldIds? (step : CheckedParallelNumericStep model) : Option (List FieldId) :=
  fieldIdsOfAll? CheckedParallelNumericMember.fieldIds? step.asMixedTable.members

theorem referencesField_eq_fieldIds (step : CheckedParallelNumericStep model) {ids : List FieldId}
    (listed : step.fieldIds? = some ids) (field : FieldId) : step.referencesField field = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field (fun _ _ memberListed =>
    CheckedParallelNumericMember.referencesField_eq_fieldIds memberListed field) listed

/-- The producers `requiresProducer` requires under every protection, where every member lists them. -/
def producerIds? (step : CheckedParallelNumericStep model) : Option (List FieldId) :=
  fieldIdsOfAll? CheckedParallelNumericMember.producerIds? step.asMixedTable.members

theorem requiresProducer_eq_producerIds (step : CheckedParallelNumericStep model) {ids : List FieldId}
    (listed : step.producerIds? = some ids) (producerProtected : FieldId → ResolvedGroupReference → Bool)
    (field : FieldId) : step.requiresProducer producerProtected field = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field (fun _ _ memberListed =>
    CheckedParallelNumericMember.requiresProducer_eq_producerIds memberListed _ field) listed

/-- Select the same checked target coverage for execution and clearing. Reading an overlaid document
keeps producer values fresh; source-relative change classification belongs to the caller's immutable
input. A target skipped because an index column it reads is invalid is cleared and poisoned, so a later
computation that reads it is cleared too (a12-dmkits `fecf8552`, `JoinedInstanceSkipDependentDiffTest`); a
target over its group's capacity is a clean clear. Neither selects a guard or observes an operand. -/
def execute (step : CheckedParallelNumericStep model) (document : CheckedDocument model) :
    Except ParallelNumericStepFault (List ParallelNumericDirectOutcome) := do
  let selected := model.fields.filterMap fun declaration =>
    if step.referencesField declaration.id then some declaration.id else none
  let preliminary ← (document.applySelectedFullIndexPreliminary selected).mapError .preliminary
  let targets ← (CheckedIsolatedParallelNumericDirectRun.targetCoverage
    step.primary.join ((step.operandRoutes.drop 1).map (·.join)) preliminary).mapError .execution
  -- Every target row asks its join columns, which the rows under one parent share (2026-11-27).
  let held := HeldIndexColumns.hold preliminary
    (step.primary.groups.leftGroup :: step.operandRoutes.flatMap fun route =>
      [route.groups.rightGroup, route.join.groups.rightGroup]).eraseDups
    (targets.map (·.environment))
  targets.mapM fun target => do
    if target.overLimit then
      pure { address := target.address, outcome := .noValue }
    else if target.indexInvalid then
      pure { address := target.address, outcome := .inheritedPoison .computedDependency }
    else
      match step with
      | .single operation =>
          (operation.executeTargetWith preliminary document.read document.parallelGuardContextAt
            target.environment target.address held).mapError .execution
      | .alternatives table =>
          (table.executeTargetWith preliminary document.read document.parallelGuardContextAt target held).mapError
            .execution
      | .mixed table => (table.executeTarget preliminary document target held).mapError .execution

end CheckedParallelNumericStep
end A12Kernel
