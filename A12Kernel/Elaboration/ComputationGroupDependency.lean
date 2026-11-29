module

public import A12Kernel.Elaboration.SingleGroup
public import A12Kernel.Semantics.GroupPresence
public import A12Kernel.Semantics.ComputationGroupDependency
public import A12Kernel.Semantics.ComputationCondition

@[expose] public section

/-! # Model-bound computation group dependencies

These queries resolve target identities and consume resolved group references after model
validation. Group membership remains the complete subtree inventory, independently of which cells
presence evaluation reads. Positive ancestor-group references alone receive the conditional
scheduling exemption; negative and foreign-group reads retain their ordinary field dependencies.
The profile query also retains the target's implicit repeatable-group protection. Static guard
admission and construction of a complete computation plan remain caller responsibilities.
-/

namespace A12Kernel

/-- A positive group leaf protects an ancestor query only when the leaf's group contains the
computed target. The depth and connective controls are in `src-group-conditional-profiles`. -/
def ResolvedGroupReference.protectsComputationGroup (reference : ResolvedGroupReference)
    (operator : GroupPresenceOperator) (targetGroup queriedGroup : GroupPath) : Bool :=
  match operator with
  | .filled => reference.path.isPrefixOf targetGroup && queriedGroup.isPrefixOf reference.path
  | .notFilled => false

/-- An enclosing repeatable group supplies implicit protection of itself and its ancestors.
Fixed descendants below that group still need their own positive guard; the one-level producer
control is retained in `src-group-conditional-profiles`. -/
def FlatModel.computationImplicitGroupProtection (model : FlatModel)
    (targetGroup queriedGroup : GroupPath) : Bool :=
  model.repeatableGroups.any fun group =>
    group.path.isPrefixOf targetGroup && queriedGroup.isPrefixOf group.path

/-- `computationImplicitGroupProtection` over the groups above the target's group only: scanning every
group per protection query grew planning with the model's size squared (scaling guard, 2026-11-29). -/
def FlatModel.computationImplicitGroupProtectionFast (model : FlatModel)
    (targetGroup queriedGroup : GroupPath) : Bool :=
  (model.groupsAbove targetGroup).any fun group => queriedGroup.isPrefixOf group.path

@[csimp] theorem FlatModel.computationImplicitGroupProtection_eq_fast :
    @computationImplicitGroupProtection = @computationImplicitGroupProtectionFast := by
  funext model targetGroup queriedGroup
  rw [computationImplicitGroupProtection, computationImplicitGroupProtectionFast, any_groupsAbove]

/-- Query a resolved target's profile after common-precondition distribution and same-target
assembly. The leaf selector retains operator and resolved group identity; ordinary leaves return
none. Kernel dependency preparation supplies implicit row guards before target assembly
(`src-repeatable-group-profiles`), so absence below that row is an unprotected condition rather
than an omitted condition. Static admission permits absence only in a sole alternative
(`src-repeatable-row-alternatives`), so this projection needs no authored-computation partition.
Implicit protection of the row itself remains unconditional. Unknown targets or group paths
establish no protection; this query does not replace static admission. -/
def FlatModel.computationProtectsGroup (model : FlatModel) (target : FieldId)
    (queriedGroup : GroupPath)
    (groupLeaf : Leaf → Option (GroupPresenceOperator × ResolvedGroupReference))
    (conditions : List (Option (ConditionTree Leaf))) : Bool :=
  match model.lookupUniqueId target with
  | .error _ => false
  | .ok declaration =>
      let implicitProtection := model.computationImplicitGroupProtection declaration.groupPath queriedGroup
      let absentProtection := if declaration.repeatableScope.isEmpty then none else some implicitProtection
      model.hasGroupPath queriedGroup &&
        (implicitProtection ||
          ComputationGroupDependency.alternativesProtect (fun leaf =>
            (groupLeaf leaf).any fun (operator, reference) =>
              model.hasGroupPath reference.path &&
                reference.protectsComputationGroup operator declaration.groupPath queriedGroup) conditions absentProtection)

/-- Fields contributed by the implicit nearest-row guard, independently of scheduling edges.
An explicit positive containing-group profile suppresses that guard; a narrower guard must not
widen to outer siblings (`src-computation-guard-operand-scope`). On admitted tables an absent
alternative is a sole authored computation, so absence contributes an unprotected profile even
after same-target assembly. Unknown targets and nonrepeatable targets contribute no subtree. -/
def FlatModel.computationImplicitOperand (model : FlatModel) (target : FieldId)
    (groupLeaf : Leaf → Option (GroupPresenceOperator × ResolvedGroupReference))
    (conditions : List (Option (ConditionTree Leaf))) (field : FieldId) : Bool :=
  match model.lookupUniqueId target with
  | .error _ => false
  | .ok declaration =>
      match declaration.repeatableScope.getLast? >>= model.repeatableGroupAtLevel? with
      | none => false
      | some row =>
          let explicitlyProtected := ComputationGroupDependency.alternativesProtect (fun leaf =>
            (groupLeaf leaf).any fun (operator, reference) =>
              model.hasGroupPath reference.path &&
                reference.protectsComputationGroup operator declaration.groupPath row.path)
            conditions (some false)
          !explicitlyProtected && (model.groupSubtreeFields row.path).any (·.id == field)

/-- The fields `computationImplicitOperand` admits, as one list. Its target lookup and group subtree scan
every field, so asking it of every field cost fields² per target; a caller asking of many fields computes
this list once ([performance programme](../../docs/PLAN.md#performance-and-scalability)). -/
def FlatModel.computationImplicitOperands (model : FlatModel) (target : FieldId)
    (groupLeaf : Leaf → Option (GroupPresenceOperator × ResolvedGroupReference))
    (conditions : List (Option (ConditionTree Leaf))) : List FieldId :=
  match model.lookupUniqueId target with
  | .error _ => []
  | .ok declaration =>
      match declaration.repeatableScope.getLast? >>= model.repeatableGroupAtLevel? with
      | none => []
      | some row =>
          let explicitlyProtected := ComputationGroupDependency.alternativesProtect (fun leaf =>
            (groupLeaf leaf).any fun (operator, reference) =>
              model.hasGroupPath reference.path &&
                reference.protectsComputationGroup operator declaration.groupPath row.path)
            conditions (some false)
          if explicitlyProtected then [] else (model.groupSubtreeFields row.path).map (·.id)

theorem FlatModel.computationImplicitOperand_eq_contains (model : FlatModel) (target : FieldId)
    (groupLeaf : Leaf → Option (GroupPresenceOperator × ResolvedGroupReference))
    (conditions : List (Option (ConditionTree Leaf))) (field : FieldId) :
    model.computationImplicitOperand target groupLeaf conditions field =
      (model.computationImplicitOperands target groupLeaf conditions).contains field := by
  unfold computationImplicitOperand computationImplicitOperands
  cases model.lookupUniqueId target with
  | error _ => rfl
  | ok declaration =>
      simp only
      cases declaration.repeatableScope.getLast? >>= model.repeatableGroupAtLevel? with
      | none => rfl
      | some row =>
          simp only
          generalize ComputationGroupDependency.alternativesProtect _ _ _ = protected_
          cases protected_ <;> simp [List.any_eq]

/-- Combine authored operands with the implicit guard's expansion. Keep this inventory separate
from producer requirements: conditional group reads include operands whose scheduling edges are
exempt (`spec/09` §1.1 and formal-input scope). -/
def computationOperandField (model : FlatModel) (target : FieldId)
    (references : FieldId → Bool)
    (conditions : List (Option (ComputationConditionOf Atom Predicate))) (field : FieldId)
    (predicateReference : Predicate → Option (GroupPresenceOperator × ResolvedGroupReference) := fun _ => none) : Bool :=
  references field || model.computationImplicitOperand target (fun leaf => match leaf with
    | .predicate source => predicateReference source
    | leaf => leaf.groupReference?) conditions field

/-- The implicit operands `computationOperandField` admits beside the authored references, as one list
computed once per target. -/
def computationOperandImplicits (model : FlatModel) (target : FieldId)
    (conditions : List (Option (ComputationConditionOf Atom Predicate)))
    (predicateReference : Predicate → Option (GroupPresenceOperator × ResolvedGroupReference) := fun _ => none) :
    List FieldId :=
  model.computationImplicitOperands target (fun leaf => match leaf with
    | .predicate source => predicateReference source
    | leaf => leaf.groupReference?) conditions

theorem computationOperandField_eq_implicits (model : FlatModel) (target : FieldId)
    (references : FieldId → Bool) (conditions : List (Option (ComputationConditionOf Atom Predicate)))
    (field : FieldId) (predicateReference : Predicate → Option (GroupPresenceOperator × ResolvedGroupReference)) :
    computationOperandField model target references conditions field predicateReference =
      (references field || (computationOperandImplicits model target conditions predicateReference).contains field) := by
  unfold computationOperandField computationOperandImplicits
  rw [FlatModel.computationImplicitOperand_eq_contains]

/-- Positive reads of a containing group are exempt from the computed-target reference ban;
negative reads retain it, as `spec/09` §5's paired group controls establish. -/
def ResolvedGroupReference.computationForbidsTarget (reference : ResolvedGroupReference)
    (operator : GroupPresenceOperator) (model : FlatModel) (target : FieldId) : Bool :=
  match operator with
  | .filled => false
  | .notFilled => reference.referencesField model target

/-- Only a positive reference containing the consumer uses producer protection. Preserve the
full group inventory for other reads; the profile does not change operand membership. -/
def ResolvedGroupReference.requiresComputationProducer (reference : ResolvedGroupReference)
    (operator : GroupPresenceOperator) (model : FlatModel) (consumer producer : FieldId)
    (producerProtected : Bool) : Bool :=
  let referenced := reference.referencesField model producer
  let conditional := match operator with
    | .filled => reference.referencesField model consumer
    | .notFilled => false
  ComputationGroupDependency.requiresProducer (referenced && !conditional)
    (referenced && conditional) (consumer == producer) producerProtected

/-- Assemble a producer's present conditions across every authored computation of that target.
Callers supply common-expanded conditions; the model-bound query accounts for implicit guards. -/
def computationProducerProtection (model : FlatModel) (targetOf : Step → FieldId)
    (conditionsOf : Step → List (Option (ComputationConditionOf Atom Predicate))) (steps : List Step)
    (producer : FieldId) (reference : ResolvedGroupReference)
    (predicateReference : Predicate → Option (GroupPresenceOperator × ResolvedGroupReference) := fun _ => none) : Bool :=
  model.computationProtectsGroup producer reference.path (fun leaf => match leaf with
    | .predicate source => predicateReference source
    | leaf => leaf.groupReference?)
    ((steps.filter (fun step => targetOf step == producer)).flatMap conditionsOf)

end A12Kernel
