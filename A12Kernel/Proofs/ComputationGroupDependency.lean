module

public import A12Kernel.Semantics.ComputationGroupDependency
public import A12Kernel.Elaboration.ComputationGroupDependency
public import A12Kernel.Elaboration.ComputationNumericGuard
import all A12Kernel.Semantics.ComputationGroupDependency
import all A12Kernel.Elaboration.ComputationGroupDependency
import all A12Kernel.Elaboration.ComputationNumericGuard
import all A12Kernel.Elaboration.ComputationPredicate

@[expose] public section

/-! # Syntactic group-protection laws

These laws connect the shared Boolean fold to the dependency profile and establish that its
exemptions cannot erase ordinary reads. They make no runtime truth or kernel-equivalence claim.
-/

namespace A12Kernel.ComputationGroupDependency

theorem conditionProtects_and (protectsLeaf : Leaf → Bool)
    (left right : ConditionTree Leaf) :
    conditionProtects protectsLeaf (.and left right) =
      (conditionProtects protectsLeaf left || conditionProtects protectsLeaf right) := by
  simp only [conditionProtects, ConditionTree.evalBool]
  cases left.evalBool (fun leaf => !protectsLeaf leaf) <;>
    cases right.evalBool (fun leaf => !protectsLeaf leaf) <;> rfl

theorem conditionProtects_or (protectsLeaf : Leaf → Bool)
    (left right : ConditionTree Leaf) :
    conditionProtects protectsLeaf (.or left right) =
      (conditionProtects protectsLeaf left && conditionProtects protectsLeaf right) := by
  simp only [conditionProtects, ConditionTree.evalBool]
  cases left.evalBool (fun leaf => !protectsLeaf leaf) <;>
    cases right.evalBool (fun leaf => !protectsLeaf leaf) <;> rfl

/-- Without implicit guards, inserting an absent condition leaves the profile unchanged, even
though it can change first-match execution. The fixed split-target grid separates these roles. -/
theorem alternativesProtect_insert_absent (protectsLeaf : Leaf → Bool)
    (before after : List (Option (ConditionTree Leaf))) :
    alternativesProtect protectsLeaf (before ++ none :: after) =
      alternativesProtect protectsLeaf (before ++ after) := by
  simp [alternativesProtect, List.filterMap_append]

theorem requiresProducer_of_ordinary (conditionalReference sameTarget producerProtected : Bool) :
    requiresProducer true conditionalReference sameTarget producerProtected = true := by
  rfl

/-- An implicit condition that misses the queried group prevents protection at that group,
regardless of every explicit alternative around it. -/
theorem alternativesProtect_insert_unprotected (protectsLeaf : Leaf → Bool)
    (before after : List (Option (ConditionTree Leaf))) :
    alternativesProtect protectsLeaf (before ++ none :: after) (some false) = false := by
  simp [alternativesProtect, List.filterMap_append]

theorem alternativesProtect_perm (protectsLeaf : Leaf → Bool)
    {left right : List (Option (ConditionTree Leaf))} (permuted : left.Perm right)
    (absentProtection : Option Bool := none) :
    alternativesProtect protectsLeaf left absentProtection =
      alternativesProtect protectsLeaf right absentProtection := by
  have profiles := permuted.filterMap (fun condition =>
    (condition.map (conditionProtects protectsLeaf)).or absentProtection)
  dsimp only [alternativesProtect]
  rw [profiles.isEmpty_eq, profiles.all_eq]

end A12Kernel.ComputationGroupDependency

namespace A12Kernel

/-- Implicit guard expansion cannot erase any authored operand. This is an inventory law,
not a claim that every operand creates a scheduling edge or is read during evaluation. -/
theorem computationOperandField_of_reference (model : FlatModel) (target field : FieldId)
    (references : FieldId → Bool)
    (conditions : List (Option (ComputationConditionOf Atom Predicate)))
    (predicateReference : Predicate → Option (GroupPresenceOperator × ResolvedGroupReference))
    (referenced : references field = true) :
    computationOperandField model target references conditions field predicateReference = true := by
  simp [computationOperandField, referenced]

/-- Nonrepeatable targets cannot introduce an implicit group operand. -/
theorem computationImplicitOperand_nonrepeatable (model : FlatModel) (target field : FieldId)
    (declaration : FlatFieldDecl)
    (groupLeaf : Leaf → Option (GroupPresenceOperator × ResolvedGroupReference))
    (conditions : List (Option (ConditionTree Leaf)))
    (resolved : model.lookupUniqueId target = .ok declaration)
    (fixed : declaration.repeatableScope = []) :
    model.computationImplicitOperand target groupLeaf conditions field = false := by
  simp [FlatModel.computationImplicitOperand, resolved, fixed]

theorem negativeGroupRead_preservesOperandDependency (reference : ResolvedGroupReference)
    (model : FlatModel) (consumer producer : FieldId) (producerProtected : Bool) :
    reference.requiresComputationProducer .notFilled model consumer producer producerProtected =
      reference.referencesField model producer := by
  simp [ResolvedGroupReference.requiresComputationProducer,
    ComputationGroupDependency.requiresProducer]

theorem positiveGroupRead_excludesOwnDependency (reference : ResolvedGroupReference)
    (model : FlatModel) (target : FieldId) (producerProtected : Bool) :
    reference.requiresComputationProducer .filled model target target producerProtected = false := by
  cases member : reference.referencesField model target <;>
    simp [ResolvedGroupReference.requiresComputationProducer,
      ComputationGroupDependency.requiresProducer, member]

theorem implicitGroupProtection_preserved (model : FlatModel) (target : FieldId)
    (declaration : FlatFieldDecl)
    (queriedGroup : GroupPath)
    (groupLeaf : Leaf → Option (GroupPresenceOperator × ResolvedGroupReference))
    (conditions : List (Option (ConditionTree Leaf)))
    (resolved : model.lookupUniqueId target = .ok declaration)
    (ownedGroup : model.hasGroupPath queriedGroup = true)
    (implicitProtection : model.computationImplicitGroupProtection declaration.groupPath queriedGroup = true) :
    model.computationProtectsGroup target queriedGroup groupLeaf conditions = true := by
  simp [FlatModel.computationProtectsGroup, resolved, ownedGroup, implicitProtection]

/-- Self-dependency is exactly the static target ban for every typed leaf family. -/
theorem computationConditionOf_requires_own (condition : ComputationConditionOf Atom Predicate)
    (references : Atom → FieldId → Bool) (predicateReferences : Predicate → FieldId → Bool)
    (target : FieldId) (producerProtected : ResolvedGroupReference → Bool) :
    ComputationConditionOf.requiresProducerWith condition references predicateReferences
      target target producerProtected =
      ComputationConditionOf.forbidsTargetWith condition references predicateReferences target := by
  induction condition with
  | leaf leaf =>
      cases leaf with
      | groupPresence operator source =>
          cases kind : source.dependencyKind <;> cases operator <;>
            simp [ComputationConditionOf.requiresProducerWith, kind,
              ComputationConditionOf.forbidsTargetWith,
              ComputationConditionOf.referencesFieldWith, ConditionTree.anyLeaf,
              ComputationGroupDependency.requiresProducer]
      | _ => rfl
  | and left right leftIH rightIH | or left right leftIH rightIH =>
      simp only [ComputationConditionOf.requiresProducerWith,
        ComputationConditionOf.forbidsTargetWith, leftIH, rightIH]

/-- The legacy condition is a specialization of the same structural dependency invariant. -/
@[simp] theorem computationCondition_requires_own (condition : ComputationCondition)
    (target : FieldId) (producerProtected : ResolvedGroupReference → Bool) :
    condition.requiresProducer target target producerProtected = condition.forbidsTarget target :=
  computationConditionOf_requires_own condition _ _ target producerProtected

/-- Filter groups retain the ordinary condition's target-ban and self-dependency invariant. -/
@[simp] theorem correlatedHaving_requires_own (condition : CorrelatedHaving)
    (target : FieldId) (protectedGroup : ResolvedGroupReference → Bool) :
    condition.requiresProducer target target protectedGroup = condition.forbidsTarget target := by
  induction condition with
  | leaf leaf =>
      cases leaf with
      | groupPresence operator origin source =>
          exact computationConditionOf_requires_own
            (.leaf (.groupPresence operator source) : ComputationConditionOf Empty Empty)
            (fun atom => nomatch atom) (fun predicate => nomatch predicate)
            target protectedGroup
      | groupFill operator first rest =>
          exact computationConditionOf_requires_own (havingGroupFillDependencies operator first rest)
            (fun atom => nomatch atom) (fun predicate => nomatch predicate) target protectedGroup
      | _ => rfl
  | and left right leftIH rightIH | or left right leftIH rightIH =>
      simp only [CorrelatedHaving.requiresProducer, CorrelatedHaving.forbidsTarget, leftIH, rightIH]

/-- The atom walk changes only its filter callback, so filter self-dependency equality lifts to every numeric carrier. -/
@[simp] theorem checkedNumericComputationAtom_requires_own (atom : CheckedNumericComputationAtom model)
    (target : FieldId) (protectedGroup : ResolvedGroupReference → Bool) :
    atom.requiresProducer model target target protectedGroup = atom.forbidsTarget model target := by
  unfold CheckedNumericComputationAtom.requiresProducer CheckedNumericComputationAtom.forbidsTarget
  apply congrArg (fun filterReads => atom.referencesWith model target filterReads)
  funext condition
  exact correlatedHaving_requires_own condition target protectedGroup

/-- Reordering computations cannot change a producer's syntactic group profile. -/
theorem computationProducerProtection_perm (model : FlatModel) (targetOf : Step → FieldId)
    (conditionsOf : Step → List (Option (ComputationConditionOf Atom Predicate))) {left right : List Step}
    (permuted : left.Perm right) (producer : FieldId) (reference : ResolvedGroupReference)
    (predicateReference : Predicate → Option (GroupPresenceOperator × ResolvedGroupReference) := fun _ => none) :
    computationProducerProtection model targetOf conditionsOf left producer reference predicateReference =
      computationProducerProtection model targetOf conditionsOf right producer reference predicateReference := by
  unfold computationProducerProtection FlatModel.computationProtectsGroup
  have conditionsPerm := (permuted.filter (fun step => targetOf step == producer)).flatMap_right conditionsOf
  cases resolution : model.lookupUniqueId producer with
  | error error => rfl
  | ok declaration =>
      simp only
      rw [ComputationGroupDependency.alternativesProtect_perm _ conditionsPerm _]

theorem checkedComputationPredicate_requires_own (predicate : CheckedComputationPredicate model)
    (target : FieldId) (protectedGroup : ResolvedGroupReference → Bool) :
    predicate.requiresProducer target target protectedGroup = predicate.forbidsTarget target := by
  have filterOwn : (fun having : CorrelatedHaving => having.requiresProducer target target protectedGroup) =
      (fun having => having.forbidsTarget target) := by
    funext having
    exact correlatedHaving_requires_own having target protectedGroup
  cases predicate <;>
    simp only [CheckedComputationPredicate.requiresProducer, CheckedComputationPredicate.forbidsTarget,
      computationCondition_requires_own, filterOwn]

theorem checkedComputationCondition_requires_own (condition : CheckedComputationCondition model)
    (target : FieldId) (protectedGroup : ResolvedGroupReference → Bool) :
    condition.requiresProducer target target protectedGroup = condition.forbidsTarget target := by
  induction condition with
  | leaf leaf =>
      cases leaf with
      | predicate predicate => exact checkedComputationPredicate_requires_own predicate target protectedGroup
      | groupPresence operator source =>
          simpa only [CheckedComputationCondition.requiresProducer, CheckedComputationCondition.forbidsTarget,
            ComputationConditionOf.requiresProducerWith, ComputationConditionOf.forbidsTargetWith,
            ComputationConditionOf.referencesFieldWith, ConditionTree.anyLeaf] using
              computationConditionOf_requires_own (.leaf (.groupPresence operator source))
                (fun (atom : CheckedNumericComputationAtom model) field => atom.forbidsTarget model field)
                (CheckedComputationPredicate.forbidsTarget (model := model)) target protectedGroup
      | numeric comparison =>
          simp [CheckedComputationCondition.requiresProducer, CheckedComputationCondition.forbidsTarget,
            ComputationConditionOf.requiresProducerWith, ComputationConditionOf.forbidsTargetWith,
            ComputationConditionOf.referencesFieldWith, ConditionTree.anyLeaf]
      | _ => rfl
  | and left right ihLeft ihRight | or left right ihLeft ihRight =>
      simp only [CheckedComputationCondition.requiresProducer, CheckedComputationCondition.forbidsTarget] at ihLeft ihRight ⊢
      simp only [ComputationConditionOf.requiresProducerWith, ComputationConditionOf.forbidsTargetWith, ihLeft, ihRight]

end A12Kernel
