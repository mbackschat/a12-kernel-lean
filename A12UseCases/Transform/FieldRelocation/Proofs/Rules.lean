module

public import A12Kernel.Elaboration.ValidationRule.Execution
public import A12UseCases.Transform.FieldRelocation.Proofs.Documents
public import A12Kernel.Proofs.EnumerationDeclarationNotification
public import A12Kernel.Proofs.ConditionTree
import all A12Kernel.Elaboration.ValidationCondition
import all A12Kernel.Elaboration.ValidationCondition.Core
import all A12Kernel.Elaboration.ValidationCondition.Evaluation
import all A12Kernel.Elaboration.ValidationCondition.Iteration
import all A12Kernel.Elaboration.ValidationCondition.StaticIteration
import all A12Kernel.Elaboration.ValidationRule.ErrorPlacement
import all A12Kernel.Elaboration.ValidationRule.Execution
import all A12UseCases.Transform.FieldRelocation.Check
import all A12UseCases.Transform.FieldRelocation.Proofs.Relation
import all A12Kernel.Proofs.EnumerationDeclarationNotification
import all A12Kernel.Proofs.ConditionTree

@[expose] public section

/-! # A relocated field's rules draw the same outcomes -/

namespace A12UseCases.Transform

open A12Kernel

namespace FieldRelocation


/-- Every leaf of a tree satisfies `holds`. -/
def EveryLeaf (holds : Leaf → Prop) : ConditionTree Leaf → Prop
  | .leaf value => holds value
  | .and left right | .or left right => EveryLeaf holds left ∧ EveryLeaf holds right

section Folds

variable {Leaf : Type} {holds : Leaf → Prop}

private theorem evalBoolExcept_congr {read other : Leaf → Except Error Bool}
    (alike : ∀ leaf, holds leaf → read leaf = other leaf) :
    ∀ tree : ConditionTree Leaf, EveryLeaf holds tree → tree.evalBoolExcept read = tree.evalBoolExcept other
  | .leaf _, covered => alike _ covered
  | .and left right, covered | .or left right, covered => by
      have first := evalBoolExcept_congr alike left covered.1
      have second := evalBoolExcept_congr alike right covered.2
      simp only [ConditionTree.evalBoolExcept, ConditionTree.evalBoolM] at first second ⊢
      rw [first, second]

private theorem evalClassificationExcept_congr {read other : Leaf → Except Error Verdict}
    (alike : ∀ leaf, holds leaf → read leaf = other leaf) :
    ∀ tree : ConditionTree Leaf, EveryLeaf holds tree →
      tree.evalClassificationExcept read = tree.evalClassificationExcept other
  | .leaf _, covered => alike _ covered
  | .and left right, covered | .or left right, covered => by
      have first := evalClassificationExcept_congr alike left covered.1
      have second := evalClassificationExcept_congr alike right covered.2
      simp only [ConditionTree.evalClassificationExcept, ConditionTree.evalClassificationM] at first second ⊢
      rw [first, second]

private theorem evalVerdictExcept_congr {read other : Leaf → Except Error Verdict}
    (alike : ∀ leaf, holds leaf → read leaf = other leaf) :
    ∀ tree : ConditionTree Leaf, EveryLeaf holds tree →
      tree.evalVerdictExcept read = tree.evalVerdictExcept other
  | .leaf _, covered => alike _ covered
  | .and left right, covered | .or left right, covered => by
      simp only [ConditionTree.evalVerdictExcept, evalVerdictExcept_congr alike left covered.1,
        evalVerdictExcept_congr alike right covered.2]

private theorem evalVerdictExcept_map (translate : Source → Target) (read : Target → Except Error Verdict) :
    ∀ tree : ConditionTree Source,
      (tree.map translate).evalVerdictExcept read = tree.evalVerdictExcept (fun leaf => read (translate leaf))
  | .leaf _ => rfl
  | .and left right | .or left right => by
      simp only [ConditionTree.map, ConditionTree.evalVerdictExcept, evalVerdictExcept_map translate read left,
        evalVerdictExcept_map translate read right]

private theorem anyLeaf_map (translate : Source → Target) (holds : Target → Bool) :
    ∀ tree : ConditionTree Source,
      (tree.map translate).anyLeaf holds = tree.anyLeaf (fun leaf => holds (translate leaf))
  | .leaf _ => rfl
  | .and left right | .or left right => by
      simp only [ConditionTree.map, ConditionTree.anyLeaf, anyLeaf_map translate holds left,
        anyLeaf_map translate holds right]

private theorem evalBool_map (translate : Source → Target) (holds : Target → Bool) :
    ∀ tree : ConditionTree Source,
      (tree.map translate).evalBool holds = tree.evalBool (fun leaf => holds (translate leaf))
  | .leaf _ => rfl
  | .and left right | .or left right => by
      simp only [ConditionTree.map, ConditionTree.evalBool, evalBool_map translate holds left,
        evalBool_map translate holds right]

end Folds

/-- A covered leaf reads alike in both models: its group holds the moved field in both or in neither, and
no field it names repeats. -/
def Reads (move : FieldRelocation) (origin : GroupPath) (source : FlatModel) (leaf : RelocatableLeaf) : Prop :=
  match leaf with
  | .flat condition =>
      (ValidationConditionLeaf.flat (model := source) condition).requiresAddressedValidation = false
  | .groupPresence _ reference => move.keepsGroup origin reference.path = true

theorem relocatable_covers {move : FieldRelocation} {origin : GroupPath} :
    ∀ {condition : ValidationCondition source} {covered : ConditionTree RelocatableLeaf},
      move.relocatable origin condition = .ok covered →
        condition = covered.map (RelocatableLeaf.toLeaf source) ∧ EveryLeaf (move.Reads origin source) covered
  | .leaf leaf, covered, accepted => by
      cases leaf with
      | flat condition =>
          by_cases addressed :
              (ValidationConditionLeaf.flat (model := source) condition).requiresAddressedValidation = true
          · simp [relocatable, RelocatableLeaf.ofLeaf?, addressed] at accepted
          · simp [relocatable, RelocatableLeaf.ofLeaf?, addressed, RelocatableLeaf.groupPath?] at accepted
            subst accepted
            exact ⟨rfl, by simpa [EveryLeaf, Reads] using addressed⟩
      | groupPresence operator reference =>
          by_cases keeps : move.keepsGroup origin reference.path = true
          · simp [relocatable, RelocatableLeaf.ofLeaf?, RelocatableLeaf.groupPath?, Option.filter, keeps] at accepted
            subst accepted
            exact ⟨rfl, keeps⟩
          · simp [relocatable, RelocatableLeaf.ofLeaf?, RelocatableLeaf.groupPath?, Option.filter, keeps] at accepted
      | _ => simp [relocatable, RelocatableLeaf.ofLeaf?] at accepted
  | .and left right, covered, accepted | .or left right, covered, accepted => by
      simp only [relocatable, bind, Except.bind, pure, Except.pure] at accepted
      cases first : move.relocatable origin left with
      | error _ => simp [first] at accepted
      | ok coveredLeft =>
        cases second : move.relocatable origin right with
        | error _ => simp [first, second] at accepted
        | ok coveredRight =>
          simp only [first, second, Except.ok.injEq] at accepted
          subst accepted
          have ⟨leftSame, leftReads⟩ := relocatable_covers first
          have ⟨rightSame, rightReads⟩ := relocatable_covers second
          exact ⟨by rw [leftSame, rightSame]; rfl, leftReads, rightReads⟩

/-- The context a nonrepeatable rule is evaluated in: the checked document's own scalar view, at no row. -/
structure ScalarView (world : World) (checked : CheckedDocument model)
    (context : AddressedValidationEvaluationContext model) : Prop where
  fields : context.scalar.fields = checked.flatContext.withWorld world
  outer : context.outer = []
  unindexed : context.unindexed = []
  input : ∃ selected, context.input = .checked checked selected

section Conditions

variable {move : FieldRelocation} {origin : GroupPath} {source target : FlatModel}
  {before : CheckedDocument source} {after : CheckedDocument target} {world : World}
  {contextBefore : AddressedValidationEvaluationContext source}
  {contextAfter : AddressedValidationEvaluationContext target}

private theorem requiresAddressed_flat (related : move.Relates origin source target) (condition : FlatConditionLeaf) :
    (ValidationConditionLeaf.flat (model := target) condition).requiresAddressedValidation =
      (ValidationConditionLeaf.flat (model := source) condition).requiresAddressedValidation := by
  rw [Bool.eq_iff_iff]
  simp only [ValidationConditionLeaf.requiresAddressedValidation, List.any_eq_true, related.fields_iff]
  constructor
  · rintro ⟨_, ⟨prior, member, rfl⟩, held⟩; exact ⟨prior, member, by simpa using held⟩
  · rintro ⟨prior, member, held⟩; exact ⟨_, ⟨prior, member, rfl⟩, by simpa using held⟩

private theorem leafVerdict (agrees : Agrees before after) (related : move.Relates origin source target)
    (viewBefore : ScalarView world before contextBefore) (viewAfter : ScalarView world after contextAfter)
    (leaf : RelocatableLeaf) (reads : move.Reads origin source leaf) :
    (leaf.toLeaf target).evalAddressedWithRepetitionNotUnique contextAfter none =
      (leaf.toLeaf source).evalAddressedWithRepetitionNotUnique contextBefore none := by
  cases leaf with
  | flat condition =>
      have still := (requiresAddressed_flat related condition).trans reads
      simp only [Reads] at reads
      simp only [RelocatableLeaf.toLeaf, ValidationConditionLeaf.evalAddressedWithRepetitionNotUnique,
        ValidationConditionLeaf.evalAddressed, reads, still, Bool.not_false, ↓reduceIte, viewBefore.fields,
        viewAfter.fields, agrees.flatContext related]
      rfl
  | groupPresence operator reference =>
      obtain ⟨_, inputBefore⟩ := viewBefore.input
      obtain ⟨_, inputAfter⟩ := viewAfter.input
      simp only [RelocatableLeaf.toLeaf, ValidationConditionLeaf.evalAddressedWithRepetitionNotUnique,
        ValidationConditionLeaf.evalAddressed, inputBefore, inputAfter, viewBefore.outer, viewAfter.outer,
        AddressedValidationEvaluationContext.groupPresenceReleased, viewBefore.unindexed, viewAfter.unindexed,
        agrees.groupPresence related reads]

private theorem bind_congr {first second : Except Error α} {next other : α → Except Error β}
    (same : first = second) (alike : ∀ value, next value = other value) :
    (first >>= next) = (second >>= other) := by
  subst same
  cases first with
  | error _ => rfl
  | ok value => exact alike value

private theorem conditionVerdict (agrees : Agrees before after) (related : move.Relates origin source target)
    (viewBefore : ScalarView world before contextBefore) (viewAfter : ScalarView world after contextAfter)
    {covered : ConditionTree RelocatableLeaf} (reads : EveryLeaf (move.Reads origin source) covered) :
    ValidationCondition.evalAddressedWithRepetitionNotUniqueResult
        (covered.map (RelocatableLeaf.toLeaf target)) contextAfter none =
      ValidationCondition.evalAddressedWithRepetitionNotUniqueResult
        (covered.map (RelocatableLeaf.toLeaf source)) contextBefore none := by
  have classify : (fun leaf : RelocatableLeaf => (leaf.toLeaf target).requiresClassificationPass) =
      fun leaf => (leaf.toLeaf source).requiresClassificationPass := by
    funext leaf
    cases leaf with
    | flat condition => cases condition <;> rfl
    | groupPresence _ _ => rfl
  have custom (model : FlatModel) : (covered.map (RelocatableLeaf.toLeaf model)).anyLeaf
      (fun | .customCondition _ => true | _ => false) = false := by
    rw [anyLeaf_map]
    induction covered with
    | leaf leaf => cases leaf <;> rfl
    | and _ _ left right | or _ _ left right => simp [ConditionTree.anyLeaf, left reads.1, right reads.2]
  have flags : (covered.map (RelocatableLeaf.toLeaf target)).anyLeaf
        ValidationConditionLeaf.requiresClassificationPass =
      (covered.map (RelocatableLeaf.toLeaf source)).anyLeaf
        ValidationConditionLeaf.requiresClassificationPass := by
    rw [anyLeaf_map, anyLeaf_map, classify]
  unfold ValidationCondition.evalAddressedWithRepetitionNotUniqueResult ValidationCondition.evalWithTemporalResult
  have skips (model : FlatModel) {Failure : Type} {result other : Except Failure Verdict} :
      (if (covered.map (RelocatableLeaf.toLeaf model)).anyLeaf
        (fun | .customCondition _ => true | _ => false) = true then result else other) = other := by
    rw [custom model]; rfl
  dsimp only
  congr 1
  refine (skips target).trans (Eq.trans ?_ (skips source).symm)
  cases covered with
  | leaf leaf =>
      have same := leafVerdict agrees related viewBefore viewAfter leaf reads
      cases leaf <;> simp only [ConditionTree.map, RelocatableLeaf.toLeaf] at same ⊢ <;> rw [same]
  | and left right | or left right =>
      have same := fun leaf held => leafVerdict agrees related viewBefore viewAfter leaf held
      refine bind_congr ?_ fun holds => ?_
      · refine (ConditionTree.evalBoolExcept_map _ _ _).trans (Eq.trans ?_ (ConditionTree.evalBoolExcept_map _ _ _).symm)
        refine evalBoolExcept_congr (fun leaf held => ?_) _ reads
        have same := same leaf held
        cases leaf <;> simp only [RelocatableLeaf.toLeaf] at same ⊢ <;> rw [same]
      · cases holds
        · refine (evalVerdictExcept_map _ _ _).trans (Eq.trans ?_ (evalVerdictExcept_map _ _ _).symm)
          refine evalVerdictExcept_congr (fun leaf held => ?_) _ reads
          have same := same leaf held
          cases leaf <;> simp only [RelocatableLeaf.toLeaf] at same ⊢ <;> rw [same]
        · simp only [↓reduceIte]
          erw [flags]
          split
          · refine (ConditionTree.evalClassificationExcept_map _ _ _).trans
              (Eq.trans ?_ (ConditionTree.evalClassificationExcept_map _ _ _).symm)
            refine evalClassificationExcept_congr (fun leaf held => ?_) _ reads
            have same := same leaf held
            cases leaf <;> simp only [RelocatableLeaf.toLeaf] at same ⊢ <;> rw [same]
          · refine (evalVerdictExcept_map _ _ _).trans (Eq.trans ?_ (evalVerdictExcept_map _ _ _).symm)
            refine evalVerdictExcept_congr (fun leaf held => ?_) _ reads
            have same := same leaf held
            cases leaf <;> simp only [RelocatableLeaf.toLeaf] at same ⊢ <;> rw [same]

end Conditions

/-! ## Rules -/

section Rules

variable {move : FieldRelocation} {origin : GroupPath} {source target : FlatModel}

/-- A whole root holds the moved field in both models or in neither. -/
private theorem Relates.keepsRoot (related : move.Relates origin source target) (path : GroupPath) :
    move.keepsGroup origin (path.take 1) = true := by
  rw [keepsGroup_iff]
  have roots := related.root
  cases path with
  | nil => simp [GroupPath.isPrefixOf]
  | cons first rest =>
      cases left : origin <;> cases right : move.groupPath <;> simp_all [GroupPath.isPrefixOf]

private theorem length_eq_of_same_members {left right : List String}
    (same : ∀ value, value ∈ left ↔ value ∈ right) : left.eraseDups.length = right.eraseDups.length :=
  ((List.perm_ext_iff_of_nodup (eraseDups_nodup_of_length_le _ left Nat.le.refl)
    (eraseDups_nodup_of_length_le _ right Nat.le.refl)).mpr (by simpa using same)).length_eq

/-- The two readings of one covered tree name the same fields. -/
private theorem referencesField_eq (related : move.Relates origin source target) (field : FieldId) :
    ∀ {covered : ConditionTree RelocatableLeaf}, EveryLeaf (move.Reads origin source) covered →
      ValidationCondition.referencesField (covered.map (RelocatableLeaf.toLeaf target)) field =
        ValidationCondition.referencesField (covered.map (RelocatableLeaf.toLeaf source)) field
  | .leaf (.flat _), _ => rfl
  | .leaf (.groupPresence _ reference), reads => by
      simp only [ValidationCondition.referencesField, ConditionTree.map, ConditionTree.anyLeaf,
        RelocatableLeaf.toLeaf, ValidationConditionLeaf.referencesField, ResolvedGroupReference.referencesField,
        related.lookup]
      cases found : source.lookupUniqueId field with
      | error _ => rfl
      | ok declaration =>
          exact related.group_of_place (lookupUniqueId_ok_mem found).1 reads
  | .and left right, reads | .or left right, reads => by
      have first := referencesField_eq related field reads.1
      have second := referencesField_eq related field reads.2
      simp only [ValidationCondition.referencesField, ConditionTree.map, ConditionTree.anyLeaf] at first second ⊢
      rw [first, second]

private theorem structuralGroups_eq : ∀ covered : ConditionTree RelocatableLeaf,
    ValidationCondition.structuralGroups (covered.map (RelocatableLeaf.toLeaf target)) =
      ValidationCondition.structuralGroups (covered.map (RelocatableLeaf.toLeaf source))
  | .leaf (.flat _) | .leaf (.groupPresence _ _) => rfl
  | .and left right | .or left right => by
      simp only [ConditionTree.map, ValidationCondition.structuralGroups, structuralGroups_eq left,
        structuralGroups_eq right]

/-- The rule evaluates without root content in both models or in neither. -/
private theorem canFireOnEmpty_eq (related : move.Relates origin source target)
    {covered : ConditionTree RelocatableLeaf} (reads : EveryLeaf (move.Reads origin source) covered) :
    ValidationCondition.canFireOnEmpty (covered.map (RelocatableLeaf.toLeaf target)) =
      ValidationCondition.canFireOnEmpty (covered.map (RelocatableLeaf.toLeaf source)) := by
  have leaves : (fun leaf : RelocatableLeaf => (leaf.toLeaf target).canFireOnEmpty) =
      fun leaf => (leaf.toLeaf source).canFireOnEmpty := by funext leaf; cases leaf <;> rfl
  have lifts : (fun leaf : RelocatableLeaf => (leaf.toLeaf target).liftsEmptyGate) =
      fun leaf => (leaf.toLeaf source).liftsEmptyGate := by funext leaf; cases leaf <;> rfl
  unfold ValidationCondition.canFireOnEmpty ValidationCondition.referencesMultipleRoots
    ValidationCondition.referencedRoots
  rw [evalBool_map, evalBool_map, anyLeaf_map, anyLeaf_map, leaves, lifts, structuralGroups_eq covered]
  congr 3
  refine length_eq_of_same_members fun root => ?_
  simp only [List.mem_append, List.mem_filterMap, related.fields_iff]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨_, ⟨prior, member, rfl⟩, named⟩
    exact ⟨prior, member, by
      rwa [place_id, related.fieldRoot member, referencesField_eq related _ reads] at named⟩
  · rintro ⟨prior, member, named⟩
    exact ⟨_, ⟨prior, member, rfl⟩, by
      rwa [place_id, related.fieldRoot member, referencesField_eq related _ reads]⟩

/-- `after` states the rule `before` states, its condition carried across by the check. -/
structure Relocated (move : FieldRelocation) (origin : GroupPath)
    (before : CheckedResolvedValidationRule source) (after : CheckedResolvedValidationRule target) : Prop where
  condition : move.relocateCondition origin target before.condition.core = .ok after.condition.core
  errorEntity : after.errorEntity = before.errorEntity
  errorCode : after.errorCode = before.errorCode
  severity : after.severity = before.severity

/-- An outcome whose message, if it fired one, reads `text`. -/
def respelled (text : ResolvedMessageText) : FlatRuleOutcome → FlatRuleOutcome
  | .fired message => .fired { message with text }
  | silent => silent

variable {ruleBefore : CheckedResolvedValidationRule source} {ruleAfter : CheckedResolvedValidationRule target}
  {before : CheckedDocument source} {after : CheckedDocument target} {world : World}
  {contextBefore : AddressedValidationEvaluationContext source}
  {contextAfter : AddressedValidationEvaluationContext target}

private theorem Relocated.covered (relocated : move.Relocated origin ruleBefore ruleAfter) :
    ∃ covered : ConditionTree RelocatableLeaf, EveryLeaf (move.Reads origin source) covered ∧
      ruleBefore.condition.core = covered.map (RelocatableLeaf.toLeaf source) ∧
      ruleAfter.condition.core = covered.map (RelocatableLeaf.toLeaf target) := by
  have condition := relocated.condition
  unfold relocateCondition at condition
  cases accepted : move.relocatable origin ruleBefore.condition.core with
  | error _ => simp [accepted, Except.map] at condition
  | ok covered =>
      simp only [accepted, Except.map, Except.ok.injEq] at condition
      have ⟨same, reads⟩ := relocatable_covers accepted
      exact ⟨covered, reads, same, condition.symm⟩

/-- The error entity keeps its repeatable levels, its pinned levels and its root. -/
private theorem Relocated.placement (related : move.Relates origin source target)
    (relocated : move.Relocated origin ruleBefore ruleAfter) :
    ruleAfter.errorPlacement.repeatableScope = ruleBefore.errorPlacement.repeatableScope ∧
      ruleAfter.errorPlacement.unindexed = ruleBefore.errorPlacement.unindexed ∧
      ruleAfter.errorPlacement.groupPath.take 1 = ruleBefore.errorPlacement.groupPath.take 1 := by
  have ownedBefore := ruleBefore.errorPlacementOwned
  have ownedAfter := ruleAfter.errorPlacementOwned
  rw [relocated.errorEntity] at ownedAfter
  cases entity : ruleBefore.errorEntity with
  | field field =>
      simp only [entity, FlatModel.ruleErrorPlacement, related.lookup] at ownedBefore ownedAfter
      cases found : source.lookupUniqueId field with
      | error _ => simp [found] at ownedBefore
      | ok declaration =>
          simp only [found, Except.map, Except.ok.injEq] at ownedBefore ownedAfter
          rw [← ownedBefore, ← ownedAfter]
          refine ⟨place_scope _ _, rfl, ?_⟩
          have root := related.fieldRoot (lookupUniqueId_ok_mem found).1
          simp only [RuleErrorPlacement.groupPath]
          cases left : (move.place declaration).groupPath <;> cases right : declaration.groupPath <;>
            simp_all
  | group path =>
      simp only [entity, FlatModel.ruleErrorPlacement, related.scopeFor] at ownedBefore ownedAfter
      split at ownedBefore
      · cases ownedBefore
      split at ownedAfter
      · cases ownedAfter
      simp only [Except.ok.injEq] at ownedBefore ownedAfter
      rw [← ownedBefore, ← ownedAfter]
      refine ⟨rfl, ?_, rfl⟩
      simp only [RuleErrorPlacement.unindexed, FlatModel.repeatableGroupAtPath?, related.groups]

/-- The root's content opens both rules or neither. -/
private theorem Relocated.rootContent (related : move.Relates origin source target) (agrees : Agrees before after)
    (relocated : move.Relocated origin ruleBefore ruleAfter) (environment : Env) :
    ruleAfter.ordinaryOnceRootHasContent after environment =
      ruleBefore.ordinaryOnceRootHasContent before environment := by
  unfold CheckedResolvedValidationRule.ordinaryOnceRootHasContent
  rw [(relocated.placement related).2.2]
  simp only [related.scopeFor, agrees.dispatched related (related.keepsRoot _)]

/-- **A relocated scalar rule draws the same outcome** in its own words: the same verdict, message type,
code, severity and error address, at either setting of the root gate. -/
private theorem Relocated.outcome (related : move.Relates origin source target) (agrees : Agrees before after)
    (relocated : move.Relocated origin ruleBefore ruleAfter)
    (viewBefore : ScalarView world before contextBefore) (viewAfter : ScalarView world after contextAfter)
    (hasContent : Bool) (registryBefore : CustomValidationRegistry source)
    (registryAfter : CustomValidationRegistry target) :
    ruleAfter.evalAddressedFull contextAfter hasContent registryAfter =
      (ruleBefore.evalAddressedFull contextBefore hasContent registryBefore).map
        (respelled ruleAfter.messagePlan.render) := by
  obtain ⟨covered, reads, coreBefore, coreAfter⟩ := relocated.covered
  have viewBefore : ScalarView world before
      (ruleBefore.withCustomConditions contextBefore .all registryBefore) :=
    ⟨viewBefore.fields, viewBefore.outer, viewBefore.unindexed, viewBefore.input⟩
  have viewAfter : ScalarView world after
      (ruleAfter.withCustomConditions contextAfter .all registryAfter) :=
    ⟨viewAfter.fields, viewAfter.outer, viewAfter.unindexed, viewAfter.input⟩
  unfold CheckedResolvedValidationRule.evalAddressedFull ResolvedValidationRule.evalAddressedFull
    ResolvedValidationRule.evalAddressedFullAt
  simp only [CheckedResolvedValidationRule.core, coreBefore, coreAfter, canFireOnEmpty_eq related reads,
    conditionVerdict agrees related viewBefore viewAfter reads]
  split
  · rfl
  · split
    · next verdict _ =>
        cases verdict <;> simp [ResolvedRule.emitAt, ResolvedRule.emitAtCoordinates, respelled, pure, Except.pure,
          Except.map, relocated.errorEntity, relocated.errorCode, relocated.severity]
    · rfl
    · simp [ResolvedRule.emitAt, ResolvedRule.emitRuntimeFailureAt, ResolvedRule.emitAtCoordinates, respelled,
        pure, Except.pure, Except.map, relocated.errorEntity, relocated.errorCode, relocated.severity]

private theorem mergedNone : ∀ {scopes : List (Option (List RepeatableLevel))}, (∀ scope ∈ scopes, scope = none) →
    ValidationCondition.mergeIterationScopeList scopes = .ok none
  | [], _ => rfl
  | scope :: rest, every => by
      have first := every scope (by simp)
      subst first
      simp only [ValidationCondition.mergeIterationScopeList,
        mergedNone (scopes := rest) fun scope member => every scope (by simp [member])]
      rfl

private theorem flatScope {model : FlatModel} {condition : FlatConditionLeaf}
    (still : (ValidationConditionLeaf.flat (model := model) condition).requiresAddressedValidation = false) :
    ValidationCondition.flatConditionIterationScope model condition = .ok none := by
  unfold ValidationCondition.flatConditionIterationScope
  refine mergedNone fun scope listed => ?_
  simp only [List.mem_map, List.mem_filter] at listed
  obtain ⟨declaration, ⟨member, named⟩, rfl⟩ := listed
  simp only [ValidationConditionLeaf.requiresAddressedValidation, List.any_eq_false] at still
  have := still declaration member
  simp_all

private theorem iterationScope_eq (related : move.Relates origin source target) :
    ∀ {covered : ConditionTree RelocatableLeaf}, EveryLeaf (move.Reads origin source) covered →
      ValidationCondition.ordinaryIterationScope (covered.map (RelocatableLeaf.toLeaf target)) =
        ValidationCondition.ordinaryIterationScope (covered.map (RelocatableLeaf.toLeaf source))
  | .leaf (.flat condition), reads => by
      simp only [ConditionTree.map, RelocatableLeaf.toLeaf, ValidationCondition.ordinaryIterationScope,
        flatScope reads, flatScope ((requiresAddressed_flat related condition).trans reads)]
  | .leaf (.groupPresence _ _), _ => by
      simp only [ConditionTree.map, RelocatableLeaf.toLeaf, ValidationCondition.ordinaryIterationScope,
        related.scopeFor]
  | .and left right, reads | .or left right, reads => by
      simp only [ConditionTree.map, ValidationCondition.ordinaryIterationScope,
        iterationScope_eq related reads.1, iterationScope_eq related reads.2]

/-- A rule that runs once at no row does so in both models. -/
private theorem Relocated.iterationPlan (related : move.Relates origin source target)
    (relocated : move.Relocated origin ruleBefore ruleAfter) :
    ruleAfter.ordinaryIterationPlan = ruleBefore.ordinaryIterationPlan := by
  obtain ⟨covered, reads, coreBefore, coreAfter⟩ := relocated.covered
  have scope : ruleAfter.iterationScope = ruleBefore.iterationScope := by
    have ownedBefore := ruleBefore.iterationScopeOwned
    have ownedAfter := ruleAfter.iterationScopeOwned
    rw [coreBefore] at ownedBefore
    rw [coreAfter, iterationScope_eq related reads, ownedBefore] at ownedAfter
    exact (Except.ok.inj ownedAfter).symm
  have placement := relocated.placement related
  unfold CheckedResolvedValidationRule.ordinaryIterationPlan CheckedResolvedValidationRule.iteratedScope
  rw [scope, placement.1, placement.2.1]

/-- **An accepted relocation leaves a scalar rule's validation unchanged.** For the same stored data, checked
by each model and carrying each model's own requirement findings, the rule runs on the same plan, passes or
fails the same root gate and draws the same outcome, its message spelled by the target rule's own plan. The
contexts bind no row, so for a rule that runs per row, or once with a level pinned, only the plan and the
gate at the empty environment are claimed. -/
theorem relocation_preserves_validation (accepted : move.check source target = .ok origin)
    [FlatModel.Validity source] [FlatModel.Validity target] {compile : StringPatternCompiler}
    {preparedBefore : PreparedFlatStringContext source compile}
    {preparedAfter : PreparedFlatStringContext target compile}
    (preparesBefore : prepareFlatStringContext world compile source = .ok preparedBefore)
    (preparesAfter : prepareFlatStringContext world compile target = .ok preparedAfter)
    {locale : String} {data : DocumentData} {fullBefore : CheckedDocument source}
    {fullAfter : CheckedDocument target}
    (checksBefore : checkDocument preparedBefore locale data = .ok before)
    (checksAfter : checkDocument preparedAfter locale data = .ok after)
    (findsBefore : before.fullValidationDocument = .ok fullBefore)
    (findsAfter : after.fullValidationDocument = .ok fullAfter)
    (relocated : move.Relocated origin ruleBefore ruleAfter)
    (viewBefore : ScalarView world fullBefore contextBefore)
    (viewAfter : ScalarView world fullAfter contextAfter)
    (registryBefore : CustomValidationRegistry source) (registryAfter : CustomValidationRegistry target) :
    ruleAfter.ordinaryIterationPlan = ruleBefore.ordinaryIterationPlan ∧
      ruleAfter.ordinaryOnceRootHasContent fullAfter [] = ruleBefore.ordinaryOnceRootHasContent fullBefore [] ∧
      ∀ hasContent, ruleAfter.evalAddressedFull contextAfter hasContent registryAfter =
        (ruleBefore.evalAddressedFull contextBefore hasContent registryBefore).map
          (respelled ruleAfter.messagePlan.render) := by
  have related := relates_of_check accepted
  have agrees := relocatedFindings related
    (relocatedDocuments_agree related preparesBefore preparesAfter checksBefore checksAfter)
    findsBefore findsAfter
  exact ⟨relocated.iterationPlan related, relocated.rootContent related agrees [], fun hasContent =>
    relocated.outcome related agrees viewBefore viewAfter hasContent registryBefore registryAfter⟩

/-- **A rename meets none of the location conditions**: no group gains or loses the field, so every rule over
covered leaves crosses, whatever groups it asks. -/
theorem rename_crosses_every_group (same : move.groupPath = origin) {condition : ValidationCondition source}
    {refusal : FieldRelocationRefusal} (refused : move.relocatable origin condition = .error refusal) :
    refusal = .undecidedCondition := by
  have keeps (path : GroupPath) : move.keepsGroup origin path = true := by simp [keepsGroup, same]
  induction condition generalizing refusal with
  | leaf leaf =>
      unfold relocatable at refused
      split at refused
      · exact (Except.error.inj refused).symm
      · split at refused
        · next held => simp [keeps] at held
        · cases refused
  | and left right first second | or left right first second =>
      simp only [relocatable, bind, Except.bind, pure, Except.pure] at refused
      split at refused
      · next held => exact first (held.trans (by simpa using refused))
      · split at refused
        · next held => exact second (held.trans (by simpa using refused))
        · cases refused

end Rules

end FieldRelocation

end A12UseCases.Transform
