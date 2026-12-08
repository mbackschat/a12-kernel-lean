module

public import A12Kernel.Elaboration.ScalarComputationRun
public import A12Kernel.Elaboration.DocumentStepFieldIds
public import A12Kernel.Elaboration.RepeatableNumberPlan
public import A12Kernel.Elaboration.RowComputationStep
public import A12Kernel.Elaboration.ParallelNumericStep
public import A12Kernel.Elaboration.ParallelPreliminaryAgreement
public import A12Kernel.Elaboration.ComputationFormalInput

public section

/-! # One computation plan over every target kind, fixed and repeatable

The scalar plan runs fixed String, Number and whole-document targets, and the repeatable Number plan
runs Number targets at fixed and row addresses. A model mixing a row target with a target of another
kind needs both at once, so this plan composes them rather than choosing one: every step keeps its own
checked family and evaluator, and the plan owns only the order and what a step reads.

**The order** is the shared authored-order rule (`computationAuthoredOrder`), so a step runs after
its required producer dependencies, with independent steps in supplied order, which the DM reader makes the
Kernel's full-name order.

**What a step reads** is one overlay, the rule both component plans already apply: a completed
target at its exact address through the cell its outcome reads back as, every other address of a
plan target as clean empty, and the immutable document otherwise, so a stale stored value in a plan
target is never read ([`kf459`](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf459)). A Number table
runs through the repeatable Number plan's own fixed and row executors with that overlay as its read;
a String table reads completed fixed targets through their String-family cell, as in the scalar
plan; a whole-document step, row step and parallel Number step read the overlaid document.
Parallel Number steps retain their checked key joins and include index-invalid rows as clean clears.

A **row step** ([`RowComputationStep`](RowComputationStep.lean)) is a checked computation into a
repeatable target of a kind other than Number, run once per instantiated target row by its own carrier.
A **joined row step** ([`ParallelJoinedRowStep`](ParallelJoinedRowStep.lean)) is its key-joined String or
temporal counterpart, which reads the overlaid document like a parallel Number step.
-/

namespace A12Kernel

/-- One plan step with its family retained. A Number table runs at its fixed target or at every row
of its target's scope, by its own reading scope. -/
inductive MixedComputationStep (model : FlatModel) (compilePattern : StringPatternCompiler) where
  | number (table : CheckedNumericComputationTable model)
  | parallel (step : CheckedParallelNumericStep model)
  | string (table : CheckedStringComputationTable model)
  | document (step : CheckedDocumentComputationStep model)
  | rows (step : CheckedRowComputationStep model compilePattern)
  | joinedRows (step : CheckedParallelJoinedRowStep model)

namespace MixedComputationStep

def targetField : MixedComputationStep model compilePattern → FieldId
  | .number table => table.targetField
  | .parallel step => step.targetField
  | .string table => table.targetField
  | .document step => step.target
  | .rows step => step.target
  | .joinedRows step => step.targetField

def referencesField : MixedComputationStep model compilePattern → FieldId → Bool
  | .number table => table.referencesField
  | .parallel step => step.referencesField
  | .string table => table.referencesField
  | .document step => step.referencesField
  | .rows step => step.referencesField
  | .joinedRows step => step.referencesField

/-- Each guard's group-presence projection; a joined guard is typed by its instance view, so the
plan's steps share only this projection. -/
def protectionConditions : MixedComputationStep model compilePattern → List (Option ComputationProtectionView)
  | .number table => table.protectionConditions.map (·.map (·.protectionView))
  | .parallel step => step.protectionConditions
  | .string table => table.protectionConditions.map (·.map (·.protectionView))
  | .document step => step.protectionConditions.map (·.map (·.protectionView))
  | .rows step => step.protectionConditions.map (·.map (·.protectionView))
  | .joinedRows step => step.protectionConditions

/-- The fields the step reads, `referencesField`'s support, where its family lists them. -/
def fieldIds? : MixedComputationStep model compilePattern → Option (List FieldId)
  | .number table => table.fieldIds?
  | .parallel step => step.fieldIds?
  | .document step => step.fieldIds?
  | .rows step => step.fieldIds?
  | .string table => table.fieldIds?
  | .joinedRows step => step.fieldIds?

theorem fieldIds?_agree : FieldIdsAgree (referencesField (model := model) (compilePattern := compilePattern)) fieldIds? := by
  intro step ids listed field
  cases step with
  | number table => exact table.referencesField_eq_fieldIds listed field
  | document step => exact step.referencesField_eq_fieldIds listed field
  | rows step => exact step.referencesField_eq_fieldIds listed field
  | string table => exact table.referencesField_eq_fieldIds listed field
  | parallel step => exact step.referencesField_eq_fieldIds listed field
  | joinedRows step => exact step.referencesField_eq_fieldIds listed field

/-- Expanded operands are independent of the scheduler's conditional producer exemptions. -/
def operandField (step : MixedComputationStep model compilePattern) (field : FieldId) : Bool :=
  computationOperandField model step.targetField step.referencesField step.protectionConditions
    field id

def requiresProducer (producerProtected : FieldId → ResolvedGroupReference → Bool) :
    MixedComputationStep model compilePattern → FieldId → Bool
  | .number table => table.requiresProducer producerProtected
  | .parallel step => step.requiresProducer producerProtected
  | .string table => table.requiresProducer producerProtected
  | .document step => step.requiresProducer producerProtected
  | .rows step => step.requiresProducer producerProtected
  | .joinedRows step => step.requiresProducer producerProtected

/-- What a joined table keeps of a separate declaration that reads no partner field. -/
def readFootprint (step : MixedComputationStep model compilePattern) : ComputationReadFootprint :=
  { references := step.referencesField
    requiresProducer := fun producerProtected => MixedComputationStep.requiresProducer producerProtected step
    protectionConditions := step.protectionConditions }

end MixedComputationStep

def mixedComputationProducerProtection (steps : List (MixedComputationStep model compilePattern)) : FieldId → ResolvedGroupReference → Bool :=
  fun producer reference => computationProducerProtection model MixedComputationStep.targetField MixedComputationStep.protectionConditions steps producer reference id

/-- `mixedComputationProducerProtection` over steps filed by target, one target's steps read from its slot.
A caller files the steps once and passes the table: a group-presence guard asks for the protection of each
producer it tests, and filtering every step per ask grew planning with the model's size cubed (scaling
guard, 2026-11-29). Building the table inside a function returned per call rebuilds it on every call, since
the compiler eta-expands such a definition (`KeySet`). -/
def mixedProtectionIn (table : Array (List (MixedComputationStep model compilePattern))) (slots : Nat)
    (producer : FieldId) (reference : ResolvedGroupReference) : Bool :=
  model.computationProtectsGroup producer reference.path (fun leaf => match leaf with
    | .predicate source => id source
    | leaf => leaf.groupReference?)
    (((table.getD (producer % slots) []).filter fun step => step.targetField == producer).flatMap
      MixedComputationStep.protectionConditions)

theorem mixedProtectionIn_slotted (steps : List (MixedComputationStep model compilePattern)) :
    mixedProtectionIn (slotted (steps.length + 1) (·.targetField) steps) (steps.length + 1) =
      mixedComputationProducerProtection steps := by
  funext producer reference
  unfold mixedComputationProducerProtection mixedProtectionIn computationProducerProtection
  rw [slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by simpa using same)]
  congr 1
  funext leaf
  cases leaf <;> rfl

def mixedComputationDependencies (steps : List (MixedComputationStep model compilePattern)) :
    MixedComputationStep model compilePattern → FieldId → Bool :=
  MixedComputationStep.requiresProducer (mixedComputationProducerProtection steps)

/-- The producers the step requires, `requiresProducer`'s support under every protection, where its
family lists them. -/
def MixedComputationStep.producerIds? : MixedComputationStep model compilePattern → Option (List FieldId)
  | .number table => table.producerIds?
  | .parallel step => step.producerIds?
  | .document step => step.producerIds?
  | .rows step => step.producerIds?
  | .string table => table.producerIds?
  | .joinedRows step => step.producerIds?

theorem MixedComputationStep.requiresProducer_eq_producerIds {step : MixedComputationStep model compilePattern}
    {ids : List FieldId} (listed : step.producerIds? = some ids)
    (producerProtected : FieldId → ResolvedGroupReference → Bool) (field : FieldId) :
    MixedComputationStep.requiresProducer producerProtected step field = ids.contains field := by
  cases step with
  | number table => exact table.requiresProducer_eq_producerIds listed producerProtected field
  | document step => exact step.requiresProducer_eq_producerIds listed producerProtected field
  | rows step => exact step.requiresProducer_eq_producerIds listed producerProtected field
  | string table => exact table.requiresProducer_eq_producerIds listed producerProtected field
  | parallel step => exact step.requiresProducer_eq_producerIds listed producerProtected field
  | joinedRows step => exact step.requiresProducer_eq_producerIds listed producerProtected field

/-- Fields that include every producer the step requires under any protection: its producers where its
family lists them, else its guards' candidates and its operation's reads. -/
def MixedComputationStep.producerCandidates? : MixedComputationStep model compilePattern → Option (List FieldId)
  | .number table => table.producerCandidates?
  | .string table => table.producerCandidates?
  | .document step => step.producerCandidates?
  | .rows step => step.producerCandidates?
  | step => step.producerIds?

theorem MixedComputationStep.contains_of_requiresProducer {step : MixedComputationStep model compilePattern}
    {ids : List FieldId} (listed : step.producerCandidates? = some ids)
    (producerProtected : FieldId → ResolvedGroupReference → Bool) (field : FieldId)
    (required : MixedComputationStep.requiresProducer producerProtected step field = true) :
    ids.contains field = true := by
  cases step with
  | number table => exact table.contains_of_requiresProducer listed producerProtected field required
  | string table => exact table.contains_of_requiresProducer listed producerProtected field required
  | document step => exact step.contains_of_requiresProducer listed producerProtected field required
  | rows step => exact step.contains_of_requiresProducer listed producerProtected field required
  | parallel step =>
      rw [← MixedComputationStep.requiresProducer_eq_producerIds (step := .parallel step) listed producerProtected field]
      exact required
  | joinedRows step =>
      rw [← MixedComputationStep.requiresProducer_eq_producerIds (step := .joinedRows step) listed producerProtected field]
      exact required

/-- The producers a document or row step requires under one protection, its filters reading groups among
them. -/
def MixedComputationStep.protectedProducers? (producerProtected : FieldId → ResolvedGroupReference → Bool) :
    MixedComputationStep model compilePattern → Option (List FieldId)
  | .document step => step.producersUnder? producerProtected
  | .rows step => step.producersUnder? producerProtected
  | _ => none

theorem MixedComputationStep.requiresProducer_eq_protectedProducers
    {producerProtected : FieldId → ResolvedGroupReference → Bool} {step : MixedComputationStep model compilePattern}
    {ids : List FieldId} (listed : step.protectedProducers? producerProtected = some ids) (field : FieldId) :
    MixedComputationStep.requiresProducer producerProtected step field = ids.contains field := by
  cases step <;> simp only [protectedProducers?, reduceCtorEq] at listed
  · exact CheckedDocumentComputationStep.requiresProducer_eq_producersUnder _ listed field
  · exact CheckedRowComputationStep.requiresProducer_eq_producersUnder _ listed field

/-- The producers the step requires under one protection: its listed producers, else those it lists under
that protection, else its candidates that protection requires. -/
def MixedComputationStep.producersUnder? (producerProtected : FieldId → ResolvedGroupReference → Bool)
    (step : MixedComputationStep model compilePattern) : Option (List FieldId) :=
  match step.producerIds? with
  | some ids => some ids
  | none => (step.protectedProducers? producerProtected).or
      (step.producerCandidates?.map (·.filter (MixedComputationStep.requiresProducer producerProtected step ·)))

theorem MixedComputationStep.requiresProducer_eq_producersUnder {step : MixedComputationStep model compilePattern}
    {producerProtected : FieldId → ResolvedGroupReference → Bool} {ids : List FieldId}
    (listed : step.producersUnder? producerProtected = some ids) :
    MixedComputationStep.requiresProducer producerProtected step = ids.contains := by
  funext field
  unfold producersUnder? at listed
  cases exact : step.producerIds? with
  | some exactIds =>
      simp only [exact, Option.some.injEq] at listed; subst listed
      exact step.requiresProducer_eq_producerIds exact producerProtected field
  | none =>
      cases underProtection : step.protectedProducers? producerProtected with
      | some protectedIds =>
          simp only [exact, underProtection, Option.some_or, Option.some.injEq] at listed; subst listed
          exact step.requiresProducer_eq_protectedProducers underProtection field
      | none =>
      cases candidates : step.producerCandidates? with
      | none => simp [exact, underProtection, candidates] at listed
      | some candidateIds =>
          simp only [exact, underProtection, candidates, Option.none_or, Option.map_some, Option.some.injEq] at listed
          subst listed
          cases required : MixedComputationStep.requiresProducer producerProtected step field
          · symm
            rw [List.contains_eq_any_beq, List.any_eq_false]
            intro other member same
            rw [List.mem_filter] at member
            rw [beq_iff_eq] at same
            subst same
            rw [required] at member
            exact Bool.false_ne_true member.2
          · symm
            rw [List.contains_eq_any_beq, List.any_eq_true]
            have := step.contains_of_requiresProducer candidates producerProtected field required
            rw [List.contains_iff_mem] at this
            exact ⟨field, List.mem_filter.mpr ⟨this, required⟩, beq_self_eq_true field⟩

/-- A step with the producers it requires as a key set, where its family lists them. Ordering tests every
pending step against every other's target, and walking a step's expressions for each test made planning
grow with the model's size squared (scaling guard, 2026-11-16); a memo built once per step answers each
test by one slot read and keeps the walk for the steps that do not list their producers. That walk asks a
group read's protection under the plan's filed table (`fallback`): asking the unfiled protection filtered every
step per test, so planning grew with the model's size cubed (scaling guard, 2026-11-29). -/
structure MixedProducerMemo (dependencies : MixedComputationStep model compilePattern → FieldId → Bool) where
  step : MixedComputationStep model compilePattern
  fallback : FieldId → Bool
  fallbackAgree : fallback = dependencies step
  producers : Option KeySet
  agree : ∀ set, producers = some set → dependencies step = set.contains
  producerIds : Option (List FieldId)
  idsAgree : ∀ ids, producerIds = some ids → dependencies step = ids.contains

namespace MixedProducerMemo

def requires (memo : MixedProducerMemo dependencies) (field : FieldId) : Bool :=
  match memo.producers with
  | some set => set.contains field
  | none => memo.fallback field

theorem requires_eq (memo : MixedProducerMemo dependencies) : memo.requires = dependencies memo.step := by
  funext field
  unfold requires
  cases listed : memo.producers with
  | none => rw [memo.fallbackAgree]
  | some set => rw [memo.agree set listed]

/-- A step's memo, its producers taken under `protection`, the plan's own (`mixedProtectionIn_slotted`). -/
def of (steps : List (MixedComputationStep model compilePattern))
    (protection : FieldId → ResolvedGroupReference → Bool) (filed : protection = mixedComputationProducerProtection steps)
    (step : MixedComputationStep model compilePattern) :
    MixedProducerMemo (mixedComputationDependencies steps) :=
  match listed : step.producersUnder? protection with
  | some ids =>
      { step, fallback := MixedComputationStep.requiresProducer protection step
        fallbackAgree := by cases filed; rfl
        producers := some (KeySet.of ids), producerIds := some ids
        agree := fun set same => by
          cases same; cases filed; funext field
          rw [KeySet.contains_of]
          exact congrFun (MixedComputationStep.requiresProducer_eq_producersUnder listed) field
        idsAgree := fun ids' same => by
          cases same; cases filed
          exact MixedComputationStep.requiresProducer_eq_producersUnder listed }
  | none => { step, fallback := MixedComputationStep.requiresProducer protection step
              fallbackAgree := by cases filed; rfl
              producers := none, agree := fun _ same => by cases same
              producerIds := none, idsAgree := fun _ same => by cases same }

theorem requires_listed (memo : MixedProducerMemo dependencies) (ids : List FieldId)
    (listed : memo.producerIds = some ids) (field : FieldId) : memo.requires field = ids.contains field := by
  rw [memo.requires_eq, memo.idsAgree ids listed]

theorem map_of_step (steps listed : List (MixedComputationStep model compilePattern))
    (protection : FieldId → ResolvedGroupReference → Bool) (filed : protection = mixedComputationProducerProtection steps) :
    (listed.map (of steps protection filed)).map (·.step) = listed := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id listed]
  apply List.map_congr_left
  intro step _
  simp only [Function.comp_apply, of]
  split <;> rfl

end MixedProducerMemo

/-- The plan's execution order: the shared authored-order rule over its producer dependencies. -/
def mixedComputationOrder (steps : List (MixedComputationStep model compilePattern)) :
    List (MixedComputationStep model compilePattern) :=
  computationAuthoredOrder MixedComputationStep.targetField (mixedComputationDependencies steps) steps.length steps

/-- `mixedComputationOrder` over the steps' memos, testing a listed step against the pending targets' counts. -/
def mixedComputationOrderFast (steps : List (MixedComputationStep model compilePattern)) :
    List (MixedComputationStep model compilePattern) :=
  let memos := steps.map (MixedProducerMemo.of steps _ (mixedProtectionIn_slotted steps))
  (computationAuthoredOrderFast (MixedComputationStep.targetField ∘ MixedProducerMemo.step) MixedProducerMemo.requires
    MixedProducerMemo.producerIds (computationTargetCounts (MixedComputationStep.targetField ∘ MixedProducerMemo.step) memos)
    steps.length memos).map (·.step)

@[csimp] theorem mixedComputationOrder_eq_fast : @mixedComputationOrder = @mixedComputationOrderFast := by
  funext model compilePattern steps
  unfold mixedComputationOrder mixedComputationOrderFast
  dsimp only
  rw [computationAuthoredOrderFast_eq (fun memo => memo.requires_listed) _ _ _ (computationTargetCounts_counts _ _),
    ← computationAuthoredOrder_map MixedProducerMemo.step _ _ _ MixedProducerMemo.requires_eq,
    MixedProducerMemo.map_of_step]

/-- The first step of `execution` that reads a target of a later one. -/
def mixedForwardDependency? (steps execution : List (MixedComputationStep model compilePattern)) :
    Option (FieldId × FieldId) :=
  firstForwardComputationDependency? MixedComputationStep.targetField (mixedComputationDependencies steps) execution

def mixedForwardDependencyFast? (steps execution : List (MixedComputationStep model compilePattern)) :
    Option (FieldId × FieldId) :=
  firstForwardComputationDependency? (MixedComputationStep.targetField ∘ MixedProducerMemo.step)
    MixedProducerMemo.requires (execution.map (MixedProducerMemo.of steps _ (mixedProtectionIn_slotted steps)))

@[csimp] theorem mixedForwardDependency?_eq_fast : @mixedForwardDependency? = @mixedForwardDependencyFast? := by
  funext model compilePattern steps execution
  unfold mixedForwardDependency? mixedForwardDependencyFast?
  rw [← firstForwardComputationDependency?_map MixedProducerMemo.step _ _ _ MixedProducerMemo.requires_eq,
    MixedProducerMemo.map_of_step]

/-- The first forward read left in the plan's execution order, which certification refuses. -/
def mixedOrderedForward? (steps : List (MixedComputationStep model compilePattern)) : Option (FieldId × FieldId) :=
  mixedForwardDependency? steps (mixedComputationOrder steps)

/-- With distinct targets only the steps the order could not run are tested
(`firstForwardComputationDependency?_order`): testing every step against every later one grew with the
steps squared (scaling guard, 2026-11-16). Repeated targets keep the full test. -/
def mixedOrderedForwardFast? (steps : List (MixedComputationStep model compilePattern)) : Option (FieldId × FieldId) :=
  match FieldId.firstDuplicate? (steps.map (·.targetField)) with
  | none =>
      let memos := steps.map (MixedProducerMemo.of steps _ (mixedProtectionIn_slotted steps))
      firstForwardComputationDependency? (MixedComputationStep.targetField ∘ MixedProducerMemo.step)
        MixedProducerMemo.requires
        (computationStuckStepsFast (MixedComputationStep.targetField ∘ MixedProducerMemo.step) MixedProducerMemo.requires
          MixedProducerMemo.producerIds
          (computationTargetCounts (MixedComputationStep.targetField ∘ MixedProducerMemo.step) memos)
          steps.length memos)
  | some _ => mixedForwardDependency? steps (mixedComputationOrder steps)

@[csimp] theorem mixedOrderedForward?_eq_fast : @mixedOrderedForward? = @mixedOrderedForwardFast? := by
  funext model compilePattern steps
  unfold mixedOrderedForward? mixedOrderedForwardFast?
  split
  · next unique =>
      have distinct : ((steps.map (MixedProducerMemo.of steps _ (mixedProtectionIn_slotted steps))).map
          (MixedComputationStep.targetField ∘ MixedProducerMemo.step)).Nodup := by
        rw [← List.map_map, MixedProducerMemo.map_of_step]
        exact (fieldId_firstDuplicate_none_iff_nodup _).mp unique
      dsimp only
      rw [computationStuckStepsFast_eq (fun memo => memo.requires_listed) _ _ _ (computationTargetCounts_counts _ _),
        ← firstForwardComputationDependency?_order _ _ _ _ distinct]
      unfold mixedForwardDependency? mixedComputationOrder
      rw [← firstForwardComputationDependency?_map MixedProducerMemo.step _ _ _ MixedProducerMemo.requires_eq,
        ← computationAuthoredOrder_map MixedProducerMemo.step _ _ _ MixedProducerMemo.requires_eq,
        MixedProducerMemo.map_of_step]
  · rfl


/-- One reported outcome. A Number keeps its sourced change projection; a String and a whole-document
target keep their family outcome at their address. -/
inductive MixedComputationOutcome where
  | number (outcome : SourcedNumericTargetOutcome CellAddr)
  | string (target : FieldId) (outcome : StringTargetOutcome)
  | document (target : CellAddr) (outcome : DocumentTargetOutcome)
  deriving Repr, DecidableEq

inductive MixedComputationPlanError where
  | empty
  | duplicateTarget (target : FieldId)
  | conflictingTargetPolicy (target : FieldId)
  | cycle (step reads : FieldId)
  deriving Repr, DecidableEq

inductive MixedComputationPlanFault where
  | number (cause : RepeatableNumberPlanFault)
  | parallel (target : FieldId) (cause : ParallelNumericStepFault)
  | string (cause : StringComputationRunFault)
  | document (target : FieldId) (cause : DocumentComputationStepFault)
  | rows (target : FieldId) (cause : RowComputationStepFault)
  | joinedRows (target : FieldId) (cause : ParallelJoinedRowStepFault)
  deriving Repr, DecidableEq

/-- An authored mixed plan with its certified dependency order. -/
structure CheckedMixedComputationPlan (model : FlatModel) (compilePattern : StringPatternCompiler) where
  private mk ::
  authored : List (MixedComputationStep model compilePattern)
  execution : List (MixedComputationStep model compilePattern)
  executionOrdered : execution = mixedComputationOrder authored
  uniqueTargets : FieldId.firstDuplicate? (authored.map (·.targetField)) = none
  dependenciesOrdered : mixedForwardDependency? authored execution = none
  /-- The targets as a key set, built once per plan for the overlay every step reads. -/
  targetSet : KeySet := KeySet.of (authored.map (·.targetField))
  targetSet_eq : targetSet = KeySet.of (authored.map (·.targetField)) := by rfl
  /-- The repeatable groups' index fields, built once per plan for the runs sharing their columns. -/
  indexFields : {set : KeySet // ∀ field, set.contains field = model.repeatableIndexField field} :=
    model.repeatableIndexFieldSet
  /-- The non-repeatable nominations' keys, built once per plan. -/
  nominatedKeys : {set : KeySet // ∀ field, set.contains field = model.nonrepeatableIndexFields.any (·.2 == field)} :=
    model.nominatedKeySet
  /-- The fields a non-repeatable nomination's generated check reads, built once per plan. -/
  nominationReach : {reach : FieldId → Bool // ∀ field, reach field = model.underNonrepeatableNomination field} :=
    model.nominationReachSet
  /-- Whether a run's steps may read the index columns of its input (`CheckedDocument.AgreeOn`): no step
  computes an index field, which the model check refuses (spec/09). -/
  sharesIndexColumns : Bool :=
    !authored.any fun step => indexFields.val.contains step.targetField || nominatedKeys.val.contains step.targetField
  sharesIndexColumns_eq : sharesIndexColumns =
      (!authored.any fun step =>
        indexFields.val.contains step.targetField || nominatedKeys.val.contains step.targetField) := by
    rfl
  /-- Whether no step computes a field below a non-repeatable nomination's group, whose generated check reads
  it as the group's content; otherwise a selection of that nomination's key is derived per read. -/
  nominationsUntouched : Bool := !authored.any fun step => nominationReach.val step.targetField
  nominationsUntouched_eq : nominationsUntouched = !authored.any fun step => nominationReach.val step.targetField := by
    rfl

def certifyMixedComputationPlan (steps : List (MixedComputationStep model compilePattern)) :
    Except MixedComputationPlanError (CheckedMixedComputationPlan model compilePattern) :=
  if steps.isEmpty then .error .empty else
  match hDuplicate : FieldId.firstDuplicate? (steps.map (·.targetField)) with
  | some target => .error (.duplicateTarget target)
  | none =>
      match hForward : mixedOrderedForward? steps with
      | some (step, reads) => .error (.cycle step reads)
      | none => .ok { authored := steps, execution := _, executionOrdered := rfl
                      uniqueTargets := hDuplicate, dependenciesOrdered := hForward }

private def MixedComputationStep.rowTable? : MixedComputationStep model compilePattern →
    Option (CheckedRowComputationTable model)
  | .rows step => step.sourceTable?
  | .document step => CheckedRowComputationTable.ofDocument? step
  | .string table => CheckedRowComputationTable.ofString? table
  | .number _ | .parallel _ | .joinedRows _ => none

/-- Keep the first target position and concatenate checked alternatives; each operation retains
its own addressing and target evaluator (spec/09 §§1.1, 5). -/
private def insertMixedComputationStep (incoming : MixedComputationStep model compilePattern) :
    List (MixedComputationStep model compilePattern) →
      Except MixedComputationPlanError (List (MixedComputationStep model compilePattern))
  | [] => pure [incoming]
  | current :: rest => do
      if same : incoming.targetField = current.targetField then
        match hIncoming : incoming, hCurrent : current with
        | .number incoming, .number current =>
            have sameTarget : incoming.targetField = current.targetField := by
              simpa [hIncoming, hCurrent, MixedComputationStep.targetField] using same
            if policy : incoming.targetPolicy = current.targetPolicy then
              pure (.number (current.appendSameTarget incoming sameTarget policy) :: rest)
            else throw (.conflictingTargetPolicy current.targetField)
        | .string incoming, .string current =>
            have sameTarget : incoming.targetField = current.targetField := by
              simpa [hIncoming, hCurrent, MixedComputationStep.targetField] using same
            if policy : incoming.targetPolicy = current.targetPolicy then
              pure (.string (current.appendSameTarget incoming sameTarget policy) :: rest)
            else throw (.conflictingTargetPolicy current.targetField)
        | .parallel incoming, .parallel current =>
            have sameTarget : incoming.targetField = current.targetField := by
              simpa [hIncoming, hCurrent, MixedComputationStep.targetField] using same
            pure (.parallel (current.appendSameTarget incoming sameTarget) :: rest)
        | .number incoming, .parallel current =>
            have sameTarget : incoming.targetField = current.targetField := by
              simpa [hIncoming, hCurrent, MixedComputationStep.targetField] using same
            if incoming.targetPolicy == current.primary.targetPolicy then
              pure (.parallel (current.withBoundTable incoming sameTarget false) :: rest)
            else throw (.conflictingTargetPolicy current.targetField)
        | .parallel incoming, .number current =>
            have sameTarget : current.targetField = incoming.targetField := by
              simpa [hIncoming, hCurrent, MixedComputationStep.targetField] using same.symm
            if current.targetPolicy == incoming.primary.targetPolicy then
              pure (.parallel (incoming.withBoundTable current sameTarget true) :: rest)
            else throw (.conflictingTargetPolicy current.targetField)
        | .rows incoming, .rows current =>
            match current.appendSameTarget? incoming with
            | some combined => pure (.rows combined :: rest)
            | none => throw (.duplicateTarget current.target)
        | .joinedRows incoming, .joinedRows current =>
            match current.appendSameTarget? incoming with
            | some combined => pure (.joinedRows combined :: rest)
            | none => throw (.duplicateTarget current.targetField)
        | _, .joinedRows joined =>
            match joined.withBound incoming.readFootprint false with
            | some combined => pure (.joinedRows combined :: rest)
            | none => throw (.duplicateTarget joined.targetField)
        | .joinedRows joined, _ =>
            match joined.withBound current.readFootprint true with
            | some combined => pure (.joinedRows combined :: rest)
            | none => throw (.duplicateTarget joined.targetField)
        | _, _ =>
            match (do
              let left ← current.rowTable?
              let right ← incoming.rowTable?
              let table ← left.appendSameTarget? right
              let step ← CheckedRowComputationStep.ofTable? table
              pure (step compilePattern)) with
            | some combined => pure (.rows combined :: rest)
            | none => throw (.duplicateTarget current.targetField)
      else pure (current :: (← insertMixedComputationStep incoming rest))

private theorem insertMixedComputationStep_new (incoming : MixedComputationStep model compilePattern) :
    ∀ grouped : List (MixedComputationStep model compilePattern),
      grouped.any (·.targetField == incoming.targetField) = false →
        insertMixedComputationStep incoming grouped = pure (grouped ++ [incoming])
  | [], _ => rfl
  | current :: rest, absent => by
      simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at absent
      rw [insertMixedComputationStep, dite_eq_right_of_eq_false (eq_false (Ne.symm absent.1)),
        insertMixedComputationStep_new incoming rest absent.2]
      rfl

/-- Marks the target of every step in `grouped`, within `size`. -/
private def markGroupedTargets (size : Nat) (grouped : List (MixedComputationStep model compilePattern)) : Array Bool :=
  grouped.foldl (fun marks step => marks.setIfInBounds step.targetField true) (Array.replicate size false)

/-- A target `marks` reads as unmarked, out-of-bounds ones reading as marked, is no grouped step's. -/
private def MarksAbsent (marks : Array Bool) (grouped : List (MixedComputationStep model compilePattern)) : Prop :=
  ∀ target, marks.getD target true = false → grouped.any (·.targetField == target) = false

private theorem marked_getD :
    ∀ (grouped : List (MixedComputationStep model compilePattern)) (marks : Array Bool) (target : FieldId),
      (grouped.foldl (fun marks step => marks.setIfInBounds step.targetField true) marks).getD target true = false →
        marks.getD target true = false ∧ grouped.any (·.targetField == target) = false
  | [], _, _, unmarked => ⟨unmarked, rfl⟩
  | step :: rest, marks, target, unmarked => by
      obtain ⟨before, later⟩ := marked_getD rest _ target unmarked
      have apart : step.targetField ≠ target := by
        intro same; subst same
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self] at before
        split at before <;> simp at before
      refine ⟨?_, by simp [later, apart]⟩
      simpa [Array.getD_eq_getD_getElem?, apart] using before

private theorem markGroupedTargets_absent (size : Nat) (grouped : List (MixedComputationStep model compilePattern)) :
    MarksAbsent (markGroupedTargets size grouped) grouped := fun target unmarked =>
  (marked_getD grouped _ target unmarked).2

/-- Group same-target steps as `insertMixedComputationStep` does, appending a step whose target no grouped
step has without scanning them: inserting into the list scanned and rebuilt it per step, which grew
with the steps squared (scaling guard, 2026-11-16). A merge keeps the definitional insert. -/
private def groupMixedComputationSteps (grouped : Array (MixedComputationStep model compilePattern))
    (marks : Array Bool) : List (MixedComputationStep model compilePattern) →
      Except MixedComputationPlanError (List (MixedComputationStep model compilePattern))
  | [] => pure grouped.toList
  | incoming :: rest =>
      if marks.getD incoming.targetField true = false then
        groupMixedComputationSteps (grouped.push incoming) (marks.setIfInBounds incoming.targetField true) rest
      else do
        let merged ← insertMixedComputationStep incoming grouped.toList
        groupMixedComputationSteps merged.toArray (markGroupedTargets marks.size merged) rest

private theorem groupMixedComputationSteps_eq :
    ∀ (grouped : Array (MixedComputationStep model compilePattern)) (marks : Array Bool)
      (steps : List (MixedComputationStep model compilePattern)), MarksAbsent marks grouped.toList →
      groupMixedComputationSteps grouped marks steps =
        steps.foldlM (fun grouped incoming => insertMixedComputationStep incoming grouped) grouped.toList
  | _, _, [], _ => rfl
  | grouped, marks, incoming :: rest, absent => by
      rw [groupMixedComputationSteps, List.foldlM_cons]
      split
      · next unmarked =>
          rw [insertMixedComputationStep_new incoming _ (absent _ unmarked), pure_bind, ← Array.toList_push]
          apply groupMixedComputationSteps_eq
          intro target unmarkedNow
          have apart : incoming.targetField ≠ target := by
            intro same; subst same
            have inside : incoming.targetField < marks.size := by
              apply Classical.byContradiction; intro outside
              simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at unmarked
            simp [Array.getD_eq_getD_getElem?, inside] at unmarkedNow
          have before : marks.getD target true = false := by
            simpa [Array.getD_eq_getD_getElem?, apart] using unmarkedNow
          simp [absent target before, apart]
      · congr 1; funext merged
        have := groupMixedComputationSteps_eq merged.toArray (markGroupedTargets marks.size merged) rest
          (by simpa using markGroupedTargets_absent marks.size merged)
        simpa using this

/-- Preserve authored alternative order before certifying one execution step per target. -/
def certifyAuthoredMixedComputationPlan (steps : List (MixedComputationStep model compilePattern)) :
    Except MixedComputationPlanError (CheckedMixedComputationPlan model compilePattern) := do
  let grouped ← steps.foldlM (fun grouped incoming => insertMixedComputationStep incoming grouped) []
  certifyMixedComputationPlan grouped

def certifyAuthoredMixedComputationPlanFast (steps : List (MixedComputationStep model compilePattern)) :
    Except MixedComputationPlanError (CheckedMixedComputationPlan model compilePattern) := do
  let grouped ← groupMixedComputationSteps #[] (Array.replicate (keyBound (steps.map (·.targetField))) false) steps
  certifyMixedComputationPlan grouped

@[csimp] theorem certifyAuthoredMixedComputationPlan_eq_fast :
    @certifyAuthoredMixedComputationPlan = @certifyAuthoredMixedComputationPlanFast := by
  funext model compilePattern steps
  unfold certifyAuthoredMixedComputationPlan certifyAuthoredMixedComputationPlanFast
  rw [groupMixedComputationSteps_eq _ _ _ (fun _ _ => rfl)]

/-- What the plan has completed: fixed targets through the scalar plan's completion, which owns each
family's String and Number read cells and its placement, and row targets as placements. Each list holds its
entries newest first, so that recording one costs no copy of the others, which appending did per step
(scaling guard, 2026-11-16); `fixed`, `rows` and `outcomes` read them in completion order. -/
structure MixedComputationState where
  /-- Each completed fixed target's placement, rendered once when it completes: every later step overlays
  it, and rendering it per step cost a Number rendering per completed target per step (scaling guard,
  2026-11-16). -/
  fixedRev : List CheckedCellPlacement := []
  rowsRev : List CheckedCellPlacement := []
  outcomesRev : List MixedComputationOutcome := []
  /-- The placements filed by address, kept as they complete, so every later step's overlay reads them
  before the document instead of rebuilding its cells (scaling guard, 2026-11-16). -/
  fixedTable : PlacementTable
  rowsTable : PlacementTable
  tablesHold : fixedTable.Holds fixedRev.reverse ∧ rowsTable.Holds rowsRev.reverse

namespace MixedComputationState

def fixed (state : MixedComputationState) : List CheckedCellPlacement := state.fixedRev.reverse

def rows (state : MixedComputationState) : List CheckedCellPlacement := state.rowsRev.reverse

def outcomes (state : MixedComputationState) : List MixedComputationOutcome := state.outcomesRev.reverse

/-- Nothing completed, with tables of `slots` slots, which grow as placements complete. -/
def initial (slots : Nat) : MixedComputationState :=
  { fixedRev := [], rowsRev := [], fixedTable := .empty slots, rowsTable := .empty slots
    tablesHold := ⟨PlacementTable.empty_holds slots, PlacementTable.empty_holds slots⟩ }

/-- Record a completed fixed target's placement. -/
def addFixed (state : MixedComputationState) (placement : CheckedCellPlacement) : MixedComputationState :=
  { state with
    fixedRev := placement :: state.fixedRev
    fixedTable := state.fixedTable.add state.fixedRev placement
    tablesHold := ⟨PlacementTable.add_holds state.tablesHold.1 placement, state.tablesHold.2⟩ }

/-- Record completed row placements. -/
def addRows (state : MixedComputationState) (placements : List CheckedCellPlacement) : MixedComputationState :=
  { state with
    rowsRev := placements.reverse ++ state.rowsRev
    rowsTable := state.rowsTable.addAll state.rowsRev placements
    tablesHold := ⟨state.tablesHold.1, PlacementTable.addAll_holds placements state.tablesHold.2⟩ }

/-- Record outcomes after those already recorded. -/
def record (state : MixedComputationState) (outcomes : List MixedComputationOutcome) : MixedComputationState :=
  { state with outcomesRev := outcomes.reverse ++ state.outcomesRev }

/-- Record a row-addressed step's completed targets as placements and their outcomes. -/
def withRowResults (state : MixedComputationState)
    (results : List (CellAddr × DocumentTargetOutcome × CheckedCell)) : MixedComputationState :=
  (state.addRows (results.map fun (address, outcome, cell) =>
      ({ address, cell, storedText := outcome.storedText? } : CheckedCellPlacement))).record
    (results.map fun (address, outcome, _) => .document address outcome)

end MixedComputationState

/-- A successfully assembled call keeps its outcomes beside every selected noncomputed input finding. -/
structure MixedComputationCheckedResult where
  outcomes : List MixedComputationOutcome
  formalErrorsInOperands : List ComputationFormalInputFinding
  deriving Repr, DecidableEq

/-- Whether an errored Date target draws a second diagnostic at its pointer: the target check refuses the
attempt, the store then re-parses it as no real day and fails again, so the call cannot assemble its result
(spec/09's result assembly; a12-dmkits KF666 reads the mechanism from source). A day and month with no year
fails so where its Base-Year re-completion is no real date (spec/05 §3.1); a complete Date where its text names
29 February of a common year, which a landing at year 0 or below reaches by rendering its year of era (spec/05
§2.7; the Q3 M1 capture, 2026-12-08). A wide year or a real day below the floor draws one diagnostic, as does
a day and month refused only for a Base Year past 9999, which errors alone and lets the call assemble (FC2b
reads capture, 2026-11-18). -/
def DocumentTargetOutcome.drawsSecondDiagnostic (model : FlatModel) (target : FieldId) :
    DocumentTargetOutcome → Bool
  | .fullDate (.errored attempted _) => reCompletionFails attempted.text || unrealDay attempted.text
  | _ => false
where
  /-- A complete Date's attempted text read back as `TemporalTargetText.year` and two-digit fields render it,
  naming no real day. -/
  unrealDay (text : String) : Bool :=
    match model.lookupUniqueId target with
    | .ok declaration =>
        match certifyFullDateInputField declaration with
        | .ok _ =>
            let chars := text.toList
            let number (digits : List Char) : Option Nat :=
              (String.ofList (if digits.head? == some '+' then digits.tail else digits)).toNat?
            let n := chars.length
            let decoded : Option DateParts := do
              if chars[2]? == some '.' then
                pure { day := ← number (chars.take 2), month := ← number ((chars.drop 3).take 2),
                       year := ← number (chars.drop 6) }
              else
                let fields := if chars.contains '-' then 3 else 2
                let tail := chars.drop (n - 2 * fields)
                pure { day := ← number (chars.drop (n - 2)), month := ← number (tail.filter (· != '-') |>.take 2),
                       year := ← number (chars.take (n - 2 * fields)) }
            match decoded with
            | some parts => !parts.isReal
            | none => false
        | .error _ => false
    | .error _ => false
  reCompletionFails (text : String) : Bool :=
    match model.lookupUniqueId target, ModelZone.ConcreteProfile.ofId? model.timeZoneId with
    | .ok declaration, some profile =>
        match declaration.policy.kind, certifyOmittingDateInputField declaration with
        | .temporal _ components, .ok field =>
            components.day && components.month && !components.year &&
              match field.classifyStoredForModel profile model.baseYear text with
              | .rejected .dateFormat => true
              | _ => false
        | _, _ => false
    | _, _ => false

namespace CheckedMixedComputationPlan

def targetFields (plan : CheckedMixedComputationPlan model compilePattern) : List FieldId :=
  plan.authored.map (·.targetField)

/-- The fields the filter rows keep a row for: every step's target and operands. -/
def filterRelevant (plan : CheckedMixedComputationPlan model compilePattern) (field : FieldId) : Bool :=
  plan.authored.any fun step => step.targetField == field || step.operandField field

/-- The input with the rows a filter in the plan may scan fixed: those of a repeatable group holding a field
some step targets or reads. -/
def filterInput (plan : CheckedMixedComputationPlan model compilePattern)
    (input : CheckedDocument model) : CheckedDocument model :=
  input.withComputationFilterRows plan.filterRelevant

/-- The overlaid document every step reads. -/
def documentFor (plan : CheckedMixedComputationPlan model compilePattern)
    (state : MixedComputationState) (input : CheckedDocument model) : CheckedDocument model :=
  (plan.filterInput input).overlayCells plan.targetFields (state.fixed ++ state.rows)

/-- `documentFor` reading the targets through the plan's key set. Hiding every target through a scan of
the target list cost targets × cells per step, which dominated a 395-step capture model's run
(`QStarOps`, native profile of 2026-11-16). -/
def documentForFast (plan : CheckedMixedComputationPlan model compilePattern)
    (state : MixedComputationState) (input : CheckedDocument model) : CheckedDocument model :=
  (plan.filterInput input).overlayCellsLayered plan.targetSet state.fixedRev state.rowsRev state.fixedTable
    state.rowsTable state.tablesHold.1 state.tablesHold.2

@[csimp] theorem documentFor_eq_fast : @documentFor = @documentForFast := by
  funext model compilePattern plan state input
  unfold documentFor documentForFast targetFields MixedComputationState.fixed MixedComputationState.rows
  rw [CheckedDocument.overlayCellsLayered_eq, plan.targetSet_eq, CheckedDocument.overlayCellsWith_eq]

/-- The document overlay owns both fixed and row-table completions, including fixed targets
executed by row tables. Its String projection also preserves Number formal-read text (spec/09 §3.1). -/
def stringContext (plan : CheckedMixedComputationPlan model compilePattern)
    (state : MixedComputationState) (input : CheckedDocument model) : StringComputationContext :=
  (plan.documentFor state input).stringComputationContext

private def numberCompletion (outcome : SourcedNumericTargetOutcome CellAddr) :
    ScalarComputationCompletion :=
  .number { targetField := outcome.targetField.field, outcome := outcome.outcome }

private def numberPlacement (outcome : SourcedNumericTargetOutcome CellAddr) : CheckedCellPlacement :=
  { (numberCompletion outcome).placement with address := outcome.targetField }

def executeStep (plan : CheckedMixedComputationPlan model compilePattern) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (state : MixedComputationState)
    (selected : SelectedIndexPreliminaries (plan.documentFor state input)) :
    MixedComputationStep model compilePattern → Except MixedComputationPlanFault MixedComputationState
  | .number table => do
      -- Evaluation reads completed cells and spellings together; change projection still compares
      -- with the original target (calendar review-control grid, 2026-10-04).
      let current := plan.documentFor state input
      if table.readingScope.isEmpty then
        let outcome ← (CheckedRepeatableNumberPlan.executeFixed table world current current.read current.computationFillContext.numberText
          (current.heldColumnReader selected)).mapError .number
        let outcome := { outcome with source := input.numericTargetPlacementStateAt outcome.targetField }
        pure ((state.addFixed (numberCompletion outcome).placement).record [.number outcome])
      else
        let outcomes ← (CheckedRepeatableNumberPlan.executeRows table world current current.read current.computationFillContext.numberText
          (current.heldColumnReader selected)).mapError .number
        let outcomes := outcomes.map fun outcome =>
          { outcome with source := input.numericTargetPlacementStateAt outcome.targetField }
        pure ((state.addRows (outcomes.map numberPlacement)).record (outcomes.map .number))
  | .parallel step => do
      -- The input's held preliminary, where it agrees with this step's view: derived per step over the whole
      -- view, a model with a parallel step per group computed in its groups squared (2026-11-28).
      let current := plan.documentFor state input
      let derived := (selected.agreeingFields step.selectedFields).getD
        (current.applySelectedFullIndexPreliminary step.selectedFields)
      let results ← (step.executeFrom derived current selected).mapError (.parallel step.targetField)
      let outcomes := results.map fun result =>
        ({ targetField := result.address, outcome := result.outcome
           source := input.numericTargetPlacementStateAt result.address } : SourcedNumericTargetOutcome CellAddr)
      pure ((state.addRows (outcomes.map numberPlacement)).record (outcomes.map .number))
  | .string table => do
      let current := plan.documentFor state input
      let completion ← (table.evaluateCompletion patterns (plan.stringContext state input)
        (current.scalarComputationContext world)
        (some (current.heldColumnReader selected))).mapError .string
      pure ((state.addFixed (ScalarComputationCompletion.string completion).placement).record
        [.string completion.targetField completion.outcome])
  | .document step => do
      let (outcome, cell) ← (step.run world patterns.targetMatcher? (plan.documentFor state input) selected).mapError
        (.document step.target)
      pure ((state.addFixed (ScalarComputationCompletion.document step.target outcome cell).placement).record
        [.document { field := step.target, path := [] } outcome])
  | .rows step => do
      let results ← (step.runHeld world patterns (plan.documentFor state input) selected).mapError (.rows step.target)
      pure (state.withRowResults results)
  | .joinedRows step => do
      let current := plan.documentFor state input
      let derived := (selected.agreeingFields step.selectedFields).getD
        (current.applySelectedFullIndexPreliminary step.selectedFields)
      let results ← (step.executeFrom world patterns.targetMatcher? derived current selected).mapError
        (.joinedRows step.targetField)
      pure (state.withRowResults results)

def executeSteps (plan : CheckedMixedComputationPlan model compilePattern) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model) :
    List (MixedComputationStep model compilePattern) → MixedComputationState →
      Except MixedComputationPlanFault MixedComputationState
  | [], state => pure state
  | step :: remaining, state => do
      plan.executeSteps world patterns input remaining (← plan.executeStep world patterns input state (.direct _) step)

end CheckedMixedComputationPlan

end A12Kernel
