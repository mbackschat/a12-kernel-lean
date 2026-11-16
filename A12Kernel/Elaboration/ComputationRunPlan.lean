module

public import A12Kernel.Document
public import A12Kernel.Elaboration.FieldBuckets

@[expose] public section

/-! # Shared computation dependency check and authored order

The first helper checks one invariant shared by typed computation families: a step may not read a target owned by a later supplied step. The second puts an authored plan into dependency order by running the earliest authored step that reads no other pending target. Both deliberately say nothing about a step reading its own target; each family must state separately what its checked construction establishes. Neither constructs a graph or erases the family's checked step type.
-/

namespace A12Kernel

/-- Return the first supplied-order step that reads a target owned by a later step. -/
def firstForwardComputationDependency?
    (targetOf : Step → FieldId)
    (references : Step → FieldId → Bool) :
    List Step → Option (FieldId × FieldId)
  | [] => none
  | step :: remaining =>
      match remaining.find? fun later =>
          references step (targetOf later) with
      | some dependency => some (targetOf step, targetOf dependency)
      | none => firstForwardComputationDependency?
          targetOf references remaining

/-- The first step of `scan` that reads no target of another step in `pending`, and `scan`
without it. A step's own target does not block it: a self-read is the family owner's refusal. -/
def firstReadyComputationStep?
    (targetOf : Step → FieldId)
    (references : Step → FieldId → Bool)
    (pending : List Step) : List Step → Option (Step × List Step)
  | [] => none
  | step :: rest =>
      if pending.all fun other =>
          targetOf other == targetOf step || !references step (targetOf other) then
        some (step, rest)
      else
        (firstReadyComputationStep? targetOf references pending rest).map
          fun (ready, remaining) => (ready, step :: remaining)

/-- Run the earliest authored step that reads no other pending target, then repeat. When every
pending step reads another pending target, the steps left form or wait on a cycle and stay in
authored order, where the family's certification reports the first forward read among them.
Among the orders that run every producer before its readers, the result is the least by authored
position, compared step by step. Which of those orders the Kernel takes is unmeasured: independent
steps read nothing of each other, and no retained row separates two of them. -/
def computationAuthoredOrder
    (targetOf : Step → FieldId)
    (references : Step → FieldId → Bool) : Nat → List Step → List Step
  | 0, pending => pending
  | fuel + 1, pending =>
      match firstReadyComputationStep? targetOf references pending pending with
      | none => pending
      | some (ready, remaining) =>
          ready :: computationAuthoredOrder targetOf references fuel remaining

/-! Both helpers see a step only through its target and its reference test, so a caller may run them
over steps carrying a cheaper test that agrees with the original one, such as a precomputed producer
set, and map the result back. -/

theorem firstForwardComputationDependency?_map (view : Carrier → Step) (targetOf : Step → FieldId)
    (references : Step → FieldId → Bool) (carried : Carrier → FieldId → Bool)
    (agree : ∀ carrier, carried carrier = references (view carrier)) (steps : List Carrier) :
    firstForwardComputationDependency? targetOf references (steps.map view) =
      firstForwardComputationDependency? (targetOf ∘ view) carried steps := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      simp only [List.map_cons, firstForwardComputationDependency?, List.find?_map, agree, ih, Function.comp_def]
      cases rest.find? (fun later => references (view step) (targetOf (view later))) <;> rfl

theorem firstReadyComputationStep?_map (view : Carrier → Step) (targetOf : Step → FieldId)
    (references : Step → FieldId → Bool) (carried : Carrier → FieldId → Bool)
    (agree : ∀ carrier, carried carrier = references (view carrier)) (pending : List Carrier) :
    ∀ scan : List Carrier,
      firstReadyComputationStep? targetOf references (pending.map view) (scan.map view) =
        (firstReadyComputationStep? (targetOf ∘ view) carried pending scan).map
          fun (ready, remaining) => (view ready, remaining.map view)
  | [] => rfl
  | step :: rest => by
      simp only [List.map_cons, firstReadyComputationStep?, List.all_map, Function.comp_def, agree]
      split
      · rfl
      · rw [firstReadyComputationStep?_map view targetOf references carried agree pending rest, Option.map_map,
          Option.map_map]
        rfl

theorem computationAuthoredOrder_map (view : Carrier → Step) (targetOf : Step → FieldId)
    (references : Step → FieldId → Bool) (carried : Carrier → FieldId → Bool)
    (agree : ∀ carrier, carried carrier = references (view carrier)) :
    ∀ (fuel : Nat) (pending : List Carrier),
      computationAuthoredOrder targetOf references fuel (pending.map view) =
        (computationAuthoredOrder (targetOf ∘ view) carried fuel pending).map view
  | 0, _ => rfl
  | fuel + 1, pending => by
      simp only [computationAuthoredOrder]
      rw [firstReadyComputationStep?_map view targetOf references carried agree pending pending]
      cases firstReadyComputationStep? (targetOf ∘ view) carried pending pending with
      | none => rfl
      | some found =>
          simp only [Option.map_some, List.map_cons,
            computationAuthoredOrder_map view targetOf references carried agree fuel found.2]

/-- Selecting a ready step removes it from the scanned list and changes nothing else. -/
theorem firstReadyComputationStep_perm
    (targetOf : Step → FieldId) (references : Step → FieldId → Bool)
    (pending : List Step) :
    ∀ (scan rest : List Step) (ready : Step),
      firstReadyComputationStep? targetOf references pending scan = some (ready, rest) →
        (ready :: rest).Perm scan := by
  intro scan
  induction scan with
  | nil => intro _ _ selected; simp [firstReadyComputationStep?] at selected
  | cons step tail ih =>
    intro rest ready selected
    unfold firstReadyComputationStep? at selected
    split at selected
    · simp only [Option.some.injEq, Prod.mk.injEq] at selected
      obtain ⟨rfl, rfl⟩ := selected
      exact List.Perm.refl _
    · cases hTail : firstReadyComputationStep? targetOf references pending tail with
      | none => simp [hTail] at selected
      | some found =>
        obtain ⟨found, remaining⟩ := found
        simp only [hTail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
        obtain ⟨sameReady, sameRest⟩ := selected
        rw [← sameReady, ← sameRest]
        exact (List.Perm.swap _ _ remaining).trans
          (List.Perm.cons step (ih remaining found hTail))

/-- Ordering only reorders: every authored step is run exactly once. -/
theorem computationAuthoredOrder_perm
    (targetOf : Step → FieldId) (references : Step → FieldId → Bool) :
    ∀ (fuel : Nat) (pending : List Step),
      (computationAuthoredOrder targetOf references fuel pending).Perm pending := by
  intro fuel
  induction fuel with
  | zero => intro pending; exact List.Perm.refl _
  | succ fuel ih =>
    intro pending
    unfold computationAuthoredOrder
    split
    · exact List.Perm.refl _
    · rename_i ready remaining selected
      exact (List.Perm.cons ready (ih remaining)).trans
        (firstReadyComputationStep_perm targetOf references pending pending remaining ready
          selected)

/-- A selected step reads no target of another pending step. -/
theorem firstReadyComputationStep_ready
    (targetOf : Step → FieldId) (references : Step → FieldId → Bool)
    (pending : List Step) :
    ∀ (scan rest : List Step) (ready : Step),
      firstReadyComputationStep? targetOf references pending scan = some (ready, rest) →
        ∀ other ∈ pending, targetOf other ≠ targetOf ready →
          references ready (targetOf other) = false := by
  intro scan
  induction scan with
  | nil => intro _ _ selected; simp [firstReadyComputationStep?] at selected
  | cons step tail ih =>
    intro rest ready selected other member distinct
    unfold firstReadyComputationStep? at selected
    split at selected
    · rename_i allReady
      simp only [Option.some.injEq, Prod.mk.injEq] at selected
      obtain ⟨rfl, rfl⟩ := selected
      have := List.all_eq_true.mp allReady other member
      simpa [beq_false_of_ne distinct] using this
    · cases hTail : firstReadyComputationStep? targetOf references pending tail with
      | none => simp [hTail] at selected
      | some found =>
        obtain ⟨found, remaining⟩ := found
        simp only [hTail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
        rw [← selected.1]
        exact ih remaining found hTail other member (selected.1 ▸ distinct)

/-! ### Ordering by pending-target counts

`computationAuthoredOrder` tests a step against every pending step, every round, so ordering a plan grew
with its steps squared (scaling guard, 2026-11-16). A step whose producers are listed is instead tested
against how many pending steps target each producer, an array kept as steps leave; a step whose family
lists none keeps the definitional test. -/

/-- `counts` holds, at every field, how many of `pending` target it. -/
def ComputationTargetCounts (targetOf : Step → FieldId) (pending : List Step) (counts : Array Nat) : Prop :=
  ∀ field, counts.getD field 0 = pending.countP (targetOf · == field)

/-- One count raised at `field`, within the array's bounds. -/
def raiseTargetCount (counts : Array Nat) (field : FieldId) : Array Nat :=
  counts.setIfInBounds field (counts.getD field 0 + 1)

/-- One count lowered at `field`, within the array's bounds. -/
def lowerTargetCount (counts : Array Nat) (field : FieldId) : Array Nat :=
  counts.setIfInBounds field (counts.getD field 0 - 1)

/-- How many of `steps` target each field. -/
def computationTargetCounts (targetOf : Step → FieldId) (steps : List Step) : Array Nat :=
  steps.foldl (fun counts step => raiseTargetCount counts (targetOf step))
    (Array.replicate (keyBound (steps.map targetOf)) 0)

private theorem raised_getD (targetOf : Step → FieldId) :
    ∀ (steps : List Step) (counts : Array Nat), (∀ step ∈ steps, targetOf step < counts.size) → ∀ field,
      (steps.foldl (fun counts step => raiseTargetCount counts (targetOf step)) counts).getD field 0 =
        counts.getD field 0 + steps.countP (targetOf · == field)
  | [], _, _, _ => rfl
  | step :: rest, counts, bounded, field => by
      have inside := bounded step List.mem_cons_self
      rw [List.foldl_cons, raised_getD targetOf rest _ (fun other member => by
        simpa [raiseTargetCount] using bounded other (List.mem_cons_of_mem _ member)), List.countP_cons]
      by_cases same : targetOf step = field
      · subst same; simp [raiseTargetCount, Array.getD_eq_getD_getElem?, inside]; omega
      · simp [raiseTargetCount, Array.getD_eq_getD_getElem?, same]

theorem computationTargetCounts_counts (targetOf : Step → FieldId) (steps : List Step) :
    ComputationTargetCounts targetOf steps (computationTargetCounts targetOf steps) := by
  intro field
  rw [computationTargetCounts, raised_getD targetOf steps _ (fun step member => by
    simpa using lt_keyBound (List.mem_map_of_mem member))]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp

/-- `firstReadyComputationStep?`'s test of `step`, reading listed producers against the counts. -/
def computationStepReady (targetOf : Step → FieldId) (references : Step → FieldId → Bool)
    (producers : Step → Option (List FieldId)) (counts : Array Nat) (pending : List Step) (step : Step) : Bool :=
  match producers step with
  | some ids => ids.all fun producer => producer == targetOf step || counts.getD producer 0 == 0
  | none => pending.all fun other => targetOf other == targetOf step || !references step (targetOf other)

theorem computationStepReady_eq {targetOf : Step → FieldId} {references : Step → FieldId → Bool}
    {producers : Step → Option (List FieldId)}
    (agree : ∀ step ids, producers step = some ids → ∀ field, references step field = ids.contains field)
    {counts : Array Nat} {pending : List Step} (counted : ComputationTargetCounts targetOf pending counts)
    (step : Step) :
    computationStepReady targetOf references producers counts pending step =
      pending.all fun other => targetOf other == targetOf step || !references step (targetOf other) := by
  unfold computationStepReady
  cases listed : producers step with
  | none => rfl
  | some ids =>
      simp only
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor
      · intro fast other member
        by_cases same : targetOf other = targetOf step
        · simp [same]
        · rw [agree step ids listed]
          cases contains : ids.contains (targetOf other)
          · simp
          · exfalso
            have hit := fast (targetOf other) (List.mem_of_elem_eq_true contains)
            have pos : 0 < pending.countP (targetOf · == targetOf other) :=
              List.countP_pos_iff.mpr ⟨other, member, by simp⟩
            simp only [Bool.or_eq_true, beq_iff_eq, same, false_or] at hit
            rw [counted (targetOf other)] at hit
            omega
      · intro slow producer member
        by_cases same : producer = targetOf step
        · simp [same]
        · simp only [Bool.or_eq_true, beq_iff_eq, same, false_or]
          rw [counted producer, List.countP_eq_zero]
          intro other otherMember hit
          have := slow other otherMember
          simp only [beq_iff_eq] at hit
          subst hit
          rw [agree step ids listed] at this
          simp [same] at this
          exact this member

/-- `firstReadyComputationStep?` through `computationStepReady`. -/
def firstReadyComputationStepFast? (targetOf : Step → FieldId) (references : Step → FieldId → Bool)
    (producers : Step → Option (List FieldId)) (counts : Array Nat) (pending : List Step) :
    List Step → Option (Step × List Step)
  | [] => none
  | step :: rest =>
      if computationStepReady targetOf references producers counts pending step then some (step, rest)
      else (firstReadyComputationStepFast? targetOf references producers counts pending rest).map
        fun (ready, remaining) => (ready, step :: remaining)

theorem firstReadyComputationStepFast?_eq {targetOf : Step → FieldId} {references : Step → FieldId → Bool}
    {producers : Step → Option (List FieldId)}
    (agree : ∀ step ids, producers step = some ids → ∀ field, references step field = ids.contains field)
    {counts : Array Nat} {pending : List Step} (counted : ComputationTargetCounts targetOf pending counts) :
    ∀ scan, firstReadyComputationStepFast? targetOf references producers counts pending scan =
      firstReadyComputationStep? targetOf references pending scan
  | [] => rfl
  | step :: rest => by
      rw [firstReadyComputationStepFast?, firstReadyComputationStep?, computationStepReady_eq agree counted,
        firstReadyComputationStepFast?_eq agree counted rest]

private theorem lowered_counts {targetOf : Step → FieldId} {pending remaining : List Step} {ready : Step}
    {counts : Array Nat} (counted : ComputationTargetCounts targetOf pending counts)
    (perm : (ready :: remaining).Perm pending) :
    ComputationTargetCounts targetOf remaining (lowerTargetCount counts (targetOf ready)) := by
  intro field
  have before := counted field
  rw [← perm.countP_eq, List.countP_cons] at before
  by_cases same : targetOf ready = field
  · subst same
    simp only [beq_self_eq_true, ↓reduceIte] at before
    rw [Array.getD_eq_getD_getElem?] at before
    have inside : targetOf ready < counts.size := by
      apply Classical.byContradiction; intro outside
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at before
      simp at before
    simp only [Array.getElem?_eq_getElem inside, Option.getD_some] at before
    simp [lowerTargetCount, Array.getD_eq_getD_getElem?, inside]
    omega
  · simp [lowerTargetCount, Array.getD_eq_getD_getElem?, same]
    simpa [same, Array.getD_eq_getD_getElem?] using before

/-- `computationAuthoredOrder`, keeping the pending targets' counts as steps leave. -/
def computationAuthoredOrderFast (targetOf : Step → FieldId) (references : Step → FieldId → Bool)
    (producers : Step → Option (List FieldId)) : Array Nat → Nat → List Step → List Step
  | _, 0, pending => pending
  | counts, fuel + 1, pending =>
      match firstReadyComputationStepFast? targetOf references producers counts pending pending with
      | none => pending
      | some (ready, remaining) =>
          ready :: computationAuthoredOrderFast targetOf references producers
            (lowerTargetCount counts (targetOf ready)) fuel remaining

theorem computationAuthoredOrderFast_eq {targetOf : Step → FieldId} {references : Step → FieldId → Bool}
    {producers : Step → Option (List FieldId)}
    (agree : ∀ step ids, producers step = some ids → ∀ field, references step field = ids.contains field) :
    ∀ (counts : Array Nat) (fuel : Nat) (pending : List Step), ComputationTargetCounts targetOf pending counts →
      computationAuthoredOrderFast targetOf references producers counts fuel pending =
        computationAuthoredOrder targetOf references fuel pending
  | _, 0, _, _ => rfl
  | counts, fuel + 1, pending, counted => by
      rw [computationAuthoredOrderFast, computationAuthoredOrder, firstReadyComputationStepFast?_eq agree counted]
      cases found : firstReadyComputationStep? targetOf references pending pending with
      | none => rfl
      | some pair =>
          obtain ⟨ready, remaining⟩ := pair
          simp only
          rw [computationAuthoredOrderFast_eq agree _ fuel remaining
            (lowered_counts counted (firstReadyComputationStep_perm _ _ _ _ _ _ found))]

/-- The steps `computationAuthoredOrder` leaves in authored order because none of them could run first. -/
def computationStuckSteps (targetOf : Step → FieldId) (references : Step → FieldId → Bool) :
    Nat → List Step → List Step
  | 0, pending => pending
  | fuel + 1, pending =>
      match firstReadyComputationStep? targetOf references pending pending with
      | none => pending
      | some (_, remaining) => computationStuckSteps targetOf references fuel remaining

/-- With distinct targets, a step the order runs reads no target of a step after it, so the first forward
read of the order is the first among the steps it could not run. -/
theorem firstForwardComputationDependency?_order (targetOf : Step → FieldId) (references : Step → FieldId → Bool) :
    ∀ (fuel : Nat) (pending : List Step), (pending.map targetOf).Nodup →
      firstForwardComputationDependency? targetOf references (computationAuthoredOrder targetOf references fuel pending) =
        firstForwardComputationDependency? targetOf references (computationStuckSteps targetOf references fuel pending)
  | 0, _, _ => rfl
  | fuel + 1, pending, distinct => by
      rw [computationAuthoredOrder, computationStuckSteps]
      cases found : firstReadyComputationStep? targetOf references pending pending with
      | none => rfl
      | some pair =>
          obtain ⟨ready, remaining⟩ := pair
          have perm := firstReadyComputationStep_perm _ _ _ _ _ _ found
          have spread := (perm.map targetOf).nodup_iff.mpr distinct
          rw [List.map_cons, List.nodup_cons] at spread
          have later : (computationAuthoredOrder targetOf references fuel remaining).find?
              (fun step => references ready (targetOf step)) = none := by
            rw [List.find?_eq_none]
            intro step member
            have kept := (computationAuthoredOrder_perm targetOf references fuel remaining).mem_iff.mp member
            have apart : targetOf step ≠ targetOf ready := fun same =>
              spread.1 (same ▸ List.mem_map_of_mem kept)
            simp [firstReadyComputationStep_ready _ _ _ _ _ _ found step
              (perm.subset (List.mem_cons_of_mem _ kept)) apart]
          simp only [firstForwardComputationDependency?, later]
          exact firstForwardComputationDependency?_order targetOf references fuel remaining spread.2

/-- `computationStuckSteps`, keeping the pending targets' counts as steps leave. -/
def computationStuckStepsFast (targetOf : Step → FieldId) (references : Step → FieldId → Bool)
    (producers : Step → Option (List FieldId)) : Array Nat → Nat → List Step → List Step
  | _, 0, pending => pending
  | counts, fuel + 1, pending =>
      match firstReadyComputationStepFast? targetOf references producers counts pending pending with
      | none => pending
      | some (ready, remaining) =>
          computationStuckStepsFast targetOf references producers (lowerTargetCount counts (targetOf ready)) fuel remaining

theorem computationStuckStepsFast_eq {targetOf : Step → FieldId} {references : Step → FieldId → Bool}
    {producers : Step → Option (List FieldId)}
    (agree : ∀ step ids, producers step = some ids → ∀ field, references step field = ids.contains field) :
    ∀ (counts : Array Nat) (fuel : Nat) (pending : List Step), ComputationTargetCounts targetOf pending counts →
      computationStuckStepsFast targetOf references producers counts fuel pending =
        computationStuckSteps targetOf references fuel pending
  | _, 0, _, _ => rfl
  | counts, fuel + 1, pending, counted => by
      rw [computationStuckStepsFast, computationStuckSteps, firstReadyComputationStepFast?_eq agree counted]
      cases found : firstReadyComputationStep? targetOf references pending pending with
      | none => rfl
      | some pair =>
          obtain ⟨ready, remaining⟩ := pair
          simp only
          rw [computationStuckStepsFast_eq agree _ fuel remaining
            (lowered_counts counted (firstReadyComputationStep_perm _ _ _ _ _ _ found))]

/-- Steps none of which can run first: the list is nonempty and each member reads the target of
another member. Following reads inside such a list must revisit a step, so it closes a cycle, and a
step waiting on a cycle lies in one with it. -/
def ComputationStepsReadClosed
    (targetOf : Step → FieldId)
    (references : Step → FieldId → Bool) (stuck : List Step) : Prop :=
  stuck ≠ [] ∧ ∀ step ∈ stuck, ∃ other ∈ stuck,
    targetOf other ≠ targetOf step ∧ references step (targetOf other) = true

end A12Kernel
