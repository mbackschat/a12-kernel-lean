module

public import A12Kernel.Elaboration.MixedComputationPlan
public import Std.Data.TreeSet

@[expose] public section

/-! # The Kernel's run order over mixed computation steps

The plan's own order runs the first supplied step whose producers have run; the Kernel instead runs the ready
field with the least full name. `kernelOrderedSteps` puts a reader's steps into the Kernel's order once, so the
plan's order keeps them as supplied.
-/

namespace A12Kernel.KernelRunOrder

/-- `ids` sorted ascending, each value once. -/
def ascendingDistinct (ids : List FieldId) : List FieldId :=
  let rec keep : Option FieldId → List FieldId → List FieldId
    | _, [] => []
    | previous, id :: rest => if previous == some id then keep previous rest else id :: keep (some id) rest
  keep none ids.mergeSort

/-- Kahn's walk over step indices: run the least ready index, release the steps reading its target once every
step of that target has run, repeat; returns the run order and which steps ran. -/
def kahnWalk (targets : Array FieldId) (readers : Array (List Nat)) :
    Nat → Std.TreeSet Nat → Array Nat → Array Bool → Array Nat → Array Nat × Array Bool
  | 0, _, _, done, order => (order, done)
  | fuel + 1, ready, waiting, done, order =>
      match ready.min? with
      | none => (order, done)
      | some index =>
          let (ready, waiting) := (readers.getD (targets.getD index 0) []).foldl
            (fun (ready, waiting) reader =>
              let left := waiting.getD reader 0 - 1
              (if left == 0 then ready.insert reader else ready, waiting.set! reader left))
            (ready.erase index, waiting)
          kahnWalk targets readers fuel ready waiting (done.set! index true) (order.push index)

end A12Kernel.KernelRunOrder

namespace A12Kernel

/-- The steps in the Kernel's run order.

The Kernel orders computed fields by Kahn's algorithm, taking among the fields whose producers have all run the
one with the least full name, `/` followed by the group path and name joined by `/`, in Java's natural `String`
order ([spec/09 §1.1](../../spec/09-computations.md#11-group-derived-scheduling-dependencies)). This walks
the same way over the steps sorted stably by that name, so one target's declarations keep their supplied
order, the DM reader's model order (spec/09 §5.3); steps left waiting on a cycle follow in name order, where certification reports the first forward read.
The plan's own order (`computationAuthoredOrder`) runs the first supplied step that reads no other pending
target, so over a list already in this order it keeps it, each head being ready.

A step's producers are `producersUnder?` under the plan's protection, filed once (`mixedProtectionIn_slotted`),
or, for a step that neither lists them nor bounds them by candidates, the targets its dependency test reads,
each tested once. Sorting the steps and walking them once costs steps × log steps plus the
producer lists; handing the plan the name-sorted list instead let the plan's scan pass every blocked step
on each run, which grew with the steps squared (scaling guard, 2026-11-18). Lean compares code points where
Java compares UTF-16 units; the two disagree only between a character above U+FFFF and one from U+E000 to
U+FFFF. A target the model does not resolve would sort first, under the empty name. -/
def kernelOrderedSteps (supplied : List (MixedComputationStep model compilePattern)) :
    List (MixedComputationStep model compilePattern) :=
  let keyed := supplied.map fun step =>
    (((model.fieldWithId? step.targetField).map fun field => "/" ++ "/".intercalate field.path).getD "", step)
  let steps := ((keyed.mergeSort fun a b => !decide (b.1 < a.1)).map (·.2)).toArray
  let targets := steps.map (·.targetField)
  let bound := targets.foldl (fun bound target => max bound (target + 1)) 0
  let counts := targets.foldl (fun counts target => counts.modify target (· + 1)) (Array.replicate bound 0)
  let isTarget (field : FieldId) : Bool := counts.getD field 0 > 0
  let targetIds := (List.range bound).filter isTarget
  let slots := steps.size + 1
  let protection := mixedProtectionIn (slotted slots (·.targetField) steps.toList) slots
  let producers := steps.map fun step =>
    let listed := match step.producersUnder? protection with
      | some ids => ids
      | none => targetIds.filter (MixedComputationStep.requiresProducer protection step ·)
    KernelRunOrder.ascendingDistinct (listed.filter fun field => field != step.targetField && isTarget field)
  let waiting := producers.map fun ids => ids.foldl (fun sum field => sum + counts.getD field 0) 0
  let readers := producers.zipIdx.foldl (fun readers (ids, index) =>
    ids.foldl (fun readers field => readers.modify field (index :: ·)) readers) (Array.replicate bound [])
  let ready := (List.range steps.size).foldl (fun ready index =>
    if waiting.getD index 0 == 0 then ready.insert index else ready) (∅ : Std.TreeSet Nat)
  let (order, done) := KernelRunOrder.kahnWalk targets readers steps.size ready waiting (Array.replicate steps.size false) #[]
  (order.toList ++ (List.range steps.size).filter (!done.getD · false)).filterMap (steps[·]?)

end A12Kernel
