module

public import A12Kernel.Semantics.ComputationSelfValidation
public meta import A12Kernel.Semantics.ComputationSelfValidation

@[expose] public section

/-! # The implicit self-validation message's type, over a starred operand

Replays the ten retained documents of the [message-polarity
checkpoint](../../docs/sources/group-and-iteration-probes.md#src-starred-operand-message-polarity) at the clause that derives
the type, on both Kernel codegen strategies' agreeing observation.

The computed values are **inputs** here, read off the same capture; the clauses that produce them
are locked elsewhere. What these cases lock is the mapping from a document's growth state to the
message type, under a stated mapping from each measured document to an operand list — a filled
`FlatValue` to a present fixed group, `n` instantiated `Rows` of a `max 5` group to that operand's
row state, and whether every instantiated row carries its `RowValue`.

The ten documents all have their computed value **below** the stored seed, so none of them
separates the directional reading from a coarser "can it move at all" one. The separating document
was measured afterwards and is locked below; the account here is the rule arm's, and it survives.
-/

namespace A12Kernel.Conformance.ComputationSelfValidation

open A12Kernel

/-- Declared `repeatability` of `/Probe/Rows` in every model these documents use. -/
private def capacity : Nat := 5

/-- `NumberOfFilledGroups(Flat, Other)` — the wildcard-free control target. -/
private def fixedPair (flat other : Bool) : List ComputationOperandGrowth :=
  [.fixedGroup flat, .fixedGroup other]

/-- `NumberOfFilledGroups(Rows*)`. -/
private def starCount (rows : Nat) : List ComputationOperandGrowth :=
  [.starredGroupCount rows capacity]

/-- `NumberOfFilledGroups(Flat, Rows*)`. -/
private def mixedCount (flat : Bool) (rows : Nat) : List ComputationOperandGrowth :=
  [.fixedGroup flat, .starredGroupCount rows capacity]

/-- `Sum(Rows*/RowValue)`. Every document's computed value lies below its seed, where a fall
    cannot close the gap, so the field's sign is immaterial and fixed unsigned here. -/
private def starSum (rows : Nat) (everyRowCellFilled : Bool) : List ComputationOperandGrowth :=
  [.starredRowValues rows capacity everyRowCellFilled (everyRowCellFilled && 0 < rows) false]

private def typeOf (stored computed : Rat) (operands : List ComputationOperandGrowth) : Verdict :=
  computedNumberSelfValidation stored computed operands

/- **The capacity boundary.** One document apart in row count alone, at a seed no row can reach.
   With five of five rows filled every target is fixed and types VALUE; with four of five the three
   starred targets can still grow and type OMISSION, while the wildcard-free pair stays VALUE in
   both. One row of remaining capacity is the entire difference. -/
example :
    [typeOf 99 2 (fixedPair true true), typeOf 99 5 (starCount 5),
      typeOf 99 6 (mixedCount true 5), typeOf 99 5 (starSum 5 true)] =
      [.fired .value, .fired .value, .fired .value, .fired .value] := by
  native_decide

example :
    [typeOf 99 2 (fixedPair true true), typeOf 99 4 (starCount 4),
      typeOf 99 5 (mixedCount true 4), typeOf 99 4 (starSum 4 true)] =
      [.fired .value, .fired .omission, .fired .omission, .fired .omission] := by
  native_decide

/- **The separator.** Five of five rows, every row empty: the two counts cannot move, because a
   count grows only by rows and capacity is exhausted, while the sum over the same rows still can,
   because a row's empty cell can be filled. Operand form is held constant and the two starred
   targets still differ, which is what rules out an account keyed on starredness itself. -/
example :
    [typeOf 99 2 (fixedPair true true), typeOf 99 5 (starCount 5),
      typeOf 99 6 (mixedCount true 5), typeOf 99 0 (starSum 5 false)] =
      [.fired .value, .fired .value, .fired .value, .fired .omission] := by
  native_decide

/- The witness run, two of five rows with every cell filled. The wildcard-free target reads its own
   cells and types VALUE; the three with headroom type OMISSION even though every referenced cell
   is filled. Below capacity, so it corroborates the boundary rather than establishing it. -/
example :
    [typeOf 9 2 (fixedPair true true), typeOf 9 2 (starCount 2),
      typeOf 9 3 (mixedCount true 2), typeOf 99 15 (starSum 2 true)] =
      [.fired .value, .fired .omission, .fired .omission, .fired .omission] := by
  native_decide

/- No rows at all. The starred targets keep their whole capacity as headroom. -/
example :
    [typeOf 9 2 (fixedPair true true), typeOf 9 0 (starCount 0),
      typeOf 9 1 (mixedCount true 0), typeOf 99 0 (starSum 0 true)] =
      [.fired .value, .fired .omission, .fired .omission, .fired .omission] := by
  native_decide

/- Both fixed operands emptied. The wildcard-free target flips to OMISSION, which is what shows
   its VALUE above reading its own cells rather than being an inert default for a starless list. -/
example :
    [typeOf 9 0 (fixedPair false false), typeOf 9 1 (starCount 1),
      typeOf 9 1 (mixedCount false 1), typeOf 99 7 (starSum 1 true)] =
      [.fired .omission, .fired .omission, .fired .omission, .fired .omission] := by
  native_decide

/- The three all-referenced-filled documents of the third capture, on the two-target model. Every
   referenced cell is filled in the first two and the fixed group is empty in the third, and all
   six type OMISSION — headroom, not cell content, is what decides. -/
example :
    [typeOf 9 1 (starCount 1), typeOf 9 2 (mixedCount true 1),
      typeOf 9 2 (starCount 2), typeOf 9 3 (mixedCount true 2),
      typeOf 9 2 (starCount 2), typeOf 9 2 (mixedCount false 2)] =
      List.replicate 6 (.fired .omission) := by
  native_decide

/-! ## The fall of a `Sum`

The ten documents of the [shrink checkpoint](../../docs/sources/kernel-31-calibration-probes.md#src-self-validation-sum-shrink)
use a `max 3` group whose rows carry a signed `V` and a `positivesOnly` `U`, and seed every target
except one below its computed value, the region the earlier documents never reached. The list is
`(rows, every instantiated cell filled, some cell filled)` per document; the five targets are
`Sum` over each field alone, the row count plus each `Sum`, and the count alone. -/

/-- One document's five verdicts, in the order `Sum(V)`, `Sum(U)`, count plus `Sum(V)`,
    count plus `Sum(U)`, count. -/
private def shrinkVerdicts (rows : Nat) (everyFilled anyFilled : Bool)
    (storedSum computedSum storedMix computedMix storedCount : Rat) : List Verdict :=
  let sumOf (signed : Bool) := ComputationOperandGrowth.starredRowValues rows 3 everyFilled anyFilled signed
  let count := ComputationOperandGrowth.starredGroupCount rows 3
  [typeOf storedSum computedSum [sumOf true], typeOf storedSum computedSum [sumOf false],
    typeOf storedMix computedMix [count, sumOf true], typeOf storedMix computedMix [count, sumOf false],
    typeOf storedCount rows [count]]

/- A signed `Sum` falls whenever a contributor is missing; an unsigned one only while no
   contributor holds a value, a present `0` included. The count never falls, so above its seed it
   types VALUE in every document, and at capacity with every cell filled nothing moves at all. -/
example :
    [shrinkVerdicts 2 false false (-1) 0 1 2 1, shrinkVerdicts 2 false true (-1) 0 1 2 1,
      shrinkVerdicts 2 false true 0 1 2 3 1, shrinkVerdicts 3 false false (-1) 0 2 3 2,
      shrinkVerdicts 3 true true (-1) 0 2 3 2, shrinkVerdicts 0 true false (-1) 0 (-1) 0 (-1),
      shrinkVerdicts 3 false true (-1) 0 2 3 2, shrinkVerdicts 3 false true 1 2 4 5 2,
      shrinkVerdicts 2 true true 1 2 3 4 1] =
    let o : Verdict := .fired .omission
    let v : Verdict := .fired .value
    [[o, o, o, o, v], [o, v, o, v, v], [o, v, o, v, v], [o, o, o, o, v], [v, v, v, v, v],
      [o, o, o, o, v], [o, v, o, v, v], [o, v, o, v, v], [o, v, o, v, v]] := by
  native_decide

/- The one document seeded above its computed values, where every target can still rise. -/
example : shrinkVerdicts 2 false false 1 0 3 2 3 = List.replicate 5 (.fired .omission) := by
  native_decide

/- **The control.** A seed already equal to its computed value produces no message at all, which is
   the established changed-subset projection and is what makes every row above a stored-versus-
   computed mismatch rather than an independent finding. -/
example : typeOf 2 2 (starCount 2) = .notFired ∧ typeOf 3 3 (mixedCount true 2) = .notFired := by
  native_decide

/-! ## Direction

Measured after the ten documents above, on the separating document none of them supplies.
-/

/- **The direction discriminator.** One document, one variable: the stored seed. A grow-only count
   three of five rows deep with every cell filled types VALUE when its computed `3` already
   *exceeds* a seed of `1`, because growing moves it further away, and OMISSION at a seed of `9`.
   A coarse "can the quantity move at all" account predicts OMISSION on both and is refuted here;
   headroom is necessary but not sufficient. -/
example :
    typeOf 1 3 (starCount 3) = .fired .value ∧
      typeOf 9 3 (starCount 3) = .fired .omission := by
  native_decide

end A12Kernel.Conformance.ComputationSelfValidation
