module

public import A12Kernel.Elaboration.CheckedCellPlacement
public import A12Kernel.Elaboration.FieldBuckets

public section

/-! # The stored cells an overlay keeps

`CheckedDocument.overlayCells` keeps a stored cell only when its field is not hidden and no placement takes
its address. A computation plan overlays every completed placement before each step with every target
hidden, so a scan of both lists per cell cost cells × (targets + placements) per step and grew compute
about 6 times per doubling of the model (scaling guard, 2026-11-16). `overlayKeptIndexed` files both lists
by field id once per call, and `overlayKept_eq_indexed` makes it the compiled form while proofs and
kernel-reduced cases keep `overlayKept` ([LF228](../../docs/LEAN-FINDINGS.md)). Both take the whole cell
list, so the buckets are built after every argument is supplied: a predicate returning a closure over them
would be eta-expanded by the compiler and rebuild them per cell. -/

namespace A12Kernel

/-- The stored cells whose field is not `hidden` and whose address no placement takes, in order. -/
def overlayKept (hidden : List FieldId) (placements : List CheckedCellPlacement)
    (cells : List CheckedCellPlacement) : List CheckedCellPlacement :=
  cells.filter fun placement =>
    !hidden.contains placement.address.field && !placements.any (·.address == placement.address)

/-- `overlayKept` reading the hidden fields and the placements' addresses through one bucket per field id. -/
def overlayKeptIndexed (hidden : List FieldId) (placements : List CheckedCellPlacement)
    (cells : List CheckedCellPlacement) : List CheckedCellPlacement :=
  let bound := keyBound (hidden ++ placements.map (·.address.field))
  let hiddenAt := bucketsOf bound (hidden.map ((·, ())))
  let placedAt := bucketsOf bound (placements.map fun placement => (placement.address.field, placement.address.path))
  cells.filter fun placement =>
    (hiddenAt.getD placement.address.field []).isEmpty &&
      !(placedAt.getD placement.address.field []).contains placement.address.path

/-- The cell `overlayKept` keeps is the one `overlayKeptIndexed` keeps, its buckets read below their bound
and empty above it. -/
private theorem overlayKeptIndexed_keeps (hidden : List FieldId) (placements : List CheckedCellPlacement)
    (cell : CheckedCellPlacement) :
    (((bucketsOf (keyBound (hidden ++ placements.map (·.address.field))) (hidden.map ((·, ())))).getD
        cell.address.field []).isEmpty &&
      !((bucketsOf (keyBound (hidden ++ placements.map (·.address.field)))
        (placements.map fun placement => (placement.address.field, placement.address.path))).getD
          cell.address.field []).contains cell.address.path) =
    (!hidden.contains cell.address.field && !placements.any (·.address == cell.address)) := by
  have sameAddress : ∀ (left right : CellAddr), (left.field = right.field ∧ left.path = right.path) ↔ left = right := by
    intro left right; cases left; cases right; simp
  by_cases inside : cell.address.field < keyBound (hidden ++ placements.map (·.address.field))
  · have hiddenIff : (cell.address.field, ()) ∈ hidden.map ((·, ())) ↔ hidden.contains cell.address.field := by
      simp
    have placedIff : (cell.address.field, cell.address.path) ∈
        placements.map (fun placement => (placement.address.field, placement.address.path)) ↔
          placements.any (·.address == cell.address) := by
      simp only [List.mem_map, List.any_eq_true, beq_iff_eq, Prod.mk.injEq, sameAddress]
    have hiddenEmpty : ((bucketsOf (keyBound (hidden ++ placements.map (·.address.field)))
        (hidden.map ((·, ())))).getD cell.address.field []).isEmpty =
        !hidden.contains cell.address.field := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, Bool.not_eq_true', ← Bool.not_eq_true, ← hiddenIff,
        ← mem_bucketsOf inside, List.eq_nil_iff_forall_not_mem]
      exact ⟨fun h member => h () member, fun h value member => h (by cases value; exact member)⟩
    have placedEq : ((bucketsOf (keyBound (hidden ++ placements.map (·.address.field)))
        (placements.map fun placement => (placement.address.field, placement.address.path))).getD
          cell.address.field []).contains cell.address.path = placements.any (·.address == cell.address) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_bucketsOf inside, placedIff]
    rw [hiddenEmpty, placedEq]
  · have outside := Nat.le_of_not_lt inside
    rw [bucketsOf_getD_of_le outside, bucketsOf_getD_of_le outside]
    have notHidden : hidden.contains cell.address.field = false := by
      rw [Bool.eq_false_iff]; intro member
      exact inside (lt_keyBound (List.mem_append_left _ (List.contains_iff_mem.mp member)))
    have notPlaced : placements.any (·.address == cell.address) = false := by
      rw [Bool.eq_false_iff]; intro member
      obtain ⟨placement, inList, same⟩ := List.any_eq_true.mp member
      exact inside (lt_keyBound (List.mem_append_right _
        (List.mem_map.mpr ⟨placement, inList, by simp [beq_iff_eq.mp same]⟩)))
    rw [notHidden, notPlaced]; rfl

@[csimp] theorem overlayKept_eq_indexed : @overlayKept = @overlayKeptIndexed := by
  funext hidden placements cells
  exact List.filter_congr fun cell _ => (overlayKeptIndexed_keeps hidden placements cell).symm

/-- `overlayKept` with the hidden fields given as a key set built once by the caller, for a caller that
overlays the same hidden fields many times. A cell at a placement's address has that placement's field,
so only a placement outside the hidden fields needs the address test; a computation plan hides every
target its placements fill, so none does. -/
def overlayKeptWith (hidden : KeySet) (placements : List CheckedCellPlacement)
    (cells : List CheckedCellPlacement) : List CheckedCellPlacement :=
  let outside := placements.filter fun placement => !hidden.contains placement.address.field
  cells.filter fun cell => !hidden.contains cell.address.field && !outside.any (·.address == cell.address)

theorem overlayKeptWith_eq (hidden : List FieldId) (placements cells : List CheckedCellPlacement) :
    overlayKeptWith (KeySet.of hidden) placements cells = overlayKept hidden placements cells := by
  unfold overlayKeptWith overlayKept
  rw [KeySet.contains_of]
  apply List.filter_congr
  intro cell _
  by_cases hiddenCell : hidden.contains cell.address.field = true
  · have member : cell.address.field ∈ hidden := by simpa using hiddenCell
    simp [member]
  · simp only [hiddenCell, Bool.not_false, Bool.true_and]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨placement, ⟨member, _⟩, same⟩; exact ⟨placement, member, same⟩
    · rintro ⟨placement, member, same⟩
      exact ⟨placement, ⟨member, by rw [same]; simpa using hiddenCell⟩, same⟩

end A12Kernel
