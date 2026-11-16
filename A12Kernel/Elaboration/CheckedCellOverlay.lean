module

public import A12Kernel.Elaboration.CheckedCellPlacement
public import A12Kernel.Elaboration.CheckedCellIndex
public import A12Kernel.FieldBuckets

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

/-- `overlayKept` reading the hidden fields from a key set and the placements' addresses from a slot table,
each sized by its own entries: sized by the largest field id, every call cost the model's whole id range,
once per document for the index preliminary and the required findings (2026-11-16). The placements are
filed by their whole address, since filed by field every cell of a field scanned that field's placements,
which made an overlay of a document's cells grow with its rows squared (scaling guard `selected`,
2026-11-16). -/
def overlayKeptIndexed (hidden : List FieldId) (placements : List CheckedCellPlacement)
    (cells : List CheckedCellPlacement) : List CheckedCellPlacement :=
  let hiddenSet := KeySet.of hidden
  let slots := placements.length + 1
  let placedAt := slotted slots (·.address.slotKey) placements
  cells.filter fun placement =>
    !hiddenSet.contains placement.address.field &&
      ((placedAt.getD (placement.address.slotKey % slots) []).filter (·.address == placement.address)).isEmpty

@[csimp] theorem overlayKept_eq_indexed : @overlayKept = @overlayKeptIndexed := by
  funext hidden placements cells
  unfold overlayKept overlayKeptIndexed
  dsimp only
  rw [KeySet.contains_of]
  apply List.filter_congr
  intro cell _
  rw [slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by rw [beq_iff_eq.mp same])]
  congr 1
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true', List.any_eq_false]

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
