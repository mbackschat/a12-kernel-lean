module

public import A12Kernel.Elaboration.CheckedCellIndex
public import A12Kernel.Elaboration.CheckedCellOverlay
import all A12Kernel.Elaboration.CheckedCellOverlay

@[expose] public section

/-! # Reading a document's cells through tables, its overlays included

A computation plan reads, before each step, the document overlaid with every completed placement and every
target hidden. Building that overlay's cell list per step and scanning it per read made computation grow
with the model's size squared (scaling guard, 2026-11-16). A `CellReader` answers a read through the
document's cell index, and an overlay's read through its placement tables before the reader it overlays;
`CellReader.layered_reads` relates the answer to a scan of the overlay's cells, so a document can make the
reader its compiled read while proofs keep the scan ([LF228](../../docs/LEAN-FINDINGS.md)). -/

namespace A12Kernel

/-- Placements filed by their address's slot, each slot in insertion order, with their number. -/
structure PlacementTable where
  buckets : Array (List CheckedCellPlacement)
  count : Nat

namespace PlacementTable

def empty (slots : Nat) : PlacementTable := ⟨Array.replicate (slots + 1) [], 0⟩

def slot (table : PlacementTable) (address : CellAddr) : Nat := address.slotKey % table.buckets.size

def find? (table : PlacementTable) (address : CellAddr) : Option CheckedCellPlacement :=
  (table.buckets.getD (table.slot address) []).find? (·.address == address)

def push (table : PlacementTable) (placement : CheckedCellPlacement) : PlacementTable :=
  ⟨table.buckets.modify (table.slot placement.address) (· ++ [placement]), table.count + 1⟩

def pushAll (table : PlacementTable) (placements : List CheckedCellPlacement) : PlacementTable :=
  placements.foldl push table

/-- The table answers as a scan of `placements` does, and counts them. -/
def Holds (table : PlacementTable) (placements : List CheckedCellPlacement) : Prop :=
  0 < table.buckets.size ∧ table.count = placements.length ∧
    ∀ address, table.find? address = placements.find? (·.address == address)

theorem empty_holds (slots : Nat) : (empty slots).Holds [] := by
  refine ⟨by simp [empty], rfl, fun address => ?_⟩
  simp only [find?, empty, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem push_holds {table : PlacementTable} {placements : List CheckedCellPlacement}
    (holds : table.Holds placements) (placement : CheckedCellPlacement) :
    (table.push placement).Holds (placements ++ [placement]) := by
  obtain ⟨positive, counted, answers⟩ := holds
  refine ⟨by simpa [push] using positive, by simp [push, counted], fun address => ?_⟩
  have sameSize : (table.push placement).buckets.size = table.buckets.size := by simp [push]
  rw [List.find?_append, ← answers]
  simp only [find?, slot, sameSize]
  by_cases same : address.slotKey % table.buckets.size = placement.address.slotKey % table.buckets.size
  · have inside : placement.address.slotKey % table.buckets.size < table.buckets.size := Nat.mod_lt _ positive
    simp only [push, slot, same, Array.getD_eq_getD_getElem?, Array.getElem?_modify, inside, getElem?_pos,
      Option.map_some, Option.getD_some, ite_true, List.find?_append]
  · have apart : placement.address ≠ address := fun equal => same (by rw [equal])
    simp only [push, slot, Array.getD_eq_getD_getElem?, Array.getElem?_modify, Ne.symm same, ↓reduceIte]
    simp [apart]

theorem pushAll_holds : ∀ {table : PlacementTable} {placements : List CheckedCellPlacement}
    (added : List CheckedCellPlacement), table.Holds placements →
      (table.pushAll added).Holds (placements ++ added)
  | _, _, [], holds => by simpa [pushAll] using holds
  | table, placements, placement :: rest, holds => by
      have := pushAll_holds rest (push_holds holds placement)
      simpa [pushAll, List.foldl_cons] using this

/-- The table of `placementsRev.reverse ++ [placement]`, rebuilt at twice the size when every slot is
taken, so a slot holds about one placement. The placements arrive newest first, so that recording one
costs no copy of the others. -/
def add (table : PlacementTable) (placementsRev : List CheckedCellPlacement) (placement : CheckedCellPlacement) :
    PlacementTable :=
  if table.count < table.buckets.size then table.push placement
  else (empty (2 * table.buckets.size)).pushAll (placement :: placementsRev).reverse

theorem add_holds {table : PlacementTable} {placementsRev : List CheckedCellPlacement}
    (holds : table.Holds placementsRev.reverse) (placement : CheckedCellPlacement) :
    (table.add placementsRev placement).Holds (placement :: placementsRev).reverse := by
  unfold add
  split
  · simpa using push_holds holds placement
  · simpa using pushAll_holds (placement :: placementsRev).reverse (empty_holds _)

/-- The table of `placementsRev.reverse ++ added`, adding one placement at a time. -/
def addAll (table : PlacementTable) (placementsRev : List CheckedCellPlacement) :
    List CheckedCellPlacement → PlacementTable
  | [] => table
  | placement :: rest => (table.add placementsRev placement).addAll (placement :: placementsRev) rest

theorem addAll_holds : ∀ {table : PlacementTable} {placementsRev : List CheckedCellPlacement}
    (added : List CheckedCellPlacement), table.Holds placementsRev.reverse →
      (table.addAll placementsRev added).Holds (added.reverse ++ placementsRev).reverse
  | _, _, [], holds => by simpa [addAll] using holds
  | table, placementsRev, placement :: rest, holds => by
      have := addAll_holds rest (add_holds holds placement)
      simpa [addAll] using this

end PlacementTable

/-- How a document answers a read: through its cell index, or, for an overlay, through the tables of its
placements before the reader it overlays, a hidden field reading empty there. -/
inductive CellReader where
  | indexed (index : Thunk CheckedCellIndex)
  | layered (base : CellReader) (hidden : KeySet) (fixed rows : PlacementTable)

namespace CellReader

def placementAt? : CellReader → CellAddr → Option CheckedCellPlacement
  | .indexed index, address => index.get.placementAt? address
  | .layered base hidden fixed rows, address =>
      match fixed.find? address with
      | some placement => some placement
      | none =>
          match rows.find? address with
          | some placement => some placement
          | none => if hidden.contains address.field then none else base.placementAt? address

def hasRow : CellReader → RowAddr → Bool
  | .indexed index, row => index.get.hasRow row
  | .layered base _ _ _, row => base.hasRow row

/-- The reader answers as scans of `cells` and `rows` do. -/
def Reads (reader : CellReader) (cells : List CheckedCellPlacement) (rows : List RowAddr) : Prop :=
  (∀ address, reader.placementAt? address = cells.find? (·.address == address)) ∧
    ∀ row, reader.hasRow row = rows.contains row

theorem indexed_reads (index : Thunk CheckedCellIndex) :
    (CellReader.indexed index).Reads index.get.cells index.get.rows :=
  ⟨fun address => index.get.placementAt?_eq address, fun row => index.get.hasRow_eq row⟩

private theorem find?_filter_of_imp {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = true → q x = true) → (xs.filter q).find? p = xs.find? p
  | [], _ => rfl
  | x :: rest, imp => by
      have restImp := fun y member => imp y (List.mem_cons_of_mem _ member)
      by_cases hit : p x = true
      · simp [imp x List.mem_cons_self hit, hit]
      · cases kept : q x <;> simp [kept, hit, find?_filter_of_imp restImp]

private theorem find?_filter_none {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = true → q x = false) → (xs.filter q).find? p = none
  | [], _ => rfl
  | x :: rest, excluded => by
      have restExcluded := fun y member => excluded y (List.mem_cons_of_mem _ member)
      by_cases hit : p x = true
      · simp [excluded x List.mem_cons_self hit, find?_filter_none restExcluded]
      · cases kept : q x <;> simp [kept, hit, find?_filter_none restExcluded]

theorem layered_reads {base : CellReader} {cells : List CheckedCellPlacement} {rows : List RowAddr}
    {hidden : KeySet} {fixed rowTable : PlacementTable} {fixedPlacements rowPlacements : List CheckedCellPlacement}
    (reads : base.Reads cells rows) (fixedHolds : fixed.Holds fixedPlacements)
    (rowsHolds : rowTable.Holds rowPlacements) :
    (layered base hidden fixed rowTable).Reads
      (overlayKeptWith hidden (fixedPlacements ++ rowPlacements) cells ++ (fixedPlacements ++ rowPlacements)) rows := by
  refine ⟨fun address => ?_, fun row => reads.2 row⟩
  have placedFind : (fixedPlacements ++ rowPlacements).find? (·.address == address) =
      match fixed.find? address with
      | some placement => some placement
      | none => rowTable.find? address := by
    rw [List.find?_append, fixedHolds.2.2, rowsHolds.2.2]
    cases fixedPlacements.find? (·.address == address) <;> rfl
  rw [List.find?_append]
  cases placed : (fixedPlacements ++ rowPlacements).find? (·.address == address) with
  | some placement =>
      have member := List.mem_of_find?_eq_some placed
      have atAddress : placement.address = address := by simpa using List.find?_some placed
      have keptNone : (overlayKeptWith hidden (fixedPlacements ++ rowPlacements) cells).find?
          (·.address == address) = none := by
        unfold overlayKeptWith
        apply find?_filter_none
        intro cell _ hit
        have cellAt : cell.address = address := by simpa using hit
        by_cases hiddenField : hidden.contains address.field = true
        · simp [cellAt, hiddenField]
        · have outside : (((fixedPlacements ++ rowPlacements).filter fun placement =>
              !hidden.contains placement.address.field).any (·.address == cell.address)) = true := by
            rw [List.any_eq_true]
            exact ⟨placement, List.mem_filter.mpr ⟨member, by simp [atAddress, hiddenField]⟩, by
              simp [atAddress, cellAt]⟩
          simp only [outside, Bool.not_true, Bool.and_false]
      rw [keptNone]
      simp only [Option.none_or]
      rw [placedFind] at placed
      simp only [placementAt?]
      cases found : fixed.find? address with
      | some _ => simpa [found] using placed
      | none =>
          simp only [found] at placed
          simp only [placed]
  | none =>
      simp only [Option.or_none]
      rw [placedFind] at placed
      have fixedNone : fixed.find? address = none := by
        cases found : fixed.find? address with
        | none => rfl
        | some _ => simp [found] at placed
      simp only [fixedNone] at placed
      simp only [placementAt?, fixedNone, placed]
      have noPlacement : ∀ placement ∈ fixedPlacements ++ rowPlacements, placement.address ≠ address := by
        intro placement member same
        have := List.find?_eq_none.mp (by rw [placedFind, fixedNone]; exact placed) placement member
        simp [same] at this
      unfold overlayKeptWith
      by_cases hiddenField : hidden.contains address.field = true
      · simp only [hiddenField, ↓reduceIte]
        symm; apply find?_filter_none
        intro cell _ hit
        have cellAt : cell.address = address := by simpa using hit
        simp [cellAt, hiddenField]
      · simp only [hiddenField, Bool.false_eq_true, ↓reduceIte]
        rw [reads.1 address]
        symm; apply find?_filter_of_imp
        intro cell _ hit
        have cellAt : cell.address = address := by simpa using hit
        have notOutside : (((fixedPlacements ++ rowPlacements).filter fun placement =>
            !hidden.contains placement.address.field).any (·.address == cell.address)) = false := by
          rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
          rintro ⟨placement, member, same⟩
          exact noPlacement placement (List.mem_filter.mp member).1 (by simpa [cellAt] using same)
        have visible : hidden.contains cell.address.field = false := by simpa [cellAt] using hiddenField
        simp only [visible, notOutside, Bool.not_false, Bool.and_self]

end CellReader

end A12Kernel
