module

public import A12Kernel.Elaboration.CheckedCellPlacement
public import A12Kernel.Elaboration.FieldBuckets

@[expose] public section

/-! # A checked document's cells and rows filed by address

Every read of a checked document finds its cell among all placed cells and tests each enclosing row
against all instantiated rows, so a document reading each of its cells once cost cells × (cells + rows):
computation and validation both grew with the model's size squared (scaling guard, 2026-11-16). This index
files both lists once per document by a hash of the address, and `placementAt?_eq` and `hasRow_eq` relate
each slot read back to the list scan it replaces, so `CheckedDocument` can make the indexed forms its
compiled reads while proofs and kernel-reduced cases keep the scans
([LF228](../../docs/LEAN-FINDINGS.md)). -/

namespace A12Kernel

/-- The slot key of a cell address. -/
def CellAddr.slotKey (address : CellAddr) : Nat := (hash (address.field, address.path)).toNat

/-- The slot key of a row address. -/
def RowAddr.slotKey (row : RowAddr) : Nat := (hash (row.group, row.path)).toNat

/-- A document's placed cells and instantiated rows, each filed by its address's slot key. -/
structure CheckedCellIndex where
  cells : List CheckedCellPlacement
  rows : List RowAddr
  slots : Nat
  slots_pos : 0 < slots
  byAddress : Array (List CheckedCellPlacement)
  byAddress_eq : byAddress = slotted slots (·.address.slotKey) cells
  byRow : Array (List RowAddr)
  byRow_eq : byRow = slotted slots RowAddr.slotKey rows

namespace CheckedCellIndex

def of (cells : List CheckedCellPlacement) (rows : List RowAddr) : CheckedCellIndex :=
  let slots := cells.length + rows.length + 1
  { cells, rows, slots, slots_pos := by omega
    byAddress := slotted slots (·.address.slotKey) cells, byAddress_eq := rfl
    byRow := slotted slots RowAddr.slotKey rows, byRow_eq := rfl }

/-- The first placement at `address`, read from its slot. -/
def placementAt? (index : CheckedCellIndex) (address : CellAddr) : Option CheckedCellPlacement :=
  (index.byAddress.getD (address.slotKey % index.slots) []).find? (·.address == address)

theorem placementAt?_eq (index : CheckedCellIndex) (address : CellAddr) :
    index.placementAt? address = index.cells.find? (·.address == address) := by
  rw [placementAt?, ← List.head?_filter, index.byAddress_eq,
    slotted_filter _ _ _ index.slots_pos (fun _ same => by rw [beq_iff_eq.mp same]), List.head?_filter]

/-- Whether `row` is instantiated, read from its slot. -/
def hasRow (index : CheckedCellIndex) (row : RowAddr) : Bool :=
  (index.byRow.getD (row.slotKey % index.slots) []).contains row

theorem hasRow_eq (index : CheckedCellIndex) (row : RowAddr) : index.hasRow row = index.rows.contains row := by
  rw [hasRow, index.byRow_eq, slotted_contains _ index.slots_pos]

end CheckedCellIndex

end A12Kernel
