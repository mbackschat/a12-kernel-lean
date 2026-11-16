module

public import A12Kernel.Elaboration.CheckedCellPlacement
public import A12Kernel.Elaboration.Flat.Context
public import A12Kernel.Semantics.GroupPresence

public section

namespace A12Kernel

/-- Full validation's document-wide occupancy: the coordinates of every instantiated row and admitted
stored field, and the first coordinates each root group dispatches. Every rule's row domain and every
full-validation read of a repeatable cell asks for them, so `CheckedDocument.withFullValidationOccupancy`
computes them once per document instead of once per read: per read, they cost every cell's declaration
and coordinates, which made full validation grow with the model's size cubed
([performance programme](../../docs/PLAN.md#performance-and-scalability)). -/
structure FullValidationOccupancy where
  occupied : List (List Nat)
  dispatched : List (GroupPath × List Nat)

namespace FullValidationOccupancy

/-- Occupancy is coordinate-based across the document, not local to the rule's group.
Fixed group levels remain in the coordinates (iteration-domain grid, 2026-10-04).
Stored field content and explicit repeated rows contribute independently. -/
def occupiedOf (model : FlatModel) (rows : List RowAddr) (cells : List CheckedCellPlacement) :
    List (List Nat) :=
  let rows := rows.filterMap fun row => do
    let group ← model.repeatableGroupAtLevel? row.group
    let scope := model.repeatableScopeForGroupPath group.path
    pure (model.groupCoordinates group.path (scope.zip row.path))
  let cells := cells.filterMap fun placement => do
    if !placement.cell.admitsGroupContent then none else do
      let declaration ← (model.lookupUniqueId placement.address.field).toOption
      pure (model.groupCoordinates declaration.groupPath
        (declaration.repeatableScope.zip placement.address.path) ++ [1])
  rows ++ cells

/-- Root-content dispatch includes explicit repeated rows and admitted stored fields. -/
def dispatchedOf (model : FlatModel) (rows : List RowAddr) (cells : List CheckedCellPlacement)
    (root : GroupPath) : List Nat :=
  let rows := rows.filterMap fun row => do
    let group ← model.repeatableGroupAtLevel? row.group
    if !root.isPrefixOf group.path then none else
      (model.groupCoordinates group.path
        ((model.repeatableScopeForGroupPath group.path).zip row.path)).head?
  let cells := cells.filterMap fun placement => do
    if !placement.cell.admitsGroupContent then none else do
      let declaration ← (model.lookupUniqueId placement.address.field).toOption
      if !root.isPrefixOf declaration.groupPath then none else
        (model.groupCoordinates declaration.groupPath
          (declaration.repeatableScope.zip placement.address.path)).head?
  rows ++ cells

/-- The roots a rule's row domain dispatches from: the first group of every repeatable group. -/
def roots (model : FlatModel) : List GroupPath :=
  (model.repeatableGroups.map (·.path.take 1)).eraseDups

/-- The occupancy of `cells` and `rows` in `model`, dispatched from every root `roots` names. -/
@[expose] def of (model : FlatModel) (rows : List RowAddr) (cells : List CheckedCellPlacement) :
    FullValidationOccupancy where
  occupied := occupiedOf model rows cells
  dispatched := (roots model).map fun root => (root, dispatchedOf model rows cells root)

theorem of_occupied (model : FlatModel) (rows : List RowAddr) (cells : List CheckedCellPlacement) :
    (of model rows cells).occupied = occupiedOf model rows cells := rfl

/-- A dispatch the occupancy holds is the dispatch it stands for. -/
theorem of_dispatched_lookup {model : FlatModel} {rows : List RowAddr} {cells : List CheckedCellPlacement}
    {root : GroupPath} {found : List Nat}
    (lookup : (of model rows cells).dispatched.lookup root = some found) :
    found = dispatchedOf model rows cells root := by
  change ((roots model).map fun root => (root, dispatchedOf model rows cells root)).lookup root =
    some found at lookup
  generalize roots model = candidates at lookup
  induction candidates with
  | nil => simp at lookup
  | cons candidate rest ih =>
      by_cases same : root = candidate
      · subst same
        simp at lookup
        exact lookup.symm
      · simp only [List.map_cons, List.lookup, beq_false_of_ne same] at lookup
        exact ih lookup

end FullValidationOccupancy

end A12Kernel
