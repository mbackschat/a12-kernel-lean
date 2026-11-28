module

public import A12Kernel.Elaboration.CheckedCellPlacement
public import A12Kernel.Elaboration.Flat.Context
public import A12Kernel.Elaboration.RowEnvironments
public import A12Kernel.Semantics.GroupPresence

public section

namespace A12Kernel

/-- One repeatable level's ungated full-validation row domain over its scope, computed when first read. -/
structure FullValidationLevelRows where
  level : RepeatableLevel
  scope : List RepeatableLevel
  /-- The ungated domain, which a rule that can fire on empty rows and a read of a repeatable cell visit. -/
  rows : Thunk (Except ActualRowEnvironmentError (List Env))
  /-- The gated domain, which a rule that cannot fire on empty rows visits. -/
  gated : Thunk (Except ActualRowEnvironmentError (List Env))
  /-- The ungated domain as a set, which a read of a repeatable cell tests its row against: tested by
  list membership, every keyed read of a rule over a level cost the level's rows (scaling guard
  `selected`, 2026-11-16). -/
  members : Thunk (Except ActualRowEnvironmentError (SlotSet Env))
  members_eq : members.get = rows.get.map SlotSet.of

/-- Full validation's document-wide occupancy: the coordinates of every instantiated row and admitted
stored field, and the first coordinates each root group dispatches. Every rule's row domain and every
full-validation read of a repeatable cell asks for them, so `CheckedDocument.withFullValidationOccupancy`
computes them once per document instead of once per read: per read, they cost every cell's declaration
and coordinates, which made full validation grow with the model's size cubed
([performance programme](../../docs/PLAN.md#performance-and-scalability)). -/
structure FullValidationOccupancy where
  occupied : List (List Nat)
  dispatched : List (GroupPath × List Nat)
  /-- The occupied prefixes, the rows by level and each root's dispatched first coordinates, indexed
  for the level domains: computed over the lists, each level's domain scanned the whole document. -/
  prefixSlots : Nat
  prefixes : Array (List (List Nat))
  rowSlots : Nat
  rowsByLevel : Array (List RowAddr)
  rootSets : List (GroupPath × KeySet)
  /-- Every repeatable level's domain, filed by level: a full-validation read of a repeatable cell asks
  for its level's domain, which costs the document's rows and occupancy whenever it is computed. -/
  levelSlots : Nat
  levels : Array (List FullValidationLevelRows)
  /-- The highest occupied coordinate at each index up to the model's deepest group, at least 1: the
  uniqueness relation bounds each axis by it, and folding the whole occupancy per rule grew validation with
  the rules times the document (`repetitionKeyRowEnvironments`). -/
  highest : List Nat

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

/-- The highest coordinate at `index` among `occupied`, at least 1. -/
@[expose] def highestOf (occupied : List (List Nat)) (index : Nat) : Nat :=
  occupied.foldl (fun upper path => max upper (path[index]?.getD 1)) 1

/-- Every prefix of every occupied coordinate, the empty one included. -/
def prefixesOf (occupied : List (List Nat)) : List (List Nat) :=
  occupied.flatMap fun coordinates => (List.range (coordinates.length + 1)).map coordinates.take

theorem any_isPrefixOf_eq (occupied : List (List Nat)) (path : List Nat) :
    occupied.any (path.isPrefixOf ·) = (prefixesOf occupied).contains path := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  simp only [prefixesOf, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨coordinates, member, isPrefix⟩
    have leading := List.isPrefixOf_iff_prefix.mp isPrefix
    exact ⟨coordinates, member, path.length, by have := leading.length_le; omega,
      (List.prefix_iff_eq_take.mp leading).symm⟩
  · rintro ⟨coordinates, member, depth, _, rfl⟩
    exact ⟨coordinates, member, List.isPrefixOf_iff_prefix.mpr (List.take_prefix depth coordinates)⟩

/-- The rows at `level`, read from their slot. -/
def rowsIn (table : Array (List RowAddr)) (slots : Nat) (level : RepeatableLevel) : List RowAddr :=
  (table.getD (level % slots) []).filter (·.group == level)

/-- Whether `path` is an occupied prefix, read from its slot. -/
def prefixIn (table : Array (List (List Nat))) (slots : Nat) (path : List Nat) : Bool :=
  (table.getD ((hash path).toNat % slots) []).contains path

/-- Whether `root` dispatches the first coordinate `first`, read from its key set when one is held. -/
def rootIn (sets : List (GroupPath × KeySet)) (dispatched : GroupPath → List Nat) (root : GroupPath)
    (first : Nat) : Bool :=
  match sets.lookup root with
  | some set => set.contains first
  | none => (dispatched root).contains first

/-- The level domains `of` files: each level's ungated and gated full-validation domains over its group's
scope. -/
def levelRowsOf (model : FlatModel) (rows : List RowAddr) (cells : List CheckedCellPlacement)
    (prefixes : Array (List (List Nat))) (prefixSlots : Nat) (rowsByLevel : Array (List RowAddr))
    (rowSlots : Nat) (rootSets : List (GroupPath × KeySet)) : List FullValidationLevelRows :=
  model.repeatableGroups.map fun group =>
    let scope := model.repeatableScopeForGroupPath group.path
    let domain (ungated : Bool) := Thunk.mk fun _ =>
      model.fullValidationRowEnvironmentsBy rows (rowsIn rowsByLevel rowSlots) (prefixIn prefixes prefixSlots)
        (rootIn rootSets (dispatchedOf model rows cells)) scope ungated
    let ungatedRows := domain true
    { level := group.level, scope, rows := ungatedRows, gated := domain false
      members := Thunk.mk fun _ => ungatedRows.get.map SlotSet.of, members_eq := rfl }

/-- The occupancy of `cells` and `rows` in `model`, dispatched from every root `roots` names. -/
@[expose] def of (model : FlatModel) (rows : List RowAddr) (cells : List CheckedCellPlacement) :
    FullValidationOccupancy :=
  let occupied := occupiedOf model rows cells
  let dispatched := (roots model).map fun root => (root, dispatchedOf model rows cells root)
  let prefixList := prefixesOf occupied
  let prefixSlots := prefixList.length + 1
  let prefixes := slotted prefixSlots (fun path => (hash path).toNat) prefixList
  let rowSlots := rows.length + 1
  let rowsByLevel := slotted rowSlots (·.group) rows
  let rootSets := dispatched.map fun entry => (entry.1, KeySet.of entry.2)
  let levels := levelRowsOf model rows cells prefixes prefixSlots rowsByLevel rowSlots rootSets
  let depth := model.repeatableGroups.foldl (fun deepest group => max deepest group.path.length) 0
  { occupied, dispatched, prefixSlots, prefixes, rowSlots, rowsByLevel, rootSets
    levelSlots := levels.length + 1
    levels := slotted (levels.length + 1) (·.level) levels
    highest := (List.range depth).map (highestOf occupied) }

theorem of_occupied (model : FlatModel) (rows : List RowAddr) (cells : List CheckedCellPlacement) :
    (of model rows cells).occupied = occupiedOf model rows cells := rfl

/-- `highestOf` the occupancy's coordinates at `index`, read from `highest` where it reaches. -/
def highestAt (occupancy : FullValidationOccupancy) (index : Nat) : Nat :=
  match occupancy.highest[index]? with
  | some found => found
  | none => highestOf occupancy.occupied index

theorem of_highestAt (model : FlatModel) (rows : List RowAddr) (cells : List CheckedCellPlacement)
    (index : Nat) : (of model rows cells).highestAt index = highestOf (occupiedOf model rows cells) index := by
  unfold highestAt
  split
  · next found lookup =>
      simp only [of, List.getElem?_map, Option.map_eq_some_iff] at lookup
      obtain ⟨position, ranged, rfl⟩ := lookup
      obtain ⟨_, same⟩ := List.getElem?_eq_some_iff.mp ranged
      rw [List.getElem_range] at same
      rw [same]
  · rfl

/-- Whether `path` is an occupied prefix of the occupancy's coordinates, read from its slot. -/
theorem of_prefixIn (model : FlatModel) (rows : List RowAddr) (cells : List CheckedCellPlacement)
    (path : List Nat) :
    prefixIn (of model rows cells).prefixes (of model rows cells).prefixSlots path =
      (occupiedOf model rows cells).any (path.isPrefixOf ·) := by
  rw [any_isPrefixOf_eq]
  exact slotted_contains _ (Nat.succ_pos _) _ path

private theorem lookup_map_pair {candidates : List GroupPath} {value : GroupPath → β} {root : GroupPath}
    {found : β} (lookup : (candidates.map fun root => (root, value root)).lookup root = some found) :
    found = value root := by
  induction candidates with
  | nil => simp at lookup
  | cons candidate rest ih =>
      by_cases same : root = candidate
      · subst same
        simp at lookup
        exact lookup.symm
      · simp only [List.map_cons, List.lookup, beq_false_of_ne same] at lookup
        exact ih lookup

/-- A dispatch the occupancy holds is the dispatch it stands for. -/
theorem of_dispatched_lookup {model : FlatModel} {rows : List RowAddr} {cells : List CheckedCellPlacement}
    {root : GroupPath} {found : List Nat}
    (lookup : (of model rows cells).dispatched.lookup root = some found) :
    found = dispatchedOf model rows cells root := by
  change ((roots model).map fun root => (root, dispatchedOf model rows cells root)).lookup root =
    some found at lookup
  exact lookup_map_pair lookup

/-- The ungated or gated domain of `scope`'s deepest level, when it was computed over `scope` itself. -/
def levelRows? (occupancy : FullValidationOccupancy) (scope : List RepeatableLevel) (ungated : Bool := true) :
    Option (Except ActualRowEnvironmentError (List Env)) := do
  let deepest ← scope.getLast?
  let entry ← (occupancy.levels.getD (deepest % occupancy.levelSlots) []).find? (·.level == deepest)
  if entry.scope == scope then some (if ungated then entry.rows.get else entry.gated.get) else none

/-- Whether the ungated domain of `scope`'s deepest level holds `environment`, when it was computed over
`scope` itself. -/
def levelContains? (occupancy : FullValidationOccupancy) (scope : List RepeatableLevel) (environment : Env) :
    Option (Except ActualRowEnvironmentError Bool) := do
  let deepest ← scope.getLast?
  let entry ← (occupancy.levels.getD (deepest % occupancy.levelSlots) []).find? (·.level == deepest)
  if entry.scope == scope then some (entry.members.get.map (·.contains environment)) else none

theorem levelContains?_eq (occupancy : FullValidationOccupancy) (scope : List RepeatableLevel)
    (environment : Env) :
    occupancy.levelContains? scope environment =
      (occupancy.levelRows? scope).map (·.map (·.contains environment)) := by
  unfold levelContains? levelRows?
  simp only [Option.bind_eq_bind]
  cases scope.getLast? with
  | none => rfl
  | some deepest =>
      simp only [Option.bind_some]
      cases (occupancy.levels.getD (deepest % occupancy.levelSlots) []).find? (·.level == deepest) with
      | none => rfl
      | some entry =>
          simp only [Option.bind_some]
          split
          · rw [entry.members_eq]
            cases entry.rows.get <;> simp [Except.map, SlotSet.contains_of]
          · rfl

/-- A domain the occupancy holds is the full-validation domain it stands for. -/
theorem of_levelRows? {model : FlatModel} {rows : List RowAddr} {cells : List CheckedCellPlacement}
    {scope : List RepeatableLevel} {ungated : Bool} {found : Except ActualRowEnvironmentError (List Env)}
    (lookup : (of model rows cells).levelRows? scope ungated = some found) :
    found = model.fullValidationRowEnvironmentsWith rows (occupiedOf model rows cells)
      (dispatchedOf model rows cells) scope ungated := by
  simp only [levelRows?, of, Option.bind_eq_bind, Option.bind_eq_some_iff] at lookup
  obtain ⟨_, _, entry, entryFound, settled⟩ := lookup
  have member := mem_of_mem_slotted (List.mem_of_find?_eq_some entryFound)
  split at settled
  · next sameScope =>
      cases settled
      simp only [levelRowsOf, List.mem_map] at member
      obtain ⟨group, _, rfl⟩ := member
      rw [← beq_iff_eq.mp sameScope]
      cases ungated
      all_goals
        show model.fullValidationRowEnvironmentsBy _ _ _ _ _ _ = model.fullValidationRowEnvironmentsBy _ _ _ _ _ _
        congr 1
        · funext level
          exact slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by simpa using same) rows
        · funext path
          rw [any_isPrefixOf_eq]
          exact slotted_contains _ (Nat.succ_pos _) _ path
        · funext root first
          unfold rootIn
          split
          · next set found =>
              rw [List.map_map] at found
              rw [lookup_map_pair (value := fun root => KeySet.of (dispatchedOf model rows cells root)) found,
                KeySet.contains_of]
          · rfl
  · cases settled

end FullValidationOccupancy

end A12Kernel
