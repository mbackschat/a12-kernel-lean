module

public import A12Kernel.Elaboration.CheckedCellPlacement
public import A12Kernel.Elaboration.Flat.Capacity
public import A12Kernel.Semantics.GroupPresence
public import A12Kernel.FieldBuckets

@[expose] public section

namespace A12Kernel

inductive CheckedGroupPresenceError where
  | unknownGroup (path : GroupPath)
  | missingBinding (level : RepeatableLevel)
  | duplicateBinding (level : RepeatableLevel)
  | zeroBinding (level : RepeatableLevel)
  | incoherentRepeatableScope (scope : List RepeatableLevel)
  deriving Repr, DecidableEq

namespace CheckedDocument

def CheckedGroupPresenceError.ofEnvBinding : EnvBindingError →
    CheckedGroupPresenceError
  | .missingBinding level => .missingBinding level
  | .duplicateBinding level => .duplicateBinding level
  | .zeroBinding level => .zeroBinding level

/-- Whether one instantiated row lies inside a group's subtree, at a bound outer address.

    The row-containment half of group content, and the rule both arms answer: the compute arm's
    group-count operand reaches the same decision through its own repeatable-descendant shape, and
    `groupCount_rowConstituent_eq_validationArm` states that agreement. Containment is by path
    prefix and carries no repetition-depth bound, which is what the Kernel was measured to do
    ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-deep-repeatable-descendant-group-count)). Public because
    that cross-arm law needs it, not because callers outside this module should re-decide it. -/
def rowWithinGroup (model : FlatModel) (groupPath : GroupPath)
    (addressPrefix : List Nat) (row : RowAddr) : Bool :=
  match model.repeatableGroupAtLevel? row.group with
  | none => false
  | some group =>
      groupPath.isPrefixOf group.path && addressPrefix.isPrefixOf row.path

def resolveGroupPresenceScope (model : FlatModel)
    (groupPath : GroupPath) (environment : Env) (released : List RepeatableLevel) :
    Except CheckedGroupPresenceError (List Nat) :=
  (environment.pathForScope ((model.repeatableScopeForGroupPath groupPath).filter (!released.contains ·)))
    |>.mapError CheckedGroupPresenceError.ofEnvBinding

end CheckedDocument

/-- Derive one resolved validation-group slice using call-selected rows and a later checked-cell placement view over the same immutable document. The supplied slice must retain base addresses and may add model-owned absent-cell findings. A `released` level is left unbound, so the slice holds every row at that level; only the group's own level is released. -/
@[no_expose] def FlatModel.groupPresenceInputFromSlice (model : FlatModel)
    (rows : List RowAddr) (cells : List CheckedCellPlacement)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool)
    (silentErrorAddresses : List CellAddr := []) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  if !model.hasGroupPath groupPath then
    .error (.unknownGroup groupPath)
  else
    match CheckedDocument.resolveGroupPresenceScope model groupPath environment released with
    | .error error => .error error
    | .ok addressPrefix =>
        let descendantCells := cells.filterMap fun placement =>
          match model.lookupUniqueId placement.address.field with
          | .ok declaration =>
              -- Capacity-invalid entries report structural findings before cache admission;
              -- they do not mark ancestor groups erroneous (CheckCommand's index-admission gate, spec/10 §5).
              if groupPath.isPrefixOf declaration.groupPath &&
                  addressPrefix.isPrefixOf placement.address.path &&
                  model.addressOverLimit? declaration.repeatableScope placement.address.path == some false then
                some placement.cell
              else
                none
          | .error _ => none
        let silentError := silentErrorAddresses.any fun address =>
          match model.lookupUniqueId address.field with
          | .ok declaration =>
              groupPath.isPrefixOf declaration.groupPath &&
                addressPrefix.isPrefixOf address.path &&
                model.addressOverLimit? declaration.repeatableScope address.path == some false
          | .error _ => false
        .ok {
          descendantCells
          hasInstantiatedRow := rows.any
            (CheckedDocument.rowWithinGroup model groupPath addressPrefix)
          structuralError
          silentError
          relevance
        }

/-! ## The slice read from tables

`groupPresenceInputFromSlice` filters every cell and row of a document per call, and a rule reads a
group's presence once per row it fires on, so validating a document with a group-presence rule per group
grew with its size squared (scaling guard, 2026-11-16). A slice keeps a cell when its declaration's group
path starts with the queried group path and its address with the queried address prefix, so the cell's
group path cut to the query's length, and its address cut likewise, equal the query. `GroupPresenceTables`
files a document's cells and rows under those cuts, one table per pair of lengths built when first read,
and `A12Kernel.FlatModel.groupPresenceInputFromTables_eq` relates a slot read back to the scan. -/

/-- The slot key of a slice: a group path and an address prefix. -/
def presenceKey (groupPath : GroupPath) (addressPrefix : List Nat) : Nat :=
  (hash (groupPath, addressPrefix)).toNat

/-- A cell's key in the table of lengths `i` and `j`; a cell whose field the model lacks is in no slice. -/
def FlatModel.presenceCellKey (model : FlatModel) (i j : Nat) (placement : CheckedCellPlacement) : Nat :=
  match model.lookupUniqueId placement.address.field with
  | .ok declaration => presenceKey (declaration.groupPath.take i) (placement.address.path.take j)
  | .error _ => 0

/-- A row's key in the table of lengths `i` and `j`; a row of no repeatable group is in no slice. -/
def FlatModel.presenceRowKey (model : FlatModel) (i j : Nat) (row : RowAddr) : Nat :=
  match model.repeatableGroupAtLevel? row.group with
  | some group => presenceKey (group.path.take i) (row.path.take j)
  | none => 0

/-- `xs` filed per pair of lengths below `depth` and `width`, each table built when first read. -/
def presenceTablesOf (depth width slots : Nat) (key : Nat → Nat → α → Nat) (xs : List α) :
    Array (Array (Thunk (Array (List α)))) :=
  Array.ofFn (n := depth) fun i => Array.ofFn (n := width) fun j => Thunk.mk fun _ => slotted slots (key i j) xs

theorem presenceTablesOf_get {depth width slots : Nat} {key : Nat → Nat → α → Nat} {xs : List α} {i j : Nat}
    (inDepth : i < depth) (inWidth : j < width) :
    (((presenceTablesOf depth width slots key xs).getD i #[]).getD j (Thunk.pure #[])).get =
      slotted slots (key i j) xs := by
  simp [presenceTablesOf, Array.getD, inDepth, inWidth, Thunk.get]

/-- A document's cells and rows filed for group-presence slices. -/
structure GroupPresenceTables (model : FlatModel) where
  cells : List CheckedCellPlacement
  rows : List RowAddr
  depth : Nat
  width : Nat
  slots : Nat
  slots_pos : 0 < slots
  cellTables : Array (Array (Thunk (Array (List CheckedCellPlacement))))
  cellTables_eq : cellTables = presenceTablesOf depth width slots model.presenceCellKey cells
  rowTables : Array (Array (Thunk (Array (List RowAddr))))
  rowTables_eq : rowTables = presenceTablesOf depth width slots model.presenceRowKey rows

/-- The tables over `cells` and `rows`, sized by the model's deepest group path and the deeper of its
deepest repeatable scope and the rows' deepest address; a slice beyond them is scanned. Sized by the rows
alone, a group read below every instantiated row, such as at an implicit row, scanned the whole
document (cold review of P4, 2026-11-17). -/
def GroupPresenceTables.of (model : FlatModel) (cells : List CheckedCellPlacement) (rows : List RowAddr) :
    GroupPresenceTables model :=
  let depth := model.fields.foldl (fun deepest field => max deepest field.groupPath.length) 0 + 1
  let scopeWidth := model.fields.foldl (fun deepest field => max deepest field.repeatableScope.length) 0
  let width := rows.foldl (fun deepest row => max deepest row.path.length) scopeWidth + 1
  let slots := cells.length + rows.length + 1
  { cells, rows, depth, width, slots, slots_pos := by omega
    cellTables := presenceTablesOf depth width slots model.presenceCellKey cells, cellTables_eq := rfl
    rowTables := presenceTablesOf depth width slots model.presenceRowKey rows, rowTables_eq := rfl }

private theorem filterMap_filter_of_imp {p : α → Bool} {f : α → Option β}
    (keeps : ∀ x, (f x).isSome = true → p x = true) : ∀ xs : List α, (xs.filter p).filterMap f = xs.filterMap f
  | [] => rfl
  | x :: rest => by
      by_cases kept : p x = true
      · simp [kept, List.filterMap_cons, filterMap_filter_of_imp keeps rest]
      · have none : f x = none := by
          cases found : f x with
          | none => rfl
          | some _ => exact absurd (keeps x (by simp [found])) kept
        simp [kept, none, filterMap_filter_of_imp keeps rest]

private theorem any_filter_of_imp {p q : α → Bool} (keeps : ∀ x, q x = true → p x = true) (xs : List α) :
    (xs.filter p).any q = xs.any q := by
  rw [List.any_filter]
  congr 1
  funext x
  cases holds : q x
  · simp
  · simp [keeps x holds]

private theorem take_of_isPrefixOf {short long : List β} [BEq β] [LawfulBEq β]
    (isPrefix : short.isPrefixOf long = true) : long.take short.length = short :=
  ((List.prefix_iff_eq_take).mp (List.isPrefixOf_iff_prefix.mp isPrefix)).symm

private theorem take_of_groupPrefix {short long : GroupPath}
    (isPrefix : GroupPath.isPrefixOf short long = true) : long.take short.length = short :=
  ((List.prefix_iff_eq_take).mp ((GroupPath.isPrefixOf_iff_prefix _ _).mp isPrefix)).symm

/-- `groupPresenceInputFromSlice` over the tables' lists, its cells and rows read from the slot of the
queried group path and address prefix. -/
def FlatModel.groupPresenceInputFromTables (model : FlatModel) (tables : GroupPresenceTables model)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool)
    (silentErrorAddresses : List CellAddr := []) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  if !model.hasGroupPath groupPath then
    .error (.unknownGroup groupPath)
  else
    match CheckedDocument.resolveGroupPresenceScope model groupPath environment released with
    | .error error => .error error
    | .ok addressPrefix =>
        let inTables := decide (groupPath.length < tables.depth ∧ addressPrefix.length < tables.width)
        let slot := presenceKey groupPath addressPrefix % tables.slots
        let cells := if inTables then
            (((tables.cellTables.getD groupPath.length #[]).getD addressPrefix.length (Thunk.pure #[])).get.getD
              slot [])
          else tables.cells
        let rows := if inTables then
            (((tables.rowTables.getD groupPath.length #[]).getD addressPrefix.length (Thunk.pure #[])).get.getD
              slot [])
          else tables.rows
        let descendantCells := cells.filterMap fun placement =>
          match model.lookupUniqueId placement.address.field with
          | .ok declaration =>
              if groupPath.isPrefixOf declaration.groupPath &&
                  addressPrefix.isPrefixOf placement.address.path &&
                  model.addressOverLimit? declaration.repeatableScope placement.address.path == some false then
                some placement.cell
              else
                none
          | .error _ => none
        let silentError := silentErrorAddresses.any fun address =>
          match model.lookupUniqueId address.field with
          | .ok declaration =>
              groupPath.isPrefixOf declaration.groupPath &&
                addressPrefix.isPrefixOf address.path &&
                model.addressOverLimit? declaration.repeatableScope address.path == some false
          | .error _ => false
        .ok {
          descendantCells
          hasInstantiatedRow := rows.any (CheckedDocument.rowWithinGroup model groupPath addressPrefix)
          structuralError
          silentError
          relevance
        }

theorem FlatModel.groupPresenceInputFromTables_eq (model : FlatModel) (tables : GroupPresenceTables model)
    (groupPath : GroupPath) (environment : Env) (relevance : GroupRelevance) (structuralError : Bool)
    (silentErrorAddresses : List CellAddr) (released : List RepeatableLevel) :
    model.groupPresenceInputFromTables tables groupPath environment relevance structuralError
        silentErrorAddresses released =
      model.groupPresenceInputFromSlice tables.rows tables.cells groupPath environment relevance structuralError
        silentErrorAddresses released := by
  unfold groupPresenceInputFromTables groupPresenceInputFromSlice
  split
  · rfl
  · cases scope : CheckedDocument.resolveGroupPresenceScope model groupPath environment released with
    | error error => rfl
    | ok addressPrefix =>
      dsimp only
      split
      · rename_i inTables
        simp only [decide_eq_true_eq] at inTables
        rw [tables.cellTables_eq, presenceTablesOf_get inTables.1 inTables.2,
          tables.rowTables_eq, presenceTablesOf_get inTables.1 inTables.2,
          getD_slotted _ _ tables.slots_pos, getD_slotted _ _ tables.slots_pos,
          filterMap_filter_of_imp, any_filter_of_imp]
        · rfl
        · intro row within
          unfold CheckedDocument.rowWithinGroup at within
          unfold presenceRowKey
          split at within
          · contradiction
          · rename_i group found
            simp only [found]
            simp only [Bool.and_eq_true] at within
            rw [take_of_groupPrefix within.1, take_of_isPrefixOf within.2]
            simp
        · intro placement kept
          unfold presenceCellKey
          split at kept
          · rename_i declaration found
            split at kept
            · rename_i holds
              simp only [Bool.and_eq_true] at holds
              rw [take_of_groupPrefix holds.1.1, take_of_isPrefixOf holds.1.2]
              simp
            · simp at kept
          · simp at kept
      · rfl

end A12Kernel
