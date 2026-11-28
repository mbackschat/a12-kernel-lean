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
and `A12Kernel.FlatModel.groupPresenceInputFromTables_eq` relates a read back to the scan.

Each slot of a table holds its entries grouped under their exact cut, so a read returns its slice without
filtering it. Filing only by slot, a read filtered the whole slot, which holds every cell below a group: rows
reading their nonrepeatable parent's presence validated in 0.8, 8.5 and 129G instructions beyond the model's
read at 256, 1024 and 4096 rows, and in 0.24, 0.73 and 2.8G filed by cut (a temporary scaling-guard phase,
2026-11-28). -/

/-- The slot key of a slice: a group path and an address prefix. -/
def presenceKey (groupPath : GroupPath) (addressPrefix : List Nat) : Nat :=
  (hash (groupPath, addressPrefix)).toNat

/-- `x` filed under `key` in `entries`, after the elements already filed there. -/
def insertGrouped [BEq κ] (key : κ) (x : β) : List (κ × List β) → List (κ × List β)
  | [] => [(key, [x])]
  | entry :: rest => if entry.1 == key then (entry.1, x :: entry.2) :: rest else entry :: insertGrouped key x rest

/-- The elements filed under `key`. -/
def lookupGrouped [BEq κ] (key : κ) : List (κ × List β) → List β
  | [] => []
  | entry :: rest => if entry.1 == key then entry.2 else lookupGrouped key rest

/-- `pairs`' second components filed under their first, each key's in the list's order. -/
def groupedOf [BEq κ] (pairs : List (κ × β)) : List (κ × List β) :=
  pairs.foldr (fun pair entries => insertGrouped pair.1 pair.2 entries) []

theorem lookupGrouped_insertGrouped [BEq κ] [LawfulBEq κ] (key query : κ) (x : β) :
    ∀ entries : List (κ × List β), lookupGrouped query (insertGrouped key x entries) =
      if key == query then x :: lookupGrouped query entries else lookupGrouped query entries
  | [] => by by_cases same : key = query <;> simp [insertGrouped, lookupGrouped, same]
  | entry :: rest => by
      by_cases filed : entry.1 = key
      · by_cases same : key = query
        · subst filed; subst same; simp [insertGrouped, lookupGrouped]
        · simp [insertGrouped, lookupGrouped, filed, same]
      · have rest' := lookupGrouped_insertGrouped key query x rest
        by_cases same : key = query
        · subst same; simp [insertGrouped, lookupGrouped, filed, rest']
        · simp only [insertGrouped, lookupGrouped, beq_iff_eq, filed, ite_false, rest', same]

theorem lookupGrouped_groupedOf [BEq κ] [LawfulBEq κ] (query : κ) :
    ∀ pairs : List (κ × β), lookupGrouped query (groupedOf pairs) = (pairs.filter (·.1 == query)).map (·.2)
  | [] => rfl
  | pair :: rest => by
      have rest' := lookupGrouped_groupedOf query rest
      unfold groupedOf at rest' ⊢
      rw [List.foldr_cons, lookupGrouped_insertGrouped, rest', List.filter_cons]
      split <;> simp

/-- The cut of a slice: a group path and an address prefix. -/
abbrev PresenceCut := GroupPath × List Nat

/-- The model-known, in-capacity cells, each under its cut at lengths `i` and `j`. -/
def FlatModel.presenceCellPairs (model : FlatModel) (i j : Nat) (cells : List CheckedCellPlacement) :
    List (PresenceCut × CheckedCell) :=
  cells.filterMap fun placement =>
    match model.lookupUniqueId placement.address.field with
    | .ok declaration =>
        if model.addressOverLimit? declaration.repeatableScope placement.address.path == some false then
          some ((declaration.groupPath.take i, placement.address.path.take j), placement.cell)
        else
          none
    | .error _ => none

/-- The rows of repeatable groups, each under its cut at lengths `i` and `j`. -/
def FlatModel.presenceRowPairs (model : FlatModel) (i j : Nat) (rows : List RowAddr) :
    List (PresenceCut × RowAddr) :=
  rows.filterMap fun row =>
    match model.repeatableGroupAtLevel? row.group with
    | some group => some ((group.path.take i, row.path.take j), row)
    | none => none

/-- `pairs i j` filed per pair of lengths below `depth` and `width`, each slot grouped by cut and each
table built when first read. -/
def presenceTablesOf (depth width slots : Nat) (pairs : Nat → Nat → List (PresenceCut × β)) :
    Array (Array (Thunk (Array (List (PresenceCut × List β))))) :=
  Array.ofFn (n := depth) fun i => Array.ofFn (n := width) fun j => Thunk.mk fun _ =>
    (slotted slots (fun pair => presenceKey pair.1.1 pair.1.2) (pairs i j)).map groupedOf

/-- The slice filed under `cut` in a table of `presenceTablesOf`. -/
def presenceSliceOf (tables : Array (Array (Thunk (Array (List (PresenceCut × List β))))))
    (slots : Nat) (cut : PresenceCut) : List β :=
  lookupGrouped cut ((((tables.getD cut.1.length #[]).getD cut.2.length (Thunk.pure #[])).get).getD
    (presenceKey cut.1 cut.2 % slots) [])

theorem presenceSliceOf_eq {depth width slots : Nat} {pairs : Nat → Nat → List (PresenceCut × β)}
    {cut : PresenceCut} (inDepth : cut.1.length < depth) (inWidth : cut.2.length < width) (positive : 0 < slots) :
    presenceSliceOf (presenceTablesOf depth width slots pairs) slots cut =
      ((pairs cut.1.length cut.2.length).filter (·.1 == cut)).map (·.2) := by
  have mapped : ∀ (xs : Array (List (PresenceCut × β))) (k : Nat),
      (xs.map groupedOf).getD k [] = groupedOf (xs.getD k []) := by
    intro xs k
    simp only [Array.getD, Array.size_map]
    split <;> simp [groupedOf]
  have got : (((presenceTablesOf depth width slots pairs).getD cut.1.length #[]).getD cut.2.length
      (Thunk.pure #[])).get = (slotted slots (fun pair => presenceKey pair.1.1 pair.1.2)
        (pairs cut.1.length cut.2.length)).map groupedOf := by
    simp [presenceTablesOf, Array.getD, inDepth, inWidth, Thunk.get]
  unfold presenceSliceOf
  rw [got, mapped, lookupGrouped_groupedOf,
    slotted_filter _ _ _ positive (fun pair same => by rw [beq_iff_eq.mp same])]

/-- A document's cells and rows filed for group-presence slices. -/
structure GroupPresenceTables (model : FlatModel) where
  cells : List CheckedCellPlacement
  rows : List RowAddr
  depth : Nat
  width : Nat
  slots : Nat
  slots_pos : 0 < slots
  cellTables : Array (Array (Thunk (Array (List (PresenceCut × List CheckedCell)))))
  cellTables_eq : cellTables = presenceTablesOf depth width slots fun i j => model.presenceCellPairs i j cells
  rowTables : Array (Array (Thunk (Array (List (PresenceCut × List RowAddr)))))
  rowTables_eq : rowTables = presenceTablesOf depth width slots fun i j => model.presenceRowPairs i j rows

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
    cellTables := presenceTablesOf depth width slots fun i j => model.presenceCellPairs i j cells
    cellTables_eq := rfl
    rowTables := presenceTablesOf depth width slots fun i j => model.presenceRowPairs i j rows
    rowTables_eq := rfl }

/-- `groupPresenceInputFromSlice` over the tables' lists, its cells and rows read from the entry of the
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
        if groupPath.length < tables.depth ∧ addressPrefix.length < tables.width then
          let silentError := silentErrorAddresses.any fun address =>
            match model.lookupUniqueId address.field with
            | .ok declaration =>
                groupPath.isPrefixOf declaration.groupPath &&
                  addressPrefix.isPrefixOf address.path &&
                  model.addressOverLimit? declaration.repeatableScope address.path == some false
            | .error _ => false
          .ok {
            descendantCells := presenceSliceOf tables.cellTables tables.slots (groupPath, addressPrefix)
            hasInstantiatedRow := !(presenceSliceOf tables.rowTables tables.slots (groupPath, addressPrefix)).isEmpty
            structuralError
            silentError
            relevance
          }
        else
          model.groupPresenceInputFromSlice tables.rows tables.cells groupPath environment relevance structuralError
            silentErrorAddresses released

private theorem take_eq_iff_isPrefixOf (short long : GroupPath) :
    (long.take short.length = short) ↔ GroupPath.isPrefixOf short long = true := by
  rw [GroupPath.isPrefixOf_iff_prefix, List.prefix_iff_eq_take, eq_comm]

private theorem take_eq_iff_listPrefix (short long : List Nat) :
    (long.take short.length = short) ↔ short.isPrefixOf long = true := by
  rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take, eq_comm]

private theorem cut_beq (short long : GroupPath) (shortPrefix path : List Nat) :
    ((long.take short.length, path.take shortPrefix.length) == (short, shortPrefix)) =
      (GroupPath.isPrefixOf short long && shortPrefix.isPrefixOf path) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Prod.mk.injEq, Bool.and_eq_true, take_eq_iff_isPrefixOf, take_eq_iff_listPrefix]

private theorem cellPairs_slice (model : FlatModel) (groupPath : GroupPath) (addressPrefix : List Nat) :
    ∀ cells : List CheckedCellPlacement,
      ((model.presenceCellPairs groupPath.length addressPrefix.length cells).filter
          (·.1 == (groupPath, addressPrefix))).map (·.2) =
        cells.filterMap fun placement =>
          match model.lookupUniqueId placement.address.field with
          | .ok declaration =>
              if groupPath.isPrefixOf declaration.groupPath &&
                  addressPrefix.isPrefixOf placement.address.path &&
                  model.addressOverLimit? declaration.repeatableScope placement.address.path == some false then
                some placement.cell
              else
                none
          | .error _ => none
  | cells => by
      unfold FlatModel.presenceCellPairs
      rw [List.filter_filterMap, List.map_filterMap]
      congr 1
      funext placement
      cases found : model.lookupUniqueId placement.address.field with
      | error _ => simp
      | ok declaration =>
          by_cases inCapacity : (model.addressOverLimit? declaration.repeatableScope placement.address.path ==
              some false) = true <;>
            simp [inCapacity, Option.filter, cut_beq] <;> split <;> simp_all

private theorem not_isEmpty_filterMap (select : α → Option β) (holds : α → Bool)
    (agrees : ∀ x, (select x).isSome = holds x) :
    ∀ xs : List α, (!(xs.filterMap select).isEmpty) = xs.any holds
  | [] => rfl
  | x :: rest => by
      rw [List.filterMap_cons, List.any_cons, ← agrees x, ← not_isEmpty_filterMap select holds agrees rest]
      cases select x <;> simp

private theorem rowPairs_slice (model : FlatModel) (groupPath : GroupPath) (addressPrefix : List Nat) :
    ∀ rows : List RowAddr,
      (!(((model.presenceRowPairs groupPath.length addressPrefix.length rows).filter
          (·.1 == (groupPath, addressPrefix))).map (·.2)).isEmpty) =
        rows.any (CheckedDocument.rowWithinGroup model groupPath addressPrefix)
  | rows => by
      unfold FlatModel.presenceRowPairs
      rw [List.filter_filterMap, List.map_filterMap]
      apply not_isEmpty_filterMap
      intro row
      cases found : model.repeatableGroupAtLevel? row.group with
      | none => simp [CheckedDocument.rowWithinGroup, found]
      | some group =>
          simp only [CheckedDocument.rowWithinGroup, found, Option.filter, cut_beq]
          cases groupPath.isPrefixOf group.path <;> cases addressPrefix.isPrefixOf row.path <;> rfl

theorem FlatModel.groupPresenceInputFromTables_eq (model : FlatModel) (tables : GroupPresenceTables model)
    (groupPath : GroupPath) (environment : Env) (relevance : GroupRelevance) (structuralError : Bool)
    (silentErrorAddresses : List CellAddr) (released : List RepeatableLevel) :
    model.groupPresenceInputFromTables tables groupPath environment relevance structuralError
        silentErrorAddresses released =
      model.groupPresenceInputFromSlice tables.rows tables.cells groupPath environment relevance structuralError
        silentErrorAddresses released := by
  unfold groupPresenceInputFromTables
  split
  · unfold groupPresenceInputFromSlice
    rename_i unknown
    simp only [unknown, ite_true]
  · cases scope : CheckedDocument.resolveGroupPresenceScope model groupPath environment released with
    | error error =>
      unfold groupPresenceInputFromSlice
      rename_i known
      simp only [known, scope, Bool.false_eq_true, ite_false]
    | ok addressPrefix =>
      dsimp only
      split
      · rename_i inTables
        unfold groupPresenceInputFromSlice
        rename_i known
        simp only [known, scope]
        rw [tables.cellTables_eq, presenceSliceOf_eq inTables.1 inTables.2 tables.slots_pos,
          tables.rowTables_eq, presenceSliceOf_eq inTables.1 inTables.2 tables.slots_pos]
        simp only
        rw [cellPairs_slice, rowPairs_slice]
        simp only [Bool.false_eq_true, ite_false]
        rfl
      · rfl

end A12Kernel
