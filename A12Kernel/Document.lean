module

/- # A12Kernel.Document — addressing and the document instance

The document must represent **instantiated rows independently of cell values**: a
blank-but-instantiated repeat row is observable content, so `GroupFilled`, requiredness,
the row-gate, and repeatable-group quantifiers all misbehave if row existence is inferred
from non-empty cells. (`spec/01`, `spec/07`; see [`docs/ARCHITECTURE.md`](../docs/ARCHITECTURE.md).) -/
public import A12Kernel.Cell
public meta import A12Kernel.Cell
public import A12Kernel.FieldBuckets

@[expose] public section

namespace A12Kernel

abbrev GroupId := Nat
abbrev FieldId := Nat

/-- A repeatable level, identified by its group. -/
abbrev RepeatableLevel := GroupId

/-- Address of one instantiated repeatable row: its group plus the repetition indices of
    the enclosing repeatable levels (never an ordinal into storage — rows are addressed by
    semantic key, `spec/08`). -/
structure RowAddr where
  group : GroupId
  path  : List Nat
  deriving Repr, DecidableEq

/-- Address of one cell: a field at a repetition path. -/
structure CellAddr where
  field : FieldId
  path  : List Nat
  deriving Repr, DecidableEq

/-- The slot key of a row address. -/
def RowAddr.slotKey (row : RowAddr) : Nat := (hash (row.group, row.path)).toNat

/-- The slot key of a row's level and parent path. -/
def RowAddr.parentKey (row : RowAddr) : Nat := (hash (row.group, row.path.dropLast)).toNat

/-- Each prefix of the row's path, paired with its level. -/
def RowAddr.prefixes (row : RowAddr) : List (RepeatableLevel × List Nat) :=
  (List.range (row.path.length + 1)).map fun length => (row.group, row.path.take length)

/-- A value derived from the structure that carries it, kept only for speed. Every two caches of a type are
equal, so a cache never distinguishes two documents, and `read` returns the answer it stands for whatever
the cache holds. -/
structure Cache (α : Type) where
  value : Squash α

namespace Cache

def of (value : α) : Cache α := ⟨Squash.mk value⟩

instance : Subsingleton (Cache α) := ⟨fun ⟨first⟩ ⟨second⟩ => congrArg Cache.mk (Subsingleton.elim first second)⟩
instance : DecidableEq (Cache α) := fun first second => isTrue (Subsingleton.elim first second)
instance : Repr (Cache α) := ⟨fun _ _ => "⟨cache⟩"⟩

/-- `slow ()`, computed by `fast` from the cached value. `slow` is a function so the work it stands for runs
only on `fast`'s fallback: an argument is evaluated before the call. -/
def read (cache : Cache α) (fast : α → β) (slow : Unit → β) (agree : ∀ value, fast value = slow ()) : β :=
  Quot.lift fast (fun first second _ => (agree first).trans (agree second).symm) cache.value

theorem read_eq (cache : Cache α) (fast : α → β) (slow : Unit → β) agree :
    cache.read fast slow agree = slow () := by
  rcases cache with ⟨value⟩
  induction value using Quot.ind with
  | mk value => exact agree value

end Cache

/-- What every instantiated row of one level shares: its path length, when all agree, and the levels of
rows found at every one of its parent paths. Star addressing validated each level's depths and parents
per resolved operand by scanning the level's rows, so a starred read per parent grew with the parents
squared (2026-11-17); a level's shape answers both checks for a well-formed document at once. -/
structure LevelShape (rows : List RowAddr) where
  level : RepeatableLevel
  depth : Option Nat
  depth_sound : ∀ length, depth = some length → ∀ row ∈ rows, row.group = level → row.path.length = length
  /-- Tested when first read: a level's parent is usually answered by its `ParentTest`. -/
  parents : Thunk (List RepeatableLevel)
  parents_sound : ∀ parent ∈ parents.get, ∀ row ∈ rows, row.group = level →
    rows.contains { group := parent, path := row.path.dropLast } = true

/-- The shape of `level` from its rows `atLevel`, testing as its parents the levels `candidates` lists. -/
def LevelShape.of (rows : List RowAddr) (level : RepeatableLevel) (atLevel : List RowAddr)
    (atLevel_eq : atLevel = rows.filter (·.group == level)) (candidates : Unit → List RepeatableLevel)
    (contains : RowAddr → Bool) (contains_eq : ∀ row, contains row = rows.contains row) : LevelShape rows :=
  have member : ∀ row ∈ rows, row.group = level → row ∈ atLevel := fun row inRows grouped => by
    rw [atLevel_eq]; exact List.mem_filter.mpr ⟨inRows, by simp [grouped]⟩
  let depth : {depth : Option Nat // ∀ length, depth = some length → ∀ row ∈ rows, row.group = level →
      row.path.length = length} :=
    match atLevel.head? with
    | none => ⟨none, by intro _ none; cases none⟩
    | some first =>
        if uniform : atLevel.all (·.path.length == first.path.length) then
          ⟨some first.path.length, by
            intro length same row inRows grouped
            cases same
            simpa using List.all_eq_true.mp uniform row (member row inRows grouped)⟩
        else ⟨none, by intro _ none; cases none⟩
  { level, depth := depth.val, depth_sound := depth.property
    parents := Thunk.mk fun _ => (candidates ()).filter fun parent =>
      atLevel.all fun row => contains { group := parent, path := row.path.dropLast }
    parents_sound := by
      intro parent chosen row inRows grouped
      have held := List.all_eq_true.mp (List.mem_filter.mp chosen).2 row (member row inRows grouped)
      rwa [contains_eq] at held }

/-- Every row of `level` has its row at `parent`, one path step up. -/
def RowsParented (rows : List RowAddr) (level parent : RepeatableLevel) : Prop :=
  ∀ row ∈ rows, row.group = level → rows.contains { group := parent, path := row.path.dropLast } = true

/-- Whether the rows of `level` all have their row at `parent`, tested when first read. -/
structure ParentTest (rows : List RowAddr) where
  level : RepeatableLevel
  parent : RepeatableLevel
  answer : Thunk {holds : Bool // holds = true → RowsParented rows level parent}

/-- A document's instantiated rows filed by level and by address, so a question about one level or one row
reads one slot instead of scanning every row: star addressing asked both for every resolved operand, which
grew a computation run with the model's size squared (scaling guard, 2026-11-16). -/
structure RowTable where
  rows : List RowAddr
  slots : Nat
  slots_pos : 0 < slots
  byLevel : Array (List RowAddr)
  byLevel_eq : byLevel = slotted slots (·.group) rows
  byAddress : Array (List RowAddr)
  byAddress_eq : byAddress = slotted slots RowAddr.slotKey rows
  /-- The rows filed by level and parent path, for a question about one parent's rows; built when first
  read, since most documents never ask. -/
  byParent : Thunk (Array (List RowAddr))
  byParent_eq : byParent.get = slotted slots RowAddr.parentKey rows
  /-- Each level's shape, built when first read. -/
  shapes : Thunk (Array (List (LevelShape rows)))
  /-- A test per level-and-parent pair the table was given, filed by level: a shape knows no parent level, so
  it tests every level holding a row at its first row's parent path, and G sibling groups holding nested
  groups cost G² tests per row (scaling probe, 2026-11-28). -/
  parentTests : Thunk (Array (List (ParentTest rows)))
  /-- Each level-and-prefix pair the rows' paths hold, for whether a level has a row below one address;
  built when first read. -/
  byPrefix : Thunk (Array (List (RepeatableLevel × List Nat)))
  byPrefix_eq : byPrefix.get = slotted slots (fun entry => (hash entry).toNat) (rows.flatMap RowAddr.prefixes)

namespace RowTable

/-- The rows' table, with a parent test for each of `parents`' level-and-parent pairs. -/
def of (rows : List RowAddr) (parents : List (RepeatableLevel × RepeatableLevel) := []) : RowTable :=
  let slots := rows.length + 1
  let byLevel := slotted slots (·.group) rows
  let byAddress := slotted slots RowAddr.slotKey rows
  { rows, slots, slots_pos := Nat.succ_pos _
    byLevel, byLevel_eq := rfl
    byAddress, byAddress_eq := rfl
    byParent := Thunk.mk fun _ => slotted slots RowAddr.parentKey rows, byParent_eq := rfl
    byPrefix := Thunk.mk fun _ => slotted slots (fun entry => (hash entry).toNat) (rows.flatMap RowAddr.prefixes)
    byPrefix_eq := rfl
    shapes := Thunk.mk fun _ =>
      let byPath := slotted slots (fun row => (hash row.path).toNat) rows
      let levels := byLevel.toList.flatMap fun slot => (slot.map (·.group)).eraseDups
      let shapeOf (level : RepeatableLevel) : LevelShape rows :=
        let atLevel := (byLevel.getD (level % slots) []).filter (·.group == level)
        let candidates := fun _ => match atLevel.head? with
          | none => []
          | some first =>
              ((byPath.getD ((hash first.path.dropLast).toNat % slots) []).filter
                (·.path == first.path.dropLast)).map (·.group)
        LevelShape.of rows level atLevel
          (slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by simpa using same) rows) candidates
          (fun row => (byAddress.getD (row.slotKey % slots) []).contains row)
          (fun row => slotted_contains _ (Nat.succ_pos _) rows row)
      slotted slots (·.level) (levels.map shapeOf)
    parentTests := Thunk.mk fun _ => slotted slots (·.level) (parents.map fun (level, parent) =>
      { level, parent, answer := Thunk.mk fun _ =>
          let atLevel := (byLevel.getD (level % slots) []).filter (·.group == level)
          let parentRow (row : RowAddr) : RowAddr := { group := parent, path := row.path.dropLast }
          ⟨atLevel.all fun row => (byAddress.getD ((parentRow row).slotKey % slots) []).contains (parentRow row), by
            intro holds row inRows grouped
            have atLevel_eq : atLevel = rows.filter (·.group == level) :=
              slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by simpa using same) rows
            have member : row ∈ atLevel := by
              rw [atLevel_eq]; exact List.mem_filter.mpr ⟨inRows, by simp [grouped]⟩
            have held := List.all_eq_true.mp holds row member
            rwa [slotted_contains _ (Nat.succ_pos _) rows] at held⟩ }) }

/-- Whether `row` is among the table's rows, read from its slot. -/
def contains (table : RowTable) (row : RowAddr) : Bool :=
  (table.byAddress.getD (row.slotKey % table.slots) []).contains row

theorem contains_eq (table : RowTable) (row : RowAddr) : table.contains row = table.rows.contains row := by
  rw [contains, table.byAddress_eq, slotted_contains _ table.slots_pos]

theorem contains_of (rows : List RowAddr) : (RowTable.of rows).contains = rows.contains :=
  funext fun row => contains_eq _ row

/-- The table's test of `level` under `parent`, `false` where it holds none. -/
def parentTested (table : RowTable) (level parent : RepeatableLevel) :
    {holds : Bool // holds = true → RowsParented table.rows level parent} :=
  match (table.parentTests.get.getD (level % table.slots) []).find?
      (fun test => test.level == level && test.parent == parent) with
  | some test =>
      if same : test.level = level ∧ test.parent = parent then
        ⟨test.answer.get.val, fun holds => same.1 ▸ same.2 ▸ test.answer.get.property holds⟩
      else ⟨false, fun holds => by cases holds⟩
  | none => ⟨false, fun holds => by cases holds⟩

/-- The table was built from `rows`. -/
def BuiltFrom (table : RowTable) (rows : List RowAddr) : Prop := table.rows = rows

/-- The pointer test answers at once for the table a document built from its own rows; after a structure
update replaced the rows, the lists are compared. -/
instance (table : RowTable) (rows : List RowAddr) : Decidable (table.BuiltFrom rows) :=
  withPtrEqDecEq _ _ fun _ => inferInstance

end RowTable

namespace FilterDepthTable

/-- The model depth of `level` in `depths`. -/
def depthIn (depths : List (RepeatableLevel × Nat)) (level : RepeatableLevel) : Option Nat :=
  (depths.find? (·.1 == level)).map (·.2)

/-- Raise the maximum recorded for `depth` to at least `coordinate`; an unrecorded depth starts at one. -/
def bump : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], depth, coordinate => [(depth, max 1 coordinate)]
  | (recorded, maximum) :: rest, depth, coordinate =>
      if recorded == depth then (recorded, max maximum coordinate) :: rest
      else (recorded, maximum) :: bump rest depth coordinate

/-- The maximum recorded for `depth`, one when none is. -/
def maximumIn (maxima : List (Nat × Nat)) (depth : Nat) : Nat :=
  ((maxima.find? (·.1 == depth)).map (·.2)).getD 1

theorem maximumIn_bump (maxima : List (Nat × Nat)) (depth coordinate target : Nat) :
    maximumIn (bump maxima depth coordinate) target =
      if depth == target then max (maximumIn maxima target) coordinate else maximumIn maxima target := by
  induction maxima with
  | nil => by_cases same : depth = target <;> simp [bump, maximumIn, same]
  | cons entry rest ih =>
      obtain ⟨recorded, maximum⟩ := entry
      simp only [maximumIn] at ih ⊢
      by_cases here : recorded = depth
      · subst here
        by_cases same : recorded = target <;> simp [bump, same]
      · by_cases hit : recorded = target
        · subst hit
          simp [bump, here, Ne.symm here]
        · simp [bump, here, hit, ih]

/-- The maxima of `rows`, each row raising the maximum of its level's depth to its last coordinate. -/
def build (depths : List (RepeatableLevel × Nat)) (rows : List RowAddr) : List (Nat × Nat) :=
  rows.foldl (fun maxima row =>
    match depthIn depths row.group with
    | some depth => bump maxima depth (row.path.getLast?.getD 1)
    | none => maxima) []

/-- `build` with each level's depth read from a table of `depths` filed by level rather than a scan of
them. -/
def buildFast (depths : List (RepeatableLevel × Nat)) (rows : List RowAddr) : List (Nat × Nat) :=
  let slots := depths.length + 1
  let byLevel := slotted slots (·.1) depths
  rows.foldl (fun maxima row =>
    match (((byLevel.getD (row.group % slots) []).find? (·.1 == row.group)).map (·.2)) with
    | some depth => bump maxima depth (row.path.getLast?.getD 1)
    | none => maxima) []

@[csimp] theorem build_eq_fast : @build = @buildFast := by
  funext depths rows
  unfold build buildFast depthIn
  congr
  funext maxima row
  simp only [← List.head?_filter]
  rw [slotted_filter _ _ _ (show 0 < depths.length + 1 by omega) (fun _ same => by simpa using same)]

/-- A maximum read from the built table is the fold over the rows it stands for. -/
theorem maximumIn_build (depths : List (RepeatableLevel × Nat)) (rows : List RowAddr) (target : Nat) :
    maximumIn (build depths rows) target =
      rows.foldl (fun maximum row =>
        match depthIn depths row.group with
        | some depth => if depth == target then max maximum (row.path.getLast?.getD 1) else maximum
        | none => maximum) 1 := by
  suffices general : ∀ (maxima : List (Nat × Nat)), maximumIn (rows.foldl (fun maxima row =>
        match depthIn depths row.group with
        | some depth => bump maxima depth (row.path.getLast?.getD 1)
        | none => maxima) maxima) target =
      rows.foldl (fun maximum row =>
        match depthIn depths row.group with
        | some depth => if depth == target then max maximum (row.path.getLast?.getD 1) else maximum
        | none => maximum) (maximumIn maxima target) from general []
  induction rows with
  | nil => intro _; rfl
  | cons row rest ih =>
      intro maxima
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      cases depthIn depths row.group with
      | none => rfl
      | some depth => exact maximumIn_bump _ _ _ _

end FilterDepthTable

/-- Filter iteration's depth maxima for one model and one row list: each model depth with the largest last
coordinate among the rows whose level lies at that depth. `depths` lists each repeatable level with its
model depth, as `FlatModel.levelDepths` does; the elaboration layer owns the semantics the table serves
(`FlatModel.filterDepthMaximum`). -/
structure FilterDepthTable where
  depths : List (RepeatableLevel × Nat)
  rows : List RowAddr
  maxima : List (Nat × Nat)
  maxima_eq : maxima = FilterDepthTable.build depths rows

namespace FilterDepthTable

def of (depths : List (RepeatableLevel × Nat)) (rows : List RowAddr) : FilterDepthTable :=
  { depths, rows, maxima := build depths rows, maxima_eq := rfl }

/-- The table was built from the model depths `depths` and the rows `rows`. -/
def BuiltFrom (table : FilterDepthTable) (depths : List (RepeatableLevel × Nat)) (rows : List RowAddr) : Prop :=
  table.depths = depths ∧ table.rows = rows

/-- The pointer tests answer at once for a table built from the model's cached depths and the document's
own rows; otherwise the lists are compared. -/
instance (table : FilterDepthTable) (depths : List (RepeatableLevel × Nat)) (rows : List RowAddr) :
    Decidable (table.BuiltFrom depths rows) :=
  @instDecidableAnd _ _ (withPtrEqDecEq _ _ fun _ => inferInstance) (withPtrEqDecEq _ _ fun _ => inferInstance)

end FilterDepthTable

/-- A document instance. `instantiatedRows` is kept **separate** from `rawCells`; a `List`
    (not `Finset`) because ordering is observable (`FirstFilledValue`, computation
    scheduling, poison reads) and to stay dependency-free / `#eval`-able. `rawCells` yields
    a cell's raw text when present.

    `rawCells` assigns no universal String-empty or length policy. The narrow checked
    `Length` consumer counts UTF-16 code units; patterns, coercions, and the remaining
    String consumers stay outside the current document semantics. -/
structure Document where
  instantiatedRows : List RowAddr
  rawCells         : CellAddr → Option String
  /-- An evaluation view may restrict which stored rows contribute filter-depth maxima.
  Physical addressing still uses `instantiatedRows`; `none` denotes the full input (KF528). -/
  filterRows : Option (List RowAddr) := none
  /-- The instantiated rows filed by level and by address, built when first read. A read checks that the
  table was built from `instantiatedRows`, so a structure update replacing the rows falls back to them. -/
  rowTable : Cache (Thunk RowTable) := .of (Thunk.mk fun _ => .of instantiatedRows)
  /-- Filter-depth maxima, which need the model and so are set by a model-aware producer; a read checks
  that the table was built from the reading model's depths and from this document's filter rows. -/
  filterDepths : Cache (Option (Thunk FilterDepthTable)) := .of none

namespace Document

/-- The rows instantiated at `level`, in document order. -/
def rowsAtLevel (document : Document) (level : RepeatableLevel) : List RowAddr :=
  document.instantiatedRows.filter (·.group == level)

/-- `rowsAtLevel` read from the row table. -/
def rowsAtLevelFast (document : Document) (level : RepeatableLevel) : List RowAddr :=
  document.rowTable.read
    (fun table =>
      if table.get.BuiltFrom document.instantiatedRows then
        (table.get.byLevel.getD (level % table.get.slots) []).filter (·.group == level)
      else document.instantiatedRows.filter (·.group == level))
    (fun _ => document.instantiatedRows.filter (·.group == level)) (by
      intro table
      split
      · next built =>
          rw [table.get.byLevel_eq, slotted_filter _ _ _ table.get.slots_pos (fun _ same => by simpa using same),
            built]
      · rfl)

@[csimp] theorem rowsAtLevel_eq_fast : @rowsAtLevel = @rowsAtLevelFast := by
  funext document level
  rw [rowsAtLevelFast, Cache.read_eq, rowsAtLevel]

/-- The rows instantiated at `level` whose parent path is `parent`, in document order. -/
def rowsUnder (document : Document) (level : RepeatableLevel) (parent : List Nat) : List RowAddr :=
  document.instantiatedRows.filter fun row => row.group == level && row.path.dropLast == parent

/-- `rowsUnder` read from the row table: read from the level's rows, a keyed read per row of a level cost
the level's rows (scaling guard `selected`, 2026-11-16). -/
def rowsUnderFast (document : Document) (level : RepeatableLevel) (parent : List Nat) : List RowAddr :=
  let under (row : RowAddr) := row.group == level && row.path.dropLast == parent
  document.rowTable.read
    (fun table =>
      if table.get.BuiltFrom document.instantiatedRows then
        (table.get.byParent.get.getD ((hash (level, parent)).toNat % table.get.slots) []).filter under
      else document.instantiatedRows.filter under)
    (fun _ => document.instantiatedRows.filter under) (by
      intro table
      split
      · next built =>
          rw [table.get.byParent_eq, slotted_filter _ _ _ table.get.slots_pos (fun row same => by
            have ⟨sameLevel, sameParent⟩ : row.group = level ∧ row.path.dropLast = parent := by
              simpa [under] using same
            rw [RowAddr.parentKey, sameLevel, sameParent]), built]
      · rfl)

@[csimp] theorem rowsUnder_eq_fast : @rowsUnder = @rowsUnderFast := by
  funext document level parent
  rw [rowsUnderFast, Cache.read_eq, rowsUnder]

/-- Whether a row at `level` lies at or below the address `pathPrefix`. -/
def hasRowWithPrefix (document : Document) (level : RepeatableLevel) (pathPrefix : List Nat) : Bool :=
  (document.rowsAtLevel level).any fun row => pathPrefix.isPrefixOf row.path

private theorem contains_prefixes (rows : List RowAddr) (level : RepeatableLevel) (pathPrefix : List Nat) :
    (rows.flatMap RowAddr.prefixes).contains (level, pathPrefix) =
      (rows.filter (·.group == level)).any fun row => pathPrefix.isPrefixOf row.path := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.any_eq_true]
  simp only [List.mem_flatMap, RowAddr.prefixes, List.mem_map, List.mem_range, Prod.mk.injEq, List.mem_filter,
    beq_iff_eq, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨row, member, length, _, grouped, taken⟩
    exact ⟨row, ⟨member, grouped⟩, taken ▸ List.take_prefix _ _⟩
  · rintro ⟨row, ⟨member, grouped⟩, prefixed⟩
    refine ⟨row, member, pathPrefix.length, ?_, grouped, ?_⟩
    · have := prefixed.length_le
      omega
    · exact (List.prefix_iff_eq_take.mp prefixed).symm

/-- `hasRowWithPrefix` read from the row table's prefix pairs: a group's presence below a row read per row
scanned every row of the group's levels, the parents squared (cold review of P4, 2026-11-17). -/
def hasRowWithPrefixFast (document : Document) (level : RepeatableLevel) (pathPrefix : List Nat) : Bool :=
  document.rowTable.read
    (fun table =>
      if table.get.BuiltFrom document.instantiatedRows then
        (table.get.byPrefix.get.getD ((hash (level, pathPrefix)).toNat % table.get.slots) []).contains
          (level, pathPrefix)
      else document.hasRowWithPrefix level pathPrefix)
    (fun _ => document.hasRowWithPrefix level pathPrefix) (by
      intro table
      split
      · next built =>
          rw [table.get.byPrefix_eq, slotted_contains _ table.get.slots_pos, built, contains_prefixes]
          rfl
      · rfl)

@[csimp] theorem hasRowWithPrefix_eq_fast : @hasRowWithPrefix = @hasRowWithPrefixFast := by
  funext document level pathPrefix
  rw [hasRowWithPrefixFast, Cache.read_eq]

/-- A test of the rows at some levels is a test of each level's rows. -/
theorem any_rowsAtLevel (document : Document) (levels : List RepeatableLevel) (holds : RowAddr → Bool) :
    document.instantiatedRows.any (fun row => levels.contains row.group && holds row) =
      levels.any fun level => (document.rowsAtLevel level).any holds := by
  rw [Bool.eq_iff_iff]
  simp only [rowsAtLevel, List.any_eq_true, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
    beq_iff_eq]
  constructor
  · rintro ⟨row, member, inLevels, holdsRow⟩
    exact ⟨row.group, inLevels, row, ⟨member, rfl⟩, holdsRow⟩
  · rintro ⟨level, inLevels, row, ⟨member, same⟩, holdsRow⟩
    exact ⟨row, member, by rw [same]; exact inLevels, holdsRow⟩

/-- Whether any row is instantiated at `level`. -/
def occupiesLevel (document : Document) (level : RepeatableLevel) : Bool :=
  document.instantiatedRows.any fun row => row.group == level

/-- `occupiesLevel` read from the row table. -/
def occupiesLevelFast (document : Document) (level : RepeatableLevel) : Bool :=
  !(document.rowsAtLevel level).isEmpty

@[csimp] theorem occupiesLevel_eq_fast : @occupiesLevel = @occupiesLevelFast := by
  funext document level
  rw [occupiesLevel, occupiesLevelFast, rowsAtLevel, Bool.eq_iff_iff]
  simp [List.any_eq_true, List.filter_eq_nil_iff]

/-- Whether `row` is instantiated. -/
def hasRow (document : Document) (row : RowAddr) : Bool :=
  document.instantiatedRows.contains row

/-- `hasRow` read from the row table. -/
def hasRowFast (document : Document) (row : RowAddr) : Bool :=
  document.rowTable.read
    (fun table =>
      if table.get.BuiltFrom document.instantiatedRows then
        (table.get.byAddress.getD (row.slotKey % table.get.slots) []).contains row
      else document.instantiatedRows.contains row)
    (fun _ => document.instantiatedRows.contains row) (by
      intro table
      split
      · next built => rw [table.get.byAddress_eq, slotted_contains _ table.get.slots_pos, built]
      · rfl)

@[csimp] theorem hasRow_eq_fast : @hasRow = @hasRowFast := by
  funext document row
  rw [hasRowFast, Cache.read_eq, hasRow]

end Document

/-- The **iteration environment**: each enclosing repeatable level bound to a chosen row
    index. Evaluation happens *at* such a context; iteration produces a set of them.
    (`spec/07` §9 / `spec/08` §10) -/
abbrev Env := List (RepeatableLevel × Nat)

inductive EnvBindingError where
  | missingBinding (level : RepeatableLevel)
  | duplicateBinding (level : RepeatableLevel)
  | zeroBinding (level : RepeatableLevel)
  deriving Repr, DecidableEq

namespace Env

/-- Resolve exactly one positive coordinate for a named repeatable level. Environment order is irrelevant, while missing, duplicate, and zero bindings stay distinct structural failures. -/
def bindingAt (environment : Env) (level : RepeatableLevel) :
    Except EnvBindingError Nat :=
  match environment.filter fun binding => binding.1 == level with
  | [] => .error (.missingBinding level)
  | [(_, coordinate)] =>
      if coordinate == 0 then .error (.zeroBinding level) else .ok coordinate
  | _ => .error (.duplicateBinding level)

/-- Project a complete environment to one model-owned repeatable scope in scope order. Extra bindings belong to deeper or sibling consumers and are not copied into the address. -/
def pathForScope (environment : Env) :
    List RepeatableLevel → Except EnvBindingError (List Nat)
  | [] => pure []
  | level :: levels => do
      let coordinate ← environment.bindingAt level
      pure (coordinate :: (← environment.pathForScope levels))

end Env

/-- Capability projection of one versioned model-zone account. `Today` clears the local clock at an exact instant; local-label resolution supports stored values, Base Year, and later calendar consumers. A complete kernel consumer supplies every model-legal id; a narrower consumer returns `none` for every unsupported id. -/
structure ModelZoneRules where
  today? : String → Instant → Option Instant
  resolveLocal? : String → Int → Nat → Nat → Nat → Nat → Nat → Option Instant

def ModelZoneRules.unavailable : ModelZoneRules where
  today? := fun _ _ => none
  resolveLocal? := fun _ _ _ _ _ _ _ => none

/-- Exact arguments supplied to one registered custom field-type validator. Bounds are already defaulted by the checked declaration consumer. -/
structure CustomFieldValidationContext where
  locale : String
  minLength : Option Nat
  maxLength : Option Nat
  isDisplayValue : Bool
  deriving Repr, DecidableEq

/-- A pure registered custom field validator. Acceptance is `none`; rejection retains the consumer-owned project payload. -/
abbrev RegisteredCustomFieldValidator :=
  String → CustomFieldValidationContext → Option RegisteredCustomRejection

/-- The evaluation **world** — everything `Today` / `Now` / custom hooks would otherwise read from ambient state, kept as explicit input so `eval` / `compute` stay pure. The model-zone oracle is function-valued because the canonical legal zone-id domain is wider than this repository's concrete UTC/Berlin profiles. Custom-condition / validator oracles and the label provider likewise belong to later custom stages. -/
structure World where
  now      : Instant
  modelZoneRules : ModelZoneRules := ModelZoneRules.unavailable
  customFieldValidator? : String → Option RegisteredCustomFieldValidator := fun _ => none

/-- Resolve `Today` through the explicit profile selected for the checked model. -/
def World.today? (world : World) (zoneId : String) : Option Instant :=
  world.modelZoneRules.today? zoneId world.now

/-- Resolve one complete local wall label through the same model-zone account used by `Today`. -/
def World.resolveLocal? (world : World) (zoneId : String)
    (year : Int) (month day hour minute second : Nat) : Option Instant :=
  world.modelZoneRules.resolveLocal? zoneId year month day hour minute second

/-- Resolve a registered validator by the exact authored custom type name. -/
def World.resolveCustomFieldValidator? (world : World) (name : String) :
    Option RegisteredCustomFieldValidator :=
  world.customFieldValidator? name

end A12Kernel
