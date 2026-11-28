module

public import A12Kernel.Elaboration.CheckedCellPlacement
public import A12Kernel.Elaboration.GroupOccurrence
public import A12Kernel.Elaboration.CheckedCellOverlay
public import A12Kernel.Elaboration.CheckedCellIndex
public import A12Kernel.Elaboration.CheckedCellReader
public import A12Kernel.Elaboration.GroupPresenceInput
public import A12Kernel.Elaboration.FullValidationOccupancy
public import A12Kernel.Elaboration.Flat.Capacity
public import A12Kernel.Elaboration.Flat.RepeatedKeys
public import A12Kernel.Elaboration.StringContext
public import A12Kernel.Elaboration.DateRangeRuntimeInput
public import A12Kernel.Elaboration.PartialDateInput
public import A12Kernel.Elaboration.OmittingDateInput
public import A12Kernel.Elaboration.DateTimeInput
public import A12Kernel.Elaboration.TimeInput
public import A12Kernel.Semantics.NumericInput
public import A12Kernel.Semantics.ScalarText
public import A12Kernel.Semantics.StarAddressing
public import A12Kernel.Semantics.StringComputation

public import A12Kernel.Elaboration.CheckedDocumentAdmission
public section

/-! # Immutable model-certified checked documents

This module starts at the theory's established scalar-parser boundary. A finite input retains physical rows, placed stored text, and the corresponding preclassified scalar input. Construction validates finite topology and placement once, applies the shared address-formal over-repetition gate, runs the already prepared model-owned checker once for every address-admissible placed cell, and produces one immutable checked view shared by existing consumers. Processing context, generated preliminary findings, relevance, scheduling, and application remain separate.
-/

namespace A12Kernel

/-- One exact-model checked input. `checkDocument` constructs it from source data, so every placed cell is
that source cell's one cached base formal-check result; `overlayNonrepeatableCells` derives a read view
from one, whose replaced placements are no longer that check's result and whose own documentation names
what stays source-derived. The source placement remains immutable in both. -/
structure CheckedDocument (model : FlatModel) where
  private mk ::
  source : DocumentData
  world : World
  locale : String
  /-- The placed cells, computed when first read: a computation's per-step overlay is read through its
  `cellIndex` and needs its cells only when a consumer walks them. -/
  cellsThunk : Thunk (List CheckedCellPlacement)
  modelWellFormed : model.validate.isOk = true
  rowsNodup : source.instantiatedRows.Nodup
  /-- CalculationCommand retains operand/target ancestor groups before filling its cache.
  This view affects filter bounds, never immutable topology or cell placement (KF528). -/
  filterRows : Option (List RowAddr) := none
  /-- Filter iteration's depth maxima over this view's filter rows, built when first read and carried into
  every document read from this one (`Document.filterDepths`). -/
  filterDepths : Cache (Option (Thunk FilterDepthTable)) :=
    .of (some (Thunk.mk fun _ => .of model.levelDepths (filterRows.getD source.instantiatedRows)))
  /-- Full validation's occupancy, computed when first read after `withFullValidationOccupancy`; `none`
  elsewhere, and after an overlay changes the cells it describes. Computed eagerly, it cost every index
  preliminary a pass over the document whether or not a read asked for it, a quarter of the population
  replay (2026-11-16). -/
  occupancy? : Option (Thunk {occupancy : FullValidationOccupancy //
    occupancy = .of model source.instantiatedRows cellsThunk.get}) := none
  /-- How a read finds a cell or a row: the cells and rows filed by address, built when first read, or an
  overlay's placement tables over its base's reader. Its type ties it to this document's lists, so a
  document that changes either must replace it; one without a reader scans its lists. -/
  cellIndex : Squash {reader : Option CellReader // ∀ built, reader = some built →
    built.Reads cellsThunk.get source.instantiatedRows} :=
    Squash.mk ⟨some (.indexed (Thunk.mk fun _ => .of cellsThunk.get source.instantiatedRows)), by
      intro built same; cases same; exact CellReader.indexed_reads _⟩
  /-- This document's rows filed for group-presence slices and row environments, built when first read. Its
  type ties it to the rows alone, so a cell overlay keeps it. -/
  rowTables : Thunk {tables : GroupRowTables model // tables.rows = source.instantiatedRows} :=
    Thunk.mk fun _ => ⟨.of model source.instantiatedRows, rfl⟩
  /-- Group-presence slices read through tables over this document's own cells and rows, built when first
  read. Its type ties it to both lists, so a document that changes either must replace it; `none` scans. -/
  presence : Option (Thunk {tables : GroupPresenceTables model //
    tables.cells = cellsThunk.get ∧ tables.rows = source.instantiatedRows}) :=
    some (Thunk.mk fun _ => ⟨.ofRows model cellsThunk.get rowTables.get.val, rfl, rowTables.get.property⟩)

/-- `checkDocument` with row membership answered by `hasRow`, which must agree with the document's rows. -/
def checkDocumentWith (prepared : PreparedFlatStringContext model compilePattern)
    (locale : String) (source : DocumentData) (hasRow : RowAddr → Bool) :
    Except CheckedDocumentError (CheckedDocument model) := do
  let checkedRows ← validateRows model source.instantiatedRows hasRow
  validateGroupOccurrences model hasRow source.groupOccurrences
  match firstDuplicateCell? source.cells with
  | some address => throw (.duplicateCell address)
  | none => pure ()
  let checkedCells ← source.cells.mapM
    (checkPlacedCell prepared locale hasRow)
  pure {
    source
    cellsThunk := .pure checkedCells
    world := prepared.world
    locale
    modelWellFormed := prepared.patterns.modelWellFormed
    rowsNodup := checkedRows.nodup
  }

/-- Validate finite placement, suppress scalar checking beneath over-limit ancestry, and cache every placed cell in one exact checked view. -/
def checkDocument (prepared : PreparedFlatStringContext model compilePattern)
    (locale : String) (source : DocumentData) :
    Except CheckedDocumentError (CheckedDocument model) :=
  checkDocumentWith prepared locale source source.instantiatedRows.contains

/-- `checkDocument` testing row membership through the source's held row table (`Document.hasRow`): each
cell's and each row's ancestors were tested against every row, which cost cells × rows per document (scaling
guard, 2026-11-16), and a table of its own filed the rows a second time. -/
def checkDocumentFast (prepared : PreparedFlatStringContext model compilePattern)
    (locale : String) (source : DocumentData) :
    Except CheckedDocumentError (CheckedDocument model) :=
  checkDocumentWith prepared locale source source.toDocument.hasRow

@[csimp] theorem checkDocument_eq_fast : @checkDocument = @checkDocumentFast := by
  funext model compilePattern prepared locale source
  rfl

namespace CheckedDocument

/-- The placed cells. -/
@[expose, reducible] def checkedCells (checked : CheckedDocument model) : List CheckedCellPlacement := checked.cellsThunk.get

/-- Project the physical input together with this evaluation view's filter-cache visibility. -/
def readDocument (checked : CheckedDocument model) : Document :=
  { checked.source.toDocument with filterRows := checked.filterRows, filterDepths := checked.filterDepths }

/-- Specialize physical-row enumeration to the checked document's immutable topology. -/
def actualRowEnvironments (checked : CheckedDocument model)
    (scope : List RepeatableLevel) : Except ActualRowEnvironmentError (List Env) :=
  model.actualRowEnvironments checked.source.instantiatedRows scope

/-- `actualRowEnvironments` reading each level's rows from the document's row table: a computation's row
step listed its target rows by scanning every row of the document (scaling guard, 2026-11-16). -/
def actualRowEnvironmentsFast (checked : CheckedDocument model)
    (scope : List RepeatableLevel) : Except ActualRowEnvironmentError (List Env) :=
  model.actualRowEnvironmentsIn checked.source.toDocument.rowsAtLevel scope

@[csimp] theorem actualRowEnvironments_eq_fast : @actualRowEnvironments = @actualRowEnvironmentsFast := by
  funext model checked scope
  simp only [actualRowEnvironments, actualRowEnvironmentsFast, FlatModel.actualRowEnvironments,
    DocumentData.toDocument]
  rfl

/-- Whether one target-row environment lies beyond a declared capacity on any of its axes.

Decided over the whole environment rather than the target level's own coordinate: an over-limit
**ancestor** excludes its descendants although their own coordinates are in range, measured over three
repetition axes ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-over-limit-computation-target)). -/
def environmentOverLimit (checked : CheckedDocument model)
    (scope : List RepeatableLevel) (environment : Env) : Bool :=
  let _ := checked
  model.addressOverLimit? scope (environment.map (·.2)) == some true

/-- The in-capacity physical rows at one repeatable scope, in document order.

This is **not** the general computation-target domain: an addressed target still receives an outcome
at an over-limit row (a clear), which `computationRowOutcomes` below expresses. It is the domain of a
carrier whose own index column is capacity-bounded, where an over-limit row has no index entry at all
and a structural lookup there would fail rather than produce a value. Whether such a carrier also
clears its over-limit rows is not measured; this projection claims only the execution domain. -/
def inCapacityRowEnvironments (checked : CheckedDocument model)
    (scope : List RepeatableLevel) :
    Except ActualRowEnvironmentError (List Env) := do
  let environments ← checked.actualRowEnvironments scope
  pure (environments.filter fun environment =>
    !checked.environmentOverLimit scope environment)

/-- Walk a **computation target**'s physical rows in document order, producing a value at each
in-capacity row and only a clear at each over-limit one.

The split is measured rather than derived. A repeatable target declared `max 3` receives its
computed value on exactly three rows whether the document instantiates three, four, or five, while
the excess rows draw `zuGrosseZeile` and `zuGrosseKontextnummer`. The excess row is **not** skipped:
a target cell holding a stored value there is reported cleared, in the same run where its in-capacity
siblings compute from a source present for both
([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-over-limit-computation-target)). So `clearOnly` returns the
carrier's own no-value outcome, which every application projection already turns into a clear, and
dropping the row instead would leave a stale value the Kernel removes.

Document order is preserved and the cleared row keeps its natural position, matching the observed
outcome sequence. `actualRowEnvironments` stays the physical domain because validation still reports
the excluded row. -/
def computationRowOutcomes {Outcome Fault : Type} (checked : CheckedDocument model)
    (scope : List RepeatableLevel)
    (onRowError : ActualRowEnvironmentError → Fault)
    (clearOnly produce : Env → Except Fault Outcome) :
    Except Fault (List Outcome) := do
  let environments ← (checked.actualRowEnvironments scope).mapError onRowError
  environments.mapM fun environment =>
    if checked.environmentOverLimit scope environment then clearOnly environment
    else produce environment

/-- A computation target's outcomes over its instances: a fixed target's one, at the empty
environment, or a repeatable target's per row as `computationRowOutcomes` gives them. -/
def computationTargetOutcomes {Outcome Fault : Type} (checked : CheckedDocument model)
    (scope : List RepeatableLevel)
    (onRowError : ActualRowEnvironmentError → Fault)
    (clearOnly produce : Env → Except Fault Outcome) :
    Except Fault (List Outcome) :=
  if scope.isEmpty then (·::[]) <$> produce []
  else checked.computationRowOutcomes scope onRowError clearOnly produce

/-- Project the row domain used only by nested validation iteration. The outermost level remains concrete-only. At each deeper level, every existing parent without a concrete child contributes child coordinate 1, and that projection composes recursively. As a deterministic Lean-internal account, concrete deepest rows retain their physical encounter order and implicit descendants follow them in parent projection order; external observations establish row membership and pointers but not this relative emission order. -/
def validationRowEnvironments (checked : CheckedDocument model)
    (scope : List RepeatableLevel) :
    Except ActualRowEnvironmentError (List Env) :=
  model.validationRowEnvironments checked.source.instantiatedRows scope

/-- The same document over other cells: the occupancy and the cell index describe the old cells, so
neither is kept, and the overlay scans its cells. -/
@[reducible] def replacingCells (checked : CheckedDocument model) (cells : List CheckedCellPlacement) :
    CheckedDocument model :=
  { checked with
    cellsThunk := .pure cells
    occupancy? := none
    cellIndex := Squash.mk ⟨none, fun _ same => nomatch same⟩
    presence := none }

/-- The same document with a cell index and group-presence tables over its own lists, built when first
read. An overlay read many times, such as the cells a document's computations and rules read, uses them:
without them every read scanned its cells (scaling guard, 2026-11-16). -/
def withCellIndex (checked : CheckedDocument model) : CheckedDocument model :=
  { checked with
    cellIndex := Squash.mk ⟨some (.indexed (Thunk.mk fun _ => .of checked.checkedCells checked.source.instantiatedRows)),
      by intro built same; cases same; exact CellReader.indexed_reads _⟩
    presence := some (Thunk.mk fun _ =>
      ⟨.ofRows model checked.checkedCells checked.rowTables.get.val, rfl, checked.rowTables.get.property⟩) }

/-- The document a later computation of one run reads: each listed nonrepeatable field's own placement
replaced by the listed placement, or removed, so that field reads empty. Inside a run a completed target
is read through the cell its outcome projects and a pending one reads empty, whatever the document stores
for either ([`kf459`](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf459)).

This is a read overlay for evaluators that take the whole document, and nothing here applies a result.
Every placement read — `read`, the stored text paired with a cell, the Number input regime and
formal-read text, and the contexts built on them — sees the listed placement, which is why a placement
rather than a bare cell is listed: a replaced target keeps its rendering and a Number its input regime
and formal-read text only if the caller supplies them. The source data and rows are unchanged, so what
is read off `source` — `temporallyCoherent` — still describes the source document. -/
def overlayNonrepeatableCells (checked : CheckedDocument model)
    (placements : List (FieldId × Option CheckedCellPlacement)) : CheckedDocument model :=
  checked.replacingCells <| (checked.checkedCells.filter fun placement =>
      !(placement.address.path.isEmpty && placements.any (·.1 == placement.address.field))) ++
    placements.filterMap fun (field, placement) =>
      placement.map fun placement => { placement with address := { field, path := [] } }

/-- The document a later computation of a plan with repeatable targets reads: every placement of a
`hidden` field removed, so a pending target reads empty at every row, and each completed placement put
at its exact address. `overlayNonrepeatableCells` is the instance whose placements all sit at the root;
the reasons there, a stale stored value never read and a placement rather than a bare cell, are the
same here. -/
def overlayCells (checked : CheckedDocument model) (hidden : List FieldId)
    (placements : List CheckedCellPlacement) : CheckedDocument model :=
  checked.replacingCells (overlayKept hidden placements checked.checkedCells ++ placements)

/-- `overlayCells` with its hidden fields given as a key set built once by the caller. -/
def overlayCellsWith (checked : CheckedDocument model) (hidden : KeySet)
    (placements : List CheckedCellPlacement) : CheckedDocument model :=
  checked.replacingCells (overlayKeptWith hidden placements checked.checkedCells ++ placements)

/-- `overlayCellsWith` over `fixedRev.reverse ++ rowsRev.reverse` whose reads go through the placements'
tables before this document's reader, and whose cells, the lists' reversal included, are computed only
when a consumer walks them. -/
def overlayCellsLayered (checked : CheckedDocument model) (hidden : KeySet)
    (fixedRev rowsRev : List CheckedCellPlacement) (fixedTable rowsTable : PlacementTable)
    (fixedHolds : fixedTable.Holds fixedRev.reverse) (rowsHolds : rowsTable.Holds rowsRev.reverse) :
    CheckedDocument model :=
  { checked with
    cellsThunk := Thunk.mk fun _ =>
      let placed := fixedRev.reverse ++ rowsRev.reverse
      overlayKeptWith hidden placed checked.checkedCells ++ placed
    occupancy? := none
    presence := none
    cellIndex := Quot.lift (fun (base : {reader : Option CellReader // ∀ built, reader = some built →
          built.Reads checked.checkedCells checked.source.instantiatedRows}) =>
        Squash.mk ⟨base.1.map (.layered · hidden fixedTable rowsTable), by
          intro built same
          cases base with
          | mk reader valid =>
              cases reader with
              | none => cases same
              | some reader =>
                  cases same
                  exact CellReader.layered_reads (valid reader rfl) fixedHolds rowsHolds⟩)
      (fun _ _ _ => Subsingleton.elim _ _) checked.cellIndex }

theorem overlayCellsLayered_eq (checked : CheckedDocument model) (hidden : KeySet)
    (fixedRev rowsRev : List CheckedCellPlacement) (fixedTable rowsTable : PlacementTable)
    (fixedHolds : fixedTable.Holds fixedRev.reverse) (rowsHolds : rowsTable.Holds rowsRev.reverse) :
    checked.overlayCellsLayered hidden fixedRev rowsRev fixedTable rowsTable fixedHolds rowsHolds =
      checked.overlayCellsWith hidden (fixedRev.reverse ++ rowsRev.reverse) := by
  unfold overlayCellsLayered overlayCellsWith replacingCells
  congr 1
  exact Subsingleton.elim _ _

theorem overlayCellsWith_eq (checked : CheckedDocument model) (hidden : List FieldId)
    (placements : List CheckedCellPlacement) :
    checked.overlayCellsWith (KeySet.of hidden) placements = checked.overlayCells hidden placements := by
  unfold overlayCellsWith overlayCells
  rw [overlayKeptWith_eq]

/-- The same document carrying its full-validation occupancy, which every later full-validation read
reuses. -/
def withFullValidationOccupancy (checked : CheckedDocument model) : CheckedDocument model :=
  { checked with
    occupancy? := some (Thunk.mk fun _ => ⟨.of model checked.source.instantiatedRows checked.checkedCells, rfl⟩) }

/-- The view whose filter rows are `rows`, with its depth maxima rebuilt over them. -/
def withFilterRows (checked : CheckedDocument model) (rows : List RowAddr) : CheckedDocument model :=
  { checked with
    filterRows := some rows
    filterDepths := .of (some (Thunk.mk fun _ => .of model.levelDepths rows)) }

/-- Set the whole-program calculation cache's row visibility. Include targets as well as every
static operand, even an operand behind an unevaluated branch (CalculationCommand). An outer
programme already owns an explicit view; executing a subplan must not narrow that cache. -/
def withComputationFilterRows (checked : CheckedDocument model)
    (relevant : FieldId → Bool) : CheckedDocument model :=
  if checked.filterRows.isSome then checked else
  checked.withFilterRows (checked.source.instantiatedRows.filter fun row =>
    model.fields.any fun field => relevant field.id && field.repeatableScope.contains row.group)

/-- The repeatable levels of the fields `relevant` selects, whose instantiated rows
`withComputationFilterRows` keeps. They depend on the model and the selection alone, so a caller running
many documents computes them once: asking `relevant` of every field for every row made the row view cost
rows × fields × the selection per document ([performance programme](../../docs/PLAN.md#performance-and-scalability)). -/
def computationFilterLevels (model : FlatModel) (relevant : FieldId → Bool) : List RepeatableLevel :=
  (model.fields.filter (relevant ·.id)).flatMap (·.repeatableScope)

/-- `withComputationFilterRows` over levels computed beforehand by `computationFilterLevels`. -/
def withComputationFilterLevels (checked : CheckedDocument model)
    (levels : List RepeatableLevel) : CheckedDocument model :=
  if checked.filterRows.isSome then checked else
  checked.withFilterRows (checked.source.instantiatedRows.filter fun row => levels.contains row.group)

/-- `withComputationFilterLevels` testing each row's level against a key set of the levels: testing it
against the list cost rows × levels per document (scaling guard, 2026-11-16). -/
def withComputationFilterLevelsFast (checked : CheckedDocument model)
    (levels : List RepeatableLevel) : CheckedDocument model :=
  if checked.filterRows.isSome then checked else
  let kept := KeySet.of levels
  checked.withFilterRows (checked.source.instantiatedRows.filter fun row => kept.contains row.group)

@[csimp] theorem withComputationFilterLevels_eq_fast :
    @withComputationFilterLevels = @withComputationFilterLevelsFast := by
  funext model checked levels
  simp only [withComputationFilterLevels, withComputationFilterLevelsFast, KeySet.contains_of]

theorem withComputationFilterRows_eq_levels (checked : CheckedDocument model) (relevant : FieldId → Bool) :
    checked.withComputationFilterRows relevant =
      checked.withComputationFilterLevels (computationFilterLevels model relevant) := by
  unfold withComputationFilterRows withComputationFilterLevels computationFilterLevels
  split
  · rfl
  · congr 1
    apply List.filter_congr
    intro row _
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, List.mem_flatMap, List.mem_filter, and_assoc]

/-- The first placement at `address`. -/
def placementAt? (checked : CheckedDocument model) (address : CellAddr) : Option CheckedCellPlacement :=
  checked.checkedCells.find? fun placement => placement.address == address

/-- The reader a document holds, with what it reads. -/
abbrev CellIndexOf (checked : CheckedDocument model) :=
  {reader : Option CellReader // ∀ built, reader = some built →
    built.Reads checked.checkedCells checked.source.instantiatedRows}

private def placementVia (checked : CheckedDocument model) (address : CellAddr) :
    checked.CellIndexOf → Option CheckedCellPlacement
  | ⟨some reader, _⟩ => reader.placementAt? address
  | ⟨none, _⟩ => checked.placementAt? address

private theorem placementVia_eq (checked : CheckedDocument model) (address : CellAddr)
    (index : checked.CellIndexOf) : checked.placementVia address index = checked.placementAt? address := by
  match index with
  | ⟨some reader, valid⟩ => exact (valid reader rfl).1 address
  | ⟨none, _⟩ => rfl

/-- `placementAt?` read from the document's cell index when it holds one. -/
def placementAtIndexed? (checked : CheckedDocument model) (address : CellAddr) : Option CheckedCellPlacement :=
  Quot.lift (checked.placementVia address)
    (fun first second _ => by rw [placementVia_eq, placementVia_eq]) checked.cellIndex

@[csimp] theorem placementAt?_eq_indexed : @placementAt? = @placementAtIndexed? := by
  funext model checked address
  unfold placementAtIndexed?
  induction checked.cellIndex using Quot.ind with
  | mk index => exact (placementVia_eq checked address index).symm

/-- Whether the document instantiates `row`. -/
def hasRow (checked : CheckedDocument model) (row : RowAddr) : Bool :=
  checked.source.instantiatedRows.contains row

private def hasRowVia (checked : CheckedDocument model) (row : RowAddr) : checked.CellIndexOf → Bool
  | ⟨some reader, _⟩ => reader.hasRow row
  | ⟨none, _⟩ => checked.hasRow row

private theorem hasRowVia_eq (checked : CheckedDocument model) (row : RowAddr) (index : checked.CellIndexOf) :
    checked.hasRowVia row index = checked.hasRow row := by
  match index with
  | ⟨some reader, valid⟩ => exact (valid reader rfl).2 row
  | ⟨none, _⟩ => rfl

/-- `hasRow` read from the document's cell index when it holds one. -/
def hasRowIndexed (checked : CheckedDocument model) (row : RowAddr) : Bool :=
  Quot.lift (checked.hasRowVia row) (fun first second _ => by rw [hasRowVia_eq, hasRowVia_eq]) checked.cellIndex

@[csimp] theorem hasRow_eq_indexed : @hasRow = @hasRowIndexed := by
  funext model checked row
  unfold hasRowIndexed
  induction checked.cellIndex using Quot.ind with
  | mk index => exact (hasRowVia_eq checked row index).symm

/-- Read a placement using the address declaration supplied by the validation gate. This common
body is exposed so overlay laws can unfold the lookup without duplicating the two read views. -/
def readValidatedAddress (checked : CheckedDocument model) (declaration : FlatFieldDecl)
    (address : CellAddr) : Except CheckedDocumentError CheckedCell := do
  let overLimit ← match model.addressOverLimit?
      declaration.repeatableScope address.path with
    | some overLimit => pure overLimit
    | none => throw (.incoherentRepeatableScope declaration.repeatableScope)
  match checked.placementAt? address with
  | some placement => pure placement.cell
  | none =>
      -- The over-repetition finding belongs to a stored row beyond capacity, so only the leading
      -- instantiated rows of the address count. A slot of a row the document does not instantiate,
      -- such as an unmatched side's key-only row or a child of one, reads clean empty even beyond
      -- capacity (parallel-child capture, `full` document, 2026-10-14).
      let instantiated := ((repeatableAncestorRowsFor declaration.repeatableScope address.path).takeWhile
        checked.hasRow).length
      pure ((checkAdmittedRawCell .empty).withOverRepetitionIf (overLimit &&
        model.addressOverLimit? (declaration.repeatableScope.take instantiated)
          (address.path.take instantiated) == some true))

/-- Query one model-legal instantiated address. Absence of a cell is empty, but absence of its
physical ancestor rows is an addressing failure. -/
def read (checked : CheckedDocument model) (address : CellAddr) :
    Except CheckedDocumentError CheckedCell := do
  checked.readValidatedAddress (← validateCellAddress model checked.hasRow address) address

/-- Read a declared slot even when its row is absent. The field-fill grid (2026-10-03) requires a
filter to read an absent declared cell as empty; this view leaves physical topology unchanged. -/
def readDeclared (checked : CheckedDocument model) (address : CellAddr) :
    Except CheckedDocumentError CheckedCell := do
  checked.readValidatedAddress (← validateCellAddressShape model address) address

/-- A virtual filter coordinate is empty, while a concrete coordinate keeps the supplied
phase/producer overlay. Address legality is checked before choosing either read view (KF528). -/
def filterReadWith (checked : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) (address : CellAddr) :
    Except CheckedDocumentError CheckedCell := do
  let declaration ← validateCellAddressShape model address
  if (repeatableAncestorRowsFor declaration.repeatableScope address.path).all checked.hasRow then
    read address
  else
    checked.readValidatedAddress declaration address

/-- The stored text placed at one address, read from the placement that owns it, so an overlaid
target reads its rendering; `none` where no placement or no text is placed. -/
def storedTextAt (checked : CheckedDocument model) (address : CellAddr) : Option String :=
  (checked.placementAt? address).bind (·.storedText)

/-- Select stored text through the declaration's complete scope, so validation and computation
read the same row-local spelling as their parsed-cell view. -/
def storedTextIn (checked : CheckedDocument model) (environment : Env)
    (field : FieldId) : Option String := do
  let declaration ← (model.lookupUniqueId field).toOption
  let path ← (environment.pathForScope declaration.repeatableScope).toOption
  checked.storedTextAt { field, path }

/-- Read one placed cell's **stored text**, for a Date declaring a partial precision.

The text is the one channel that carries every value such a declaration can hold: a *partially* known
Date, which denotes an interval and is placed as `Value.partialDate` with its spelling, and a fully known
one, placed as a temporal value. Reading the text therefore serves both, and what it denotes is left
entirely to the partial-Date classifier that owns it: this read reports presence, emptiness, an earlier
formal rejection, and over-repetition, and decides nothing about the text itself.

Refused for any other declaration, so a caller cannot reach a Number's or a full Date's text by a route
that skips that kind's own read.

Absence, present-emptiness, and a rejection stay distinguishable: absence carries `rawPresent := false`,
a present-but-empty text carries `true` with no parsed text, and a rejection carries its cause. -/
def readStoredText (checked : CheckedDocument model) (address : CellAddr) :
    Except CheckedDocumentError (CheckedCell String) := do
  let declaration ←
    validateCellAddress model checked.hasRow address
  if !declaration.mayStorePartialDateText then
    throw (.nonPartialDateField address)
  let cell ← checked.read address
  pure {
    rawPresent := cell.rawPresent
    parsed := if cell.parsed.isSome then checked.storedTextAt address else none
    findings := cell.findings }

/-- Read one checked Number input as a typed cell carrying the regime-selected text. Empty, invalid, and over-limit states retain their ordinary checked-cell structure; the text is never reconstructed from the parsed rational. -/
def readNumberFormalText (checked : CheckedDocument model)
    (address : CellAddr) :
    Except CheckedDocumentError (CheckedCell String) := do
  let declaration ← validateCellAddress model checked.hasRow address
  match declaration.policy.kind with
  | .number _ => pure ()
  | _ => throw (.nonNumericField address)
  let cell ← checked.read address
  let formalRead := (checked.placementAt? address).bind
      (fun placement => placement.numericFormalReadText)
  let textCell : CheckedCell String := {
    rawPresent := cell.rawPresent
    parsed := if cell.parsed.isSome then formalRead else none
    findings := cell.findings
  }
  pure textCell

/-- Observe the checked Number input through the regime-selected text required by `FieldValueAsString`. -/
def observeNumberFormalRead (checked : CheckedDocument model)
    (phase : Phase) (address : CellAddr) :
    Except CheckedDocumentError (CellObservation String) := do
  pure (observeCell phase (← checked.readNumberFormalText address))

/-- Existing nonrepeatable evaluators consume the same checked cells. Their checked plans cannot request repeatable fields; a forged request fails closed. -/
def flatContext (checked : CheckedDocument model) : FlatContext where
  storedText field := checked.storedTextAt { field, path := [] }
  read field :=
    match checked.read { field, path := [] } with
    | .ok cell => cell
    | .error _ => malformedCheckedCell

/-- Expose immutable topology with the checked document's current overlay to addressed guards. -/
def computationFillContext (checked : CheckedDocument model) : ComputationFillContext where
  document := checked.readDocument
  rowsPresent environment field :=
    let rows := do
      let declaration ← (model.lookupUniqueId field).toOption
      let path ← (environment.pathForScope declaration.repeatableScope).toOption
      pure (checked.read { field, path })
    match rows with
    | some (.error (.missingRow _)) => false
    | _ => true
  storedText := checked.storedTextIn
  numberText environment field := do
    let declaration ← (model.lookupUniqueId field).toOption
    let path ← (environment.pathForScope declaration.repeatableScope).toOption
    (← (checked.readNumberFormalText { field, path }).toOption).parsed
  read environment field :=
    let cell := do
      let declaration ← (model.lookupUniqueId field).toOption
      let path ← (environment.pathForScope declaration.repeatableScope).toOption
      (checked.read { field, path }).toOption
    cell.getD malformedCheckedCell

/-- Read a guard's cell and exact stored text at the same model-owned address. The document
already carries completed target placements (calendar review-control grid, 2026-10-04). -/
def computationContextAt (checked : CheckedDocument model) (environment : Env) : ScalarComputationContext where
  read := checked.computationFillContext.read environment
  storedText := checked.storedTextIn environment
  numberText := checked.computationFillContext.numberText environment
  row := environment
  world := some checked.world
  locale := some checked.locale
  addressed := some checked.computationFillContext

/-- The checked document's complete computation context from its ingestion world and locale. -/
def computationContext (checked : CheckedDocument model) : ScalarComputationContext :=
  { read := checked.flatContext.read, storedText := checked.flatContext.storedText,
    world := some checked.world, locale := some checked.locale,
    numberText := checked.computationFillContext.numberText []
    addressed := some checked.computationFillContext }

/-- Project ordinary nonrepeatable computation reads under one explicit world. Heterogeneous computation runs share this immutable source boundary before adding their typed dependency overlay. -/
def scalarComputationContext (checked : CheckedDocument model)
    (world : World) : ScalarComputationContext :=
  checked.computationContext.withWorld world

/-- The sole checked context for String computation. Ordinary leaves retain the exact checked document cell; Number leaves replace only their parsed payload with the already-selected formal-read text. Presence and formal poison are therefore unchanged for guards. -/
def stringComputationContext (checked : CheckedDocument model) :
    StringComputationContext :=
  { checked.computationContext with
    read := fun field =>
      match model.lookupUniqueId field with
      | .ok declaration =>
          match declaration.policy.kind with
          | .number _ =>
              match checked.readNumberFormalText { field, path := [] } with
              | .ok cell => {
                  rawPresent := cell.rawPresent
                  parsed := cell.parsed.map Value.str
                  findings := cell.findings
                }
              | .error _ => malformedCheckedCell
          | _ => checked.flatContext.read field
      | .error _ => malformedCheckedCell
  }

end CheckedDocument

end A12Kernel
