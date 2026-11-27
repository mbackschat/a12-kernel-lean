module

public import A12Kernel.Elaboration.CheckedIndexColumn
import all A12Kernel.Elaboration.CheckedDocument
import all A12Kernel.Elaboration.CheckedCellOverlay
import all A12Kernel.Elaboration.CheckedIndexPreliminaryCore
import all A12Kernel.Elaboration.CheckedIndexColumn

public section

/-! # Index columns read the index fields alone

A selected preliminary's defaults and findings, and the index column read through it, depend on a document
only through its source and its placements at index-field addresses, provided the model nominates no index
field in a non-repeatable group: such a nomination's findings read the nominating group's other content, and
the hypothesis excludes those models wholesale. A
computation never writes an index field (spec/09 §1, `MVK_ERROR_INDEX_AS_CALCULATED_FIELD`), so each step of a
run reads the column its run's input holds. -/

namespace A12Kernel

private theorem thunk_pure_get (value : α) : (Thunk.pure value).get = value := rfl

/-- A document overlaid with an address-preserving image of its own cells places that image. -/
private theorem find?_overlay_image (image : CheckedCellPlacement → CheckedCellPlacement)
    (keeps : ∀ placement, (image placement).address = placement.address)
    (cells : List CheckedCellPlacement) (address : CellAddr) :
    (overlayKept [] (cells.map image) cells ++ cells.map image).find? (·.address == address) =
      (cells.find? (·.address == address)).map image := by
  have dropped : overlayKept [] (cells.map image) cells = [] := by
    unfold overlayKept
    rw [List.filter_eq_nil_iff]
    intro placement member
    have imaged : (cells.map image).any (·.address == placement.address) = true :=
      List.any_eq_true.mpr ⟨image placement, List.mem_map_of_mem member, by simp [keeps]⟩
    simp [imaged]
  rw [dropped, List.nil_append, List.find?_map]
  simp [Function.comp_def, keeps]

/-- Two views of one source placing the same cells at every address of a field `visible` selects. -/
@[expose] def CheckedDocument.AgreeOn (visible : FieldId → Bool) (first second : CheckedDocument model) : Prop :=
  first.source = second.source ∧
    ∀ address, visible address.field = true → first.placementAt? address = second.placementAt? address

namespace CheckedDocument.AgreeOn

variable {visible : FieldId → Bool} {first second : CheckedDocument model}

/-- Agreement on the fields `visible` selects holds on any narrower selection. -/
theorem mono (agree : AgreeOn visible first second) {narrower : FieldId → Bool}
    (within : ∀ field, narrower field = true → visible field = true) : AgreeOn narrower first second :=
  ⟨agree.1, fun address shown => agree.2 address (within _ shown)⟩

theorem hasRow (agree : AgreeOn visible first second) : first.hasRow = second.hasRow := by
  funext row
  simp only [CheckedDocument.hasRow, agree.1]

theorem read (agree : AgreeOn visible first second) (address : CellAddr)
    (shown : visible address.field = true) : first.read address = second.read address := by
  simp only [CheckedDocument.read, CheckedDocument.readValidatedAddress, agree.hasRow, agree.2 address shown]

theorem storedTextAt (agree : AgreeOn visible first second) (address : CellAddr)
    (shown : visible address.field = true) : first.storedTextAt address = second.storedTextAt address := by
  simp only [CheckedDocument.storedTextAt, agree.2 address shown]

theorem withoutIndexFindings (agree : AgreeOn visible first second) :
    AgreeOn visible first.withoutIndexFindings second.withoutIndexFindings := by
  refine ⟨agree.1, fun address shown => ?_⟩
  have placed := agree.2 address shown
  unfold CheckedDocument.placementAt? at placed ⊢
  unfold CheckedDocument.withoutIndexFindings
  simp only [CheckedDocument.withFullValidationOccupancy, CheckedDocument.withCellIndex,
    CheckedDocument.overlayCells, CheckedDocument.replacingCells, CheckedDocument.checkedCells, thunk_pure_get]
  simp (disch := intro _; rfl) only [find?_overlay_image]
  simp only [CheckedDocument.checkedCells] at placed
  rw [placed]

end CheckedDocument.AgreeOn

/-- An overlay agrees with its document on every field it neither hides nor places. -/
theorem CheckedDocument.agreeOn_overlayCells (checked : CheckedDocument model) (visible : FieldId → Bool)
    (hidden : List FieldId) (placements : List CheckedCellPlacement)
    (unhidden : ∀ field ∈ hidden, visible field = false)
    (unplaced : ∀ placement ∈ placements, visible placement.address.field = false) :
    checked.AgreeOn visible (checked.overlayCells hidden placements) := by
  refine ⟨rfl, fun address shown => ?_⟩
  unfold CheckedDocument.placementAt? CheckedDocument.overlayCells CheckedDocument.replacingCells
  simp only [CheckedDocument.checkedCells, thunk_pure_get]
  have absent : placements.find? (·.address == address) = none := by
    rw [List.find?_eq_none]
    intro placement member same
    have invisible := unplaced placement member
    rw [beq_iff_eq.mp same, shown] at invisible
    cases invisible
  rw [List.find?_append, absent, Option.or_none]
  unfold overlayKept
  rw [List.find?_filter]
  congr 1
  funext placement
  by_cases same : placement.address = address
  · subst same
    have notHidden : placement.address.field ∉ hidden := fun member => by
      have := unhidden _ member
      rw [shown] at this
      cases this
    have notPlaced : ∀ other ∈ placements, other.address ≠ placement.address := fun other member placed => by
      have := unplaced other member
      rw [placed, shown] at this
      cases this
    simpa [notHidden] using notPlaced
  · simp [same]

/-- The repeatable groups' index fields, whose cells a selected preliminary and its columns read. -/
@[expose] def FlatModel.repeatableIndexField (model : FlatModel) (field : FieldId) : Bool :=
  model.repeatableGroups.any (·.indexField == some field)

private theorem lookupUniqueId_id {model : FlatModel} {id : FieldId} {declaration : FlatFieldDecl}
    (found : model.lookupUniqueId id = .ok declaration) : declaration.id = id := by
  unfold FlatModel.lookupUniqueId at found
  split at found
  case h_1 => simp at found
  case h_2 filtered =>
    have member : declaration ∈ model.fields.filter (fun d => d.id == id) := by
      simp_all
    simpa using (List.mem_filter.mp member).2
  case h_3 => simp at found

namespace CheckedDocument.AgreeOn

variable {first second : CheckedDocument model}

private theorem indexDefaultsForGroup (agree : AgreeOn model.repeatableIndexField first second)
    (group : RepeatableGroupDecl) (owned : group ∈ model.repeatableGroups) (accepts : CheckedCell → Bool) :
    first.indexDefaultsForGroup group accepts = second.indexDefaultsForGroup group accepts := by
  unfold CheckedDocument.indexDefaultsForGroup CheckedDocument.indexDefaultsAmong
  split
  · rfl
  · rename_i field indexed
    split
    · rfl
    · rename_i declaration found
      split
      · rfl
      · rw [agree.1]
        congr 1
        funext rows
        split
        · rename_i row
          have shown : model.repeatableIndexField declaration.id = true := by
            rw [lookupUniqueId_id found]
            exact List.any_eq_true.mpr ⟨group, owned, by simp [indexed]⟩
          dsimp only
          rw [agree.read { field := declaration.id, path := row.path } shown]
        · rfl

private theorem indexDefaults (agree : AgreeOn model.repeatableIndexField first second) :
    ∀ groups, (∀ group ∈ groups, group ∈ model.repeatableGroups) →
      first.indexDefaults groups = second.indexDefaults groups
  | [], _ => rfl
  | group :: groups, owned => by
      unfold CheckedDocument.indexDefaults
      rw [indexDefaultsForGroup agree group (owned group (List.mem_cons_self ..)),
        indexDefaults agree groups fun other member => owned other (List.mem_cons_of_mem _ member)]

private theorem storedAt? (agree : AgreeOn model.repeatableIndexField first second)
    (defaulted : PreliminaryTables) (address : CellAddr) (shown : model.repeatableIndexField address.field = true) :
    A12Kernel.storedAt? first defaulted address = A12Kernel.storedAt? second defaulted address := by
  unfold A12Kernel.storedAt?
  rw [agree.storedTextAt address shown, agree.1]

private theorem indexComponentAt (agree : AgreeOn model.repeatableIndexField first second)
    (defaulted : PreliminaryTables) (declaration : FlatFieldDecl) (address : CellAddr)
    (shown : model.repeatableIndexField address.field = true) :
    first.indexComponentAt defaulted declaration address = second.indexComponentAt defaulted declaration address := by
  unfold CheckedDocument.indexComponentAt
  simp only [agree.read address shown, agree.storedAt? defaulted address shown]

private theorem indexCandidates (agree : AgreeOn model.repeatableIndexField first second)
    (group : RepeatableGroupDecl) (defaulted : PreliminaryTables) (silentlyUnavailable : CellAddr → Bool)
    (declaration : FlatFieldDecl) (relevance : ValidationRelevanceScope)
    (shown : model.repeatableIndexField declaration.id = true) :
    first.indexCandidates group defaulted silentlyUnavailable declaration relevance =
      second.indexCandidates group defaulted silentlyUnavailable declaration relevance := by
  unfold CheckedDocument.indexCandidates
  rw [agree.1]
  congr 1
  funext row
  dsimp only
  rw [agree.indexComponentAt defaulted declaration _ shown]

private theorem indexFindings (agree : AgreeOn model.repeatableIndexField first second)
    (defaulted : PreliminaryTables) (silentlyUnavailable : CellAddr → Bool) (relevance : ValidationRelevanceScope) :
    ∀ groups, (∀ group ∈ groups, group ∈ model.repeatableGroups) →
      first.indexFindings defaulted silentlyUnavailable relevance groups =
        second.indexFindings defaulted silentlyUnavailable relevance groups
  | [], _ => rfl
  | group :: groups, owned => by
      have rest := indexFindings agree defaulted silentlyUnavailable relevance groups
        fun other member => owned other (List.mem_cons_of_mem _ member)
      unfold CheckedDocument.indexFindings
      rw [rest]
      cases indexed : group.indexField with
      | none => rfl
      | some field =>
          cases found : model.lookupUniqueId field with
          | error _ => simp [found, Except.mapError, bind, Except.bind]
          | ok declaration =>
              have shown : model.repeatableIndexField declaration.id = true := by
                rw [lookupUniqueId_id found]
                exact List.any_eq_true.mpr ⟨group, owned group (List.mem_cons_self ..), by simp [indexed]⟩
              simp only [bind, Except.bind, Except.mapError, found,
                agree.indexCandidates group defaulted silentlyUnavailable declaration relevance shown]

end CheckedDocument.AgreeOn

private theorem nonrepeatableIndexFindings_empty (checked : CheckedDocument model)
    (nominated : model.nonrepeatableIndexFields = []) (relevance : ValidationRelevanceScope) (rows : List RowAddr)
    (cells : List CheckedCellPlacement) (selected : FieldId → Bool) :
    checked.nonrepeatableIndexFindings relevance rows cells selected = pure [] := by
  unfold CheckedDocument.nonrepeatableIndexFindings
  rw [nominated]
  rfl

/-- Two preliminaries staging the same defaults and findings over bases agreeing on `visible`. -/
@[expose] def CheckedIndexPreliminary.AgreeOn (visible : FieldId → Bool) (first second : CheckedIndexPreliminary model) :
    Prop :=
  first.base.AgreeOn visible second.base ∧ first.defaulted = second.defaulted ∧ first.findings = second.findings

/-- Two derivations agreeing: both fail alike, or both succeed with agreeing preliminaries. -/
@[expose] def CheckedIndexPreliminary.ResultAgree (visible : FieldId → Bool)
    (first second : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)) : Prop :=
  match first, second with
  | .ok first, .ok second => first.AgreeOn visible second
  | .error first, .error second => first = second
  | _, _ => False

/-- Documents agreeing on the repeatable index fields derive agreeing selected preliminaries, when the model
nominates no index field in a non-repeatable group: that check reads the nominating group's other content. -/
theorem CheckedDocument.AgreeOn.applySelectedFullIndexPreliminary {first second : CheckedDocument model}
    (agree : first.AgreeOn model.repeatableIndexField second) (nominated : model.nonrepeatableIndexFields = [])
    (fields : List FieldId) :
    CheckedIndexPreliminary.ResultAgree model.repeatableIndexField
      (first.applySelectedFullIndexPreliminary fields) (second.applySelectedFullIndexPreliminary fields) := by
  have cleaned := agree.withoutIndexFindings
  have owned : ∀ group ∈ model.repeatableGroups.filter (fun group => group.indexField.any fields.contains),
      group ∈ model.repeatableGroups := fun group member => (List.mem_filter.mp member).1
  unfold CheckedDocument.applySelectedFullIndexPreliminary CheckedDocument.applyIndexPreliminaryForGroups
    CheckedDocument.indexPreliminaryStage CheckedDocument.IndexPreliminaryStage.finish
  simp only [nonrepeatableIndexFindings_empty _ nominated]
  rw [cleaned.indexDefaults model.repeatableGroups (fun _ member => member)]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [cleaned.indexFindings _ (fun _ => false) .full _ owned]
  split <;> simp_all [CheckedIndexPreliminary.ResultAgree, CheckedIndexPreliminary.AgreeOn]

namespace CheckedIndexPreliminary.AgreeOn

variable {first second : CheckedIndexPreliminary model}

private theorem readAuthoredValidation (agree : first.AgreeOn model.repeatableIndexField second) (address : CellAddr)
    (shown : model.repeatableIndexField address.field = true) :
    first.readAuthoredValidation address = second.readAuthoredValidation address := by
  simp only [CheckedIndexPreliminary.readAuthoredValidation, CheckedIndexPreliminary.readPreparedCell,
    CheckedIndexPreliminary.annotateCell, CheckedIndexPreliminary.stagedCell, CheckedIndexPreliminary.findingAt?,
    agree.1.read address shown, agree.2.1, agree.2.2]

/-- Agreeing preliminaries read a repeatable index field's prepared cells alike. -/
theorem readComputation (agree : first.AgreeOn model.repeatableIndexField second) (address : CellAddr)
    (shown : model.repeatableIndexField address.field = true) :
    first.readComputation address = second.readComputation address := by
  simp only [CheckedIndexPreliminary.readComputation, CheckedIndexPreliminary.readPreparedCell,
    CheckedIndexPreliminary.annotateCell, CheckedIndexPreliminary.stagedCell, CheckedIndexPreliminary.findingAt?,
    agree.1.read address shown, agree.2.1, agree.2.2]

private theorem storedAt? (agree : first.AgreeOn model.repeatableIndexField second) (address : CellAddr)
    (shown : model.repeatableIndexField address.field = true) :
    first.storedAt? address = second.storedAt? address := by
  simp only [CheckedIndexPreliminary.storedAt?, CheckedIndexPreliminary.defaultStoredAt?, agree.2.1,
    agree.1.storedTextAt address shown, agree.1.1]

private theorem addIndexCell (agree : first.AgreeOn model.repeatableIndexField second) (declaration : FlatFieldDecl)
    (scope : List RepeatableLevel) (path : List Nat) (state : IndexColumnState)
    (shown : model.repeatableIndexField declaration.id = true) :
    first.addIndexCell declaration scope path state = second.addIndexCell declaration scope path state := by
  unfold CheckedIndexPreliminary.addIndexCell CheckedIndexPreliminary.indexKey?
  simp only [agree.readAuthoredValidation { field := declaration.id, path } shown,
    agree.storedAt? { field := declaration.id, path } shown, CheckedIndexPreliminary.findingKindAt?,
    CheckedIndexPreliminary.findingAt?, agree.2.2]

private theorem scanIndexRows (agree : first.AgreeOn model.repeatableIndexField second) (groupPath : GroupPath)
    (declaration : FlatFieldDecl) (scope : List RepeatableLevel)
    (shown : model.repeatableIndexField declaration.id = true) :
    ∀ rows state, first.scanIndexRows groupPath declaration scope rows state =
      second.scanIndexRows groupPath declaration scope rows state
  | [], _ => rfl
  | row :: rows, state => by
      unfold CheckedIndexPreliminary.scanIndexRows
      simp only [agree.addIndexCell declaration scope _ state shown,
        scanIndexRows agree groupPath declaration scope shown rows]

/-- Agreeing preliminaries resolve the same column of a group whose index field is a repeatable group's. -/
theorem resolveIndexColumnAt (agree : first.AgreeOn model.repeatableIndexField second) (group : SemanticIndexGroup)
    (pathFor : List RepeatableLevel → Except EnvBindingError (List Nat)) (includeAddress : CellAddr → Bool)
    (shown : ∀ field, group.indexField = some field → model.repeatableIndexField field = true) :
    first.resolveIndexColumnAt group pathFor includeAddress =
      second.resolveIndexColumnAt group pathFor includeAddress := by
  unfold CheckedIndexPreliminary.resolveIndexColumnAt
  rw [agree.1.1]
  have scan : ∀ declaration, group.indexField = some declaration.id → ∀ path scope rows state,
      first.scanIndexRows path declaration scope rows state = second.scanIndexRows path declaration scope rows state :=
    fun declaration declared path scope => agree.scanIndexRows path declaration scope (shown _ declared)
  have add : ∀ declaration, group.indexField = some declaration.id → ∀ scope path state,
      first.addIndexCell declaration scope path state = second.addIndexCell declaration scope path state :=
    fun declaration declared scope path state => agree.addIndexCell declaration scope path state (shown _ declared)
  simp (config := { contextual := true }) only [scan, add]

/-- `resolveIndexColumnAt` under the reading row's enclosing coordinates. -/
theorem resolveIndexColumn (agree : first.AgreeOn model.repeatableIndexField second) (group : SemanticIndexGroup)
    (outer : Env) (includeAddress : CellAddr → Bool)
    (shown : ∀ field, group.indexField = some field → model.repeatableIndexField field = true) :
    first.resolveIndexColumn group outer includeAddress = second.resolveIndexColumn group outer includeAddress :=
  agree.resolveIndexColumnAt group _ includeAddress shown

end CheckedIndexPreliminary.AgreeOn

end A12Kernel
