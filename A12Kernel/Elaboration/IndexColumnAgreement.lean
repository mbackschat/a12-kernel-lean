module

public import A12Kernel.Elaboration.CheckedIndexColumn
import all A12Kernel.Elaboration.CheckedDocument
import all A12Kernel.Elaboration.CheckedCellOverlay
import all A12Kernel.Elaboration.CheckedIndexPreliminaryCore
import all A12Kernel.Elaboration.CheckedIndexColumn
import all A12Kernel.Elaboration.CheckedRequired
import all A12Kernel.Elaboration.GroupPresenceInput

public section

/-! # Index columns read the index fields alone

A selected preliminary's defaults and findings, and the index column read through it, depend on a document
only through its source, its placements at index-field addresses and, for an index nominated in a
non-repeatable group, the cells below that group, which its generated check reads as the group's content
(`CheckedDocument.NominationsAgree`). A computation never writes an index field (spec/09 §1,
`MVK_ERROR_INDEX_AS_CALCULATED_FIELD`), so each step of a run that targets no field below such a group reads
the column its run's input holds. -/

namespace A12Kernel

private theorem thunk_pure_get (value : α) : (Thunk.pure value).get = value := rfl

/-- An address-preserving image of a document's own cells overlays every one of them. -/
private theorem overlayKept_image (image : CheckedCellPlacement → CheckedCellPlacement)
    (keeps : ∀ placement, (image placement).address = placement.address) (cells : List CheckedCellPlacement) :
    overlayKept [] (cells.map image) cells = [] := by
  unfold overlayKept
  rw [List.filter_eq_nil_iff]
  intro placement member
  have imaged : (cells.map image).any (·.address == placement.address) = true :=
    List.any_eq_true.mpr ⟨image placement, List.mem_map_of_mem member, by simp [keeps]⟩
  simp [imaged]

/-- A document overlaid with an address-preserving image of its own cells places that image. -/
private theorem find?_overlay_image (image : CheckedCellPlacement → CheckedCellPlacement)
    (keeps : ∀ placement, (image placement).address = placement.address)
    (cells : List CheckedCellPlacement) (address : CellAddr) :
    (overlayKept [] (cells.map image) cells ++ cells.map image).find? (·.address == address) =
      (cells.find? (·.address == address)).map image := by
  rw [overlayKept_image image keeps, List.nil_append, List.find?_map]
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

/-- Whether `placement`'s field lies below `groupPath`: the cells a generated check relative to that group
reads as its content. -/
@[expose] def FlatModel.placementUnder (model : FlatModel) (groupPath : GroupPath) (placement : CheckedCellPlacement) :
    Bool :=
  match model.lookupUniqueId placement.address.field with
  | .ok declaration => groupPath.isPrefixOf declaration.groupPath
  | .error _ => false

/-- Whether a non-repeatable nomination's generated check reads `field`: its key, or a field below its group.
A field the model does not declare counts, so a caller testing a target need not resolve it first. -/
@[expose] def FlatModel.underNonrepeatableNomination (model : FlatModel) (field : FieldId) : Bool :=
  model.nonrepeatableIndexFields.any fun nomination => nomination.2 == field ||
    match model.lookupUniqueId field with
    | .ok declaration => nomination.1.isPrefixOf declaration.groupPath
    | .error _ => true

/-- Two documents agreeing on every non-repeatable nomination's key, and on what the generated check of each
nomination whose key `selected` names reads: the cells below its group, in order. An unselected
nomination's findings are dropped from a selected preliminary, and whether its check fails depends on its
key's cells alone. -/
@[expose] def CheckedDocument.NominationsAgree (selected : FieldId → Bool) (first second : CheckedDocument model) :
    Prop :=
  first.AgreeOn (fun field => model.nonrepeatableIndexFields.any (·.2 == field)) second ∧
    ∀ nomination ∈ model.nonrepeatableIndexFields, selected nomination.2 = true →
      first.checkedCells.filter (model.placementUnder nomination.1) =
        second.checkedCells.filter (model.placementUnder nomination.1)

/-- Agreement on the nominations `selected` names holds for any narrower selection. -/
theorem CheckedDocument.NominationsAgree.mono {selected : FieldId → Bool} {first second : CheckedDocument model}
    (agree : first.NominationsAgree selected second) {narrower : FieldId → Bool}
    (within : ∀ field, narrower field = true → selected field = true) : first.NominationsAgree narrower second :=
  ⟨agree.1, fun nomination member chosen => agree.2 nomination member (within _ chosen)⟩

private theorem filterMap_congr_filter {p : α → Bool} {f : α → Option β} (vanishes : ∀ x, p x = false → f x = none)
    {xs ys : List α} (same : xs.filter p = ys.filter p) : xs.filterMap f = ys.filterMap f := by
  have through : ∀ zs : List α, zs.filterMap f = (zs.filter p).filterMap f := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z rest ih =>
        cases kept : p z with
        | true => simp [kept, List.filterMap_cons, ih]
        | false => simp [kept, vanishes z kept, ih]
  rw [through xs, through ys, same]

/-- A group's presence reads the document's cells only below the group. -/
private theorem groupPresenceInputFromSlice_under {model : FlatModel} (rows : List RowAddr) {cells cells' : List CheckedCellPlacement}
    (groupPath : GroupPath)
    (same : cells.filter (model.placementUnder groupPath) = cells'.filter (model.placementUnder groupPath))
    (environment : Env) (relevance : GroupRelevance) (structuralError : Bool) :
    model.groupPresenceInputFromSlice rows cells groupPath environment relevance structuralError =
      model.groupPresenceInputFromSlice rows cells' groupPath environment relevance structuralError := by
  unfold FlatModel.groupPresenceInputFromSlice
  split
  · rfl
  · split
    · rfl
    · dsimp only
      rw [filterMap_congr_filter (p := model.placementUnder groupPath) (fun placement outside => ?_) same]
      unfold FlatModel.placementUnder at outside
      split <;> simp_all

private theorem requiredGate_under {model : FlatModel} (relevance : ValidationRelevanceScope) (rows : List RowAddr)
    {cells cells' : List CheckedCellPlacement} (groupPath : GroupPath)
    (same : cells.filter (model.placementUnder groupPath) = cells'.filter (model.placementUnder groupPath)) :
    CheckedDocument.requiredGate model relevance rows cells groupPath =
      CheckedDocument.requiredGate model relevance rows cells' groupPath := by
  funext environment
  unfold CheckedDocument.requiredGate
  rw [groupPresenceInputFromSlice_under rows groupPath same]

/-- A requirement relative to a group reads its declaration's cells and the group's gate. -/
private theorem requiredEvaluationsWith_relative {first second : CheckedDocument model}
    (sameSource : first.source = second.source) (relevance : ValidationRelevanceScope)
    {gate gate' : GroupPath → Env → Except CheckedGroupPresenceError GroupPresenceState} (groupPath : GroupPath)
    (sameGate : gate groupPath = gate' groupPath) (declaration : FlatFieldDecl)
    (reads : ∀ path, first.read { field := declaration.id, path } = second.read { field := declaration.id, path }) :
    first.requiredEvaluationsWith relevance gate declaration (.relativeTo groupPath) =
      second.requiredEvaluationsWith relevance gate' declaration (.relativeTo groupPath) := by
  unfold CheckedDocument.requiredEvaluationsWith CheckedDocument.actualRowEnvironments
  simp only [sameSource, sameGate, reads]

/-- Whether a computation fails, and with which error, forgetting its value. -/
private abbrev shape (result : Except ε α) : Except ε Unit := (fun _ => ()) <$> result

private theorem shape_bind {x y : Except ε α} {f g : α → Except ε β} (same : shape x = shape y)
    (each : ∀ value, x = .ok value → y = .ok value → shape (f value) = shape (g value))
    (values : ∀ value value', x = .ok value → y = .ok value' → value = value') :
    shape (x >>= f) = shape (y >>= g) := by
  cases hx : x <;> cases hy : y <;> simp_all [shape, bind, Except.bind, Functor.map, Except.map]

private theorem bind_ok {x : Except ε α} {f : α → Except ε β} {value : β} (ran : (x >>= f) = .ok value) :
    ∃ first, x = .ok first ∧ f first = .ok value := by
  cases x with
  | error _ => cases ran
  | ok first => exact ⟨first, rfl, ran⟩

private theorem mapM_shape {F G : α → Except ε β} :
    ∀ {xs : List α}, (∀ x ∈ xs, shape (F x) = shape (G x)) → shape (xs.mapM F) = shape (xs.mapM G)
  | [], _ => rfl
  | x :: rest, same => by
      have head := same x (List.mem_cons_self ..)
      have tail := mapM_shape (xs := rest) fun other member => same other (List.mem_cons_of_mem _ member)
      rw [List.mapM_cons, List.mapM_cons]
      cases hx : F x <;> cases hy : G x <;> simp_all [shape, bind, Except.bind, Functor.map, Except.map] <;>
        cases hr : rest.mapM F <;> cases hr' : rest.mapM G <;> simp_all [Except.pure, pure]

private theorem mapM_ok_mem {F : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM F = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, F x = .ok y
  | [], ys, ran, y, member => by
      cases ran
      cases member
  | x :: rest, ys, ran, y, member => by
      rw [List.mapM_cons] at ran
      cases hx : F x <;> cases hr : rest.mapM F <;>
        simp only [hx, hr, bind, Except.bind, pure, Except.pure, reduceCtorEq, Except.ok.injEq] at ran
      subst ran
      rcases List.mem_cons.mp member with same | later
      · exact ⟨x, List.mem_cons_self .., same ▸ hx⟩
      · obtain ⟨other, inRest, found⟩ := mapM_ok_mem hr y later
        exact ⟨other, List.mem_cons_of_mem _ inRest, found⟩

/-- Whether a group's presence fails depends on its query alone. -/
private theorem groupPresenceInputFromSlice_shape {model : FlatModel} (rows : List RowAddr)
    (cells cells' : List CheckedCellPlacement) (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) :
    shape (model.groupPresenceInputFromSlice rows cells groupPath environment relevance structuralError) =
      shape (model.groupPresenceInputFromSlice rows cells' groupPath environment relevance structuralError) := by
  unfold FlatModel.groupPresenceInputFromSlice
  cases model.hasGroupPath groupPath <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals first | rfl | (split <;> rfl)

private theorem shape_gate {x y : Except ε α} {wrap : ε → ε'} {k k' : α → β} (same : shape x = shape y) :
    shape (x.mapError wrap >>= fun value => pure (k value)) = shape (y.mapError wrap >>= fun value => pure (k' value)) := by
  cases x <;> cases y <;> simp only [shape, Functor.map, Except.map, reduceCtorEq, Except.error.injEq] at same
  all_goals first | (subst same; rfl) | rfl

/-- Whether a requirement relative to a group fails depends on its declaration's cells alone. -/
private theorem requiredEvaluationsWith_shape {first second : CheckedDocument model}
    (sameSource : first.source = second.source) (relevance : ValidationRelevanceScope)
    {gate gate' : GroupPath → Env → Except CheckedGroupPresenceError GroupPresenceState} (groupPath : GroupPath)
    (sameGate : ∀ environment, shape (gate groupPath environment) = shape (gate' groupPath environment))
    (declaration : FlatFieldDecl)
    (reads : ∀ path, first.read { field := declaration.id, path } = second.read { field := declaration.id, path }) :
    shape (first.requiredEvaluationsWith relevance gate declaration (.relativeTo groupPath)) =
      shape (second.requiredEvaluationsWith relevance gate' declaration (.relativeTo groupPath)) := by
  unfold CheckedDocument.requiredEvaluationsWith CheckedDocument.actualRowEnvironments
  rw [sameSource]
  dsimp only
  have sameValue : ∀ {α} (x : Except CheckedRequiredError α) (value value' : α), x = .ok value → x = .ok value' →
      value = value' := fun x value value' found found' => by
    rw [found] at found'
    cases found'
    rfl
  split
  all_goals
    refine shape_bind rfl (fun environments _ _ => mapM_shape fun environment _ => ?_)
      (fun _ _ x y => sameValue _ _ _ x y)
    refine shape_bind rfl (fun path _ _ => ?_) (fun _ _ x y => sameValue _ _ _ x y)
    rw [reads]
    refine shape_bind rfl (fun cell _ _ => ?_) (fun _ _ x y => sameValue _ _ _ x y)
    exact shape_gate (sameGate environment)

/-- A requirement's evaluations sit at its declaration's addresses. -/
private theorem requiredEvaluationsWith_fields {checked : CheckedDocument model} {relevance : ValidationRelevanceScope}
    {gate : GroupPath → Env → Except CheckedGroupPresenceError GroupPresenceState} {declaration : FlatFieldDecl}
    {requirement : RequirednessScope} {evaluations : List RequiredEvaluation}
    (ran : checked.requiredEvaluationsWith relevance gate declaration requirement = .ok evaluations) :
    ∀ evaluation ∈ evaluations, evaluation.address.field = declaration.id := by
  unfold CheckedDocument.requiredEvaluationsWith at ran
  dsimp only at ran
  intro evaluation member
  split at ran
  all_goals
    obtain ⟨environments, _, ran⟩ := bind_ok ran
    obtain ⟨environment, _, found⟩ := mapM_ok_mem ran evaluation member
    obtain ⟨path, _, found⟩ := bind_ok found
    obtain ⟨cell, _, found⟩ := bind_ok found
    cases requirement with
    | absolute =>
        cases found
        rfl
    | relativeTo groupPath =>
        obtain ⟨state, _, found⟩ := bind_ok found
        cases found
        rfl

private theorem flatMapM_map_filter (f : α → Except ε (List β)) (p : β → Bool) :
    ∀ xs : List α, (·.filter p) <$> xs.flatMapM f = xs.flatMapM fun x => (·.filter p) <$> f x
  | [] => rfl
  | x :: rest => by
      rw [List.flatMapM_cons, List.flatMapM_cons, ← flatMapM_map_filter f p rest]
      cases f x <;> cases rest.flatMapM f <;>
        simp [bind, Except.bind, Functor.map, Except.map, pure, Except.pure, List.filter_append]

private theorem flatMapM_congr {f g : α → Except ε (List β)} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMapM f = xs.flatMapM g
  | [], _ => rfl
  | x :: rest, same => by
      rw [List.flatMapM_cons, List.flatMapM_cons, same x (List.mem_cons_self ..),
        flatMapM_congr fun other member => same other (List.mem_cons_of_mem _ member)]

/-- Two documents agreeing on their non-repeatable nominations derive the same findings for those whose keys
`selected` names, and fail alike. -/
private theorem nonrepeatableIndexFindings_agree {first second : CheckedDocument model}
    (sameSource : first.source = second.source)
    (reads : ∀ address : CellAddr, model.nonrepeatableIndexFields.any (·.2 == address.field) = true →
      first.read address = second.read address)
    (relevance : ValidationRelevanceScope) (rows : List RowAddr) {cells cells' : List CheckedCellPlacement}
    (selected : FieldId → Bool)
    (same : ∀ nomination ∈ model.nonrepeatableIndexFields, selected nomination.2 = true →
      cells.filter (model.placementUnder nomination.1) = cells'.filter (model.placementUnder nomination.1)) :
    (·.filter (selected ·.address.field)) <$> first.nonrepeatableIndexFindings relevance rows cells =
      (·.filter (selected ·.address.field)) <$> second.nonrepeatableIndexFindings relevance rows cells' := by
  unfold CheckedDocument.nonrepeatableIndexFindings
  rw [flatMapM_map_filter, flatMapM_map_filter]
  apply flatMapM_congr
  rintro ⟨groupPath, field⟩ member
  have nominated := (List.mem_filter.mp member).1
  cases found : model.lookupUniqueId field with
  | error _ => simp [Except.mapError, bind, Except.bind, found, Functor.map, Except.map]
  | ok declaration =>
      have keyed : declaration.id = field := lookupUniqueId_id found
      have keyReads := fun path => reads { field := declaration.id, path }
        (List.any_eq_true.mpr ⟨_, nominated, by simp [keyed]⟩)
      simp only [Except.mapError, bind, Except.bind, found]
      unfold CheckedDocument.requiredEvaluationsFor
      cases chosen : selected field with
      | true =>
          rw [requiredEvaluationsWith_relative sameSource relevance groupPath
            (requiredGate_under relevance rows groupPath (same _ nominated chosen)) declaration keyReads]
      | false =>
          -- An unselected nomination's findings all sit at its key, so only whether its check fails survives.
          have dropped : ∀ (checked : CheckedDocument model) (cells : List CheckedCellPlacement) evaluations,
              checked.requiredEvaluationsWith relevance (CheckedDocument.requiredGate model relevance rows cells)
                declaration (.relativeTo groupPath) = .ok evaluations →
              (((RequiredEvaluation.mandatoryAddresses evaluations).map fun address =>
                ({ address, kind := .mandatory } : IndexPreliminaryFinding)).filter (selected ·.address.field)) = [] := by
            intro checked cells evaluations ran
            rw [List.filter_eq_nil_iff]
            intro finding member
            simp only [List.mem_map, RequiredEvaluation.mandatoryAddresses, List.mem_filterMap] at member
            obtain ⟨address, ⟨evaluation, inEvaluations, picked⟩, rfl⟩ := member
            split at picked
            · cases picked
              rw [requiredEvaluationsWith_fields ran evaluation inEvaluations, keyed, chosen]
              decide
            · cases picked
          have shaped := requiredEvaluationsWith_shape sameSource relevance groupPath
            (gate := CheckedDocument.requiredGate model relevance rows cells)
            (gate' := CheckedDocument.requiredGate model relevance rows cells')
            (fun environment => by
              unfold CheckedDocument.requiredGate
              have := groupPresenceInputFromSlice_shape rows cells cells' groupPath environment
                (relevance.groupRelevance model groupPath environment) false (model := model)
              cases h : model.groupPresenceInputFromSlice rows cells groupPath environment
                  (relevance.groupRelevance model groupPath environment) false <;>
                cases h' : model.groupPresenceInputFromSlice rows cells' groupPath environment
                  (relevance.groupRelevance model groupPath environment) false <;>
                simp_all [shape, Functor.map, Except.map])
            declaration keyReads
          cases hr : first.requiredEvaluationsWith relevance (CheckedDocument.requiredGate model relevance rows cells)
              declaration (.relativeTo groupPath) with
          | error failure =>
              cases hr' : second.requiredEvaluationsWith relevance
                  (CheckedDocument.requiredGate model relevance rows cells') declaration (.relativeTo groupPath) with
              | error failure' =>
                  rw [hr, hr'] at shaped
                  simp only [shape, Functor.map, Except.map, Except.error.injEq] at shaped
                  subst shaped
                  rfl
              | ok _ =>
                  rw [hr, hr'] at shaped
                  simp [shape, Functor.map, Except.map] at shaped
          | ok evaluations =>
              cases hr' : second.requiredEvaluationsWith relevance
                  (CheckedDocument.requiredGate model relevance rows cells') declaration (.relativeTo groupPath) with
              | error _ =>
                  rw [hr, hr'] at shaped
                  simp [shape, Functor.map, Except.map] at shaped
              | ok evaluations' =>
                  dsimp only [Functor.map, Except.map, pure, Except.pure]
                  rw [dropped first cells evaluations hr, dropped second cells' evaluations' hr']

/-- A finding a selected preliminary keeps: its key selected and no S-value staged at its address. Staging
reads a finding's own address, so the findings at unselected keys never decide one at a selected key. -/
private theorem filter_staged (selected : FieldId → Bool)
    (stage : IndexPreliminaryFinding → Option CheckedIndexDefault)
    (keeps : ∀ finding staged, stage finding = some staged → staged.address = finding.address)
    (findings : List IndexPreliminaryFinding) :
    findings.filter (fun finding => selected finding.address.field &&
        !(findings.filterMap stage).any (·.address == finding.address)) =
      (findings.filter (selected ·.address.field)).filter fun finding =>
        !((findings.filter (selected ·.address.field)).filterMap stage).any (·.address == finding.address) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro finding _
  cases chosen : selected finding.address.field with
  | false => simp
  | true =>
      simp only [Bool.true_and, Bool.and_true]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_filterMap, List.mem_filter, beq_iff_eq]
      constructor
      · rintro ⟨staged, ⟨other, member, found⟩, same⟩
        have := keeps other staged found
        exact ⟨staged, ⟨other, ⟨member, by rw [← this, same, chosen]⟩, found⟩, same⟩
      · rintro ⟨staged, ⟨other, ⟨member, _⟩, found⟩, same⟩
        exact ⟨staged, ⟨other, member, found⟩, same⟩

/-- `withoutIndexFindings`' image of one cell: its generated index findings removed. -/
private def cleanedPlacement (placement : CheckedCellPlacement) : CheckedCellPlacement :=
  { placement with cell := { placement.cell with findings := placement.cell.findings.filter fun cause =>
    !([IndexPreliminaryKind.mandatory, .unique].any (·.cause == cause)) } }

private theorem withoutIndexFindings_cells (checked : CheckedDocument model) :
    checked.withoutIndexFindings.checkedCells = checked.checkedCells.map cleanedPlacement := by
  unfold CheckedDocument.withoutIndexFindings
  simp only [CheckedDocument.withFullValidationOccupancy, CheckedDocument.withCellIndex,
    CheckedDocument.overlayCells, CheckedDocument.replacingCells, CheckedDocument.checkedCells, thunk_pure_get]
  exact (congrArg (· ++ _) (overlayKept_image cleanedPlacement (fun _ => rfl) _)).trans (List.nil_append _)

/-- `withoutIndexFindings` keeps a document's cells below a group as they agree with another's there. -/
private theorem withoutIndexFindings_filter {first second : CheckedDocument model} (groupPath : GroupPath)
    (same : first.checkedCells.filter (model.placementUnder groupPath) =
      second.checkedCells.filter (model.placementUnder groupPath)) :
    first.withoutIndexFindings.checkedCells.filter (model.placementUnder groupPath) =
      second.withoutIndexFindings.checkedCells.filter (model.placementUnder groupPath) := by
  have under : ∀ cells : List CheckedCellPlacement, (cells.map cleanedPlacement).filter
      (model.placementUnder groupPath) = (cells.filter (model.placementUnder groupPath)).map cleanedPlacement := by
    intro cells
    rw [List.filter_map]
    rfl
  rw [withoutIndexFindings_cells, withoutIndexFindings_cells, under, under, same]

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

/-- Documents agreeing on the repeatable index fields and on the non-repeatable nominations whose keys `fields`
names derive agreeing selected preliminaries. -/
theorem CheckedDocument.AgreeOn.applySelectedFullIndexPreliminary {first second : CheckedDocument model}
    (agree : first.AgreeOn model.repeatableIndexField second) {fields : List FieldId}
    (nominations : first.NominationsAgree fields.contains second) :
    CheckedIndexPreliminary.ResultAgree model.repeatableIndexField
      (first.applySelectedFullIndexPreliminary fields) (second.applySelectedFullIndexPreliminary fields) := by
  have cleaned := agree.withoutIndexFindings
  have keys := nominations.1.withoutIndexFindings
  have owned : ∀ group ∈ model.repeatableGroups.filter (fun group => group.indexField.any fields.contains),
      group ∈ model.repeatableGroups := fun group member => (List.mem_filter.mp member).1
  have nonrepeatable := nonrepeatableIndexFindings_agree (first := first.withoutIndexFindings)
    (second := second.withoutIndexFindings) cleaned.1 (fun address shown => keys.read address shown) .full
    first.withoutIndexFindings.source.instantiatedRows fields.contains
    (fun nomination member chosen => withoutIndexFindings_filter nomination.1 (nominations.2 nomination member chosen))
  have stagedAt : ∀ (finding : IndexPreliminaryFinding) (staged : CheckedIndexDefault),
      ((model.lookupUniqueId finding.address.field).toOption.bind fun declaration =>
        declaration.indexDefaultStored?.bind fun stored =>
          some ({ address := finding.address, stored } : CheckedIndexDefault)) = some staged →
      staged.address = finding.address := by
    intro finding staged found
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
    obtain ⟨_, _, _, _, rfl⟩ := found
    rfl
  unfold CheckedDocument.applySelectedFullIndexPreliminary CheckedDocument.applyIndexPreliminaryForGroups
    CheckedDocument.indexPreliminaryStage CheckedDocument.IndexPreliminaryStage.finish
  dsimp only
  rw [cleaned.1] at nonrepeatable ⊢
  rw [cleaned.indexDefaults model.repeatableGroups (fun _ member => member)]
  generalize first.withoutIndexFindings.nonrepeatableIndexFindings _ _ _ _ = found at nonrepeatable ⊢
  generalize second.withoutIndexFindings.nonrepeatableIndexFindings _ _ _ _ = found' at nonrepeatable ⊢
  cases found <;> cases found' <;> simp only [Functor.map, Except.map, reduceCtorEq, Except.error.injEq,
    Except.ok.injEq] at nonrepeatable
  · subst nonrepeatable
    rfl
  · rename_i findings findings'
    simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [cleaned.indexFindings _ (fun _ => false) .full _ owned]
    split
    · rfl
    · simp only [CheckedIndexPreliminary.ResultAgree, CheckedIndexPreliminary.AgreeOn]
      refine ⟨cleaned, trivial, ?_⟩
      rw [filter_staged _ _ stagedAt findings, filter_staged _ _ stagedAt findings', nonrepeatable]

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
