module

public import A12Kernel.Elaboration.SemanticIndex
public import A12Kernel.Elaboration.IndexColumnAgreement
import all A12Kernel.Elaboration.CheckedIndexColumn

public section

/-! # A document's keyed-read preliminaries

The selected preliminaries a document's keyed reads use, derived once per document, and the column
lookups those reads make, each answered from one column per index group, enclosing row and target. -/

namespace A12Kernel

/-- A keyed read's column lookup for `source` under `outer`, over the selected preliminary of its index
field: what `CheckedSemanticIndexSource.observeDocument` reads a key through. -/
@[expose] def CheckedSemanticIndexSource.keyedLookup (source : CheckedSemanticIndexSource model)
    (preliminary : CheckedIndexPreliminary model) (outer : Env) :
    Except SemanticIndexContextError SemanticIndexLookup :=
  (source.resolvePreliminaryColumn preliminary outer).map (·.lookupView)

theorem CheckedSemanticIndexSource.keyedLookup_eq (source : CheckedSemanticIndexSource model)
    (preliminary : CheckedIndexPreliminary model) (outer : Env) :
    source.keyedLookup preliminary outer = (source.resolvePreliminaryColumn preliminary outer).map (·.lookupView) :=
  rfl

/-- A document's selected full-call preliminaries, `applySelectedFullIndexPreliminary` of one field, for its
keyed reads. Each read derived its own over the whole document, so a rule reading a key per row grew with
the document's rows squared, and with that derivation's own scans cubed (scaling guard `selected`,
2026-11-16). `of` derives one per declared index field on first use, and its equation field ties every answer to the
per-read derivation.

`keyed` answers a keyed read's column lookup where it holds one: rebuilding and projecting the column per
read made a rule reading a key per row of one parent grow with that parent's rows cubed (2026-11-17).
Its soundness field ties each answer to the lookup derived per read; `none` leaves the read to derive it. -/
structure SelectedIndexPreliminaries (checked : CheckedDocument model) where
  get : FieldId → Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)
  get_eq : get = fun field => checked.applySelectedFullIndexPreliminary [field]
  keyed : CheckedSemanticIndexSource model → Env →
    Option (Except SemanticIndexContextError SemanticIndexLookup) := fun _ _ => none
  keyed_sound : ∀ source outer lookup, keyed source outer = some lookup → ∀ preliminary,
    checked.applySelectedFullIndexPreliminary [source.indexDeclaration.id] = .ok preliminary →
      lookup = source.keyedLookup preliminary outer := by
    intro _ _ _ answered; cases answered
  /-- A repeatable group's index field's preliminary derived once from a document agreeing with this one on
  every repeatable index field, such as the input of a computation run whose steps each read their own
  view: derived per step, each keyed read of a run cost the whole document (scaling guard, 2026-11-17). -/
  agreeing : FieldId → Option (Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)) :=
    fun _ => none
  agreeing_sound : ∀ field result, agreeing field = some result → model.repeatableIndexField field = true ∧
      CheckedIndexPreliminary.ResultAgree model.repeatableIndexField result
        (checked.applySelectedFullIndexPreliminary [field]) := by
    intro _ _ answered; cases answered

/-- The selected preliminaries derived per read, for a caller holding no document-wide set. -/
def SelectedIndexPreliminaries.direct (checked : CheckedDocument model) : SelectedIndexPreliminaries checked :=
  { get := fun field => checked.applySelectedFullIndexPreliminary [field], get_eq := rfl }

section Projection

/-- An entry's own bindings decide every level they bind, whatever `outer` adds. -/
private theorem bindingAt_selected (selected outer : Env) (level : RepeatableLevel)
    (bound : selected.any (·.1 == level) = true) :
    Env.bindingAt (ResolvedCheckedIndexColumn.selectedEnvironment selected outer) level =
      Env.bindingAt selected level := by
  unfold ResolvedCheckedIndexColumn.selectedEnvironment Env.bindingAt
  have none : (outer.filter fun binding => !selected.any (·.1 == binding.1)).filter
      (fun binding => binding.1 == level) = [] := by
    rw [List.filter_filter, List.filter_eq_nil_iff]
    intro binding _
    by_cases same : binding.1 = level
    · subst same; simp [bound]
    · simp [same]
  rw [List.filter_append, none, List.append_nil]

private theorem pathForScope_selected (selected outer : Env) :
    ∀ scope : List RepeatableLevel, scope.all (fun level => selected.any (·.1 == level)) = true →
      Env.pathForScope (ResolvedCheckedIndexColumn.selectedEnvironment selected outer) scope =
        Env.pathForScope selected scope
  | [] , _ => rfl
  | level :: levels, bound => by
      simp only [List.all_cons, Bool.and_eq_true] at bound
      simp only [Env.pathForScope, bindingAt_selected selected outer level bound.1,
        pathForScope_selected selected outer levels bound.2]

private def clearEntry (entry : ResolvedSemanticIndexEntry) : ResolvedSemanticIndexEntry :=
  { entry with environment := none }

private theorem targetFor?_clear (token : SemanticIndexKey) (entries : List ResolvedSemanticIndexEntry) :
    ResolvedSemanticIndexColumn.targetFor? token (entries.map clearEntry) =
      ResolvedSemanticIndexColumn.targetFor? token entries := by
  induction entries with
  | nil => rfl
  | cons entry remaining ih =>
      simp only [List.map_cons, ResolvedSemanticIndexColumn.targetFor?, clearEntry, ih]

private theorem mapM_map_congr (k : β → γ) (f g : α → Except ε β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).map k = (g x).map k) →
      (xs.mapM f).map (List.map k) = (xs.mapM g).map (List.map k)
  | [], _ => rfl
  | x :: xs, agree => by
      have head := agree x (List.mem_cons_self ..)
      have tail := mapM_map_congr k f g xs fun y member => agree y (List.mem_cons_of_mem _ member)
      simp only [List.mapM_cons]
      cases hf : f x <;> cases hg : g x <;> rw [hf, hg] at head <;>
        cases tf : xs.mapM f <;> cases tg : xs.mapM g <;> rw [tf, tg] at tail <;>
        simp_all [Except.map, bind, Except.bind, pure, Except.pure]

/-- An entry binding every level of `declaration`'s scope projects the same target whatever `outer` binds. -/
private theorem projectEntry_outer (column : ResolvedCheckedIndexColumn model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) (target : FieldId) (declaration : FlatFieldDecl)
    (outer : Env) (entry : ResolvedCheckedIndexEntry)
    (bound : declaration.repeatableScope.all (fun level => entry.environment.any (·.1 == level)) = true) :
    (column.projectEntry read target declaration outer entry).map clearEntry =
      (column.projectEntry read target declaration [] entry).map clearEntry := by
  have empty : ResolvedCheckedIndexColumn.selectedEnvironment entry.environment [] = entry.environment := by
    simp [ResolvedCheckedIndexColumn.selectedEnvironment]
  unfold ResolvedCheckedIndexColumn.projectEntry
  simp only [pathForScope_selected _ _ _ bound, empty]
  cases entry.environment.pathForScope declaration.repeatableScope with
  | error => rfl
  | ok path =>
      simp only [Except.mapError, bind, Except.bind]
      split <;> (try split) <;> rfl

/-- A target whose scope every selected row binds reads the same cells whatever `outer` binds, so its
lookup does not depend on `outer`. -/
private theorem lookupView_outer (column : ResolvedCheckedIndexColumn model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) (target : FieldId) (outer : Env)
    (declaration : FlatFieldDecl) (declared : model.lookupUniqueId target = .ok declaration)
    (bound : column.entries.all (fun entry =>
      declaration.repeatableScope.all fun level => entry.environment.any (·.1 == level)) = true) :
    (column.toSemanticIndexColumnWith read target outer).map (·.lookupView) =
      (column.toSemanticIndexColumnWith read target []).map (·.lookupView) := by
  have entries := mapM_map_congr clearEntry (column.projectEntry read target declaration outer)
    (column.projectEntry read target declaration [])
    (column.entries.filter fun entry => column.admitsSemanticKey entry.key) fun entry member =>
      projectEntry_outer column read target declaration outer entry
        (List.all_eq_true.mp bound entry (List.mem_filter.mp member).1)
  unfold ResolvedCheckedIndexColumn.toSemanticIndexColumnWith
  simp only [declared, Except.mapError, bind, Except.bind]
  split
  · rfl
  · revert entries
    generalize (column.entries.filter fun entry => column.admitsSemanticKey entry.key).mapM
      (column.projectEntry read target declaration outer) = left
    generalize (column.entries.filter fun entry => column.admitsSemanticKey entry.key).mapM
      (column.projectEntry read target declaration []) = right
    intro entries
    cases left with
    | error a =>
        cases right with
        | error b =>
            simp only [Except.map, Except.error.injEq] at entries
            subst entries; rfl
        | ok _ => simp [Except.map] at entries
    | ok left =>
        cases right with
        | error _ => simp [Except.map] at entries
        | ok right =>
            simp only [Except.map, Except.ok.injEq] at entries
            simp only [pure, Except.pure, Except.map, ResolvedSemanticIndexColumn.lookupView, Except.ok.injEq,
              SemanticIndexLookup.mk.injEq, true_and]
            funext token
            rw [← targetFor?_clear token left, ← targetFor?_clear token right, entries]

end Projection

/-- The lookup of `target` in `group`'s column under the enclosing `parent` row, built once: `none` where
the per-read lookup could depend on more of the reading row than `parent`, a target below the group's
rows among them. -/
private def cachedLookup (preliminary : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model))
    (group : RepeatableGroupDecl) (parent : List Nat) (target : FieldId) :
    Option (Except SemanticIndexContextError SemanticIndexLookup) :=
  match preliminary with
  | .error _ => none
  | .ok preliminary =>
      match preliminary.resolveIndexColumnAt (.repeatable group) (fun _ => .ok parent) with
      | .error error => some (.error (.checkedColumn error))
      | .ok column =>
          match model.lookupUniqueId target with
          | .error _ => none
          | .ok declaration =>
              if column.entries.all (fun entry =>
                  declaration.repeatableScope.all fun level => entry.environment.any (·.1 == level)) then
                some (((column.toSemanticIndexColumnWith preliminary.readAuthoredValidation target []).mapError
                  .checkedColumn).map fun resolved => resolved.lookupTabled.val)
              else none

/-- What a cached lookup promises: wherever it answers, the per-read lookup of every source reading
`target` in `group` from a row under `parent` agrees with it. -/
private def CachedSound (checked : CheckedDocument model) (field : FieldId) (group : RepeatableGroupDecl)
    (parent : List Nat) (target : FieldId) (cached : Option (Except SemanticIndexContextError SemanticIndexLookup)) :
    Prop :=
  ∀ lookup, cached = some lookup → ∀ preliminary,
    checked.applySelectedFullIndexPreliminary [field] = .ok preliminary →
    ∀ (source : CheckedSemanticIndexSource model) outer, source.group = .repeatable group →
      source.targetDeclaration.id = target →
      outer.pathForScope (model.repeatableScopeForGroupPath group.path).dropLast = .ok parent →
      lookup = source.keyedLookup preliminary outer

private theorem resolveIndexColumn_parent (preliminary : CheckedIndexPreliminary model)
    (group : RepeatableGroupDecl) (outer : Env) (parent : List Nat)
    (enclosing : outer.pathForScope (model.repeatableScopeForGroupPath group.path).dropLast = .ok parent) :
    preliminary.resolveIndexColumn (.repeatable group) outer =
      preliminary.resolveIndexColumnAt (.repeatable group) (fun _ => .ok parent) := by
  unfold CheckedIndexPreliminary.resolveIndexColumn CheckedIndexPreliminary.resolveIndexColumnAt
  simp only [SemanticIndexGroup.level?, SemanticIndexGroup.path, enclosing]
  rfl

private theorem cachedLookup_sound (checked : CheckedDocument model) (field : FieldId)
    (group : RepeatableGroupDecl) (parent : List Nat) (target : FieldId) :
    CachedSound checked field group parent target
      (cachedLookup (checked.applySelectedFullIndexPreliminary [field]) group parent target) := by
  intro lookup cached preliminary derived source outer grouped targeted enclosing
  rw [derived] at cached
  unfold CheckedSemanticIndexSource.keyedLookup CheckedSemanticIndexSource.resolvePreliminaryColumn
  rw [grouped, targeted, resolveIndexColumn_parent preliminary group outer parent enclosing]
  simp only [cachedLookup] at cached
  have tabled : ∀ resolved : ResolvedSemanticIndexColumn, resolved.lookupTabled.val = resolved.lookupView :=
    fun resolved => resolved.lookupTabled.property
  cases resolvedColumn : preliminary.resolveIndexColumnAt (.repeatable group) (fun _ => .ok parent) with
  | error error =>
      simp only [resolvedColumn, Option.some.injEq] at cached
      subst cached
      rfl
  | ok column =>
      simp only [resolvedColumn] at cached
      cases declared : model.lookupUniqueId target with
      | error _ => simp [declared] at cached
      | ok declaration =>
          simp only [declared] at cached
          split at cached
          · rename_i bound
            simp only [Option.some.injEq] at cached
            subst cached
            have outerFree := lookupView_outer column preliminary.readAuthoredValidation target outer declaration
              declared bound
            simp only [Except.mapError, bind, Except.bind]
            revert outerFree
            cases column.toSemanticIndexColumnWith preliminary.readAuthoredValidation target outer <;>
              cases column.toSemanticIndexColumnWith preliminary.readAuthoredValidation target [] <;>
              intro outerFree <;> simp_all [Except.map]
          · cases cached

/-- One target's cached lookup under one parent row. -/
private structure CachedTarget (checked : CheckedDocument model) (field : FieldId) (group : RepeatableGroupDecl)
    (parent : List Nat) where
  target : FieldId
  value : Thunk {cached // CachedSound checked field group parent target cached}

/-- The cached lookups of `group`'s targets under one parent row, built when first read. -/
private structure CachedParent (checked : CheckedDocument model) (field : FieldId) where
  group : RepeatableGroupDecl
  parent : List Nat
  targets : Thunk (List (CachedTarget checked field group parent))

/-- `parents` without repeats, in first-occurrence order, each tested against the earlier ones sharing its
slot only. -/
private def distinctParents (parents : List (List Nat)) : List (List Nat) :=
  let slots := parents.length + 1
  let (_, kept) := parents.foldl (init := (Array.replicate slots ([] : List (List Nat)), ([] : List (List Nat))))
    fun (seen, kept) parent =>
      let slot := (hash parent).toNat % slots
      if (seen.getD slot []).contains parent then (seen, kept)
      else (seen.modify slot (parent :: ·), parent :: kept)
  kept.reverse

private def parentSlot (group : RepeatableGroupDecl) (parent : List Nat) : Nat :=
  (hash (group.path, parent)).toNat

/-- The cached lookups of `field`'s groups, one entry per group and parent row the document holds. -/
private def cachedParents (checked : CheckedDocument model) (field : FieldId)
    (preliminary : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model))
    (derived : preliminary = checked.applySelectedFullIndexPreliminary [field]) :
    List (CachedParent checked field) :=
  (model.groupsWithIndexField field).flatMap fun group =>
    let scope := model.repeatableScopeForGroupPath group.path
    let targets := (model.subtreeFieldsAt group.path).filter (·.repeatableScope == scope)
    (distinctParents ((checked.source.rowsAtLevel group.level).map (·.path.dropLast))).map fun parent =>
      { group, parent
        targets := Thunk.mk fun _ => targets.map fun declaration =>
          { target := declaration.id
            value := Thunk.mk fun _ => ⟨cachedLookup preliminary group parent declaration.id, by
              rw [derived]; exact cachedLookup_sound checked field group parent declaration.id⟩ } }

/-- Read `source`'s cached lookup under `parent`, if one is held. -/
private def readCached (table : Array (List (CachedParent checked field))) (slots : Nat)
    (source : CheckedSemanticIndexSource model) (group : RepeatableGroupDecl) (parent : List Nat) :
    Option {cached // CachedSound checked field group parent source.targetDeclaration.id cached} := do
  let entry ← (table.getD (parentSlot group parent % slots) []).find? fun entry =>
    entry.group == group && entry.parent == parent
  if sameGroup : entry.group = group then
    if sameParent : entry.parent = parent then
      let cached ← entry.targets.get.find? (·.target == source.targetDeclaration.id)
      if sameTarget : cached.target = source.targetDeclaration.id then
        some (sameGroup ▸ sameParent ▸ sameTarget ▸ cached.value.get)
      else none
    else none
  else none

/-- Every nominated field's preliminary, finished on first use over one stage derived once, and the column
lookups of its keyed reads, built per group, parent row and target on first use. -/
def SelectedIndexPreliminaries.of (checked : CheckedDocument model) : SelectedIndexPreliminaries checked :=
  let selected := checked.selectedIndexPreliminaries
  let fields := model.repeatableGroups.filterMap (·.indexField)
  let fieldSlots := fields.length + 1
  let tables := slotted fieldSlots (·.1) (fields.map fun field =>
    (⟨field, Thunk.mk fun _ =>
      let entries := cachedParents checked field (selected.val field) (by rw [selected.property])
      let slots := entries.length + 1
      (slotted slots (fun entry => parentSlot entry.group entry.parent) entries, slots)⟩ :
        (field : FieldId) × Thunk (Array (List (CachedParent checked field)) × Nat)))
  { get := selected.val
    get_eq := selected.property
    keyed := fun source outer =>
      match source.group with
      | .single _ _ => none
      | .repeatable group =>
          match outer.pathForScope (model.repeatableScopeForGroupPath group.path).dropLast with
          | .error _ => none
          | .ok parent =>
              match (tables.getD (source.indexDeclaration.id % fieldSlots) []).find?
                  (·.1 == source.indexDeclaration.id) with
              | none => none
              | some ⟨_, table⟩ =>
                  (readCached table.get.1 table.get.2 source group parent).bind (·.val)
    keyed_sound := by
      intro source outer lookup answered preliminary derived
      revert answered
      split
      · intro answered; cases answered
      · rename_i group grouped
        split
        · intro answered; cases answered
        · rename_i parent enclosing
          split
          · intro answered; cases answered
          · rename_i field table found
            intro answered
            obtain ⟨cached, held, answer⟩ := Option.bind_eq_some_iff.mp answered
            have sameField : field = source.indexDeclaration.id := by
              have := List.find?_some found
              simpa using this
            subst sameField
            exact cached.property lookup answer preliminary derived source outer grouped rfl enclosing }

/-- The repeatable groups' index fields as a key set, built once per caller. -/
def FlatModel.repeatableIndexFieldSet (model : FlatModel) :
    {set : KeySet // ∀ field, set.contains field = model.repeatableIndexField field} :=
  ⟨KeySet.of (model.repeatableGroups.filterMap (·.indexField)), fun field => by
    rw [KeySet.contains_of, FlatModel.repeatableIndexField, Bool.eq_iff_iff, List.contains_iff_mem,
      List.mem_filterMap, List.any_eq_true]
    simp⟩

/-- The selected preliminaries of `checked`, a document agreeing with `base` on every repeatable index field,
answering those fields from `base`'s, derived once. The other fields, and every field of a model nominating
an index in a non-repeatable group, are derived from `checked` per read. -/
def SelectedIndexPreliminaries.sharing (checked base : CheckedDocument model)
    (agree : base.AgreeOn model.repeatableIndexField checked) (nominated : model.nonrepeatableIndexFields = [])
    (indexFields : {set : KeySet // ∀ field, set.contains field = model.repeatableIndexField field})
    (baseSelected : {get : FieldId → Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model) //
      get = fun field => base.applySelectedFullIndexPreliminary [field]}) :
    SelectedIndexPreliminaries checked :=
  { get := fun field => checked.applySelectedFullIndexPreliminary [field]
    get_eq := rfl
    agreeing := fun field => if indexFields.val.contains field then some (baseSelected.val field) else none
    agreeing_sound := by
      intro field result answered
      split at answered
      · rename_i indexed
        cases answered
        rw [baseSelected.property]
        exact ⟨(indexFields.property field) ▸ indexed, agree.applySelectedFullIndexPreliminary nominated [field]⟩
      · cases answered }

end A12Kernel
