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
  /-- The entry lookup of `target` in `group`'s column read from `outer`, held per parent row where the
  reading row binds nothing a projected target depends on: rebuilding and projecting the column per read
  made a rule reading a keyed list per row of one parent grow with that parent's rows squared
  (2026-11-27). `none` leaves the read to derive it. -/
  selecting : SemanticIndexGroup → FieldId → Env →
      Option (Except CheckedIndexColumnError SemanticIndexEntryLookup) := fun _ _ _ => none
  selecting_sound : ∀ group target outer result, selecting group target outer = some result →
      ∀ field preliminary, group.indexField = some field →
        checked.applySelectedFullIndexPreliminary [field] = .ok preliminary →
        result = (do
          let column ← preliminary.resolveIndexColumn group outer
          column.toSemanticIndexColumnWith
            (if group.indexField == some target then preliminary.readComputation else checked.read)
            target outer).map ResolvedSemanticIndexColumn.entryLookup := by
    intro _ _ _ _ answered; cases answered
  /-- The selected preliminary of a list of fields, derived over one stage held for the document. -/
  getFields : List FieldId → Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model) :=
    fun fields => checked.applySelectedFullIndexPreliminary fields
  getFields_eq : getFields = fun fields => checked.applySelectedFullIndexPreliminary fields := by rfl
  /-- A list of fields' selected preliminary derived once from a document agreeing with this one on every
  repeatable index field, as `agreeing` holds one field's: a parallel or joined-row step reads its index
  preliminary only for those fields' columns and the rows (`ParallelPreliminaryAgreement`). -/
  agreeingFields : List FieldId → Option (Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)) :=
    fun _ => none
  agreeingFields_sound : ∀ fields result, agreeingFields fields = some result →
      CheckedIndexPreliminary.ResultAgree model.repeatableIndexField result
        (checked.applySelectedFullIndexPreliminary fields) := by
    intro _ _ answered; cases answered

/-- Whether `field`'s preliminary derives, answered from the agreeing preliminary where one is held, since
agreeing derivations fail alike: asking `get` derived the whole preliminary per keyed read of a computation
run's step. -/
def SelectedIndexPreliminaries.derives (selected : SelectedIndexPreliminaries checked) (field : FieldId) :
    Except CheckedIndexPreliminaryError Unit :=
  match selected.agreeing field with
  | some result => result.map fun _ => ()
  | none => (selected.get field).map fun _ => ()

theorem SelectedIndexPreliminaries.derives_eq (selected : SelectedIndexPreliminaries checked) (field : FieldId) :
    selected.derives field = (selected.get field).map fun _ => () := by
  unfold derives
  split
  · rename_i result answered
    have agrees := (selected.agreeing_sound field result answered).2
    rw [selected.get_eq]
    dsimp only
    revert agrees
    cases result <;> cases checked.applySelectedFullIndexPreliminary [field] <;>
      simp [CheckedIndexPreliminary.ResultAgree, Except.map]
  · rfl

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

/-- An entry whose environment is rebound to a reading row's bindings. -/
private def rebindEntry (outer : Env) (entry : ResolvedSemanticIndexEntry) : ResolvedSemanticIndexEntry :=
  { entry with environment := entry.environment.map (ResolvedCheckedIndexColumn.selectedEnvironment · outer) }

/-- A lookup whose selected entries are rebound to a reading row's bindings. -/
private def rebind (outer : Env) (lookup : SemanticIndexEntryLookup) : SemanticIndexEntryLookup :=
  { lookup with entryFor := fun token => (lookup.entryFor token).map (rebindEntry outer) }

private theorem mapM_eq_map_mapM (k : β → γ) (f : α → Except ε γ) (g : α → Except ε β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = (g x).map k) → xs.mapM f = (xs.mapM g).map (List.map k)
  | [], _ => rfl
  | x :: xs, agree => by
      have head := agree x (List.mem_cons_self ..)
      have tail := mapM_eq_map_mapM k f g xs fun y member => agree y (List.mem_cons_of_mem _ member)
      simp only [List.mapM_cons]
      rw [head, tail]
      cases g x <;> cases xs.mapM g <;> rfl

/-- An entry binding every level of `declaration`'s scope projects, from `outer`, its projection from no
row with `outer`'s other bindings added. -/
private theorem projectEntry_rebind (column : ResolvedCheckedIndexColumn model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) (target : FieldId) (declaration : FlatFieldDecl)
    (outer : Env) (entry : ResolvedCheckedIndexEntry)
    (bound : declaration.repeatableScope.all (fun level => entry.environment.any (·.1 == level)) = true) :
    column.projectEntry read target declaration outer entry =
      (column.projectEntry read target declaration [] entry).map (rebindEntry outer) := by
  have empty : ResolvedCheckedIndexColumn.selectedEnvironment entry.environment [] = entry.environment := by
    simp [ResolvedCheckedIndexColumn.selectedEnvironment]
  unfold ResolvedCheckedIndexColumn.projectEntry
  simp only [pathForScope_selected _ _ _ bound, empty]
  cases entry.environment.pathForScope declaration.repeatableScope with
  | error => rfl
  | ok path =>
      simp only [Except.mapError, bind, Except.bind]
      split <;> (try split) <;> rfl

/-- A target whose scope every selected row binds reads, from `outer`, the lookup read from no row with each
selected entry rebound to `outer`. -/
private theorem entryLookup_rebind (column : ResolvedCheckedIndexColumn model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) (target : FieldId) (outer : Env)
    (declaration : FlatFieldDecl) (declared : model.lookupUniqueId target = .ok declaration)
    (bound : column.entries.all (fun entry =>
      declaration.repeatableScope.all fun level => entry.environment.any (·.1 == level)) = true) :
    (column.toSemanticIndexColumnWith read target outer).map (·.entryLookup) =
      (column.toSemanticIndexColumnWith read target []).map fun resolved => rebind outer resolved.entryLookup := by
  have entries := mapM_eq_map_mapM (rebindEntry outer) (column.projectEntry read target declaration outer)
    (column.projectEntry read target declaration [])
    (column.entries.filter fun entry => column.admitsSemanticKey entry.key) fun entry member =>
      projectEntry_rebind column read target declaration outer entry
        (List.all_eq_true.mp bound entry (List.mem_filter.mp member).1)
  unfold ResolvedCheckedIndexColumn.toSemanticIndexColumnWith
  simp only [declared, Except.mapError, bind, Except.bind]
  split
  · rfl
  · rw [entries]
    cases (column.entries.filter fun entry => column.admitsSemanticKey entry.key).mapM
      (column.projectEntry read target declaration []) with
    | error => rfl
    | ok projected =>
        simp only [Except.map, pure, Except.pure, ResolvedSemanticIndexColumn.entryLookup, rebind,
          Except.ok.injEq, SemanticIndexEntryLookup.mk.injEq, true_and]
        funext token
        rw [List.find?_map]
        rfl

end Projection

/-- `group`'s column under the enclosing `parent` row with `target`'s declaration, where every selected row
binds that declaration's whole scope, so no projected target depends on more of the reading row than
`parent`: `none` otherwise, or where the target is undeclared. -/
private def boundColumn (preliminary : CheckedIndexPreliminary model) (group : RepeatableGroupDecl)
    (parent : List Nat) (target : FieldId) :
    Option (Except CheckedIndexColumnError (ResolvedCheckedIndexColumn model × FlatFieldDecl)) :=
  match preliminary.resolveIndexColumnAt (.repeatable group) (fun _ => .ok parent) with
  | .error error => some (.error error)
  | .ok column =>
      match model.lookupUniqueId target with
      | .error _ => none
      | .ok declaration =>
          if column.entries.all (fun entry =>
              declaration.repeatableScope.all fun level => entry.environment.any (·.1 == level)) then
            some (.ok (column, declaration))
          else none

private theorem boundColumn_some {preliminary : CheckedIndexPreliminary model} {group : RepeatableGroupDecl}
    {parent : List Nat} {target : FieldId} {found}
    (held : boundColumn preliminary group parent target = some found) :
    (∃ error, found = .error error ∧
        preliminary.resolveIndexColumnAt (.repeatable group) (fun _ => .ok parent) = .error error) ∨
      ∃ column declaration, found = .ok (column, declaration) ∧
        preliminary.resolveIndexColumnAt (.repeatable group) (fun _ => .ok parent) = .ok column ∧
        model.lookupUniqueId target = .ok declaration ∧
        column.entries.all (fun entry =>
          declaration.repeatableScope.all fun level => entry.environment.any (·.1 == level)) = true := by
  unfold boundColumn at held
  split at held
  · rename_i error resolved
    cases held
    exact .inl ⟨error, rfl, resolved⟩
  · rename_i column resolved
    split at held
    · cases held
    · rename_i declaration declared
      split at held
      · rename_i bound
        cases held
        exact .inr ⟨column, declaration, rfl, resolved, declared, bound⟩
      · cases held

/-- The lookup of `target` in `group`'s column under the enclosing `parent` row, built once: `none` where
the per-read lookup could depend on more of the reading row than `parent`, a target below the group's
rows among them. -/
private def cachedLookup (preliminary : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model))
    (group : RepeatableGroupDecl) (parent : List Nat) (target : FieldId) :
    Option (Except SemanticIndexContextError SemanticIndexLookup) :=
  match preliminary with
  | .error _ => none
  | .ok preliminary =>
      (boundColumn preliminary group parent target).map fun found =>
        ((do
          let (column, _) ← found
          column.toSemanticIndexColumnWith preliminary.readAuthoredValidation target []).mapError
          SemanticIndexContextError.checkedColumn).map fun resolved : ResolvedSemanticIndexColumn =>
            resolved.lookupTabled.val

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

private theorem cachedLookup_sound (checked : CheckedDocument model) (field : FieldId)
    (group : RepeatableGroupDecl) (parent : List Nat) (target : FieldId) :
    CachedSound checked field group parent target
      (cachedLookup (checked.applySelectedFullIndexPreliminary [field]) group parent target) := by
  intro lookup cached preliminary derived source outer grouped targeted enclosing
  rw [derived] at cached
  unfold CheckedSemanticIndexSource.keyedLookup CheckedSemanticIndexSource.resolvePreliminaryColumn
  rw [grouped, targeted, preliminary.resolveIndexColumn_parent group outer parent enclosing]
  simp only [cachedLookup, Option.map_eq_some_iff] at cached
  obtain ⟨found, held, answer⟩ := cached
  subst answer
  have tabled : ∀ resolved : ResolvedSemanticIndexColumn, resolved.lookupTabled.val = resolved.lookupView :=
    fun resolved => resolved.lookupTabled.property
  rcases boundColumn_some held with ⟨error, rfl, resolved⟩ | ⟨column, declaration, rfl, resolved, declared, bound⟩
  · rw [resolved]
    rfl
  · rw [resolved]
    have outerFree := lookupView_outer column preliminary.readAuthoredValidation target outer declaration
      declared bound
    simp only [Except.mapError, bind, Except.bind]
    revert outerFree
    cases column.toSemanticIndexColumnWith preliminary.readAuthoredValidation target outer <;>
      cases column.toSemanticIndexColumnWith preliminary.readAuthoredValidation target [] <;>
      intro outerFree <;> simp_all [Except.map]

/-- The entry lookup of `target` in `group`'s column under the enclosing `parent` row, read from no row and
built once, its non-index targets read from the document as validation's column reader reads them: `none`
where a projected target could depend on more of the reading row than `parent`. -/
private def cachedSelection (checked : CheckedDocument model)
    (preliminary : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model))
    (group : RepeatableGroupDecl) (parent : List Nat) (target : FieldId) :
    Option (Except CheckedIndexColumnError SemanticIndexEntryLookup) :=
  match preliminary with
  | .error _ => none
  | .ok preliminary =>
      (boundColumn preliminary group parent target).map fun found =>
        (do
          let (column, _) ← found
          column.toSemanticIndexColumnWith
            (if group.indexField == some target then preliminary.readComputation else checked.read) target []).map
          fun resolved : ResolvedSemanticIndexColumn => resolved.entryLookupTabled.val

/-- What a cached selection promises: rebound to any reading row under `parent`, it is the entry lookup of
the column that row derives. -/
private def SelectionSound (checked : CheckedDocument model) (field : FieldId) (group : RepeatableGroupDecl)
    (parent : List Nat) (target : FieldId)
    (cached : Option (Except CheckedIndexColumnError SemanticIndexEntryLookup)) : Prop :=
  ∀ result, cached = some result → ∀ preliminary,
    checked.applySelectedFullIndexPreliminary [field] = .ok preliminary →
    ∀ outer, outer.pathForScope (model.repeatableScopeForGroupPath group.path).dropLast = .ok parent →
      result.map (rebind outer) = (do
        let column ← preliminary.resolveIndexColumn (.repeatable group) outer
        column.toSemanticIndexColumnWith
          (if group.indexField == some target then preliminary.readComputation else checked.read)
          target outer).map ResolvedSemanticIndexColumn.entryLookup

private theorem cachedSelection_sound (checked : CheckedDocument model) (field : FieldId)
    (group : RepeatableGroupDecl) (parent : List Nat) (target : FieldId) :
    SelectionSound checked field group parent target
      (cachedSelection checked (checked.applySelectedFullIndexPreliminary [field]) group parent target) := by
  intro result cached preliminary derived outer enclosing
  rw [derived] at cached
  rw [preliminary.resolveIndexColumn_parent group outer parent enclosing]
  simp only [cachedSelection, Option.map_eq_some_iff] at cached
  obtain ⟨found, held, answer⟩ := cached
  subst answer
  rcases boundColumn_some held with ⟨error, rfl, resolved⟩ | ⟨column, declaration, rfl, resolved, declared, bound⟩
  · rw [resolved]
    rfl
  · rw [resolved]
    have moved := entryLookup_rebind column
      (if group.indexField == some target then preliminary.readComputation else checked.read)
      target outer declaration declared bound
    simp only [bind, Except.bind]
    rw [moved]
    cases column.toSemanticIndexColumnWith _ target [] <;>
      simp [Except.map, (ResolvedSemanticIndexColumn.entryLookupTabled _).property]

/-- One target's cached lookup and selection under one parent row. -/
private structure CachedEntry (checked : CheckedDocument model) (field : FieldId) (group : RepeatableGroupDecl)
    (target : FieldId) where
  parent : List Nat
  value : Thunk {cached // CachedSound checked field group parent target cached}
  selection : Thunk {cached // SelectionSound checked field group parent target cached}

/-- One target's cached lookups under every parent row of `group`, filed by parent and built when the target
is first read: filed per parent with every target of the group, a read of one target cost each parent the
group's every field (scaling probe, 2026-11-28). -/
private structure CachedColumn (checked : CheckedDocument model) (field : FieldId) where
  group : RepeatableGroupDecl
  target : FieldId
  parents : Thunk (Array (List (CachedEntry checked field group target)) × Nat)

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

private def columnSlot (group : RepeatableGroupDecl) (target : FieldId) : Nat :=
  (hash (group.path, target)).toNat

/-- The cached lookups of `field`'s groups, one column per group and own-scope target. -/
private def cachedColumns (checked : CheckedDocument model) (field : FieldId)
    (preliminary : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model))
    (derived : preliminary = checked.applySelectedFullIndexPreliminary [field]) :
    List (CachedColumn checked field) :=
  (model.groupsWithIndexField field).flatMap fun group =>
    let scope := model.repeatableScopeForGroupPath group.path
    let targets := (model.subtreeFieldsAt group.path).filter (·.repeatableScope == scope)
    let parents := Thunk.mk fun _ => distinctParents ((checked.source.rowsAtLevel group.level).map (·.path.dropLast))
    targets.map fun declaration =>
      { group, target := declaration.id
        parents := Thunk.mk fun _ =>
          let entries := parents.get.map fun parent =>
            ({ parent
               value := Thunk.mk fun _ => ⟨cachedLookup preliminary group parent declaration.id, by
                 rw [derived]; exact cachedLookup_sound checked field group parent declaration.id⟩
               selection := Thunk.mk fun _ => ⟨cachedSelection checked preliminary group parent declaration.id, by
                 rw [derived]; exact cachedSelection_sound checked field group parent declaration.id⟩ } :
              CachedEntry checked field group declaration.id)
          let slots := entries.length + 1
          (slotted slots (fun entry => (hash entry.parent).toNat) entries, slots) }

/-- `target`'s column in `group`, if one is held. -/
private def findColumn (table : Array (List (CachedColumn checked field))) (slots : Nat)
    (group : RepeatableGroupDecl) (target : FieldId) : Option (CachedColumn checked field) :=
  (table.getD (columnSlot group target % slots) []).find? fun column =>
    column.group == group && column.target == target

/-- `column`'s entry under `parent`, if one is held. -/
private def findEntry (column : CachedColumn checked field) (parent : List Nat) :
    Option (CachedEntry checked field column.group column.target) :=
  (column.parents.get.1.getD ((hash parent).toNat % column.parents.get.2) []).find? (·.parent == parent)

/-- Read `source`'s cached lookup under `parent`, if one is held. -/
private def readCached (table : Array (List (CachedColumn checked field))) (slots : Nat)
    (source : CheckedSemanticIndexSource model) (group : RepeatableGroupDecl) (parent : List Nat) :
    Option {cached // CachedSound checked field group parent source.targetDeclaration.id cached} := do
  let column ← findColumn table slots group source.targetDeclaration.id
  if sameGroup : column.group = group then
    if sameTarget : column.target = source.targetDeclaration.id then
      let entry ← findEntry column parent
      if sameParent : entry.parent = parent then
        some (sameGroup ▸ sameTarget ▸ sameParent ▸ entry.value.get)
      else none
    else none
  else none

/-- Read `target`'s cached selection under `parent`, if one is held. -/
private def readSelection (table : Array (List (CachedColumn checked field))) (slots : Nat)
    (target : FieldId) (group : RepeatableGroupDecl) (parent : List Nat) :
    Option {cached // SelectionSound checked field group parent target cached} := do
  let column ← findColumn table slots group target
  if sameGroup : column.group = group then
    if sameTarget : column.target = target then
      let entry ← findEntry column parent
      if sameParent : entry.parent = parent then
        some (sameGroup ▸ sameTarget ▸ sameParent ▸ entry.selection.get)
      else none
    else none
  else none

/-- Every nominated field's preliminary, finished on first use over one stage derived once, and the column
lookups of its keyed reads, built per group, parent row and target on first use. -/
def SelectedIndexPreliminaries.of (checked : CheckedDocument model) : SelectedIndexPreliminaries checked :=
  let selected := checked.selectedIndexPreliminaries
  -- Filed on the first keyed read: a document with none pays nothing for the model's index fields.
  let tables := Thunk.mk fun _ => let fieldSlots := model.indexFields.length + 1
    (slotted fieldSlots (·.1) (model.indexFields.map fun field =>
    (⟨field, Thunk.mk fun _ =>
      let columns := cachedColumns checked field (selected.val field) (by rw [selected.property])
      let slots := columns.length + 1
      (slotted slots (fun column => columnSlot column.group column.target) columns, slots)⟩ :
        (field : FieldId) × Thunk (Array (List (CachedColumn checked field)) × Nat))), fieldSlots)
  { get := selected.val
    get_eq := selected.property
    getFields := checked.fieldsPreliminaries.val
    getFields_eq := checked.fieldsPreliminaries.property
    keyed := fun source outer =>
      match source.group with
      | .single _ _ => none
      | .repeatable group =>
          match outer.pathForScope (model.repeatableScopeForGroupPath group.path).dropLast with
          | .error _ => none
          | .ok parent =>
              match (tables.get.1.getD (source.indexDeclaration.id % tables.get.2) []).find?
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
            exact cached.property lookup answer preliminary derived source outer grouped rfl enclosing
    selecting := fun group target outer =>
      match group with
      | .single _ _ => none
      | .repeatable group =>
          match outer.pathForScope (model.repeatableScopeForGroupPath group.path).dropLast with
          | .error _ => none
          | .ok parent =>
              match group.indexField with
              | none => none
              | some field =>
                  match (tables.get.1.getD (field % tables.get.2) []).find? (·.1 == field) with
                  | none => none
                  | some ⟨_, table⟩ =>
                      ((readSelection table.get.1 table.get.2 target group parent).bind (·.val)).map
                        (·.map (rebind outer))
    selecting_sound := by
      intro group target outer result answered field preliminary indexed derived
      revert answered
      split
      · intro answered; cases answered
      · rename_i group
        split
        · intro answered; cases answered
        · rename_i parent enclosing
          split
          · intro answered; cases answered
          · rename_i field' indexed'
            have sameIndex : field' = field := by
              simp only [SemanticIndexGroup.indexField] at indexed
              rw [indexed] at indexed'
              exact (Option.some.inj indexed').symm
            subst sameIndex
            split
            · intro answered; cases answered
            · rename_i found table held
              intro answered
              obtain ⟨cachedResult, inner, mapped⟩ := Option.map_eq_some_iff.mp answered
              obtain ⟨cached, _, answer⟩ := Option.bind_eq_some_iff.mp inner
              have sameField : found = field' := by
                have := List.find?_some held
                simpa using this
              subst sameField
              subst mapped
              exact cached.property cachedResult answer preliminary derived outer enclosing }

/-- The repeatable groups' index fields as a key set, built once per caller. -/
def FlatModel.repeatableIndexFieldSet (model : FlatModel) :
    {set : KeySet // ∀ field, set.contains field = model.repeatableIndexField field} :=
  ⟨KeySet.of (model.repeatableGroups.filterMap (·.indexField)), fun field => by
    rw [KeySet.contains_of, FlatModel.repeatableIndexField, Bool.eq_iff_iff, List.contains_iff_mem,
      List.mem_filterMap, List.any_eq_true]
    simp⟩

/-- The keys of the non-repeatable nominations as a key set, built once per caller. -/
def FlatModel.nominatedKeySet (model : FlatModel) :
    {set : KeySet // ∀ field, set.contains field = model.nonrepeatableIndexFields.any (·.2 == field)} :=
  ⟨KeySet.of (model.nonrepeatableIndexFields.map (·.2)), fun field => by
    rw [KeySet.contains_of, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map, List.any_eq_true]
    constructor
    · rintro ⟨nomination, member, same⟩
      exact ⟨nomination, member, by simp [same]⟩
    · rintro ⟨nomination, member, same⟩
      exact ⟨nomination, member, by simpa using same⟩⟩

/-- `FlatModel.underNonrepeatableNomination` read from the nominated keys and group paths filed once per
caller: testing a target against every nomination cost a plan its targets times its nominations. -/
def FlatModel.nominationReachSet (model : FlatModel) :
    {reach : FieldId → Bool // ∀ field, reach field = model.underNonrepeatableNomination field} :=
  let keys := KeySet.of (model.nonrepeatableIndexFields.map (·.2))
  let groups := SlotSet.of (model.nonrepeatableIndexFields.map (·.1))
  let nominates := !model.nonrepeatableIndexFields.isEmpty
  ⟨fun field => keys.contains field ||
      match model.lookupUniqueId field with
      | .ok declaration =>
          (List.range (declaration.groupPath.length + 1)).any fun cut => groups.contains (declaration.groupPath.take cut)
      | .error _ => nominates, fun field => by
    unfold FlatModel.underNonrepeatableNomination
    simp only [keys, groups, nominates, KeySet.contains_of, SlotSet.contains_of]
    cases found : model.lookupUniqueId field with
    | error _ =>
        cases model.nonrepeatableIndexFields with
        | nil => rfl
        | cons nomination rest => simp
    | ok declaration =>
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_map, List.any_eq_true, List.mem_range,
          beq_iff_eq, GroupPath.isPrefixOf_iff_prefix]
        constructor
        · rintro (⟨nomination, member, same⟩ | ⟨cut, _, nomination, member, same⟩)
          · exact ⟨nomination, member, .inl same⟩
          · exact ⟨nomination, member, .inr (same ▸ List.take_prefix _ _)⟩
        · rintro ⟨nomination, member, same | prefixed⟩
          · exact .inl ⟨nomination, member, same⟩
          · refine .inr ⟨nomination.1.length, Nat.lt_succ_of_le prefixed.length_le, nomination, member, ?_⟩
            exact List.prefix_iff_eq_take.mp prefixed⟩

/-- The selected preliminaries of `checked`, a document agreeing with `base` on every repeatable index field,
answering those fields from `base`'s, derived once. The other fields are derived from `checked` per read. A
keyed read of a target `visible` selects, on which the two documents also agree, or of the index field, whose
prepared cells agreeing preliminaries share, takes `held`'s column lookup for the reading row's parent: a run's row step reading a key per row otherwise built the column per read, so
the run grew with the rows squared (2026-11-27). Building the held lookups per step instead cost every index
field per step, the steps times the model (scaling guard, 2026-11-27). A selection naming a field `shareable`
does not name, whose non-repeatable nomination may read other content than in `base`, is derived per read. -/
def SelectedIndexPreliminaries.sharing (checked base : CheckedDocument model)
    (agree : base.AgreeOn model.repeatableIndexField checked) (shareable : FieldId → Bool)
    (nominations : base.NominationsAgree shareable checked)
    (indexFields : {set : KeySet // ∀ field, set.contains field = model.repeatableIndexField field})
    (held : SelectedIndexPreliminaries base) (visible : FieldId → Bool) (agreeVisible : base.AgreeOn visible checked) :
    SelectedIndexPreliminaries checked :=
  { get := fun field => checked.applySelectedFullIndexPreliminary [field]
    get_eq := rfl
    agreeingFields := fun fields => if fields.all shareable then some (held.getFields fields) else none
    agreeingFields_sound := by
      intro fields result answered
      split at answered
      · rename_i all
        cases answered
        rw [held.getFields_eq]
        exact agree.applySelectedFullIndexPreliminary (nominations.mono fun field named =>
          List.all_eq_true.mp all field (List.contains_iff_mem.mp named))
      · cases answered
    agreeing := fun field =>
      if indexFields.val.contains field && shareable field then some (held.get field) else none
    agreeing_sound := by
      intro field result answered
      split at answered
      · rename_i indexed
        rw [Bool.and_eq_true] at indexed
        cases answered
        rw [held.get_eq]
        exact ⟨(indexFields.property field) ▸ indexed.1, agree.applySelectedFullIndexPreliminary
          (nominations.mono fun named chosen => by simp at chosen; exact chosen ▸ indexed.2)⟩
      · cases answered
    selecting := fun group target outer =>
      if group.indexField.all (fun field => indexFields.val.contains field && shareable field) &&
          (visible target || group.indexField == some target) then
        held.selecting group target outer
      else none
    selecting_sound := by
      intro group target outer result answered field own indexed derived
      split at answered
      · rename_i shown
        simp only [indexed, Option.all_some, Bool.and_eq_true, Bool.or_eq_true] at shown
        obtain ⟨⟨contained, shared⟩, seen⟩ := shown
        have repeatable : ∀ field', group.indexField = some field' → model.repeatableIndexField field' = true := by
          intro field' indexed'
          rw [indexed] at indexed'
          cases indexed'
          rw [← indexFields.property]
          exact contained
        have agreed := agree.applySelectedFullIndexPreliminary (fields := [field])
          (nominations.mono fun named chosen => by simp at chosen; exact chosen ▸ shared)
        rw [derived] at agreed
        cases baseDerived : base.applySelectedFullIndexPreliminary [field] with
        | error failure =>
            rw [baseDerived] at agreed
            simp [CheckedIndexPreliminary.ResultAgree] at agreed
        | ok basePreliminary =>
            rw [baseDerived] at agreed
            have agreeing : basePreliminary.AgreeOn model.repeatableIndexField own := agreed
            rw [held.selecting_sound group target outer result answered field basePreliminary indexed baseDerived,
              agreeing.resolveIndexColumn group outer _ repeatable]
            cases own.resolveIndexColumn group outer with
            | error => rfl
            | ok column =>
                simp only [bind, Except.bind]
                by_cases selfIndexed : (group.indexField == some target) = true
                · simp only [selfIndexed, ↓reduceIte]
                  have same : field = target := by
                    rw [indexed] at selfIndexed; simpa using selfIndexed
                  subst same
                  rw [column.toSemanticIndexColumnWith_congr field outer
                    (fun path => agreeing.readComputation { field, path } (repeatable field indexed))]
                · simp only [selfIndexed, Bool.false_eq_true, ↓reduceIte]
                  have visibleTarget : visible target = true := by
                    rw [indexed] at selfIndexed
                    rcases seen with seen | same
                    · exact seen
                    · exact absurd same selfIndexed
                  rw [column.toSemanticIndexColumnWith_congr target outer
                    (fun path => agreeVisible.read { field := target, path } visibleTarget)]
      · cases answered }

end A12Kernel
