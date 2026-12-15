module

public import A12UseCases.Transform.FieldRelocation.Check
public import A12Kernel.Elaboration.CheckedRequired
import all A12UseCases.Transform.FieldRelocation.Check
import all A12Kernel.Elaboration.CheckedRequired
import all A12Kernel.Elaboration.CheckedDocumentAdmission
import all A12Kernel.Elaboration.CheckedDocument
import all A12Kernel.Elaboration.GroupPresenceInput
import all A12Kernel.Elaboration.CheckedGroupPresence
import all A12Kernel.Elaboration.FullValidationOccupancy

@[expose] public section

/-! # What an accepted field relocation preserves of a model and its documents -/

namespace A12UseCases.Transform

open A12Kernel

private theorem lookupUniqueId_ok_mem {model : FlatModel} {id : FieldId} {declaration : FlatFieldDecl}
    (found : model.lookupUniqueId id = .ok declaration) :
    declaration ∈ model.fields ∧ declaration.id = id := by
  unfold FlatModel.lookupUniqueId at found
  split at found
  · cases found
  · next only =>
      cases found
      have member : declaration ∈ model.fields.filter (fun candidate => candidate.id == id) := by simp [only]
      simpa using member
  · cases found

private theorem lookupUniqueId_of_mem {model : FlatModel} {declaration : FlatFieldDecl}
    (member : declaration ∈ model.fields) (unique : (model.lookupUniqueId declaration.id).isOk = true) :
    model.lookupUniqueId declaration.id = .ok declaration := by
  have held : declaration ∈ model.fields.filter (fun candidate => candidate.id == declaration.id) := by
    simp [member]
  unfold FlatModel.lookupUniqueId at unique ⊢
  split at unique
  · simp [Except.isOk, Except.toBool] at unique
  · next only => rw [only] at held; simp_all
  · simp [Except.isOk, Except.toBool] at unique

private theorem lookupUniqueId_of_absent {model : FlatModel} {id : FieldId}
    (absent : ∀ declaration ∈ model.fields, declaration.id ≠ id) :
    model.lookupUniqueId id = .error (.unknownFieldId id) := by
  have empty : model.fields.filter (fun declaration => declaration.id == id) = [] := by
    simpa [List.filter_eq_nil_iff] using absent
  simp [FlatModel.lookupUniqueId, empty]

namespace FieldRelocation

/-- What an accepted check says about the two models, free of the check's own order. -/
structure Relates (move : FieldRelocation) (origin : GroupPath) (source target : FlatModel) : Prop where
  attributes : sameModelAttributes source target = true
  groups : target.repeatableGroups = source.repeatableGroups
  nominations : target.nonrepeatableIndexFields = source.nonrepeatableIndexFields
  unique : ∀ declaration ∈ source.fields, source.lookupUniqueId declaration.id = .ok declaration
  known : ∀ declaration ∈ target.fields, (source.lookupUniqueId declaration.id).isOk = true
  lookup : ∀ id, target.lookupUniqueId id = (source.lookupUniqueId id).map move.place
  moved : ∃ declaration, source.lookupUniqueId move.field = .ok declaration ∧
    declaration.groupPath = origin ∧ declaration.repeatableScope = []
  dateRanges : dateRangePolicies target = dateRangePolicies source
  root : origin.head? = move.groupPath.head?
  requirement : ∀ declaration ∈ source.fields, ∀ group,
    source.requirednessScopeFor declaration = .ok (some (.relativeTo group)) →
      if declaration.id = move.field then move.groupPath = origin
      else move.keepsGroup origin group = true
  indexGroups : ∀ nomination ∈ source.nonrepeatableIndexFields,
    move.keepsGroup origin nomination.1 = true

@[simp] private theorem place_id (move : FieldRelocation) (declaration : FlatFieldDecl) :
    (move.place declaration).id = declaration.id := by
  unfold place; split <;> rfl

@[simp] private theorem place_policy (move : FieldRelocation) (declaration : FlatFieldDecl) :
    (move.place declaration).policy = declaration.policy := by
  unfold place; split <;> rfl

@[simp] private theorem place_stringValueMode (move : FieldRelocation) (declaration : FlatFieldDecl) :
    (move.place declaration).stringValueMode = declaration.stringValueMode := by
  unfold place; split <;> rfl

@[simp] private theorem place_numericTarget (move : FieldRelocation) (declaration : FlatFieldDecl) :
    (move.place declaration).numericTargetConstraints = declaration.numericTargetConstraints := by
  unfold place; split <;> rfl

@[simp] private theorem place_scope (move : FieldRelocation) (declaration : FlatFieldDecl) :
    (move.place declaration).repeatableScope = declaration.repeatableScope := by
  unfold place; split <;> rfl

/-- The moved field lies in `path` after the change exactly when it did before. -/
private theorem keepsGroup_iff {move : FieldRelocation} {origin path : GroupPath} :
    move.keepsGroup origin path = true ↔ path.isPrefixOf move.groupPath = path.isPrefixOf origin := by
  unfold keepsGroup; rw [beq_iff_eq]; exact eq_comm

private theorem otherFieldChange?_none {move : FieldRelocation} {source target : FlatModel}
    (none : move.otherFieldChange? source target = none) :
    (∀ declaration ∈ source.fields, source.lookupUniqueId declaration.id = .ok declaration ∧
        target.lookupUniqueId declaration.id = .ok (move.place declaration)) ∧
      ∀ declaration ∈ target.fields, (source.lookupUniqueId declaration.id).isOk = true := by
  simp [otherFieldChange?] at none
  refine ⟨fun declaration member => ?_, none.2⟩
  have both := none.1 declaration member
  refine ⟨lookupUniqueId_of_mem member both.1, ?_⟩
  cases held : target.lookupUniqueId declaration.id with
  | error _ => simp [held, Except.toOption] at both
  | ok other => simpa [held, Except.toOption] using both.2

/-- Every accepted check establishes the relation. -/
theorem relates_of_check {move : FieldRelocation} {source target : FlatModel} {origin : GroupPath}
    (accepted : move.check source target = .ok origin) : move.Relates origin source target := by
  unfold check at accepted
  cases found : source.lookupUniqueId move.field with
  | error _ => simp [found, Except.mapError, bind, Except.bind] at accepted
  | ok moved =>
    simp only [found, Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
      Except.pure] at accepted
    repeat' split at accepted
    all_goals first | cases accepted | skip
    rename_i fixed _ attributes _ _ noChange ranges roots _ noGate _ noIndex
    have fields := otherFieldChange?_none (Option.eq_none_iff_forall_not_mem.mpr fun _ held => noChange _ held)
    have noGate := Option.eq_none_iff_forall_not_mem.mpr fun _ held => noGate _ held
    have noIndex := Option.eq_none_iff_forall_not_mem.mpr fun _ held => noIndex _ held
    have all := attributes
    simp only [Bool.not_eq_true', Bool.not_eq_false, sameModelAttributes, Bool.and_eq_true, beq_iff_eq]
      at attributes
    obtain ⟨⟨⟨⟨⟨⟨groups, nominations⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := attributes
    refine {
      attributes := by simpa using all
      groups := groups.symm
      nominations := nominations.symm
      unique := fun declaration member => (fields.1 declaration member).1
      known := fields.2
      lookup := fun id => ?_
      moved := ⟨moved, found, rfl, by simpa using fixed⟩
      dateRanges := by simpa using (Eq.comm.mp (by simpa using ranges))
      root := by simpa using roots
      requirement := fun declaration member group gated => ?_
      indexGroups := fun nomination member => by
        simpa using List.find?_eq_none.mp noIndex nomination member }
    · cases known : source.lookupUniqueId id with
      | ok declaration =>
          obtain ⟨member, rfl⟩ := lookupUniqueId_ok_mem known
          exact (fields.1 declaration member).2
      | error error =>
          have absent : ∀ declaration ∈ source.fields, declaration.id ≠ id := fun declaration member same => by
            have := (fields.1 declaration member).1
            rw [same, known] at this; cases this
          rw [lookupUniqueId_of_absent absent] at known
          cases known
          refine lookupUniqueId_of_absent fun declaration member same => ?_
          have := fields.2 declaration member
          rw [same, lookupUniqueId_of_absent absent] at this
          cases this
    · have step := List.findSome?_eq_none_iff.mp noGate declaration member
      simp only [gated] at step
      split at step
      · next same => simp only [same, ↓reduceIte]; simpa using step
      · next other => simp only [other, ↓reduceIte]; simpa using step

namespace Relates

variable {move : FieldRelocation} {origin : GroupPath} {source target : FlatModel}

private theorem fields_iff (related : move.Relates origin source target) (declaration : FlatFieldDecl) :
    declaration ∈ target.fields ↔ ∃ prior ∈ source.fields, move.place prior = declaration := by
  constructor
  · intro member
    cases known : source.lookupUniqueId declaration.id with
    | error error => have := related.known declaration member; rw [known] at this; cases this
    | ok prior =>
        have ⟨priorMember, _⟩ := lookupUniqueId_ok_mem known
        have held := related.lookup declaration.id
        rw [known] at held
        have := lookupUniqueId_of_mem member (by rw [held]; rfl)
        rw [held] at this
        exact ⟨prior, priorMember, by simpa [Except.map] using this⟩
  · rintro ⟨prior, member, rfl⟩
    have held := related.lookup prior.id
    rw [related.unique prior member] at held
    exact (lookupUniqueId_ok_mem held).1

/-- The moved field's own entry: every other declaration stands as it was. -/
private theorem group_of_place (related : move.Relates origin source target) {declaration : FlatFieldDecl}
    (member : declaration ∈ source.fields) {path : GroupPath} (keeps : move.keepsGroup origin path = true) :
    path.isPrefixOf (move.place declaration).groupPath = path.isPrefixOf declaration.groupPath := by
  unfold place
  split
  · next same =>
      obtain ⟨moved, found, rfl, _⟩ := related.moved
      have := related.unique declaration member
      rw [same, found] at this
      cases this
      exact keepsGroup_iff.mp keeps
  · rfl

private theorem atLevel (related : move.Relates origin source target) (level : RepeatableLevel) :
    target.repeatableGroupAtLevel? level = source.repeatableGroupAtLevel? level := by
  simp only [FlatModel.repeatableGroupAtLevel?, related.groups]

private theorem scopeFor (related : move.Relates origin source target) (path : GroupPath) :
    target.repeatableScopeForGroupPath path = source.repeatableScopeForGroupPath path := by
  simp only [FlatModel.repeatableScopeForGroupPath, related.groups]

private theorem axesFor (related : move.Relates origin source target) (scope : List RepeatableLevel) :
    target.repeatableAxesForScope? scope = source.repeatableAxesForScope? scope := by
  induction scope with
  | nil => rfl
  | cons level levels ih => simp only [FlatModel.repeatableAxesForScope?, related.atLevel, ih]

private theorem overLimit (related : move.Relates origin source target) (scope : List RepeatableLevel) (path : List Nat) :
    target.addressOverLimit? scope path = source.addressOverLimit? scope path := by
  simp only [FlatModel.addressOverLimit?, related.axesFor]

private theorem coordinates (related : move.Relates origin source target) (path : GroupPath) (environment : Env) :
    target.groupCoordinates path environment = source.groupCoordinates path environment := by
  simp only [FlatModel.groupCoordinates, related.groups]

private theorem contributes (related : move.Relates origin source target) {path : GroupPath}
    (keeps : move.keepsGroup origin path = true) :
    target.groupContributesField path = source.groupContributesField path := by
  rw [Bool.eq_iff_iff]
  simp only [FlatModel.groupContributesField, List.any_eq_true]
  constructor
  · rintro ⟨declaration, member, held⟩
    obtain ⟨prior, priorMember, rfl⟩ := (related.fields_iff declaration).mp member
    exact ⟨prior, priorMember, by rwa [related.group_of_place priorMember keeps] at held⟩
  · rintro ⟨prior, member, held⟩
    exact ⟨move.place prior, (related.fields_iff _).mpr ⟨prior, member, rfl⟩, by
      rwa [related.group_of_place member keeps]⟩

private theorem hasGroup (related : move.Relates origin source target) {path : GroupPath}
    (keeps : move.keepsGroup origin path = true) :
    target.hasGroupPath path = source.hasGroupPath path := by
  simp only [FlatModel.hasGroupPath, related.contributes keeps, related.groups]

/-- A nonrepeatable field stands at coordinate one of its root wherever it lies, and it keeps its root. -/
private theorem rootCoordinate (related : move.Relates origin source target) {declaration : FlatFieldDecl}
    (member : declaration ∈ source.fields) (path : List Nat) :
    (source.groupCoordinates (move.place declaration).groupPath (declaration.repeatableScope.zip path)).head? =
      (source.groupCoordinates declaration.groupPath (declaration.repeatableScope.zip path)).head? := by
  unfold place
  split
  · next same =>
      obtain ⟨moved, found, rfl, scope⟩ := related.moved
      have := related.unique declaration member
      rw [same, found] at this
      cases this
      have roots := related.root
      rw [scope]
      cases left : declaration.groupPath <;> cases right : move.groupPath <;>
        simp_all [FlatModel.groupCoordinates, List.range_succ_eq_map] <;> (repeat' split) <;> rfl
  · rfl

/-- Every field keeps the first group of its path. -/
private theorem fieldRoot (related : move.Relates origin source target) {declaration : FlatFieldDecl}
    (member : declaration ∈ source.fields) :
    (move.place declaration).groupPath.head? = declaration.groupPath.head? := by
  unfold place
  split
  · next same =>
      obtain ⟨moved, found, rfl, _⟩ := related.moved
      have := related.unique declaration member
      rw [same, found] at this
      cases this
      exact related.root.symm
  · rfl

end Relates

/-- Two checked documents holding the same rows and the same placed cells, whatever the order their cells
are listed in. Both models name a cell by its field id, so the moved value stands at one address in both. -/
structure Agrees {source target : FlatModel} (before : CheckedDocument source) (after : CheckedDocument target) :
    Prop where
  rows : after.source.instantiatedRows = before.source.instantiatedRows
  placement : ∀ address, after.placementAt? address = before.placementAt? address
  cells : ∀ placement, placement ∈ after.checkedCells ↔ placement ∈ before.checkedCells

namespace Agrees

variable {move : FieldRelocation} {origin : GroupPath} {source target : FlatModel}
  {before : CheckedDocument source} {after : CheckedDocument target}

private theorem hasRow (agrees : Agrees before after) : after.hasRow = before.hasRow := by
  funext row; simp only [CheckedDocument.hasRow, agrees.rows]

private theorem cellAddress (related : move.Relates origin source target) (hasRow : RowAddr → Bool) (address : CellAddr) :
    validateCellAddress target hasRow address =
      (validateCellAddress source hasRow address).map move.place := by
  unfold validateCellAddress validateCellAddressShape
  rw [related.lookup]
  cases source.lookupUniqueId address.field with
  | error _ => rfl
  | ok declaration =>
    simp only [Except.map, Except.mapError, bind, Except.bind, place_scope, throw, throwThe,
      MonadExceptOf.throw, pure, Except.pure]
    by_cases depth : address.path.length = declaration.repeatableScope.length
    · cases zero : address.path.any (· == 0)
      · simp only [depth, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, place_scope]
        split <;> rfl
      · simp [depth]
    · simp [depth]

/-- Every checked read answers alike, its addressing failures included. -/
private theorem read (agrees : Agrees before after) (related : move.Relates origin source target) (address : CellAddr) :
    after.read address = before.read address := by
  unfold CheckedDocument.read
  rw [cellAddress related, agrees.hasRow]
  cases validateCellAddress source before.hasRow address with
  | error _ => rfl
  | ok declaration =>
    simp only [Except.map, bind, Except.bind, CheckedDocument.readValidatedAddress, place_scope,
      related.overLimit, agrees.placement, agrees.hasRow]

/-- The scalar view both models' rules read is one function of the field id. -/
private theorem flatContext (agrees : Agrees before after) (related : move.Relates origin source target) :
    after.flatContext = before.flatContext := by
  simp only [CheckedDocument.flatContext, agrees.read related, CheckedDocument.storedTextAt, agrees.placement]

private theorem any_filterMap_congr {left right : List α} {select other : α → Option β} {holds : β → Bool}
    (same : ∀ value, value ∈ left ↔ value ∈ right) (alike : ∀ value, select value = other value) :
    (left.filterMap select).any holds = (right.filterMap other).any holds := by
  rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_filterMap, same, alike]

/-- A group that holds the moved field in both models or in neither has one presence state. -/
private theorem groupPresence (agrees : Agrees before after) (related : move.Relates origin source target)
    {path : GroupPath} (keeps : move.keepsGroup origin path = true) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel) :
    after.groupPresenceState path environment relevance structuralError released =
      before.groupPresenceState path environment relevance structuralError released := by
  simp only [CheckedDocument.groupPresenceState, CheckedDocument.groupPresenceInput,
    CheckedDocument.groupPresenceInputFromCells, CheckedDocument.groupPresenceInputFromSlice,
    FlatModel.groupPresenceInputFromSlice, related.hasGroup keeps, CheckedDocument.resolveGroupPresenceScope,
    related.scopeFor, agrees.rows]
  split
  · rfl
  · cases (environment.pathForScope _).mapError CheckedDocument.CheckedGroupPresenceError.ofEnvBinding with
    | error _ => rfl
    | ok addressPrefix =>
      have rows : CheckedDocument.rowWithinGroup target path addressPrefix =
          CheckedDocument.rowWithinGroup source path addressPrefix := by
        funext row; simp only [CheckedDocument.rowWithinGroup, related.atLevel]
      have select : ∀ placement : CheckedCellPlacement,
          (match target.lookupUniqueId placement.address.field with
            | .ok declaration =>
                if path.isPrefixOf declaration.groupPath && addressPrefix.isPrefixOf placement.address.path &&
                    target.addressOverLimit? declaration.repeatableScope placement.address.path == some false then
                  some placement.cell else none
            | .error _ => none) =
          (match source.lookupUniqueId placement.address.field with
            | .ok declaration =>
                if path.isPrefixOf declaration.groupPath && addressPrefix.isPrefixOf placement.address.path &&
                    source.addressOverLimit? declaration.repeatableScope placement.address.path == some false then
                  some placement.cell else none
            | .error _ => none) := by
        intro placement
        rw [related.lookup]
        cases found : source.lookupUniqueId placement.address.field with
        | error _ => rfl
        | ok declaration =>
          simp only [Except.map, place_scope, related.overLimit,
            related.group_of_place (lookupUniqueId_ok_mem found).1 keeps]
      simp only [Except.map, rows, ResolvedGroupPresenceInput.derive, List.any_nil]
      congr 2 <;> congr 1 <;> exact any_filterMap_congr agrees.cells select

/-- The root whose content opens a rule's evaluation is dispatched from the same coordinates. -/
private theorem dispatched (agrees : Agrees before after) (related : move.Relates origin source target)
    {root : GroupPath} (keeps : move.keepsGroup origin root = true) (coordinate : Nat) :
    (after.validationDispatchedRoots root).contains coordinate =
      (before.validationDispatchedRoots root).contains coordinate := by
  rw [CheckedDocument.validationDispatchedRoots_eq, CheckedDocument.validationDispatchedRoots_eq,
    Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  simp only [FullValidationOccupancy.dispatchedOf, List.mem_append, List.mem_filterMap, agrees.rows,
    related.atLevel, related.scopeFor, related.coordinates, agrees.cells]
  refine or_congr Iff.rfl (exists_congr fun placement => and_congr Iff.rfl ?_)
  rw [related.lookup]
  cases found : source.lookupUniqueId placement.address.field with
  | error _ => rfl
  | ok declaration =>
    have member := (lookupUniqueId_ok_mem found).1
    simp only [Except.map, Except.toOption, bind, Option.bind, place_scope,
      related.group_of_place member keeps, related.rootCoordinate member]

end Agrees

end FieldRelocation

end A12UseCases.Transform
