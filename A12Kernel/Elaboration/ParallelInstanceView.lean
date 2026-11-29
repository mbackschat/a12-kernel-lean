module

public import A12Kernel.Elaboration.Flat.Model
public import A12Kernel.Elaboration.CheckedDocument
public import A12Kernel.Elaboration.Flat.Validity

@[expose] public section

/-! # The model one joined parallel instance reads

A parallel iteration evaluates each joined instance with one row of every pair group bound: the
target row and the partner row its key matches. Read statically, each pair group is then a
non-repeatable group, so the ordinary leaf elaborators accept its fields exactly as they accept any
fixed read. The view keeps every field identity, which lets a leaf elaborated against it evaluate
over the instance's joined reads (spec/07 §2; parallel-flat-leaves capture, 2026-10-14). A side
without a matching row is read at a row of its group the document does not instantiate, whose
fields read empty.
-/

namespace A12Kernel

/-- `model` with the repeatable groups at `groups` made non-repeatable and their levels removed
from every field scope. Other repeatable groups, including common outer frames, are untouched.
Joining nothing is `model` itself by definition, so an ordinary checked guard is already a guard
over that view. -/
def FlatModel.parallelInstanceView (model : FlatModel) : List GroupPath → FlatModel
  | [] => model
  | groups =>
      let joined := (model.repeatableGroups.filter (groups.contains ·.path)).map (·.level)
      model.withLists
        (model.fields.map fun field => { field with repeatableScope := field.repeatableScope.filter (!joined.contains ·) })
        (model.repeatableGroups.filter (!groups.contains ·.path))

theorem FlatFieldDecl.withoutLevels_eq (levels : List RepeatableLevel) (field : FlatFieldDecl) :
    field.withoutLevels levels = { field with repeatableScope := field.repeatableScope.filter (!levels.contains ·) } := by
  unfold FlatFieldDecl.withoutLevels FlatFieldDecl.withoutLevelsBy
  split
  · rfl
  · next untouched =>
      rw [List.filter_eq_self.mpr (by simpa using untouched)]

@[simp] theorem FlatFieldDecl.withoutLevels_id (levels : List RepeatableLevel) (field : FlatFieldDecl) :
    (field.withoutLevels levels).id = field.id := by
  unfold FlatFieldDecl.withoutLevels FlatFieldDecl.withoutLevelsBy; split <;> rfl

@[simp] theorem FlatFieldDecl.withoutLevels_groupPath (levels : List RepeatableLevel) (field : FlatFieldDecl) :
    (field.withoutLevels levels).groupPath = field.groupPath := by
  unfold FlatFieldDecl.withoutLevels FlatFieldDecl.withoutLevelsBy; split <;> rfl

@[simp] theorem FlatFieldDecl.withoutLevels_path (levels : List RepeatableLevel) (field : FlatFieldDecl) :
    (field.withoutLevels levels).path = field.path := by
  unfold FlatFieldDecl.withoutLevels FlatFieldDecl.withoutLevelsBy; split <;> rfl

private theorem zipIdx_map (f : α → β) : ∀ (xs : List α) (start : Nat),
    (xs.map f).zipIdx start = (xs.zipIdx start).map fun entry => (f entry.1, entry.2)
  | [], _ => rfl
  | x :: rest, start => by
      rw [List.map_cons, List.zipIdx_cons, List.zipIdx_cons, List.map_cons, zipIdx_map f rest (start + 1)]

private theorem prefixEntriesBy_withoutLevels (levels : List RepeatableLevel) (fields : List FlatFieldDecl) :
    prefixEntriesBy (·.groupPath) (fields.map (·.withoutLevels levels)) =
      (prefixEntriesBy (·.groupPath) fields).map fun entry => (entry.1, entry.2.withoutLevels levels) := by
  unfold prefixEntriesBy
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext field
  simp

/-- A clean lookup's tables read as a parallel instance view's: the same slots, read with `levels` dropped
from every field's scope and without the groups at `groups`. Every table over the view's groups that a
dropped group would shift, and every derived list, is rebuilt over the view's lists when first read. -/
def FlatLookup.joined (base : FlatLookup) (levels : List RepeatableLevel) (groups : List GroupPath)
    (clean : base.droppedLevels = [] ∧ base.droppedGroups = [])
    (levelSet : ShortSet RepeatableLevel) (levelSetEq : levelSet.contains = levels.contains)
    (groupSet : ShortSet GroupPath) (groupSetEq : groupSet.contains = groups.contains)
    (fields : List FlatFieldDecl) (fieldsEq : fields = base.fields.map (·.withoutLevels levels))
    (repeatableGroups : List RepeatableGroupDecl)
    (groupsEq : repeatableGroups = base.repeatableGroups.filter (!groups.contains ·.path)) : FlatLookup where
  fields
  repeatableGroups
  slots := base.slots
  slots_pos := base.slots_pos
  droppedLevels := levels
  droppedGroups := groups
  droppedLevelSet := levelSet
  droppedLevelSet_eq := levelSetEq
  droppedGroupSet := groupSet
  droppedGroupSet_eq := groupSetEq
  byId := base.byId
  byId_eq slot := by
    have read := base.byId_eq slot
    rw [clean.1, scopedSlot_nil] at read
    rw [scopedSlot_eq, read, getD_slotted_map _ _ _ (fun _ => FlatFieldDecl.withoutLevels_id _ _), fieldsEq]
  byIdAt := base.byIdAt
  byIdAt_eq slot := by
    have read := base.byIdAt_eq slot
    rw [clean.1, scopedSlotAt_nil] at read
    rw [scopedSlotAt_eq, read, getD_slotted_map (fun entry : FlatFieldDecl × Nat => entry.1.id)
      (fun entry => entry.1.id) (fun entry => (entry.1.withoutLevels levels, entry.2))
      (fun _ => FlatFieldDecl.withoutLevels_id _ _), fieldsEq, zipIdx_map]
  byPath := base.byPath
  byPath_eq slot := by
    have read := base.byPath_eq slot
    rw [clean.1, scopedSlot_nil] at read
    rw [scopedSlot_eq, read, getD_slotted_map (fun declaration : FlatFieldDecl => (hash declaration.path).toNat)
      (fun declaration => (hash declaration.path).toNat) (·.withoutLevels levels)
      (fun _ => by rw [FlatFieldDecl.withoutLevels_path]), fieldsEq]
  byGroupPath := base.byGroupPath
  byGroupPath_eq slot := by
    have read := base.byGroupPath_eq slot
    rw [clean.2, keptSlot_nil] at read
    rw [keptSlot_eq, read, getD_slotted_filter, groupsEq]
  byLevel := base.byLevel
  byLevel_eq slot := by
    have read := base.byLevel_eq slot
    rw [clean.2, keptSlot_nil] at read
    rw [keptSlot_eq, read, getD_slotted_filter, groupsEq]
  byIndexField := base.byIndexField
  byIndexField_eq slot := by
    have read := base.byIndexField_eq slot
    rw [clean.2, keptSlot_nil] at read
    have commute : (base.repeatableGroups.filter (·.indexField.isSome)).filter (!groups.contains ·.path) =
        (base.repeatableGroups.filter (!groups.contains ·.path)).filter (·.indexField.isSome) := by
      rw [List.filter_filter, List.filter_filter]
      exact List.filter_congr fun _ _ => Bool.and_comm _ _
    rw [keptSlot_eq, read, getD_slotted_filter, commute, groupsEq]
  byIndexFieldAt := .mk fun _ =>
    slotted base.slots (·.1.indexField.getD 0) (repeatableGroups.zipIdx.filter (·.1.indexField.isSome))
  byIndexFieldAt_eq := rfl
  levelDepths := .mk fun _ => repeatableGroups.map fun group => (group.level, group.path.length)
  levelDepths_eq := rfl
  subtreeFields := base.subtreeFields
  subtreeFields_eq slot := by
    have read := base.subtreeFields_eq slot
    rw [clean.1, scopedPrefixSlot_nil] at read
    rw [scopedPrefixSlot_eq, read, getD_slotted_map (fun entry : GroupPath × FlatFieldDecl => (hash entry.1).toNat)
      (fun entry => (hash entry.1).toNat) (fun entry => (entry.1, entry.2.withoutLevels levels)) (fun _ => rfl),
      fieldsEq, prefixEntriesBy_withoutLevels]
  deepestGroupPath := base.deepestGroupPath
  deepestGroupPath_eq := by rw [base.deepestGroupPath_eq, fieldsEq, List.foldl_map]; simp
  deepestScope := .mk fun _ => fields.foldl (fun deepest field => max deepest field.repeatableScope.length) 0
  deepestScope_eq := rfl
  indexFields := .mk fun _ => repeatableGroups.filterMap (·.indexField)
  indexFields_eq := rfl
  levelParents := .mk fun _ => repeatableParentPairs repeatableGroups
  levelParents_eq := rfl
  messageNames := .mk fun _ => let names := messageFieldNamesOf fields
    (names.length + 1, slotted (names.length + 1) (·.1) names)
  messageNames_eq := rfl
  subtreeGroups := .mk fun _ => slotted base.slots (fun entry => (hash entry.1).toNat) (prefixEntriesBy (·.path) repeatableGroups)
  subtreeGroups_eq := rfl

/-- `fields` with the levels in `set` dropped from every scope. The set is a parameter, so the compiled loop
tests the one set its caller built. -/
def FlatFieldDecl.withoutLevelsIn (set : ShortSet RepeatableLevel) (fields : List FlatFieldDecl) : List FlatFieldDecl :=
  fields.map (·.withoutLevelsBy set.contains)

theorem FlatFieldDecl.withoutLevelsIn_of (levels : List RepeatableLevel) (fields : List FlatFieldDecl) :
    FlatFieldDecl.withoutLevelsIn (ShortSet.of levels) fields = fields.map (·.withoutLevels levels) := by
  unfold withoutLevelsIn FlatFieldDecl.withoutLevels
  rw [ShortSet.contains_of]

/-- The groups whose path `set` holds, or, with `held` false, the others. -/
def RepeatableGroupDecl.filterIn (set : ShortSet GroupPath) (held : Bool) (groups : List RepeatableGroupDecl) :
    List RepeatableGroupDecl :=
  groups.filter (set.contains ·.path == held)

theorem RepeatableGroupDecl.filterIn_of (paths : List GroupPath) (groups : List RepeatableGroupDecl) :
    RepeatableGroupDecl.filterIn (ShortSet.of paths) true groups = groups.filter (paths.contains ·.path) ∧
      RepeatableGroupDecl.filterIn (ShortSet.of paths) false groups = groups.filter (!paths.contains ·.path) := by
  unfold filterIn
  rw [ShortSet.contains_of]
  constructor <;> congr 1 <;> funext group <;> cases paths.contains group.path <;> rfl

/-- `FlatModel.parallelInstanceView`, its lookup read from the model's own tables when the model built them
(`FlatLookup.joined`), each field outside the joined groups shared with the model, and the joined paths and
levels tested in sets: a computation joins every indexed group, so a list test per group and per field made
planning a model with a joined computation per block grow with its size cubed (scaling guard, 2026-11-29). -/
def FlatModel.parallelInstanceViewFast (model : FlatModel) : List GroupPath → FlatModel
  | [] => model
  | groups =>
      let joinedSet := ShortSet.of groups
      let levels := (RepeatableGroupDecl.filterIn joinedSet true model.repeatableGroups).map (·.level)
      let levelSet := ShortSet.of levels
      let fields := FlatFieldDecl.withoutLevelsIn levelSet model.fields
      let repeatableGroups := RepeatableGroupDecl.filterIn joinedSet false model.repeatableGroups
      { model with fields, repeatableGroups
                   lookup := model.lookup.lift fun cached => Squash.mk (Thunk.mk fun _ =>
                     let base := cached.get
                     if clean : base.BuiltFrom model ∧ base.droppedLevels = [] ∧ base.droppedGroups = [] then
                       base.joined levels groups clean.2 levelSet (ShortSet.contains_of levels) joinedSet
                         (ShortSet.contains_of groups) fields
                         ((FlatFieldDecl.withoutLevelsIn_of levels model.fields).trans (by rw [clean.1.1]))
                         repeatableGroups
                         ((RepeatableGroupDecl.filterIn_of groups model.repeatableGroups).2.trans
                           (by rw [clean.1.2]))
                     else FlatLookup.of fields repeatableGroups) }

@[csimp] theorem FlatModel.parallelInstanceView_eq_fast :
    @FlatModel.parallelInstanceView = @FlatModel.parallelInstanceViewFast := by
  funext model groups
  cases groups with
  | nil => rfl
  | cons group rest =>
      simp only [parallelInstanceView, parallelInstanceViewFast, FlatModel.withLists,
        (RepeatableGroupDecl.filterIn_of (group :: rest) _).1, (RepeatableGroupDecl.filterIn_of (group :: rest) _).2,
        FlatFieldDecl.withoutLevelsIn_of]
      congr 1
      · exact List.map_congr_left fun field _ => (field.withoutLevels_eq _).symm
      · exact Subsingleton.elim _ _

theorem FlatModel.validate_parallelInstanceView {model : FlatModel} (joined : List GroupPath)
    (valid : model.validate = .ok ()) : (model.parallelInstanceView joined).validate = .ok () := by
  cases joined with
  | nil => exact valid
  | cons group rest => exact model.validate_ok_of_joined _ (group :: rest) rfl rfl valid

/-- The model check of a parallel instance view, read from its model's: a view of a well-formed model is
well formed (`FlatModel.validate_ok_of_joined`), so only a view of an ill-formed model runs its own. A caller
installs it as `⟨.pure check.1, check.2⟩` with `have`, as `FlatModel.Validity` describes. -/
def FlatModel.joinedCheck (model : FlatModel) [FlatModel.Validity model] (joined : List GroupPath) :
    {outcome // outcome = (model.parallelInstanceView joined).checkValidity} :=
  match valid : model.validated with
  | .ok () => ⟨.ok ⟨validate_parallelInstanceView joined (model.validate_of_validated valid)⟩,
      (checkedOutcome_of_ok _).symm⟩
  | .error _ => ⟨_, rfl⟩

/-- The first row of `group` beside `outer` that the document does not instantiate, beyond the
group's capacity when every row within it is taken. Every slot of a row that does not exist reads
clean empty, which is the account chosen for an unmatched side: its non-key fields read empty, as the
Kernel's values show where a free row exists (joined-carrier-limits capture, rows `u01b`–`u03b`,
2026-10-14). The index slot reads empty too, as a presence test of a side's own key
field measures ([spec/07 §2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row)). A full group gets the same reading, measured for an unmatched error side's keyed read and
own-key presence test (spec/07 §2.4). None only when a frame level
lies between `outer` and `group`. Bindings of `outer` outside the group's frames are dropped, so a
target row's environment serves. -/
def CheckedDocument.keyOnlyEnvironment? (document : CheckedDocument model) (outer : Env)
    (group : RepeatableGroupDecl) : Option Env := do
  let scope := model.repeatableScopeForGroupPath group.path
  let ancestors ← (outer.pathForScope scope.dropLast).toOption
  let taken := document.source.instantiatedRows
  -- `taken.length + 1` candidates cannot all be instantiated, so a free row always exists.
  let free ← ((List.range (taken.length + 1)).map (· + 1)).find? fun index =>
    !taken.contains { group := group.level, path := ancestors ++ [index] }
  pure (outer.filter (scope.dropLast.contains ·.1) ++ [(group.level, free)])

end A12Kernel
