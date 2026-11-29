module

public import A12Kernel.Elaboration.Flat.Types

@[expose] public section

/-! # Model lookups through the cached tables

The forms of the model's lookups by field id and by path that read `FlatModel.lookup` instead of scanning
a list. Each is proved equal to its list scan, and `@[csimp]` theorems beside the scans make these the
compiled forms, so proofs and kernel-reduced cases keep the scans
([LF228](../../../docs/LEAN-FINDINGS.md)). Lowering resolves every operand of every rule and computation,
and runtime reads resolve fields per read, so a scan per lookup grew both with the model's size squared
(scaling guard, 2026-11-16). -/

namespace A12Kernel

theorem FlatFieldDecl.withoutLevels_nil (field : FlatFieldDecl) : field.withoutLevels [] = field := by
  unfold FlatFieldDecl.withoutLevels FlatFieldDecl.withoutLevelsBy; simp

theorem scopedSlot_eq (levels : List RepeatableLevel) (slot : List FlatFieldDecl) :
    scopedSlot levels slot = slot.map (·.withoutLevels levels) := by
  unfold scopedSlot
  split
  · next empty => rw [List.isEmpty_iff.mp empty]; simp [FlatFieldDecl.withoutLevels_nil]
  · rfl

theorem scopedSlotAt_eq (levels : List RepeatableLevel) (slot : List (FlatFieldDecl × Nat)) :
    scopedSlotAt levels slot = slot.map fun entry => (entry.1.withoutLevels levels, entry.2) := by
  unfold scopedSlotAt
  split
  · next empty => rw [List.isEmpty_iff.mp empty]; simp [FlatFieldDecl.withoutLevels_nil]
  · rfl

theorem scopedPrefixSlot_eq (levels : List RepeatableLevel) (slot : List (GroupPath × FlatFieldDecl)) :
    scopedPrefixSlot levels slot = slot.map fun entry => (entry.1, entry.2.withoutLevels levels) := by
  unfold scopedPrefixSlot
  split
  · next empty => rw [List.isEmpty_iff.mp empty]; simp [FlatFieldDecl.withoutLevels_nil]
  · rfl

theorem keptSlot_eq (dropped : List GroupPath) (slot : List RepeatableGroupDecl) :
    keptSlot dropped slot = slot.filter (!dropped.contains ·.path) := by
  unfold keptSlot
  split
  · next empty => rw [List.isEmpty_iff.mp empty]; exact (List.filter_eq_self.mpr (by simp)).symm
  · rfl

theorem scopedSlot_nil (slot : List FlatFieldDecl) : scopedSlot [] slot = slot := rfl
theorem scopedSlotAt_nil (slot : List (FlatFieldDecl × Nat)) : scopedSlotAt [] slot = slot := rfl
theorem scopedPrefixSlot_nil (slot : List (GroupPath × FlatFieldDecl)) : scopedPrefixSlot [] slot = slot := rfl
theorem keptSlot_nil (slot : List RepeatableGroupDecl) : keptSlot [] slot = slot := rfl

/-- `scopedSlot` testing membership in a set equal to the list. -/
def scopedSlotIn (levels : List RepeatableLevel) (set : ShortSet RepeatableLevel) (slot : List FlatFieldDecl) : List FlatFieldDecl :=
  if levels.isEmpty then slot else slot.map (·.withoutLevelsBy set.contains)

def scopedSlotAtIn (levels : List RepeatableLevel) (set : ShortSet RepeatableLevel) (slot : List (FlatFieldDecl × Nat)) :
    List (FlatFieldDecl × Nat) :=
  if levels.isEmpty then slot else slot.map fun entry => (entry.1.withoutLevelsBy set.contains, entry.2)

def keptSlotIn (dropped : List GroupPath) (set : ShortSet GroupPath) (slot : List RepeatableGroupDecl) :
    List RepeatableGroupDecl :=
  if dropped.isEmpty then slot else slot.filter (!set.contains ·.path)

theorem scopedSlotIn_eq {levels : List RepeatableLevel} {set : ShortSet RepeatableLevel} (same : set.contains = levels.contains)
    (slot : List FlatFieldDecl) : scopedSlotIn levels set slot = scopedSlot levels slot := by
  unfold scopedSlotIn scopedSlot FlatFieldDecl.withoutLevels
  rw [same]

theorem scopedSlotAtIn_eq {levels : List RepeatableLevel} {set : ShortSet RepeatableLevel} (same : set.contains = levels.contains)
    (slot : List (FlatFieldDecl × Nat)) : scopedSlotAtIn levels set slot = scopedSlotAt levels slot := by
  unfold scopedSlotAtIn scopedSlotAt FlatFieldDecl.withoutLevels
  rw [same]

theorem keptSlotIn_eq {dropped : List GroupPath} {set : ShortSet GroupPath} (same : set.contains = dropped.contains)
    (slot : List RepeatableGroupDecl) : keptSlotIn dropped set slot = keptSlot dropped slot := by
  unfold keptSlotIn keptSlot
  rw [same]

/-- One slot of each table, read through the levels and groups the tables drop. -/
def FlatLookup.idSlot (tables : FlatLookup) (slot : Nat) : List FlatFieldDecl :=
  scopedSlotIn tables.droppedLevels tables.droppedLevelSet (tables.byId.getD slot [])

def FlatLookup.idAtSlot (tables : FlatLookup) (slot : Nat) : List (FlatFieldDecl × Nat) :=
  scopedSlotAtIn tables.droppedLevels tables.droppedLevelSet (tables.byIdAt.getD slot [])

def FlatLookup.pathSlot (tables : FlatLookup) (slot : Nat) : List FlatFieldDecl :=
  scopedSlotIn tables.droppedLevels tables.droppedLevelSet (tables.byPath.getD slot [])

def FlatLookup.groupPathSlot (tables : FlatLookup) (slot : Nat) : List RepeatableGroupDecl :=
  keptSlotIn tables.droppedGroups tables.droppedGroupSet (tables.byGroupPath.getD slot [])

def FlatLookup.levelSlot (tables : FlatLookup) (slot : Nat) : List RepeatableGroupDecl :=
  keptSlotIn tables.droppedGroups tables.droppedGroupSet (tables.byLevel.getD slot [])

def FlatLookup.indexFieldSlot (tables : FlatLookup) (slot : Nat) : List RepeatableGroupDecl :=
  keptSlotIn tables.droppedGroups tables.droppedGroupSet (tables.byIndexField.getD slot [])

/-- The fields of one subtree slot under `path`, scoping only the fields it returns: a shallow prefix's slot
holds nearly every field, so scoping the slot before filtering it made each read of a view linear in the
model (scaling guard, 2026-11-29). -/
def FlatLookup.subtreeAt (tables : FlatLookup) (slot : Nat) (path : GroupPath) : List FlatFieldDecl :=
  scopedSlotIn tables.droppedLevels tables.droppedLevelSet
    (((tables.subtreeFields.getD slot []).filter (·.1 == path)).map (·.2))

/-- Whether one subtree slot holds a field under `path`; scoping keeps every prefix, so it reads the slot as built. -/
def FlatLookup.subtreeHas (tables : FlatLookup) (slot : Nat) (path : GroupPath) : Bool :=
  (tables.subtreeFields.getD slot []).any (·.1 == path)

theorem FlatLookup.idSlot_eq (tables : FlatLookup) (slot : Nat) :
    tables.idSlot slot = (slotted tables.slots (·.id) tables.fields).getD slot [] := by
  rw [idSlot, scopedSlotIn_eq tables.droppedLevelSet_eq]; exact tables.byId_eq slot

theorem FlatLookup.idAtSlot_eq (tables : FlatLookup) (slot : Nat) :
    tables.idAtSlot slot = (slotted tables.slots (·.1.id) tables.fields.zipIdx).getD slot [] := by
  rw [idAtSlot, scopedSlotAtIn_eq tables.droppedLevelSet_eq]; exact tables.byIdAt_eq slot

theorem FlatLookup.pathSlot_eq (tables : FlatLookup) (slot : Nat) :
    tables.pathSlot slot =
      (slotted tables.slots (fun declaration => (hash declaration.path).toNat) tables.fields).getD slot [] := by
  rw [pathSlot, scopedSlotIn_eq tables.droppedLevelSet_eq]; exact tables.byPath_eq slot

theorem FlatLookup.groupPathSlot_eq (tables : FlatLookup) (slot : Nat) :
    tables.groupPathSlot slot =
      (slotted tables.slots (fun group => (hash group.path).toNat) tables.repeatableGroups).getD slot [] := by
  rw [groupPathSlot, keptSlotIn_eq tables.droppedGroupSet_eq]; exact tables.byGroupPath_eq slot

theorem FlatLookup.levelSlot_eq (tables : FlatLookup) (slot : Nat) :
    tables.levelSlot slot = (slotted tables.slots (·.level) tables.repeatableGroups).getD slot [] := by
  rw [levelSlot, keptSlotIn_eq tables.droppedGroupSet_eq]; exact tables.byLevel_eq slot

theorem FlatLookup.indexFieldSlot_eq (tables : FlatLookup) (slot : Nat) :
    tables.indexFieldSlot slot = (slotted tables.slots (·.indexField.getD 0)
      (tables.repeatableGroups.filter (·.indexField.isSome))).getD slot [] := by
  rw [indexFieldSlot, keptSlotIn_eq tables.droppedGroupSet_eq]; exact tables.byIndexField_eq slot

theorem FlatLookup.subtreeAt_eq (tables : FlatLookup) (slot : Nat) (path : GroupPath) :
    tables.subtreeAt slot path = (((slotted tables.slots (fun entry => (hash entry.1).toNat)
      (prefixEntriesBy (·.groupPath) tables.fields)).getD slot []).filter (·.1 == path)).map (·.2) := by
  rw [subtreeAt, scopedSlotIn_eq tables.droppedLevelSet_eq, ← tables.subtreeFields_eq slot, scopedSlot_eq,
    scopedPrefixSlot_eq, List.filter_map, List.map_map, List.map_map]
  rfl

theorem FlatLookup.subtreeHas_eq (tables : FlatLookup) (slot : Nat) (path : GroupPath) :
    tables.subtreeHas slot path = ((slotted tables.slots (fun entry => (hash entry.1).toNat)
      (prefixEntriesBy (·.groupPath) tables.fields)).getD slot []).any (·.1 == path) := by
  rw [← tables.subtreeFields_eq slot, subtreeHas, scopedPrefixSlot_eq, List.any_map]
  rfl

/-- The tables were built from `model`'s current lists. -/
def FlatLookup.BuiltFrom (tables : FlatLookup) (model : FlatModel) : Prop :=
  tables.fields = model.fields ∧ tables.repeatableGroups = model.repeatableGroups

/-- The pointer test answers at once for the tables a model built itself; after a structure update replaced
a list, the lists are compared. -/
instance (tables : FlatLookup) (model : FlatModel) : Decidable (tables.BuiltFrom model) :=
  @instDecidableAnd _ _ (withPtrEqDecEq _ _ fun _ => inferInstance) (withPtrEqDecEq _ _ fun _ => inferInstance)

/-- `slow ()`, the scan a model lookup stands for. Its compiled form, `A12Kernel.FlatModel.viaLookupFast`,
computes it by `fast` from the model's tables when they were built from its lists. The scan stays the
definition so proofs and kernel-reduced cases reduce it: the tables file paths by `hash`, which the kernel
cannot evaluate, so a `decide` through a lookup that read them stalled (cold review of P4, 2026-11-17).
`slow` is a function so the scan runs only on the fallback: an argument is evaluated before the call. -/
def FlatModel.viaLookup (_model : FlatModel) (_fast : FlatLookup → β) (slow : Unit → β)
    (_agree : ∀ tables : FlatLookup, tables.fields = _model.fields →
      tables.repeatableGroups = _model.repeatableGroups → _fast tables = slow ()) : β :=
  slow ()

/-- `A12Kernel.FlatModel.viaLookup` reading the model's tables. -/
def FlatModel.viaLookupFast (model : FlatModel) (fast : FlatLookup → β) (slow : Unit → β)
    (agree : ∀ tables : FlatLookup, tables.fields = model.fields →
      tables.repeatableGroups = model.repeatableGroups → fast tables = slow ()) : β :=
  Quot.lift (fun (cached : Thunk FlatLookup) =>
      if built : cached.get.BuiltFrom model then fast cached.get else slow ())
    (fun first second _ => by
      have settle : ∀ cached : Thunk FlatLookup,
          (if built : cached.get.BuiltFrom model then fast cached.get else slow ()) = slow () := by
        intro cached
        split
        · next built => exact agree _ built.1 built.2
        · rfl
      rw [settle first, settle second])
    model.lookup

theorem FlatModel.viaLookup_eq (model : FlatModel) (fast : FlatLookup → β) (slow : Unit → β) agree :
    model.viaLookup fast slow agree = slow () :=
  rfl

@[csimp] theorem FlatModel.viaLookup_eq_fast : @FlatModel.viaLookup = @FlatModel.viaLookupFast := by
  funext β model fast slow agree
  show slow () = _
  unfold viaLookupFast
  induction model.lookup using Quot.ind with
  | mk cached =>
      show slow () = (if built : cached.get.BuiltFrom model then fast cached.get else slow ())
      split
      · next built => exact (agree _ built.1 built.2).symm
      · rfl

/-- The model with its field and repeatable-group lists replaced and lookup tables built over the new lists.
A structure update keeps the old tables, so every lookup on the result compared its whole lists to theirs
before scanning: a parallel rule's instance view, built per leaf, made checking a model's rules grow with its
size squared, at 1,775 billion instructions for 128 scaling blocks (2026-11-16). -/
def FlatModel.withLists (model : FlatModel) (fields : List FlatFieldDecl)
    (repeatableGroups : List RepeatableGroupDecl) : FlatModel :=
  { model with fields, repeatableGroups
               lookup := Squash.mk (Thunk.mk fun _ => FlatLookup.of fields repeatableGroups) }

/-- Each repeatable group's level with its model depth, in declaration order. -/
def FlatModel.levelDepths (model : FlatModel) : List (RepeatableLevel × Nat) :=
  model.viaLookup (·.levelDepths.get)
    (fun _ => model.repeatableGroups.map fun group => (group.level, group.path.length)) (by
      intro tables _ groups
      rw [tables.levelDepths_eq, groups])

theorem FlatModel.levelDepths_eq (model : FlatModel) :
    model.levelDepths = model.repeatableGroups.map fun group => (group.level, group.path.length) :=
  viaLookup_eq ..

/-- The longest group path a field declares. -/
def FlatModel.deepestGroupPath (model : FlatModel) : Nat :=
  model.viaLookup (·.deepestGroupPath)
    (fun _ => model.fields.foldl (fun deepest field => max deepest field.groupPath.length) 0) (by
      intro tables fields _
      rw [tables.deepestGroupPath_eq, fields])

theorem FlatModel.deepestGroupPath_eq (model : FlatModel) :
    model.deepestGroupPath = model.fields.foldl (fun deepest field => max deepest field.groupPath.length) 0 :=
  viaLookup_eq ..

/-- The longest repeatable scope a field declares. -/
def FlatModel.deepestScope (model : FlatModel) : Nat :=
  model.viaLookup (·.deepestScope.get)
    (fun _ => model.fields.foldl (fun deepest field => max deepest field.repeatableScope.length) 0) (by
      intro tables fields _
      rw [tables.deepestScope_eq, fields])

theorem FlatModel.deepestScope_eq (model : FlatModel) :
    model.deepestScope = model.fields.foldl (fun deepest field => max deepest field.repeatableScope.length) 0 :=
  viaLookup_eq ..

/-- The repeatable groups' index fields, in declaration order. -/
def FlatModel.indexFields (model : FlatModel) : List FieldId :=
  model.viaLookup (·.indexFields.get) (fun _ => model.repeatableGroups.filterMap (·.indexField)) (by
    intro tables _ groups
    rw [tables.indexFields_eq, groups])

theorem FlatModel.indexFields_eq (model : FlatModel) :
    model.indexFields = model.repeatableGroups.filterMap (·.indexField) :=
  viaLookup_eq ..

/-- Each repeatable group's level with its nearest repeatable ancestor's. -/
def FlatModel.levelParents (model : FlatModel) : List (RepeatableLevel × RepeatableLevel) :=
  model.viaLookup (·.levelParents.get) (fun _ => repeatableParentPairs model.repeatableGroups) (by
    intro tables _ groups
    rw [tables.levelParents_eq, groups])

/-- The fields declaring `id`, in declaration order. -/
def FlatModel.fieldsWithId (model : FlatModel) (id : FieldId) : List FlatFieldDecl :=
  model.viaLookup (fun tables => (tables.idSlot (id % tables.slots)).filter (·.id == id))
    (fun _ => model.fields.filter (·.id == id)) (by
      intro tables fields _
      rw [tables.idSlot_eq, slotted_filter _ _ id tables.slots_pos (fun _ same => by simpa using same), fields])

/-- The fields at `path`, in declaration order. -/
def FlatModel.fieldsAtPath (model : FlatModel) (path : List String) : List FlatFieldDecl :=
  model.viaLookup
    (fun tables => (tables.pathSlot ((hash path).toNat % tables.slots)).filter (·.path == path))
    (fun _ => model.fields.filter (·.path == path)) (by
      intro tables fields _
      rw [tables.pathSlot_eq,
        slotted_filter _ _ _ tables.slots_pos (fun _ same => by rw [beq_iff_eq.mp same]), fields])

/-- The repeatable groups declared at `path`, in declaration order. -/
def FlatModel.repeatableGroupsAtPath (model : FlatModel) (path : GroupPath) : List RepeatableGroupDecl :=
  model.viaLookup
    (fun tables => (tables.groupPathSlot ((hash path).toNat % tables.slots)).filter (·.path == path))
    (fun _ => model.repeatableGroups.filter (·.path == path)) (by
      intro tables _ groups
      rw [tables.groupPathSlot_eq,
        slotted_filter _ _ _ tables.slots_pos (fun _ same => by rw [beq_iff_eq.mp same]), groups])

/-- The repeatable groups declared at `level`, in declaration order. -/
def FlatModel.repeatableGroupsAtLevel (model : FlatModel) (level : RepeatableLevel) : List RepeatableGroupDecl :=
  model.viaLookup (fun tables => (tables.levelSlot (level % tables.slots)).filter (·.level == level))
    (fun _ => model.repeatableGroups.filter (·.level == level)) (by
      intro tables _ groups
      rw [tables.levelSlot_eq, slotted_filter _ _ level tables.slots_pos (fun _ same => by simpa using same), groups])

/-- The repeatable groups whose index field is `field`, in declaration order. -/
def FlatModel.groupsWithIndexField (model : FlatModel) (field : FieldId) : List RepeatableGroupDecl :=
  model.viaLookup
    (fun tables => (tables.indexFieldSlot (field % tables.slots)).filter (·.indexField == some field))
    (fun _ => model.repeatableGroups.filter (·.indexField == some field)) (by
      intro tables _ groups
      rw [tables.indexFieldSlot_eq, slotted_filter _ _ field tables.slots_pos
        (fun group same => by rw [beq_iff_eq.mp same]; rfl), List.filter_filter, groups]
      apply List.filter_congr
      intro group _
      cases hit : group.indexField <;> simp [hit])

theorem FlatModel.groupsWithIndexField_eq (model : FlatModel) (field : FieldId) :
    model.groupsWithIndexField field = model.repeatableGroups.filter (·.indexField == some field) :=
  model.viaLookup_eq _ _ _

theorem FlatModel.repeatableGroupsAtLevel_eq (model : FlatModel) (level : RepeatableLevel) :
    model.repeatableGroupsAtLevel level = model.repeatableGroups.filter (·.level == level) :=
  model.viaLookup_eq _ _ _

theorem FlatModel.fieldsWithId_eq (model : FlatModel) (id : FieldId) :
    model.fieldsWithId id = model.fields.filter (·.id == id) :=
  model.viaLookup_eq _ _ _

theorem FlatModel.fieldsAtPath_eq (model : FlatModel) (path : List String) :
    model.fieldsAtPath path = model.fields.filter (·.path == path) :=
  model.viaLookup_eq _ _ _

theorem FlatModel.repeatableGroupsAtPath_eq (model : FlatModel) (path : GroupPath) :
    model.repeatableGroupsAtPath path = model.repeatableGroups.filter (·.path == path) :=
  model.viaLookup_eq _ _ _

/-- Whether a field is declared at `path`, through the tables. -/
def FlatModel.declaresFieldAt (model : FlatModel) (path : List String) : Bool :=
  !(model.fieldsAtPath path).isEmpty

theorem FlatModel.declaresFieldAt_eq (model : FlatModel) (path : List String) :
    model.declaresFieldAt path = model.fields.any (·.path == path) := by
  rw [declaresFieldAt, fieldsAtPath_eq, Bool.eq_iff_iff]
  simp [List.filter_eq_nil_iff]

/-- Whether a repeatable group is declared at `path`, through the tables. -/
def FlatModel.declaresRepeatableGroupAt (model : FlatModel) (path : GroupPath) : Bool :=
  !(model.repeatableGroupsAtPath path).isEmpty

theorem FlatModel.declaresRepeatableGroupAt_eq (model : FlatModel) (path : GroupPath) :
    model.declaresRepeatableGroupAt path = model.repeatableGroups.any (·.path == path) := by
  rw [declaresRepeatableGroupAt, repeatableGroupsAtPath_eq, Bool.eq_iff_iff]
  simp [List.filter_eq_nil_iff]

/-- Whether `declaration` is one of the model's fields, tested among the fields with its id. Elaborators
certify that a resolved declaration is the model's own, which scanned every field per resolution. -/
def FlatModel.declaresField (model : FlatModel) (declaration : FlatFieldDecl) : Bool :=
  (model.fieldsWithId declaration.id).contains declaration

theorem FlatModel.declaresField_eq (model : FlatModel) (declaration : FlatFieldDecl) :
    model.declaresField declaration = model.fields.contains declaration := by
  unfold declaresField
  rw [fieldsWithId_eq, Bool.eq_iff_iff]
  simp

def GroupPath.isPrefixOf : GroupPath → GroupPath → Bool
  | [], _ => true
  | _, [] => false
  | prefixHead :: prefixRest, segment :: pathRest =>
      prefixHead == segment && GroupPath.isPrefixOf prefixRest pathRest

theorem GroupPath.isPrefixOf_iff_prefix (pre path : GroupPath) : GroupPath.isPrefixOf pre path = true ↔ pre <+: path := by
  rw [List.prefix_iff_eq_take]
  induction pre generalizing path with
  | nil => simp [GroupPath.isPrefixOf]
  | cons head rest ih =>
      cases path with
      | nil => simp [GroupPath.isPrefixOf]
      | cons segment pathRest =>
          simp only [GroupPath.isPrefixOf, Bool.and_eq_true, beq_iff_eq, ih, List.length_cons, List.take_succ_cons,
            List.cons.injEq]

/-- One element's prefix entries at `path` leave the element exactly when `path` prefixes its path. -/
private theorem prefixEntries_at (x : α) : ∀ (groupPath path : GroupPath),
    (((List.range (groupPath.length + 1)).map fun k => (groupPath.take k, x)).filter (·.1 == path)).map (·.2) =
      if path.isPrefixOf groupPath then [x] else []
  | [], path => by cases path <;> simp [GroupPath.isPrefixOf]
  | segment :: groupPath, path => by
      rw [List.length_cons, List.range_succ_eq_map]
      cases path with
      | nil => simp [GroupPath.isPrefixOf, List.filter_map, Function.comp_def]
      | cons head path =>
          have rest := prefixEntries_at x groupPath path
          simp only [List.filter_map, Function.comp_def, List.map_map] at rest
          simp only [List.map_cons, List.map_map, List.filter_cons, List.filter_map, Function.comp_def,
            List.take_zero, List.take_succ_cons, GroupPath.isPrefixOf]
          by_cases same : head = segment
          · subst same
            simpa [Function.comp_def] using rest
          · simp [same, Ne.symm same]

/-- The entries at `path` are the elements whose path it prefixes, in order. -/
theorem prefixEntriesBy_at (pathOf : α → GroupPath) (xs : List α) (path : GroupPath) :
    ((prefixEntriesBy pathOf xs).filter (·.1 == path)).map (·.2) = xs.filter (path.isPrefixOf <| pathOf ·) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [prefixEntriesBy, List.flatMap_cons, List.filter_append, List.map_append, ← prefixEntriesBy, ih,
        prefixEntries_at, List.filter_cons]
      split <;> rfl

/-- The fields in `path`'s subtree, in declaration order, through the tables. -/
def FlatModel.subtreeFieldsAt (model : FlatModel) (path : GroupPath) : List FlatFieldDecl :=
  model.viaLookup
    (fun tables => tables.subtreeAt ((hash path).toNat % tables.slots) path)
    (fun _ => model.fields.filter (path.isPrefixOf ·.groupPath)) (by
      intro tables fields _
      rw [tables.subtreeAt_eq,
        slotted_filter _ _ _ tables.slots_pos (fun _ same => by rw [beq_iff_eq.mp same]), prefixEntriesBy_at, fields])

theorem FlatModel.subtreeFieldsAt_eq (model : FlatModel) (path : GroupPath) :
    model.subtreeFieldsAt path = model.fields.filter (path.isPrefixOf ·.groupPath) :=
  model.viaLookup_eq _ _ _

/-- The repeatable groups at or below `path`, in declaration order, through the tables: a group-presence
guard's row levels scanned every group per guard, so a model with such a guard per block lowered in its
size squared (scaling guard, 2026-11-29). -/
def FlatModel.groupsBelowAt (model : FlatModel) (path : GroupPath) : List RepeatableGroupDecl :=
  model.viaLookup
    (fun tables => ((tables.subtreeGroups.get.getD ((hash path).toNat % tables.slots) []).filter (·.1 == path)).map (·.2))
    (fun _ => model.repeatableGroups.filter (path.isPrefixOf ·.path)) (by
      intro tables _ groups
      rw [tables.subtreeGroups_eq,
        slotted_filter _ _ _ tables.slots_pos (fun _ same => by rw [beq_iff_eq.mp same]), prefixEntriesBy_at, groups])

theorem FlatModel.groupsBelowAt_eq (model : FlatModel) (path : GroupPath) :
    model.groupsBelowAt path = model.repeatableGroups.filter (path.isPrefixOf ·.path) :=
  model.viaLookup_eq _ _ _

private theorem any_eq_not_isEmpty_filter (xs : List α) (p : α → Bool) : xs.any p = !(xs.filter p).isEmpty := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.any_cons, List.filter_cons]; cases p x <;> simp [ih]

/-- `groupContributesField` through the tables, stopping at the first entry: the slot of a shallow
prefix holds nearly every field, and filtering it whole only to test emptiness made each test linear in
the model (scaling guard, 2026-11-16). -/
def FlatModel.groupContributesFieldFast (model : FlatModel) (path : GroupPath) : Bool :=
  model.viaLookup
    (fun tables => tables.subtreeHas ((hash path).toNat % tables.slots) path)
    (fun _ => model.fields.any (path.isPrefixOf ·.groupPath)) (by
      intro tables fields _
      rw [tables.subtreeHas_eq, any_eq_not_isEmpty_filter,
        slotted_filter _ _ _ tables.slots_pos (fun _ same => by rw [beq_iff_eq.mp same]),
        ← List.isEmpty_map (f := (·.2)), prefixEntriesBy_at, fields, ← any_eq_not_isEmpty_filter])

/-- The first field declaring `id`, through the tables. -/
def FlatModel.fieldWithId? (model : FlatModel) (id : FieldId) : Option FlatFieldDecl :=
  (model.fieldsWithId id).head?

/-- The first field at `path`, through the tables. -/
def FlatModel.fieldAtPath? (model : FlatModel) (path : List String) : Option FlatFieldDecl :=
  (model.fieldsAtPath path).head?

theorem FlatModel.fieldWithId?_eq (model : FlatModel) (id : FieldId) :
    model.fieldWithId? id = model.fields.find? (·.id == id) := by
  rw [fieldWithId?, fieldsWithId_eq, List.head?_filter]

theorem FlatModel.fieldAtPath?_eq (model : FlatModel) (path : List String) :
    model.fieldAtPath? path = model.fields.find? (·.path == path) := by
  rw [fieldAtPath?, fieldsAtPath_eq, List.head?_filter]

/-- `FlatModel.lookupUniqueId` through the tables. -/
def FlatModel.lookupUniqueIdFast (model : FlatModel) (id : FieldId) : Except ResolveError FlatFieldDecl :=
  match model.fieldsWithId id with
  | [] => .error (.unknownFieldId id)
  | [declaration] => .ok declaration
  | _ => .error (.duplicateFieldId id)

/-- `FlatModel.lookupUniqueRepeatablePath` through the tables. -/
def FlatModel.lookupUniqueRepeatablePathFast (model : FlatModel) (path : GroupPath) :
    Except ResolveError RepeatableGroupDecl :=
  match model.repeatableGroupsAtPath path with
  | [] => .error (.unknownRepeatableGroup path)
  | [group] => .ok group
  | _ => .error (.duplicateRepeatableGroupPath path)

/-- The model's private path lookup through the tables. -/
def FlatModel.lookupPathFast? (model : FlatModel) (path : List String) :
    Except ResolveError (Option FlatFieldDecl) :=
  match model.fieldsAtPath path with
  | [] => .ok none
  | [declaration] => .ok (some declaration)
  | _ => .error (.ambiguousEntity path)

/-- `FlatModel.repeatableScopeForGroupPath` through the tables. -/
def FlatModel.repeatableScopeForGroupPathFast (model : FlatModel) (groupPath : GroupPath) :
    List RepeatableLevel :=
  (List.range groupPath.length).filterMap fun offset =>
    (model.repeatableGroupsAtPath (groupPath.take (offset + 1))).head?.map (·.level)

/-- Whether a repeatable group is declared at `path`, as a scan; `@[csimp]` compiles it as the table read
`declaresRepeatableGroupAt`. Elaborators asked it per operand and per rule, which cost the model's groups per
call (2026-11-16). -/
def FlatModel.isRepeatableGroupPath (model : FlatModel) (path : GroupPath) : Bool :=
  model.repeatableGroups.any (·.path == path)

@[csimp] theorem FlatModel.isRepeatableGroupPath_eq_fast : @isRepeatableGroupPath = @declaresRepeatableGroupAt := by
  funext model path
  rw [isRepeatableGroupPath, declaresRepeatableGroupAt_eq]

/-- The first repeatable group declared at `path`. Elaboration asks it per operand, per error placement and
per message coordinate of every rule and computation, so its list scan made lowering a model cost groups ×
operands: at 4,096 scaling blocks it held half of lowering's samples (2026-11-16). -/
def FlatModel.repeatableGroupAtPath? (model : FlatModel) (path : GroupPath) : Option RepeatableGroupDecl :=
  model.repeatableGroups.find? (·.path == path)

/-- `FlatModel.repeatableGroupAtPath?` through the tables. -/
def FlatModel.repeatableGroupAtPathFast? (model : FlatModel) (path : GroupPath) : Option RepeatableGroupDecl :=
  (model.repeatableGroupsAtPath path).head?

@[csimp] theorem FlatModel.repeatableGroupAtPath?_eq_fast : @repeatableGroupAtPath? = @repeatableGroupAtPathFast? := by
  funext model path
  rw [repeatableGroupAtPath?, repeatableGroupAtPathFast?, repeatableGroupsAtPath_eq, List.head?_filter]

/-- `FlatModel.repeatableGroupAtLevel?` through the tables. -/
def FlatModel.repeatableGroupAtLevelFast? (model : FlatModel) (level : RepeatableLevel) :
    Option RepeatableGroupDecl :=
  (model.repeatableGroupsAtLevel level).head?

/-- An index-field declaration must identify one direct child of its group with an evaluation value. General repeatable-scope coherence is checked separately; individual consumers may support a narrower scope. -/
def invalidIndexField? (fields : List FlatFieldDecl) :
    List RepeatableGroupDecl → Option (GroupPath × FieldId)
  | [] => none
  | group :: rest =>
      match group.indexField with
      | none => invalidIndexField? fields rest
      | some field =>
          match fields.filter (fun declaration => declaration.id == field) with
          | [declaration] =>
              if declaration.groupPath == group.path &&
                  !declaration.isRawString then
                invalidIndexField? fields rest
              else
                some (group.path, field)
          | _ => some (group.path, field)

/-- `invalidIndexField?` over a model's own lists, the form `validate` checks. -/
def invalidIndexFieldIn? (model : FlatModel) : Option (GroupPath × FieldId) :=
  invalidIndexField? model.fields model.repeatableGroups

/-- `invalidIndexField?` reading each index field's declarations from the model's tables: filtering every
field per indexed group made reading a model with an index per group grow with its size squared, inside
the model check every elaborator runs (scaling guard, 2026-11-16). -/
def invalidIndexFieldTabled? (model : FlatModel) :
    List RepeatableGroupDecl → Option (GroupPath × FieldId)
  | [] => none
  | group :: rest =>
      match group.indexField with
      | none => invalidIndexFieldTabled? model rest
      | some field =>
          match model.fieldsWithId field with
          | [declaration] =>
              if declaration.groupPath == group.path &&
                  !declaration.isRawString then
                invalidIndexFieldTabled? model rest
              else
                some (group.path, field)
          | _ => some (group.path, field)

theorem invalidIndexFieldTabled?_eq (model : FlatModel) (groups : List RepeatableGroupDecl) :
    invalidIndexFieldTabled? model groups = invalidIndexField? model.fields groups := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
      unfold invalidIndexFieldTabled? invalidIndexField?
      simp only [model.fieldsWithId_eq, ih]

def invalidIndexFieldInFast? (model : FlatModel) : Option (GroupPath × FieldId) :=
  invalidIndexFieldTabled? model model.repeatableGroups

@[csimp] theorem invalidIndexFieldIn?_eq_fast : @invalidIndexFieldIn? = @invalidIndexFieldInFast? := by
  funext model
  rw [invalidIndexFieldIn?, invalidIndexFieldInFast?, invalidIndexFieldTabled?_eq]

/-- Whether `group` is one of the model's repeatable groups, as a scan; `@[csimp]` compiles it as a test among
the groups at its path. Elaborators certify every group they resolve as the model's own, which scanned the
model's groups per operand and per rule (scaling guard, 2026-11-16). -/
def FlatModel.declaresRepeatableGroup (model : FlatModel) (group : RepeatableGroupDecl) : Bool :=
  model.repeatableGroups.contains group

/-- `FlatModel.declaresRepeatableGroup` through the tables. -/
def FlatModel.declaresRepeatableGroupFast (model : FlatModel) (group : RepeatableGroupDecl) : Bool :=
  (model.repeatableGroupsAtPath group.path).contains group

@[csimp] theorem FlatModel.declaresRepeatableGroup_eq_fast :
    @declaresRepeatableGroup = @declaresRepeatableGroupFast := by
  funext model group
  rw [declaresRepeatableGroup, declaresRepeatableGroupFast, repeatableGroupsAtPath_eq, Bool.eq_iff_iff]
  simp

/-- `FlatModel.declaresSemanticIndexGroup` testing a repeatable group among those at its path: index columns
ask it per document and per rule (scaling guard, 2026-11-16). -/
def FlatModel.declaresSemanticIndexGroupFast (model : FlatModel) : SemanticIndexGroup → Bool
  | .repeatable group => model.declaresRepeatableGroupFast group
  | .single path field => model.nonrepeatableIndexFields.contains (path, field)

@[csimp] theorem FlatModel.declaresSemanticIndexGroup_eq_fast :
    @declaresSemanticIndexGroup = @declaresSemanticIndexGroupFast := by
  funext model group
  cases group with
  | repeatable group => exact congrFun (congrFun declaresRepeatableGroup_eq_fast model) group
  | single path field => rfl

/-- `FlatModel.semanticIndexGroupAt?` reading the repeatable groups at `path` from the tables. -/
def FlatModel.semanticIndexGroupAtFast? (model : FlatModel) (path : GroupPath) : Option SemanticIndexGroup :=
  match (model.repeatableGroupsAtPath path).find? (·.indexField.isSome) with
  | some group => some (.repeatable group)
  | none => (model.nonrepeatableIndexFields.find? (·.1 == path)).map fun (path, field) => .single path field

@[csimp] theorem FlatModel.semanticIndexGroupAt?_eq_fast :
    @semanticIndexGroupAt? = @semanticIndexGroupAtFast? := by
  funext model path
  rw [semanticIndexGroupAt?, semanticIndexGroupAtFast?, repeatableGroupsAtPath_eq, List.find?_filter]
  simp only [Bool.decide_and, Bool.decide_eq_true]
  -- The two sides differ only in their match auxiliaries.
  rfl

/-- Every indexed group at or above `path`, outermost first, repeatable or not.

Defined after `semanticIndexGroupAt?_eq_fast` so that its compiled body reads the tables: a `csimp` rewrites
only code compiled after it, and declared beside `semanticIndexGroupAt?` this kept the scan of every repeatable
group, which lowering paid per depth of every indexed source, growing with the groups times the operands
(scaling guard, 2026-11-18). -/
def FlatModel.semanticIndexGroupsOnPath (model : FlatModel) (path : GroupPath) : List SemanticIndexGroup :=
  (List.range path.length).filterMap fun depth => model.semanticIndexGroupAt? (path.take (depth + 1))

/-- The repeatable groups whose path is a prefix of `path`, outermost first, those at one path in model
order. Read by depth rather than filtered from the model's list, because elaborators ask it per operand and
per rule, and by depth a path's few prefixes are each one table read. A model read from its tree lists a group
before the groups below it, so there the two orders agree. -/
def FlatModel.groupsAbove (model : FlatModel) (path : GroupPath) : List RepeatableGroupDecl :=
  (List.range (path.length + 1)).flatMap fun depth => model.repeatableGroups.filter (·.path == path.take depth)

/-- `FlatModel.groupsAbove` through the tables. -/
def FlatModel.groupsAboveFast (model : FlatModel) (path : GroupPath) : List RepeatableGroupDecl :=
  (List.range (path.length + 1)).flatMap fun depth => model.repeatableGroupsAtPath (path.take depth)

@[csimp] theorem FlatModel.groupsAbove_eq_fast : @groupsAbove = @groupsAboveFast := by
  funext model path
  simp only [groupsAbove, groupsAboveFast, repeatableGroupsAtPath_eq]

/-- The groups above `path` are exactly the model's groups whose path prefixes it. -/
theorem FlatModel.mem_groupsAbove (model : FlatModel) (path : GroupPath) (group : RepeatableGroupDecl) :
    group ∈ model.groupsAbove path ↔
      group ∈ model.repeatableGroups ∧ GroupPath.isPrefixOf group.path path = true := by
  rw [GroupPath.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
  simp only [groupsAbove, List.mem_flatMap, List.mem_range, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨depth, below, owned, same⟩
    refine ⟨owned, ?_⟩
    have short : (path.take depth).length = depth := by rw [List.length_take]; omega
    rw [same, short]
  · rintro ⟨owned, same⟩
    refine ⟨group.path.length, ?_, owned, same⟩
    have length := congrArg List.length same
    rw [List.length_take] at length
    omega

/-- Any test over the groups above `path` is that test over the model's groups whose path prefixes it. -/
theorem FlatModel.any_groupsAbove (model : FlatModel) (path : GroupPath) (p : RepeatableGroupDecl → Bool) :
    (model.groupsAbove path).any p =
      model.repeatableGroups.any fun group => GroupPath.isPrefixOf group.path path && p group := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, mem_groupsAbove, Bool.and_eq_true]
  constructor
  · rintro ⟨group, ⟨owned, above⟩, holds⟩; exact ⟨group, owned, above, holds⟩
  · rintro ⟨group, owned, above, holds⟩; exact ⟨group, ⟨owned, above⟩, holds⟩

end A12Kernel
