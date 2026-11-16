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

/-- The tables were built from `model`'s current lists. -/
def FlatLookup.BuiltFrom (tables : FlatLookup) (model : FlatModel) : Prop :=
  tables.fields = model.fields ∧ tables.repeatableGroups = model.repeatableGroups

/-- The pointer test answers at once for the tables a model built itself; after a structure update replaced
a list, the lists are compared. -/
instance (tables : FlatLookup) (model : FlatModel) : Decidable (tables.BuiltFrom model) :=
  @instDecidableAnd _ _ (withPtrEqDecEq _ _ fun _ => inferInstance) (withPtrEqDecEq _ _ fun _ => inferInstance)

/-- `slow ()`, computed by `fast` from the model's tables when they were built from its lists. `slow` is a
function so the scan it stands for runs only on the fallback: an argument is evaluated before the call. -/
def FlatModel.viaLookup (model : FlatModel) (fast : FlatLookup → β) (slow : Unit → β)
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
    model.viaLookup fast slow agree = slow () := by
  unfold viaLookup
  induction model.lookup using Quot.ind with
  | mk cached =>
      show (if built : cached.get.BuiltFrom model then fast cached.get else slow ()) = slow ()
      split
      · next built => exact agree _ built.1 built.2
      · rfl

/-- Each repeatable group's level with its model depth, in declaration order. -/
def FlatModel.levelDepths (model : FlatModel) : List (RepeatableLevel × Nat) :=
  model.viaLookup (·.levelDepths)
    (fun _ => model.repeatableGroups.map fun group => (group.level, group.path.length)) (by
      intro tables _ groups
      rw [tables.levelDepths_eq, groups])

theorem FlatModel.levelDepths_eq (model : FlatModel) :
    model.levelDepths = model.repeatableGroups.map fun group => (group.level, group.path.length) :=
  viaLookup_eq ..

/-- The fields declaring `id`, in declaration order. -/
def FlatModel.fieldsWithId (model : FlatModel) (id : FieldId) : List FlatFieldDecl :=
  model.viaLookup (fun tables => (tables.byId.getD (id % tables.slots) []).filter (·.id == id))
    (fun _ => model.fields.filter (·.id == id)) (by
      intro tables fields _
      rw [tables.byId_eq, slotted_filter _ _ id tables.slots_pos (fun _ same => by simpa using same), fields])

/-- The fields at `path`, in declaration order. -/
def FlatModel.fieldsAtPath (model : FlatModel) (path : List String) : List FlatFieldDecl :=
  model.viaLookup
    (fun tables => (tables.byPath.getD ((hash path).toNat % tables.slots) []).filter (·.path == path))
    (fun _ => model.fields.filter (·.path == path)) (by
      intro tables fields _
      rw [tables.byPath_eq,
        slotted_filter _ _ _ tables.slots_pos (fun _ same => by rw [beq_iff_eq.mp same]), fields])

/-- The repeatable groups declared at `path`, in declaration order. -/
def FlatModel.repeatableGroupsAtPath (model : FlatModel) (path : GroupPath) : List RepeatableGroupDecl :=
  model.viaLookup
    (fun tables => (tables.byGroupPath.getD ((hash path).toNat % tables.slots) []).filter (·.path == path))
    (fun _ => model.repeatableGroups.filter (·.path == path)) (by
      intro tables _ groups
      rw [tables.byGroupPath_eq,
        slotted_filter _ _ _ tables.slots_pos (fun _ same => by rw [beq_iff_eq.mp same]), groups])

/-- The repeatable groups declared at `level`, in declaration order. -/
def FlatModel.repeatableGroupsAtLevel (model : FlatModel) (level : RepeatableLevel) : List RepeatableGroupDecl :=
  model.viaLookup (fun tables => (tables.byLevel.getD (level % tables.slots) []).filter (·.level == level))
    (fun _ => model.repeatableGroups.filter (·.level == level)) (by
      intro tables _ groups
      rw [tables.byLevel_eq, slotted_filter _ _ level tables.slots_pos (fun _ same => by simpa using same), groups])

/-- The repeatable groups whose index field is `field`, in declaration order. -/
def FlatModel.groupsWithIndexField (model : FlatModel) (field : FieldId) : List RepeatableGroupDecl :=
  model.viaLookup
    (fun tables => (tables.byIndexField.getD (field % tables.slots) []).filter (·.indexField == some field))
    (fun _ => model.repeatableGroups.filter (·.indexField == some field)) (by
      intro tables _ groups
      rw [tables.byIndexField_eq, slotted_filter _ _ field tables.slots_pos
        (fun group same => by rw [beq_iff_eq.mp same]; rfl), groups])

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
    (fun tables => ((tables.subtreeFields.getD ((hash path).toNat % tables.slots) []).filter (·.1 == path)).map (·.2))
    (fun _ => model.fields.filter (path.isPrefixOf ·.groupPath)) (by
      intro tables fields _
      rw [tables.subtreeFields_eq,
        slotted_filter _ _ _ tables.slots_pos (fun _ same => by rw [beq_iff_eq.mp same]), prefixEntriesBy_at, fields])

theorem FlatModel.subtreeFieldsAt_eq (model : FlatModel) (path : GroupPath) :
    model.subtreeFieldsAt path = model.fields.filter (path.isPrefixOf ·.groupPath) :=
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
    (fun tables => (tables.subtreeFields.getD ((hash path).toNat % tables.slots) []).any (·.1 == path))
    (fun _ => model.fields.any (path.isPrefixOf ·.groupPath)) (by
      intro tables fields _
      rw [any_eq_not_isEmpty_filter, tables.subtreeFields_eq,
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

end A12Kernel
