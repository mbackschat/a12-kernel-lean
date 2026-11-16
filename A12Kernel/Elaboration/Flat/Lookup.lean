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

theorem FlatModel.fieldsWithId_eq (model : FlatModel) (id : FieldId) :
    model.fieldsWithId id = model.fields.filter (·.id == id) :=
  model.viaLookup_eq _ _ _

theorem FlatModel.fieldsAtPath_eq (model : FlatModel) (path : List String) :
    model.fieldsAtPath path = model.fields.filter (·.path == path) :=
  model.viaLookup_eq _ _ _

theorem FlatModel.repeatableGroupsAtPath_eq (model : FlatModel) (path : GroupPath) :
    model.repeatableGroupsAtPath path = model.repeatableGroups.filter (·.path == path) :=
  model.viaLookup_eq _ _ _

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

end A12Kernel
