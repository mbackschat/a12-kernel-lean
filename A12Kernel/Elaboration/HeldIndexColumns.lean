module

public import A12Kernel.Elaboration.CheckedIndexColumn
public import A12Kernel.FieldBuckets

public section

/-! # Index columns held per parent row

A run over every target row of a join asked each row for its group's column and searched its entries, though
the rows under one parent share that column: a joined-row or parallel Number computation grew with its rows
squared (71 to 3634 and 93 to 5612 ms from 25 to 200 rows, 2026-11-27). `HeldIndexColumns.hold` resolves each
column once per parent row the run reaches and files its entries by key, by the group row each entry selects
and by environment; every answer is proved equal to resolving the column at the reading row and searching it.
A row whose parent was not held is answered that way directly, so `direct` holds nothing.
-/

namespace A12Kernel

variable {model : FlatModel}

/-- The scope a repeatable group's rows are numbered in. -/
@[expose] def RepeatableGroupDecl.rowScope (model : FlatModel) (group : RepeatableGroupDecl) : List RepeatableLevel :=
  model.repeatableScopeForGroupPath group.path

/-- The group row an index entry selects, the key a join reads a target's own key by. -/
@[expose] def ResolvedCheckedIndexEntry.rowIn (scope : List RepeatableLevel) (entry : ResolvedCheckedIndexEntry) :
    Option (List Nat) :=
  (entry.environment.pathForScope scope).toOption

/-- One repeatable group's column under one parent row, with its entries filed for the three questions a
join asks of them. -/
structure HeldIndexColumn (preliminary : CheckedIndexPreliminary model) where
  group : RepeatableGroupDecl
  parent : List Nat
  column : Except CheckedIndexColumnError (ResolvedCheckedIndexColumn model)
  column_eq : column = preliminary.resolveIndexColumnAt (.repeatable group) (fun _ => .ok parent)
  byKey : FirstByKey SemanticIndexKey ResolvedCheckedIndexEntry
  byRow : FirstByKey (Option (List Nat)) ResolvedCheckedIndexEntry
  byEnvironment : FirstByKey Env ResolvedCheckedIndexEntry
  filed : ∀ resolved, column = .ok resolved →
    byKey = .of SemanticIndexKey.slotKey (·.key) resolved.entries ∧
      byRow = .of (fun row => (hash row).toNat) (·.rowIn (group.rowScope model)) resolved.entries ∧
      byEnvironment = .of (fun environment => (hash environment).toNat) (·.environment) resolved.entries

namespace HeldIndexColumn

def of (preliminary : CheckedIndexPreliminary model) (group : RepeatableGroupDecl) (parent : List Nat) :
    HeldIndexColumn preliminary :=
  let column := preliminary.resolveIndexColumnAt (.repeatable group) (fun _ => .ok parent)
  let entries := match column with
    | .ok resolved => resolved.entries
    | .error _ => []
  { group, parent, column, column_eq := rfl
    byKey := .of SemanticIndexKey.slotKey (·.key) entries
    byRow := .of (fun row => (hash row).toNat) (·.rowIn (group.rowScope model)) entries
    byEnvironment := .of (fun environment => (hash environment).toNat) (·.environment) entries
    filed := by
      intro resolved resolvedEq
      simp [entries, column, resolvedEq] }

end HeldIndexColumn

/-- The columns a run holds, filed by group and parent row. -/
structure HeldIndexColumns (preliminary : CheckedIndexPreliminary model) where
  slots : Nat
  table : Array (List (HeldIndexColumn preliminary))

namespace HeldIndexColumns

variable {preliminary : CheckedIndexPreliminary model}

private def slotOf (group : RepeatableGroupDecl) (parent : List Nat) : Nat :=
  (hash (group.path, parent)).toNat

/-- Holds no column: every question is answered by resolving the column at the reading row. -/
def direct (preliminary : CheckedIndexPreliminary model) : HeldIndexColumns preliminary := ⟨1, #[]⟩

/-- Each of `groups`' columns under every parent row of `rows`, resolved once. -/
def hold (preliminary : CheckedIndexPreliminary model) (groups : List RepeatableGroupDecl) (rows : List Env) :
    HeldIndexColumns preliminary :=
  let held := groups.flatMap fun group =>
    let scope := (group.rowScope model).dropLast
    let parents := eraseDupsSlotted (fun parent : List Nat => (hash parent).toNat)
      (rows.filterMap fun row => (row.pathForScope scope).toOption)
    parents.map (HeldIndexColumn.of preliminary group)
  ⟨held.length + 1, slotted (held.length + 1) (fun column => slotOf column.group column.parent) held⟩

/-- The held column of `group` under the parent row `outer` binds, if held. -/
def find? (held : HeldIndexColumns preliminary) (group : RepeatableGroupDecl) (outer : Env) :
    Option (HeldIndexColumn preliminary) := do
  let parent ← (outer.pathForScope (group.rowScope model).dropLast).toOption
  (held.table.getD (slotOf group parent % held.slots) []).find? fun column =>
    column.group == group && column.parent == parent

private theorem find?_column (held : HeldIndexColumns preliminary) {group : RepeatableGroupDecl} {outer : Env}
    {column : HeldIndexColumn preliminary} (found : held.find? group outer = some column) :
    column.group = group ∧ preliminary.resolveIndexColumn (.repeatable group) outer = column.column := by
  unfold find? at found
  cases parent : (outer.pathForScope (group.rowScope model).dropLast).toOption with
  | none => simp [parent] at found
  | some parent =>
      simp only [parent, Option.bind_eq_bind, Option.bind] at found
      have matched := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at matched
      obtain ⟨sameGroup, sameParent⟩ := matched
      refine ⟨sameGroup, ?_⟩
      rw [column.column_eq, sameGroup, sameParent]
      apply preliminary.resolveIndexColumn_parent
      cases bound : outer.pathForScope (group.rowScope model).dropLast with
      | error => simp [bound, Except.toOption] at parent
      | ok path =>
          simp only [bound, Except.toOption, Option.some.injEq] at parent
          rw [← parent]
          exact bound

/-- `group`'s column at `outer`. -/
def column (held : HeldIndexColumns preliminary) (group : RepeatableGroupDecl) (outer : Env) :
    Except CheckedIndexColumnError (ResolvedCheckedIndexColumn model) :=
  match held.find? group outer with
  | some column => column.column
  | none => preliminary.resolveIndexColumn (.repeatable group) outer

theorem column_eq (held : HeldIndexColumns preliminary) (group : RepeatableGroupDecl) (outer : Env) :
    held.column group outer = preliminary.resolveIndexColumn (.repeatable group) outer := by
  unfold column
  split
  · rename_i column found
    exact ((held.find?_column found).2).symm
  · rfl

/-- The first entry of `group`'s column at `outer` whose `key` is `wanted`. -/
def entryForKey (held : HeldIndexColumns preliminary) (group : RepeatableGroupDecl) (outer : Env)
    (wanted : SemanticIndexKey) : Except CheckedIndexColumnError (Option ResolvedCheckedIndexEntry) :=
  match held.find? group outer with
  | some column => column.column.map fun _ => column.byKey.find? wanted
  | none => (preliminary.resolveIndexColumn (.repeatable group) outer).map (·.entries.find? (·.key == wanted))

theorem entryForKey_eq (held : HeldIndexColumns preliminary) (group : RepeatableGroupDecl) (outer : Env)
    (wanted : SemanticIndexKey) :
    held.entryForKey group outer wanted =
      (preliminary.resolveIndexColumn (.repeatable group) outer).map (·.entries.find? (·.key == wanted)) := by
  unfold entryForKey
  split
  · rename_i column found
    rw [(held.find?_column found).2]
    cases resolved : column.column with
    | error => rfl
    | ok resolvedColumn =>
        simp only [Except.map, (column.filed resolvedColumn resolved).1, FirstByKey.find?_of]
  · rfl

/-- The first entry of `group`'s column at `outer` selecting the group row `row`, none without a row. -/
def entryAtRow (held : HeldIndexColumns preliminary) (group : RepeatableGroupDecl) (outer : Env)
    (row : Option (List Nat)) : Except CheckedIndexColumnError (Option ResolvedCheckedIndexEntry) :=
  match held.find? group outer with
  | some column => column.column.map fun _ => if row.isSome then column.byRow.find? row else none
  | none => (preliminary.resolveIndexColumn (.repeatable group) outer).map
      (·.entries.find? fun entry => row.isSome && entry.rowIn (group.rowScope model) == row)

theorem entryAtRow_eq (held : HeldIndexColumns preliminary) (group : RepeatableGroupDecl) (outer : Env)
    (row : Option (List Nat)) :
    held.entryAtRow group outer row = (preliminary.resolveIndexColumn (.repeatable group) outer).map
      (·.entries.find? fun entry => row.isSome && entry.rowIn (group.rowScope model) == row) := by
  unfold entryAtRow
  split
  · rename_i column found
    obtain ⟨sameGroup, resolvedEq⟩ := held.find?_column found
    rw [resolvedEq]
    cases resolved : column.column with
    | error => rfl
    | ok resolvedColumn =>
        have byRow := (column.filed resolvedColumn resolved).2.1
        rw [sameGroup] at byRow
        cases row with
        | none =>
            simp only [Except.map, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact congrArg Except.ok (List.find?_eq_none.mpr fun _ _ => Bool.false_ne_true).symm
        | some row => simp [Except.map, byRow, FirstByKey.find?_of]
  · rfl

/-- The first entry of `group`'s column at `outer` whose environment is `environment`. -/
def entryAtEnvironment (held : HeldIndexColumns preliminary) (group : RepeatableGroupDecl) (outer : Env)
    (environment : Env) : Except CheckedIndexColumnError (Option ResolvedCheckedIndexEntry) :=
  match held.find? group outer with
  | some column => column.column.map fun _ => column.byEnvironment.find? environment
  | none => (preliminary.resolveIndexColumn (.repeatable group) outer).map
      (·.entries.find? (·.environment == environment))

theorem entryAtEnvironment_eq (held : HeldIndexColumns preliminary) (group : RepeatableGroupDecl) (outer : Env)
    (environment : Env) :
    held.entryAtEnvironment group outer environment = (preliminary.resolveIndexColumn (.repeatable group) outer).map
      (·.entries.find? (·.environment == environment)) := by
  unfold entryAtEnvironment
  split
  · rename_i column found
    rw [(held.find?_column found).2]
    cases resolved : column.column with
    | error => rfl
    | ok resolvedColumn =>
        simp only [Except.map, (column.filed resolvedColumn resolved).2.2, FirstByKey.find?_of]
  · rfl

end HeldIndexColumns

end A12Kernel
