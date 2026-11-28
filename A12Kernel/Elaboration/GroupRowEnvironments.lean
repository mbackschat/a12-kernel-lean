module

public import A12Kernel.Elaboration.GroupPresenceInput
public import A12Kernel.Elaboration.RowEnvironments

@[expose] public section

/-! # A scope's environments under an address prefix, read from group-presence tables

A group filter's presence read lists, for every field below the group, the environments of the field's
scope under the group's address prefix. Computed from the document's rows, that list cost a pass over every
row of the field's level per read, so a filter testing each row of a group cost the rows squared:
`Sum(R*/X Having GroupFilled(R/S))` validated in 0.38, 5.53 and 20.8G instructions beyond one row's at 256,
1024 and 2048 rows (a temporary scaling-guard phase, 2026-11-28), and in 0.72, 1.64 and 3.68G at 1024 to 4096
rows read from the tables, the rest of its growth `FilterOccupancy.allowsAfter`'s until that read a held
prefix table. `GroupRowTables.environmentsUnder` reads the list from the rows the tables file under the cut
of the level's group and the prefix, and the level's refusal from the rows they file by level, and
`GroupRowTables.environmentsUnder_eq` relates it to the scan. -/

namespace A12Kernel

/-- The environments of `scope` whose address begins with `addressPrefix`, in the rows' order, or the
refusal `FlatModel.actualRowEnvironments` reports for the scope. -/
def FlatModel.environmentsUnder (model : FlatModel) (rows : List RowAddr) (scope : List RepeatableLevel)
    (addressPrefix : List Nat) : Except ActualRowEnvironmentError (List Env) :=
  (model.actualRowEnvironments rows scope).map (·.filter fun env => addressPrefix.isPrefixOf (env.map (·.2)))

/-- `FlatModel.environmentsUnder` over the tables' rows, read from the tables. A cut beyond them is scanned. -/
def GroupRowTables.environmentsUnder (tables : GroupRowTables model) (scope : List RepeatableLevel)
    (addressPrefix : List Nat) : Except ActualRowEnvironmentError (List Env) :=
  match scope.reverse with
  | [] => .error .missingScope
  | deepest :: _ =>
      match model.repeatableGroupAtLevel? deepest with
      | none => .error (.unknownLevel deepest)
      | some group =>
          if scope != model.repeatableScopeForGroupPath group.path then
            .error (.incoherentScope scope (model.repeatableScopeForGroupPath group.path))
          else
            match (((tables.incoherent.get.getD (deepest % tables.slots) []).filter (·.1 == deepest)).map
                (·.2)).head? with
            | some row => .error (.incoherentRow row)
            | none =>
                if group.path.length < tables.depth ∧ addressPrefix.length < tables.width then
                  .ok (((presenceSliceOf tables.rowTables tables.slots [] (group.path, addressPrefix)).filter
                    (·.group == deepest)).map fun row => scope.zip row.path)
                else
                  model.environmentsUnder tables.rows scope addressPrefix

private theorem mapM_coherent (scope : List RepeatableLevel) (n : Nat) :
    ∀ rows : List RowAddr,
      rows.mapM (fun row => if row.path.length == n then pure (scope.zip row.path)
          else (throw (.incoherentRow row) : Except ActualRowEnvironmentError Env)) =
        match (rows.filter fun row => !(row.path.length == n)).head? with
        | some row => .error (.incoherentRow row)
        | none => .ok (rows.map fun row => scope.zip row.path)
  | [] => rfl
  | row :: rest => by
      have rest' := mapM_coherent scope n rest
      rw [List.mapM_cons, rest', List.filter_cons]
      by_cases fits : row.path.length = n
      · simp only [fits, beq_self_eq_true, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
        cases (rest.filter fun row => !(row.path.length == n)).head? <;> rfl
      · have : (row.path.length == n) = false := by simpa using fits
        simp only [this, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.head?_cons]
        rfl

private theorem incoherent_level (model : FlatModel) (deepest : RepeatableLevel) (group : RepeatableGroupDecl)
    (found : model.repeatableGroupAtLevel? deepest = some group) (rows : List RowAddr) :
    ((model.incoherentRowPairs rows).filter (·.1 == deepest)).map (·.2) =
      (rows.filter (·.group == deepest)).filter fun row =>
        !(row.path.length == (model.repeatableScopeForGroupPath group.path).length) := by
  unfold FlatModel.incoherentRowPairs
  rw [List.filter_filterMap, List.map_filterMap, List.filter_filter, ← List.filterMap_eq_filter]
  congr 1
  funext row
  by_cases level : row.group = deepest
  · simp only [level, found]
    by_cases fits : row.path.length = (model.repeatableScopeForGroupPath group.path).length <;>
      simp [fits, Option.guard, Option.filter, level]
  · cases model.repeatableGroupAtLevel? row.group with
    | none => simp [Option.guard, level]
    | some other =>
        dsimp only
        split <;> simp [Option.guard, Option.filter, level]

private theorem rowPairs_rows (model : FlatModel) (groupPath : GroupPath) (addressPrefix : List Nat)
    (rows : List RowAddr) :
    ((model.presenceRowPairs groupPath.length addressPrefix.length rows).filter
        (·.1 == (groupPath, addressPrefix))).map (·.2) =
      rows.filter (CheckedDocument.rowWithinGroup model groupPath addressPrefix) := by
  unfold FlatModel.presenceRowPairs
  rw [List.filter_filterMap, List.map_filterMap, ← List.filterMap_eq_filter]
  congr 1
  funext row
  cases found : model.repeatableGroupAtLevel? row.group with
  | none => simp [CheckedDocument.rowWithinGroup, found, Option.guard]
  | some group =>
      have prefixes : ((group.path.take groupPath.length, row.path.take addressPrefix.length) ==
          (groupPath, addressPrefix)) = (groupPath.isPrefixOf group.path && addressPrefix.isPrefixOf row.path) := by
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq, Prod.mk.injEq, Bool.and_eq_true, GroupPath.isPrefixOf_iff_prefix,
          List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
        constructor <;> intro both <;> exact ⟨both.1.symm, both.2.symm⟩
      simp only [CheckedDocument.rowWithinGroup, found, Option.filter, prefixes, Option.guard]
      cases groupPath.isPrefixOf group.path && addressPrefix.isPrefixOf row.path <;> rfl

private theorem actual_found (model : FlatModel) (rows : List RowAddr) (scope : List RepeatableLevel)
    (deepest : RepeatableLevel) (tail : List RepeatableLevel) (group : RepeatableGroupDecl)
    (reversed : scope.reverse = deepest :: tail) (found : model.repeatableGroupAtLevel? deepest = some group) :
    model.actualRowEnvironments rows scope =
      if scope != model.repeatableScopeForGroupPath group.path then
        .error (.incoherentScope scope (model.repeatableScopeForGroupPath group.path))
      else
        (rows.filter (·.group == deepest)).mapM fun row =>
          if row.path.length == scope.length then pure (scope.zip row.path) else throw (.incoherentRow row) := by
  unfold FlatModel.actualRowEnvironments FlatModel.actualRowEnvironmentsIn
  rw [reversed]
  simp only [found]
  rfl

theorem GroupRowTables.environmentsUnder_eq (tables : GroupRowTables model)
    (scope : List RepeatableLevel) (addressPrefix : List Nat) :
    tables.environmentsUnder scope addressPrefix = model.environmentsUnder tables.rows scope addressPrefix := by
  unfold environmentsUnder
  split
  · rename_i empty
    unfold FlatModel.environmentsUnder FlatModel.actualRowEnvironments FlatModel.actualRowEnvironmentsIn
    rw [empty]; rfl
  · rename_i deepest tail reversed
    split
    · rename_i missing
      unfold FlatModel.environmentsUnder FlatModel.actualRowEnvironments FlatModel.actualRowEnvironmentsIn
      rw [reversed]; simp only [missing]; rfl
    · rename_i group found
      have scan := actual_found model tables.rows scope deepest tail group reversed found
      split
      · rename_i differs
        rw [FlatModel.environmentsUnder, scan]
        simp only [differs, ite_true]; rfl
      · rename_i differs
        have same : scope = model.repeatableScopeForGroupPath group.path := by simpa using differs
        rw [tables.incoherent_eq, slotted_filter _ _ _ tables.slots_pos (fun _ held => by rw [beq_iff_eq.mp held]),
          incoherent_level model deepest group found, ← same]
        conv => rhs; rw [FlatModel.environmentsUnder, scan]
        simp only [differs, Bool.false_eq_true, ite_false]
        rw [mapM_coherent]
        cases first : ((tables.rows.filter (·.group == deepest)).filter fun row =>
            !(row.path.length == scope.length)).head? with
        | some row => rfl
        | none =>
            dsimp only
            split
            · rename_i inTables
              rw [tables.rowTables_eq, presenceSliceOf_eq (absent := [])
                (summarize := fun rows : List RowAddr => rows) rfl inTables.1 inTables.2 tables.slots_pos,
                rowPairs_rows]
              have fits : ∀ row ∈ tables.rows.filter (·.group == deepest), row.path.length = scope.length := by
                intro row member
                rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at first
                simpa using first row member
              have inner : ∀ row ∈ tables.rows.filter (·.group == deepest),
                  addressPrefix.isPrefixOf ((scope.zip row.path).map (·.2)) =
                    addressPrefix.isPrefixOf row.path := by
                intro row member
                rw [List.map_snd_zip (Nat.le_of_eq (fits row member))]
              show Except.ok _ = Except.ok _
              congr 1
              dsimp only
              rw [List.filter_map]
              simp only [Function.comp_def]
              rw [List.filter_congr inner, List.filter_filter, List.filter_filter]
              congr 1
              apply List.filter_congr
              intro row _
              by_cases level : row.group = deepest
              · simp [CheckedDocument.rowWithinGroup, level, found, GroupPath.isPrefixOf_iff_prefix, Bool.and_comm]
              · have other : (row.group == deepest) = false := by simpa using level
                simp only [other, Bool.and_false, Bool.false_and]
            · rw [FlatModel.environmentsUnder, scan]
              simp only [differs, Bool.false_eq_true, ite_false]
              rw [mapM_coherent, first]

end A12Kernel
