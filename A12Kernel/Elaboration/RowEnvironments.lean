module

public import A12Kernel.Elaboration.Flat.Context
public import A12Kernel.Semantics.RuleIterationDomain

@[expose] public section

/-! # Row environments of a document's instantiated rows

The row domains validation and computation iterate, as functions of the model, the instantiated rows and,
for full validation, the document's occupancy. They depend on nothing else in a checked document, so
`FullValidationOccupancy` can compute a level's full-validation domain once per document, below
`CheckedDocument`: computed per read, that domain cost every row and cell of the document for each read
of a repeatable cell (scaling guard, 2026-11-16). `CheckedDocument`'s row views are these functions
applied to its rows. -/

namespace A12Kernel

/-- Structural failures while projecting one repeatable scope's physically instantiated rows into complete named environments. -/
inductive ActualRowEnvironmentError where
  | missingScope
  | unknownLevel (level : RepeatableLevel)
  | incoherentScope (supplied expected : List RepeatableLevel)
  | incoherentRow (row : RowAddr)
  deriving Repr, DecidableEq

/-- `actualRowEnvironments` over the rows of each level, so a caller can index the rows by level. -/
def FlatModel.actualRowEnvironmentsIn (model : FlatModel) (rowsAt : RepeatableLevel → List RowAddr)
    (scope : List RepeatableLevel) :
    Except ActualRowEnvironmentError (List Env) :=
  match scope.reverse with
  | [] => .error .missingScope
  | deepest :: _ => do
      let group ← match model.repeatableGroupAtLevel? deepest with
        | some group => pure group
        | none => throw (.unknownLevel deepest)
      let expected := model.repeatableScopeForGroupPath group.path
      if scope != expected then
        throw (.incoherentScope scope expected)
      (rowsAt deepest).mapM fun row =>
        if row.path.length == scope.length then
          pure (scope.zip row.path)
        else
          throw (.incoherentRow row)

/-- Project physical rows at the deepest level of one repeatable scope into complete named environments, preserving source order. Blank-but-instantiated rows remain observable; rows belonging to other groups do not enter the result. -/
def FlatModel.actualRowEnvironments (model : FlatModel) (rows : List RowAddr)
    (scope : List RepeatableLevel) :
    Except ActualRowEnvironmentError (List Env) :=
  model.actualRowEnvironmentsIn (fun level => rows.filter fun row => row.group == level) scope

/-- Whether `child` lies under `parent`. -/
def environmentExtends (parent child : Env) : Bool :=
  child.take parent.length == parent

/-- `validationRowEnvironments` below its outermost level. -/
def FlatModel.extendValidationRowEnvironments (model : FlatModel) (rows : List RowAddr)
    (scopePrefix : List RepeatableLevel) (parents : List Env) :
    List RepeatableLevel →
      Except ActualRowEnvironmentError (List Env)
  | [] => pure parents
  | level :: remaining => do
      let scope := scopePrefix ++ [level]
      let actual ← model.actualRowEnvironments rows scope
      let implicit := (parents.filter fun parent =>
        !actual.any (environmentExtends parent)).map fun parent =>
          parent ++ [(level, 1)]
      model.extendValidationRowEnvironments rows scope
        (actual ++ implicit) remaining

/-- Project the row domain used only by nested validation iteration. The outermost level remains concrete-only. At each deeper level, every existing parent without a concrete child contributes child coordinate 1, and that projection composes recursively. As a deterministic Lean-internal account, concrete deepest rows retain their physical encounter order and implicit descendants follow them in parent projection order; external observations establish row membership and pointers but not this relative emission order. -/
def FlatModel.validationRowEnvironments (model : FlatModel) (rows : List RowAddr)
    (scope : List RepeatableLevel) :
    Except ActualRowEnvironmentError (List Env) :=
  match scope with
  | [] => .error .missingScope
  | [outer] => model.actualRowEnvironments rows [outer]
  | outer :: remaining => do
      let actualOuter ← model.actualRowEnvironments rows [outer]
      model.extendValidationRowEnvironments rows [outer]
        actualOuter remaining

/-- The ungated or gated full-validation domain over the rows of each level and `coordinatesOf`, the
coordinates of the declared `bounds` below a root group, gated by its dispatcher or ungated. -/
def FlatModel.fullValidationRowEnvironmentsOver (model : FlatModel) (rows : List RowAddr)
    (rowsAt : RepeatableLevel → List RowAddr) (coordinatesOf : List Nat → GroupPath → Bool → List (List Nat))
    (scope : List RepeatableLevel) (ungated : Bool) :
    Except ActualRowEnvironmentError (List Env) := do
  let deepest ← match scope.reverse with
    | [] => throw .missingScope
    | deepest :: _ => pure deepest
  let group ← match model.repeatableGroupAtLevel? deepest with
    | none => throw (.unknownLevel deepest)
    | some group => pure group
  let expected := model.repeatableScopeForGroupPath group.path
  if scope != expected then throw (.incoherentScope scope expected)
  let bounds? := (List.range group.path.length).mapM fun depth =>
    match (model.repeatableGroupsAtPath (group.path.take (depth + 1))).head? with
    | none => some 1
    | some group => group.repeatability
  match bounds? with
  | none => model.validationRowEnvironments rows scope
  | some bounds =>
      let coordinates := coordinatesOf bounds (group.path.take 1) ungated
      let environments ← coordinates.mapM fun path => scope.mapM fun level => do
        let declaration ← match model.repeatableGroupAtLevel? level with
          | none => throw (.unknownLevel level)
          | some declaration => pure declaration
        pure (level, path[declaration.path.length - 1]?.getD 1)
      let physical ← model.actualRowEnvironmentsIn rowsAt scope
      let inDomain := SlotSet.of environments
      let inPhysical := SlotSet.of physical
      pure (physical.filter inDomain.contains ++ environments.filter (!inPhysical.contains ·))

/-- `fullValidationRowEnvironmentsOver` with a test for an occupied prefix and a test for a dispatched root,
so a caller computing many levels' domains can index each: over the lists, every level scanned all the
document's rows, occupied coordinates and dispatched roots. -/
def FlatModel.fullValidationRowEnvironmentsBy (model : FlatModel) (rows : List RowAddr)
    (rowsAt : RepeatableLevel → List RowAddr) (occupiedPrefix : List Nat → Bool)
    (rootHas : GroupPath → Nat → Bool) (scope : List RepeatableLevel) (ungated : Bool) :
    Except ActualRowEnvironmentError (List Env) :=
  model.fullValidationRowEnvironmentsOver rows rowsAt (fun bounds root ungated =>
    if ungated then RuleIterationDomain.descendWith (RuleIterationDomain.optimized bounds) occupiedPrefix [] bounds
    else RuleIterationDomain.coordinatesWith bounds occupiedPrefix (rootHas root))
    scope ungated

/-- `fullValidationRowEnvironmentsBy` read from `children`, each stem's ascending occupied coordinates, and
`rootList`, each root's ascending dispatched first coordinates: testing
every declared slot cost each occupied row its group's capacity, so a nested rule over four rows of a group
declaring 1000000 cost 21.5G instructions (scaling probe, 2026-11-29), and a model may declare 1999999999. -/
def FlatModel.fullValidationRowEnvironmentsFrom (model : FlatModel) (rows : List RowAddr)
    (rowsAt : RepeatableLevel → List RowAddr) (children : List Nat → List Nat)
    (rootList : GroupPath → List Nat) (scope : List RepeatableLevel) (ungated : Bool) :
    Except ActualRowEnvironmentError (List Env) :=
  model.fullValidationRowEnvironmentsOver rows rowsAt (fun bounds root ungated =>
    if ungated then RuleIterationDomain.descendFrom (RuleIterationDomain.optimized bounds) children [] bounds
    else RuleIterationDomain.coordinatesFrom bounds children (rootList root)) scope ungated

/-- `rootList` lists, ascending, exactly the first coordinates a root dispatches. -/
def FlatModel.RootListOf (rootHas : GroupPath → Nat → Bool) (rootList : GroupPath → List Nat) : Prop :=
  ∀ root, (rootList root).Pairwise (· < ·) ∧ ∀ i, i ∈ rootList root ↔ rootHas root i = true

theorem FlatModel.fullValidationRowEnvironmentsFrom_eq (model : FlatModel) (rows : List RowAddr)
    (rowsAt : RepeatableLevel → List RowAddr) {occupiedPrefix : List Nat → Bool} {children : List Nat → List Nat}
    (exact : RuleIterationDomain.ChildrenOf occupiedPrefix children) {rootHas : GroupPath → Nat → Bool}
    {rootList : GroupPath → List Nat} (dispatched : RootListOf rootHas rootList)
    (scope : List RepeatableLevel) (ungated : Bool) :
    model.fullValidationRowEnvironmentsFrom rows rowsAt children rootList scope ungated =
      model.fullValidationRowEnvironmentsBy rows rowsAt occupiedPrefix rootHas scope ungated := by
  unfold fullValidationRowEnvironmentsFrom fullValidationRowEnvironmentsBy
  congr 1
  funext bounds root ungated
  cases ungated
  · exact RuleIterationDomain.coordinatesFrom_eq exact bounds (dispatched root).1 (dispatched root).2
  · exact RuleIterationDomain.descendFrom_eq exact _ [] bounds

/-- `CheckedDocument.fullValidationRowEnvironments` over the document's rows, its occupied coordinates and
its root dispatch, which own the account: `RuleIterationDomain.coordinates_eq_with` makes the tests over
these lists the semantic coordinates of a gated rule, and an ungated one walks its declared space from the empty
stem, its root's axis as any other. -/
def FlatModel.fullValidationRowEnvironmentsWith (model : FlatModel) (rows : List RowAddr)
    (occupied : List (List Nat)) (dispatched : GroupPath → List Nat)
    (scope : List RepeatableLevel) (ungated : Bool) :
    Except ActualRowEnvironmentError (List Env) :=
  model.fullValidationRowEnvironmentsBy rows (fun level => rows.filter fun row => row.group == level)
    (fun path => occupied.any (path.isPrefixOf ·)) (fun root i => (dispatched root).contains i) scope ungated

end A12Kernel
