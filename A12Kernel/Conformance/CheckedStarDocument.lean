module

public import A12Kernel.Elaboration.CheckedStarDocument
public meta import A12Kernel.Elaboration.CheckedStarDocument

@[expose] public section

/-! # Checked-document starred-field projection locks -/

namespace A12Kernel.Conformance.CheckedStarDocument

open A12Kernel

private def amount : FlatFieldDecl :=
  { id := 7
    groupPath := ["Shop", "Sections", "Items"]
    name := "Amount"
    policy := { kind := .number { scale := 0, signed := true } }
    numericTargetConstraints := { leadingZerosAllowed := true }
    repeatableScope := [10, 20] }

private def model : FlatModel :=
  { fields := [amount]
    repeatableGroups := [
      { level := 20, path := ["Shop", "Sections", "Items"],
        repeatability := some 2 },
      { level := 10, path := ["Shop", "Sections"],
        repeatability := some 2 }] }

private def segment (name : String) (starred : Bool := false) :
    SurfaceStarGroupSegment :=
  { name, starred }

private def source (outerStar : Bool := true) : SurfaceStarFieldPath :=
  { base := .absolute
    groups := [
      segment "Shop",
      segment "Sections" outerStar,
      segment "Items" true]
    field := "Amount" }

private def data : DocumentData :=
  { instantiatedRows := [
      { group := 20, path := [2, 1] },
      { group := 10, path := [2] },
      { group := 20, path := [1, 2] },
      { group := 10, path := [1] },
      { group := 20, path := [1, 1] }]
    cells := [
      { address := { field := 7, path := [1, 1] }
        stored := "01"
        raw := .parsed (.num 1) },
      { address := { field := 7, path := [1, 2] }
        stored := ""
        raw := .presentEmpty }] }

private def world : World := { now := { epochMillis := 0 } }

private def checked? : Option (CheckedDocument model) := do
  let prepared ←
    (prepareFlatStringContext world builtinStringPatternCompiler model).toOption
  (checkDocument prepared "en_US" data).toOption

/- One checked-document query resolves the selected field's model-owned scope rather than trusting environment order or copying an unrelated deeper binding. -/
example : (do
    let checked ← checked?
    let addressed ←
      (checked.addressedCell [(20, 2), (30, 9), (10, 1)] 7).toOption
    pure (addressed.address, addressed.stored,
      observeCell .validation addressed.cell)) =
    some ({ field := 7, path := [1, 2] }, some "", .empty) := by
  native_decide

private def addressedError : Except CheckedStarDocumentError
    CheckedAddressedCell → Option CheckedStarDocumentError
  | .ok _ => none
  | .error cause => some cause

/- Unknown fields and incomplete environments remain structural addressed-read failures. -/
example : (do
    let checked ← checked?
    pure (
      addressedError (checked.addressedCell [] 99),
      addressedError (checked.addressedCell [(10, 1)] 7))) =
    some (
      some (.field 99 (.unknownFieldId 99)),
      some (.environment (.missingBinding 20))) := by
  native_decide

private structure CellSnapshot where
  environment : Env
  address : CellAddr
  stored : Option String
  rawPresent : Bool
  observation : CellObservation
  deriving Repr, DecidableEq

private structure ProjectionSnapshot where
  hasOpenTail : Bool
  cells : List CellSnapshot
  deriving Repr, DecidableEq

private def snapshot : Option ProjectionSnapshot := do
  let checked ← checked?
  let path ← (elaborateStarFieldPath model amount.groupPath (source true)).toOption
  let resolved ← (path.resolveCheckedField checked []).toOption
  pure {
    hasOpenTail := resolved.topology.domain.hasOpenTail
    cells := resolved.cells.map fun entry => {
      environment := entry.environment
      address := entry.address
      stored := entry.stored
      rawPresent := entry.cell.rawPresent
      observation := observeCell .validation entry.cell
    }
  }

/- The checked projection preserves complete nested identity, canonical topology order, exact stored spelling, present-empty versus absent placement, and hierarchical tail state together. -/
example : snapshot = some {
    hasOpenTail := true
    cells := [
      { environment := [(10, 1), (20, 1)]
        address := { field := 7, path := [1, 1] }
        stored := some "01"
        rawPresent := true
        observation := .value (.num 1) },
      { environment := [(10, 1), (20, 2)]
        address := { field := 7, path := [1, 2] }
        stored := some ""
        rawPresent := true
        observation := .empty },
      { environment := [(10, 2), (20, 1)]
        address := { field := 7, path := [2, 1] }
        stored := none
        rawPresent := false
        observation := .empty }]
  } := by
  native_decide

private def overLimitModel : FlatModel :=
  { model with repeatableGroups := [
      { level := 20, path := ["Shop", "Sections", "Items"],
        repeatability := some 1 },
      { level := 10, path := ["Shop", "Sections"],
        repeatability := some 2 }] }

private structure OverLimitSnapshot where
  hasOpenTail : Bool
  observations : List CellObservation
  deriving Repr, DecidableEq

private def overLimitSnapshot : Option OverLimitSnapshot := do
  let prepared ←
    (prepareFlatStringContext world builtinStringPatternCompiler
      overLimitModel).toOption
  let checked ← (checkDocument prepared "en_US" data).toOption
  let path ←
    (elaborateStarFieldPath overLimitModel amount.groupPath (source true)).toOption
  let resolved ← (path.resolveCheckedField checked []).toOption
  pure {
    hasOpenTail := resolved.topology.domain.hasOpenTail
    observations := resolved.cells.map fun entry =>
      observeCell .validation entry.cell
  }

/- An actual over-limit row is left out of the projection, the in-capacity rows keeping canonical order,
and does not manufacture an omitted declared tail
([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-first-filled-capacity)). -/
example : overLimitSnapshot = some {
    hasOpenTail := false
    observations := [
      .value (.num 1),
      .empty]
  } := by
  native_decide

/- A missing fixed outer binding remains a structural addressing result and is never converted to a checked-cell UNKNOWN. -/
example : (do
    let checked ← checked?
    let path ← (elaborateStarFieldPath model amount.groupPath (source false)).toOption
    pure (match path.resolveCheckedField checked [] with
      | .error (.addressing (.missingBinding 10)) => true
      | _ => false)) = some true := by
  native_decide

/-- One repeatable `R` of String `T` at most three rows, for the group walk's row order. -/
private def orderModel : FlatModel where
  fields := [{
    id := 0, groupPath := ["Rg", "R"], name := "T", repeatableScope := [10]
    policy := { kind := .string } }]
  repeatableGroups := [{ level := 10, path := ["Rg", "R"], repeatability := some 3 }]

/-- The rows a group operand over `R` reaches, its rows stored in the given order. -/
private def groupRows? (stored : List (List Nat)) : Option (List (List Nat)) := do
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler orderModel).toOption
  let document ← (checkDocument prepared "en_US"
    { instantiatedRows := stored.map fun path => { group := 10, path }
      cells := stored.map fun path =>
        { address := { field := 0, path }, stored := "t", raw := .parsed (.str "t") } }).toOption
  let core ← (document.resolveCheckedGroupEntityOperandCore [] 0 orderModel.fields).toOption
  pure (core.addressedCells.map (·.address.path))

/- A group operand reaches its rows in index order whatever order they are stored in, which is the
only order a Kernel document carries, since it stores a repeatable group's repetitions positionally
([`kf178`](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf178)). An order-sensitive group consumer such as `FirstFilledValue` therefore reads the first
row first however a caller lists the rows. -/
example : groupRows? [[2], [1]] = some [[1], [2]] ∧ groupRows? [[1], [2]] = some [[1], [2]] := by
  native_decide

/-- The rows a group operand over `R` reaches when the outer environment binds `R` at `row`, with
`stored` the instantiated rows. -/
private def boundRows (stored : List (List Nat)) (row : Nat) : Option (List Env) :=
  (orderModel.groupOperandEnvironments
    { instantiatedRows := stored.map fun path => { group := 10, path }, rawCells := fun _ => none }
    [(10, row)] 1 [10]).toOption

/- A scope the outer environment binds completely is that one row, read only when it is instantiated
and in capacity: an uninstantiated row and an over-limit one reach nothing. -/
example :
    boundRows [[1], [2]] 2 = some [[(10, 2)]] ∧ boundRows [[1]] 2 = some [] ∧
      boundRows [[1], [2], [3], [4]] 4 = some [] := by
  native_decide

end A12Kernel.Conformance.CheckedStarDocument
