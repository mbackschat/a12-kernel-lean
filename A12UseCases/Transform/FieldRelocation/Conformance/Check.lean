module

public import A12UseCases.Transform.FieldRelocation.Check
public import A12Kernel.Elaboration.CheckedRequired
public import A12Kernel.Elaboration.DateRangeRuntimeInput
public meta import A12UseCases.Transform.FieldRelocation.Check
public meta import A12Kernel.Elaboration.CheckedRequired
public meta import A12Kernel.Elaboration.DateRangeRuntimeInput

@[expose] public section

/-!
# Which changes a field relocation check accepts, and what each refusal protects

Each refusal is paired with a read that does differ between the two models, so no condition is idle. The
Kernel basis is the [field-move checkpoint](../../../../docs/sources/cross-layer-routes.md#src-field-move-conditions).
-/

namespace A12UseCases.Transform.FieldRelocation.Conformance.Check

open A12Kernel
open A12UseCases.Transform

private def field (id : FieldId) (group name : String) (requiredness : Option RequirednessMode := none) :
    FlatFieldDecl :=
  { id, groupPath := ["Order", group], name, policy := { kind := .string }, requiredness }

private def world : World where
  now := { epochMillis := 0 }

private def model (fields : List FlatFieldDecl) : FlatModel :=
  { fields
    repeatableGroups := [{ level := 10, path := ["Order", "Lines"], repeatability := some 5 }] }

private def source : FlatModel := model [field 1 "Left" "Amount", field 2 "Left" "Memo", field 3 "Right" "Code"]

private def toRight : FieldRelocation := { field := 1, groupPath := ["Order", "Right"], name := "Amount" }
private def rename : FieldRelocation := { field := 1, groupPath := ["Order", "Left"], name := "Total" }

private def relocated (move : FieldRelocation) (before : FlatModel) : FlatModel :=
  { before with fields := before.fields.map move.place }

private def refusalOf : Except FieldRelocationRefusal Accepted → Option FieldRelocationRefusal
  | .error refusal => some refusal
  | .ok _ => none

/-- The refusal, or `none` when the check accepts the pair. -/
private def refusal? (move : FieldRelocation) (before after : FlatModel) : Option FieldRelocationRefusal :=
  refusalOf (move.check before after)

/-- The addresses full validation finds mandatory when only `filled` holds a value. -/
private def mandatory? (before : FlatModel) (filled : FieldId) : Option (List CellAddr) := do
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler before).toOption
  let checked ← (checkDocument prepared "en_US" {
    instantiatedRows := []
    cells := [{ address := { field := filled, path := [] }, stored := "x", raw := .parsed (.str "x") }]
  }).toOption
  let evaluations ← checked.fullRequiredEvaluations.toOption
  pure (RequiredEvaluation.mandatoryAddresses evaluations)

private def presence? (before : FlatModel) (group : GroupPath) : Option GroupPresenceState := do
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler before).toOption
  let checked ← (checkDocument prepared "en_US" {
    instantiatedRows := []
    cells := [{ address := { field := 1, path := [] }, stored := "x", raw := .parsed (.str "x") }]
  }).toOption
  (checked.groupPresenceInput group [] .fullyRelevant false).toOption.map (·.derive)

/- A rename and a plain move are accepted, in whatever order the target declares its fields. -/
example : [toRight.check source (relocated toRight source), rename.check source (relocated rename source),
      toRight.check source (model [field 3 "Right" "Code", field 1 "Right" "Amount", field 2 "Left" "Memo"])].map
        Except.toOption = List.replicate 3 (some ["Order", "Left"]) := by
  native_decide

/-! ## Rules -/

private def amountFilled : ValidationCondition source :=
  .leaf (.flat (.fieldFilled (.string { id := 1 })))

private def groupFilled (path : GroupPath) : ValidationCondition source :=
  .leaf (.groupPresence .filled { path, origin := .path })

/- A condition naming the field crosses, as does one asking a group that holds it before and after. -/
example : refusalOf (toRight.relocatable ["Order", "Left"] (.and amountFilled (groupFilled ["Order"]))) = none := by
  native_decide

/- Asking the group the field leaves, or the one it joins, is refused by that group's name; a rename asks
nothing of either. -/
example : refusalOf (toRight.relocatable ["Order", "Left"] (.and amountFilled (groupFilled ["Order", "Left"]))) =
      some (.groupOperand ["Order", "Left"]) ∧
    refusalOf (toRight.relocatable ["Order", "Left"] (.or (groupFilled ["Order", "Right"]) amountFilled)) =
      some (.groupOperand ["Order", "Right"]) ∧
    refusalOf (rename.relocatable ["Order", "Left"] (groupFilled ["Order", "Left"])) = none := by
  native_decide

/- The filled field is content of its new group and no longer of its old one, and of their parent in both. -/
example : ["Left", "Right"].map (fun group => ((presence? source ["Order", group]).map (·.content),
      (presence? (relocated toRight source) ["Order", group]).map (·.content))) =
        [(some true, some false), (some false, some true)] ∧
    presence? source ["Order"] = presence? (relocated toRight source) ["Order"] := by
  native_decide

/- A leaf outside the covered set is refused as undecided, never as changed. -/
example : refusalOf (toRight.relocatable (source := source) ["Order", "Left"]
      (.leaf (.repeatableFieldPresence .filled (field 2 "Left" "Memo")))) = some .undecidedCondition := by
  native_decide

/- Such a leaf can read a group's fields in declaration order, which a move changes for equal members. -/
example : (source.groupSubtreeFields ["Order"]).map (·.id) = [1, 2, 3] ∧
    ((model [field 2 "Left" "Memo", field 3 "Right" "Code", field 1 "Right" "Amount"]).groupSubtreeFields
      ["Order"]).map (·.id) = [2, 3, 1] := by
  native_decide

/-! ## Requirements -/

private def ownRequired : FlatModel :=
  model [field 1 "Left" "Amount" (some .relativeToParent), field 2 "Left" "Memo", field 3 "Right" "Code"]

private def leftNeighbour : FlatModel :=
  model [field 1 "Left" "Amount", field 2 "Left" "Memo" (some .relativeToParent), field 3 "Right" "Code"]

private def rightNeighbour : FlatModel :=
  model [field 1 "Left" "Amount", field 2 "Left" "Memo", field 3 "Right" "Code" (some .relativeToParent)]

/- The moved field's own requirement, and a neighbour's on either side, are refused; a rename keeps all
three. -/
example : refusal? toRight ownRequired (relocated toRight ownRequired) = some (.ownRequirement ["Order", "Left"]) ∧
    refusal? toRight leftNeighbour (relocated toRight leftNeighbour) =
      some (.gatedRequirement 2 ["Order", "Left"]) ∧
    refusal? toRight rightNeighbour (relocated toRight rightNeighbour) =
      some (.gatedRequirement 3 ["Order", "Right"]) ∧
    [ownRequired, leftNeighbour, rightNeighbour].map (fun before => refusal? rename before (relocated rename before)) =
      [none, none, none] := by
  native_decide

/- Each of the three requirements does change its finding: the own one on its neighbour's content, the
neighbours' on the moved field's. -/
example : (mandatory? ownRequired 2, mandatory? (relocated toRight ownRequired) 2) =
      (some [{ field := 1, path := [] }], some []) ∧
    (mandatory? leftNeighbour 1, mandatory? (relocated toRight leftNeighbour) 1) =
      (some [{ field := 2, path := [] }], some []) ∧
    (mandatory? rightNeighbour 1, mandatory? (relocated toRight rightNeighbour) 1) =
      (some [], some [{ field := 3, path := [] }]) := by
  native_decide

/- An absolute requirement asks no group, so the move keeps it. -/
example : refusal? toRight (model [field 1 "Left" "Amount" (some .absoluteOrNearestRepeatableAncestor)])
    (model [field 1 "Right" "Amount" (some .absoluteOrNearestRepeatableAncestor)]) = none := by
  native_decide

/-! ## The models themselves -/

private def range (id : FieldId) (group format separator : String) : FlatFieldDecl :=
  { id
    groupPath := ["Order", group]
    name := s!"Range{id}"
    policy := { kind := .dateRange }
    dateRangePolicy := some { format, separator, interpretationOfYear := some .anchorStart } }

private def moveRange : FieldRelocation := { field := 1, groupPath := ["Order", "Right"], name := "Range1" }

private def ranges : FlatModel := model [range 1 "Left" "dd.MM" "-", range 2 "Left" "MM" "/"]
private def rangesReordered : FlatModel := model [range 2 "Left" "MM" "/", range 1 "Right" "dd.MM" "-"]

/- Two DateRange fields of one format class may not change places: the first one lends both its format. A
move that keeps their order is accepted. -/
example : refusal? moveRange ranges rangesReordered = some .dateRangeOrder ∧
    refusal? moveRange ranges (relocated moveRange ranges) = none ∧
    [ranges, rangesReordered].map (fun declared =>
      (declared.dateRangeRuntimePolicy { format := "MM", separator := "/", interpretationOfYear := some .anchorStart }).format) =
        ["dd.MM", "MM"] := by
  native_decide

/- A move to another root, below a repeatable group, or of a field below one is refused. -/
example : refusal? { toRight with groupPath := ["Other"] } source
      (relocated { toRight with groupPath := ["Other"] } source) = some (.rootChange ["Order", "Left"] ["Other"]) ∧
    refusal? { toRight with groupPath := ["Order", "Lines"] } source
      (relocated { toRight with groupPath := ["Order", "Lines"] } source) =
        some (.repeatableLocation ["Order", "Lines"]) ∧
    refusal? toRight (model [{ field 1 "Lines" "Amount" with repeatableScope := [10] }])
      (model [{ field 1 "Right" "Amount" with repeatableScope := [10] }]) =
        some (.repeatableLocation ["Order", "Lines"]) := by
  native_decide

/- A group's index field is generated a check of its own, gated on that group. -/
example : refusal? toRight { source with nonrepeatableIndexFields := [(["Order", "Right"], 3)] }
    { relocated toRight source with nonrepeatableIndexFields := [(["Order", "Right"], 3)] } =
      some (.indexGroup ["Order", "Right"]) := by
  native_decide

/- A group holds what lies in its subgroups: it keeps a field that moves into one, and loses a field that
leaves one for another group. -/
example :
    let nested := { model [field 1 "Left" "Amount", field 2 "Left" "Memo",
        { field 3 "Left" "Deep" with groupPath := ["Order", "Left", "Inner"] }, field 4 "Right" "Code"] with
      nonrepeatableIndexFields := [(["Order", "Left"], 2)] }
    let inward : FieldRelocation := { field := 1, groupPath := ["Order", "Left", "Inner"], name := "Amount" }
    let outward : FieldRelocation := { field := 3, groupPath := ["Order", "Right"], name := "Deep" }
    refusal? inward nested (relocated inward nested) = none ∧
      refusal? outward nested (relocated outward nested) = some (.indexGroup ["Order", "Left"]) := by
  native_decide

/- Any other difference is named, so a move is never shown to excuse a second edit: a changed, a dropped and an
added field, and a changed model attribute. -/
example : refusal? toRight source (relocated toRight (model
      [field 1 "Left" "Amount", field 2 "Left" "Remark", field 3 "Right" "Code"])) = some (.otherFieldChange 2) ∧
    refusal? toRight source (relocated toRight (model [field 1 "Left" "Amount", field 2 "Left" "Memo"])) =
      some (.otherFieldChange 3) ∧
    refusal? toRight source (relocated toRight (model
      [field 1 "Left" "Amount", field 2 "Left" "Memo", field 3 "Right" "Code", field 4 "Right" "Extra"])) =
        some (.otherFieldChange 4) ∧
    refusal? toRight source { relocated toRight source with baseYear := some 2024 } = some .otherModelChange ∧
    refusal? { toRight with field := 9 } source source = some (.unknownField 9) := by
  native_decide

/- The group a move empties joins the listed empty groups and the one it fills leaves them. Any other new
empty group is a second edit. -/
example :
    let lone := model [field 1 "Left" "Amount", field 3 "Other" "Code"]
    let before := { lone with emptyNonrepeatableGroups := [["Order", "Right"], ["Order", "Hollow"]] }
    let after (empty : List GroupPath) := { relocated toRight lone with emptyNonrepeatableGroups := empty }
    refusal? toRight before (after [["Order", "Left"], ["Order", "Hollow"]]) = none ∧
      refusal? toRight before (after [["Order", "Left"]]) = some .otherModelChange ∧
      refusal? toRight before (after [["Order", "Left"], ["Order", "Hollow"], ["Order", "New"]]) =
        some .otherModelChange := by
  native_decide

end A12UseCases.Transform.FieldRelocation.Conformance.Check
