module

public import A12Kernel.Reference.Dm.ParallelValidation
public meta import A12Kernel.Reference.Dm.ParallelValidation
public import A12Kernel.Reference.Dm.ComputationCheck
public meta import A12Kernel.Reference.Dm.ComputationCheck

@[expose] public section

/-! # Which key a `SumOfProducts` pair may carry on one side

Kernel 31.3.1 admits a pair keyed on both sides, with equal or different keys, and a pair keyed on
neither; one key beside an unkeyed operand draws `MVK_INVALID_PARAMS_FOR_OP` when the key selects a
root group's row, and is admitted when it selects a nested group's row the declaring group binds
([checkpoint](../../../docs/sources/static-admission-and-class-probes.md#src-product-root-index-key)).
The rows read each DM-JSON model through the reader and judge the rule and the computation, whose
target is the anchor's `T`.
-/

namespace A12Kernel.Dm.ProductKeyAdmissionLocks

open Lean A12Kernel

private def string : Json := Json.mkObj [("type", "StringType")]
private def number : Json := Json.mkObj [("type", "NumberType"), ("NumberType", Json.mkObj [("maxFractionalDigits", toJson 0)])]

private def field (parent name : String) (type : Json := number) : Json :=
  Json.mkObj [("type", "Field"), ("id", .str s!"{parent}/{name}"), ("name", .str name), ("Field", Json.mkObj [("fieldType", type)])]

private def group (parent name : String) (elements : List Json) (repeatability : Option Nat := none)
    (index : Option String := none) : Json :=
  Json.mkObj [("type", "Group"), ("id", .str s!"{parent}/{name}"), ("name", .str name), ("Group", Json.mkObj (
    (repeatability.map fun count => [("repeatability", toJson count)]).getD [] ++
    (index.map fun name => [("indexFieldName", Json.str name)]).getD [] ++
    [("elements", Json.arr elements.toArray)]))]

private def document (roots : List Json) : Json :=
  Json.mkObj [
    ("header", Json.mkObj [("id", "P_DM"), ("modelType", "document"), ("modelVersion", "29.8.0"),
      ("locales", Json.arr #[Json.mkObj [("code", "en_US")]])]),
    ("content", Json.mkObj [("modelInfo", Json.mkObj [("name", "P")]),
      ("modelConfig", Json.mkObj [("timeZone", "UTC"), ("conditionLanguage", Json.mkObj [("code", "en_US")])]),
      ("modelRoot", Json.mkObj [("rootGroups", Json.arr roots.toArray)])])]

/-- The root layouts: `Order` indexed by `OrderKey` over `Items`, fixed or repeatable, read from
`Order` itself or from a second root `Summary`, or with `Items` carrying an index of its own. -/
private inductive RootLayout where
  | fixed | repeated | remote | itemIndex
  deriving Repr, DecidableEq

private def rootModel (layout : RootLayout) : Json :=
  let items := group "/Order" "Items"
    ((if layout == .itemIndex then [field "/Order/Items" "ItemKey" string] else []) ++
      [field "/Order/Items" "Weight", field "/Order/Items" "Quantity"]) (some 5)
    (if layout == .itemIndex then some "ItemKey" else none)
  let order := group "" "Order" [field "/Order" "OrderKey" string, field "/Order" "T", items]
    (if layout == .fixed then none else some 4) (some "OrderKey")
  document (order :: if layout == .remote then [group "" "Summary" [field "/Summary" "T"]] else [])

/-- `R` fixed over `Lines`, indexed by `LKey`, over `Sub`; the pair is read from `R` or from `Lines`. -/
private def nestedModel : Json :=
  document [group "" "R" [field "/R" "T", group "/R" "Lines" [field "/R/Lines" "LKey" string, field "/R/Lines" "T",
    group "/R/Lines" "Sub" [field "/R/Lines/Sub" "X", field "/R/Lines/Sub" "Y"] (some 5)] (some 4) (some "LKey")]]

/-- The five operand spellings, in the order every row lists them. -/
private def pairs (left right : String) : List String :=
  let key := " For \"pickup\""
  let other := " For \"delivery\""
  [s!"{left}, {right}", s!"{left}{key}, {right}{key}", s!"{left}{key}, {right}",
    s!"{left}, {right}{key}", s!"{left}{key}, {right}{other}"]

private def productRule (group : List String) (operation : String) : DmRule :=
  { group, name := "R", severity := "ERROR", errorCode := "R", condition := operation ++ " > [T]"
    errorEntityRelPath := "../T" }

private def productComputation (group : List String) (operation : String) : DmComputation :=
  { group, name := "C", targetRelPath := "../T", commonPrecondition := none
    alternatives := [{ precondition := none, operation }], errorCodesToSuppress := [] }

private def verdicts (json : Json) (group : List String) (operands : String) : Option (String × String) := do
  let dm ← (readModel json).toOption
  let operation := "SumOfProducts(" ++ operands ++ ")"
  let ruleVerdict := match checkValidationRule dm .english (productRule group operation) with
    | .ok _ => "admitted"
    | .error refusal => if refusal.kernelClasses.isEmpty then "unclassified" else " ".intercalate refusal.kernelClasses
  let computationVerdict := match checkComputation dm .english (productComputation group operation) with
    | .ok _ => "admitted"
    | .error refusal => refusal.kernelClass?.getD "unclassified"
  pure (ruleVerdict, computationVerdict)

private def row (json : Json) (group : List String) (left right : String) : List (Option String) :=
  (pairs left right).map fun operands => (verdicts json group operands).bind fun (rule, computation) =>
    if rule == computation then some rule else none

private def admitted := some "admitted"
private def invalidParams := some KernelStaticDiagnostic.invalidParamsForOp.kernelCode
private def noIndex := some KernelStaticDiagnostic.errorFieldNoIndex.kernelCode
private def noWildcard := some KernelStaticDiagnostic.noWildcard.kernelCode
private def multipleIndex := some KernelStaticDiagnostic.multipleIndexFields.kernelCode

/- One key on the root's index refuses the pair from either side, on a fixed and on a repeatable root;
   two keys, equal or different, are admitted as the unkeyed pair is. -/
example :
    row (rootModel .fixed) ["Order"] "Items*/Weight" "Items*/Quantity" =
      [admitted, admitted, invalidParams, invalidParams, admitted] ∧
    row (rootModel .repeated) ["Order"] "Items*/Weight" "Items*/Quantity" =
      [admitted, admitted, invalidParams, invalidParams, admitted] := by
  native_decide

/- From a second root the unkeyed operand's unbound indexed `Order` answers first, with the index class
   rather than the missing star, while two keys bind it. An index of `Items`' own refuses every keyed
   spelling ahead of the pair's gates. -/
example :
    row (rootModel .remote) ["Summary"] "/Order/Items*/Weight" "/Order/Items*/Quantity" =
      [noIndex, admitted, noIndex, noIndex, admitted] ∧
    row (rootModel .itemIndex) ["Order"] "Items*/Weight" "Items*/Quantity" =
      [admitted, multipleIndex, multipleIndex, multipleIndex, multipleIndex] := by
  native_decide

/- Below a nested index the unkeyed operand's unstarred `Lines` answers from `R`. Read from `Lines` the
   Kernel admits all five; the two one-key rows stay refused here with no class, because how such a pair
   evaluates is unmeasured (SG29). -/
example :
    row nestedModel ["R"] "Lines/Sub*/X" "Lines/Sub*/Y" =
      [noWildcard, admitted, noWildcard, noWildcard, admitted] ∧
    row nestedModel ["R", "Lines"] "Sub*/X" "Sub*/Y" =
      [admitted, admitted, some "unclassified", some "unclassified", admitted] := by
  native_decide

end A12Kernel.Dm.ProductKeyAdmissionLocks
