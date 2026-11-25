module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Multi-cell extents under a partial call against kernel 31.3.1

The [partial-extent controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/MANIFEST.sha256) run one rule per model over a root `P`, its
error field `V` filled and covered in every row, a two-row `Rows` of `Qty`, `Price` and `Tag` and a fixed `Box` of
`X` and `Y`, through `validateFull` and `validatePart`, each row naming its own relevant set
([checkpoint](../../../docs/sources/kernel-31-calibration-probes.md#src-fc10b-partial-extents)). Every row's
document is rejected by full validation, so each accepted partial row is an answer the partial account alone gives.
Each control separates one extent predicate of
[spec/10 §5.4–§5.6](../../../spec/10-validation-and-polarity.md#54-the-extent-of-a-multi-cell-operand):

| Control | Predicate | Accepted under the partial call |
|---|---|---|
| XSum, XFilled, XDistinct | all-rows | both rows named concretely, and `V` alone for XSum and XFilled: only a wildcard decides |
| XValCount | declared slots | one row named: both rows named decide |
| XAtLeast, XAllFilled | per slot | the uncovered filled row, and for the universal one row named |
| XUnique | none | one row named: the duplicate's partner outside the coverage is skipped |
| XFirst | ordered prefix | the second row named after an empty uncovered first |
| XProd | complete cross-product | `Qty` alone: concrete rows of both operands decide |
| XAnyVal, XNoVal | declared slots, side-specific | the row missing the value, and for the negative one row named |
| XGroupNot, XGroupFilled | group relevance | `X` alone for the absence; `V` or the empty `Y` alone for the presence of a filled `X` |
| XGroupCount, XNoGroup | group-count walk, group relevance | one column, and one row of two named |
-/

namespace A12Kernel.Dm.PartialExtentControlLocks

open CaptureCodes

private def controls : List (String × Capture) := [
  ("XSum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XSum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XSum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XSum.json" }),
  ("XFilled",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XFilled.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XFilled.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XFilled.json" }),
  ("XDistinct",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XDistinct.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XDistinct.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XDistinct.json" }),
  ("XValCount",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XValCount.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XValCount.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XValCount.json" }),
  ("XAtLeast",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XAtLeast.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XAtLeast.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XAtLeast.json" }),
  ("XAllFilled",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XAllFilled.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XAllFilled.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XAllFilled.json" }),
  ("XUnique",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XUnique.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XUnique.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XUnique.json" }),
  ("XFirst",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XFirst.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XFirst.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XFirst.json" }),
  ("XProd",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XProd.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XProd.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XProd.json" }),
  ("XAnyVal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XAnyVal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XAnyVal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XAnyVal.json" }),
  ("XNoVal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XNoVal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XNoVal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XNoVal.json" }),
  ("XGroupNot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XGroupNot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XGroupNot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XGroupNot.json" }),
  ("XGroupFilled",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XGroupFilled.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XGroupFilled.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XGroupFilled.json" }),
  ("XGroupCount",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XGroupCount.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XGroupCount.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XGroupCount.json" }),
  ("XNoGroup",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/XNoGroup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/request-XNoGroup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25/artifact-XNoGroup.json" })]

/-- The rows whose partial call reports no message, or `none` when a row is undecided or Lean disagrees. -/
private def acceptedPartial (c : Capture) : Option (List String) := do
  let acceptance ← SampleAcceptanceCapture.agreedPartial c.model c.request c.artifact
  let request ← (Lean.Json.parse c.request).toOption
  let rows ← (request.getObjValAs? (Array Lean.Json) "rows").toOption
  let names ← rows.toList.mapM fun row => (row.getObjValAs? String "name").toOption
  pure ((names.zip acceptance).filterMap fun (name, (messageFree, _)) => if messageFree then some name else none)

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c)) = [
    ("XSum", ["v", "rows"]), ("XFilled", ["v", "rows"]), ("XDistinct", ["rows"]), ("XValCount", ["row1"]),
    ("XAtLeast", ["row2"]), ("XAllFilled", ["row1"]), ("XUnique", ["row1"]), ("XFirst", ["late2"]),
    ("XProd", ["qty"]), ("XAnyVal", ["miss2"]), ("XNoVal", ["row1"]), ("XGroupNot", ["x"]),
    ("XGroupFilled", ["v", "y"]), ("XGroupCount", ["qty", "row1"]), ("XNoGroup", ["qty"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation rejects every row's document on both sides, so no accepted partial row is a full answer. -/
example : controls.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (messageFree, _) => !messageFree) := by
  native_decide

end A12Kernel.Dm.PartialExtentControlLocks
