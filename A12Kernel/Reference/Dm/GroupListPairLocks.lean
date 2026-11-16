module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # A starred group under the group-list pair over a starred field

`NoGroupFilled` and `AtLeastOneGroupFilled` whose list holds a starred field read that list's fields and
fixed groups as their field-fill twins do, but a starred group by its created rows, so an empty created
row counts as filled and an invalid cell inside one neither unfills nor poisons it ([spec/02
A.4.9](../../../spec/02-logic-and-formal-errors.md#a49-static-admission-of-group-and-field-slot-operands)).
The [operator-control capture](../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/MANIFEST.sha256)
gave a starred group only absent or filled rows, under which both readings agree; these two captures
separate them:

| Capture | Lists beside a starred field | Documents |
|---|---|---|
| [empty row](../../../evidence/kernel-31.3.1/captures/fc7-group-list-empty-row-2026-11-16/MANIFEST.sha256) | one starred group, filtered field, in a rule | an empty created row of the starred group |
| [composition](../../../evidence/kernel-31.3.1/captures/fc7-group-list-composition-2026-11-16/MANIFEST.sha256) | the same in a computation precondition; two starred groups in a rule and a precondition; a fixed group beside a starred group in a rule | an empty created row of either starred group, an invalid cell in one, a filled one, and no rows |

Every row agrees with the Kernel on its validation codes through the Lean document route, and every
computation on its computed outcome, both strategies agreeing. -/

namespace A12Kernel.Dm.GroupListPairLocks

open Lean CaptureCodes

private def captures : List (String × Capture) := [
  ("empty row",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-group-list-empty-row-2026-11-16/model.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-group-list-empty-row-2026-11-16/request.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-group-list-empty-row-2026-11-16/artifact.json" }),
  ("composition",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-group-list-composition-2026-11-16/model.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-group-list-composition-2026-11-16/request.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-group-list-composition-2026-11-16/artifact.json" })]

/-- Per document of one capture: its Kernel and its Lean codes, each sorted. -/
private def codeRows (c : Capture) : Option (List (List String × List String)) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let artifact ← (Json.parse c.artifact).toOption
  let world := SampleAcceptanceCapture.requestWorld request
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let sort (codes : List String) := (codes.toArray.qsort (· < ·)).toList
  let codes := prepareCodes world dm
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    pure (sort (← kernelCodes kernelRow), sort (← codes.bind (·.codes doc)))

/-- One document of the first capture and five of the second, each agreeing on its codes. -/
example : (captures.mapM fun (_, c) => (codeRows c).map fun rs => (rs.length, rs.all fun (k, l) => k == l)) =
    some [(1, true), (5, true)] := by
  native_decide

/-- Every computation agrees with the Kernel's computed outcome on every document. -/
example : captures.all (fun (_, c) => ComputeCapture.agreed c.model c.request c.artifact) := by
  native_decide

end A12Kernel.Dm.GroupListPairLocks
