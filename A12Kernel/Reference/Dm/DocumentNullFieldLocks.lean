module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # A field written JSON `null` reads as an omitted one

The [null-field capture](../../../evidence/kernel-31.3.1/captures/fc13-null-fields-2026-11-25/MANIFEST.sha256) runs a
computation from a source onto a target, a Number pair and a Date pair under UTC, with each of the two
written omitted, `null`, as the empty text `""` and with a value. On every row the Kernel reports the same
validation codes and the same change partition for `null` as for the omitted field and for `""`: a `null`
target holding no value draws no `CN`, and a `null` source computes as an empty one. Lean, whose document
reader reads `null` as present-empty, agrees with every row. The applied document, the only place an absent
and a present-empty cell could still differ, is observed by no maintained route. -/

namespace A12Kernel.Dm.DocumentNullFieldLocks

open CaptureCodes

private def captures : List (String × Capture) := [
  ("NlNum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc13-null-fields-2026-11-25/NlNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc13-null-fields-2026-11-25/request-NlNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc13-null-fields-2026-11-25/artifact-NlNum.json" }),
  ("NlDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc13-null-fields-2026-11-25/NlDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc13-null-fields-2026-11-25/request-NlDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc13-null-fields-2026-11-25/artifact-NlDate.json" })]

/-- Per model, the rows whose Kernel run reports no message, `none` where Lean's codes differ from the
Kernel's on any row. -/
private def accepted (c : Capture) : Option (List String) := do
  let rows ← codeRows c
  if !rows.all fun (_, kernel, lean) => kernel == lean then none
  pure (rows.filterMap fun (name, kernel, _) => if kernel.isEmpty then some name else none)

/-- Lean's validation codes equal the Kernel's on every row, and a `null` target is accepted wherever the
omitted one is. -/
example : captures.map (fun (name, c) => (name, accepted c)) = [
    ("NlNum", ["srcAbsent,tgtAbsent", "srcAbsent,tgtNull", "srcAbsent,tgtEmpty", "srcNull,tgtAbsent",
      "srcNull,tgtNull", "srcNull,tgtEmpty", "srcEmpty,tgtAbsent", "srcEmpty,tgtNull", "srcEmpty,tgtEmpty",
      "srcSet,tgtAbsent", "srcSet,tgtNull", "srcSet,tgtEmpty"]),
    ("NlDate", ["srcAbsent,tgtAbsent", "srcAbsent,tgtNull", "srcAbsent,tgtEmpty", "srcAbsent,tgtSet",
      "srcNull,tgtAbsent", "srcNull,tgtNull", "srcNull,tgtEmpty", "srcNull,tgtSet", "srcEmpty,tgtAbsent",
      "srcEmpty,tgtNull", "srcEmpty,tgtEmpty", "srcEmpty,tgtSet", "srcSet,tgtAbsent", "srcSet,tgtNull",
      "srcSet,tgtEmpty"])].map
      fun (name, rows) => (name, some rows) := by
  native_decide

/-- Lean's computed outcomes and formal-error channel equal the Kernel's on every row. -/
example : captures.all fun (_, c) => ComputeCapture.agreed c.model c.request c.artifact := by
  native_decide

end A12Kernel.Dm.DocumentNullFieldLocks
