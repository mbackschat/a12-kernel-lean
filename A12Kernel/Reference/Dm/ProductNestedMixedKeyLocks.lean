module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # A `SumOfProducts` keyed on one side below a nested index, against kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/product-nested-mixed-key-2026-12-11/MANIFEST.sha256) holds an index-keyed `Lines` below a fixed root `Order`, each row owning a repeatable `Sub` of `X` and `Y` cells, and five products declared in `Lines`: neither operand keyed, both keyed `"Pickup"`, the left or the right one alone keyed `"Pickup"`, and the two keyed to different rows ([checkpoint](../../../docs/sources/static-admission-and-class-probes.md#src-product-nested-mixed-key)).
A keyed operand reads the selected row's list and an unkeyed one the caller's own row's, the two lists paired by position. Each product is a computation whose target the documents fill with that account's sum, so a generated finding marks a differing value, and a rule comparing it with the row's `Threshold`.

| Document | What the rows show |
|---|---|
| `agree` | every computed sum as the account gives it: 31 and 434 unkeyed, 31 keyed alike, 91 and 146 with one side keyed on the `Delivery` row, 91 keyed apart |
| `off` | every target one above its sum, every generated rule firing on both rows |
| `rag` | a three-entry `Delivery` list beside a two-entry `Pickup` one: the unpaired entry adds nothing |
| `miss`, `missOff` | no row keyed `"Pickup"`: a keyed operand reads an empty list and the product is 0 |

`NMix4` declares `Lines` with capacity four, so the two absent rows run the rules too: a product keyed on both sides fires there against an empty `Threshold`, and one reading the absent row's own list does not.
-/

namespace A12Kernel.Dm.ProductNestedMixedKeyLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("NMix2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/product-nested-mixed-key-2026-12-11/NMix2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/product-nested-mixed-key-2026-12-11/request-NMix2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/product-nested-mixed-key-2026-12-11/artifact-NMix2.json" }),
  ("NMix4",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/product-nested-mixed-key-2026-12-11/NMix4.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/product-nested-mixed-key-2026-12-11/request-NMix4.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/product-nested-mixed-key-2026-12-11/artifact-NMix4.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("NMix2", ["agree-l1", "agree-l2t", "agree-l2ts", "agree-l2tl1", "off-l2t", "off-l2ts", "rag-l1", "rag-l2t",
      "rag-l2ts", "rag-l2tl1", "miss-l2t", "miss-l2ts", "missOff-l2t", "missOff-l2ts"]),
    ("NMix4", ["agree-l1", "agree-l2t", "agree-l2ts", "agree-l2tl1", "off-l2t", "off-l2ts", "rag-l1", "rag-l2t",
      "rag-l2ts", "rag-l2tl1", "miss-l2t", "miss-l2ts", "missOff-l2t", "missOff-l2ts"])].map (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row. -/
example : controls.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (lean, kernel) => lean == kernel) := by
  native_decide

/-- Every row's partial rule messages, pointers included, and generated findings agree with the Kernel's. -/
example : controls.all fun (_, c) =>
    (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
    (partialGeneratedFindings c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) := by
  native_decide

end A12Kernel.Dm.ProductNestedMixedKeyLocks
