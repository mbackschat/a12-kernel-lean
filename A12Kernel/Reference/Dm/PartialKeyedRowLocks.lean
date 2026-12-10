module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Keyed reads in rules iterating a repeatable group under a partial call against kernel 31.3.1

The [keyed-row forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/MANIFEST.sha256) each hold one rule `R` that is a tautology wherever a keyed read of `Rows`, indexed by String `K`, is decided, conjoined with a read of its error field, a tautology over it in `QSelf`, or a positive read of `V` in `QOnce`, so it fires at a row exactly where both are decided and that read holds, and full validation fires it at every filled row of `L`, at both declared slots of `Rows` in `QSelf` whatever `Rows` holds, a document without `L` drawing nothing from a rule iterating `L` ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-rows-forcing)). `L` is a second repeatable group of two rows `C`, `X`, `X` required, filled in every document but `aL0`, which omits `L`, and `aLE`, which leaves `X` empty and so draws `mandatoryField` at each covered `X`; a bare `FieldNotFilled(X)` beside it is refused by the iteration guard ([spec/07 §1.8](../../../spec/07-repetition-and-iteration.md#18-the-negative-condition-guard)), so the row read is `FieldFilled(X)`.

| Controls | Rule | What the rows show |
|---|---|---|
| QLit, QRoot | in `L`, or in `P` reporting on `L/X`; key `"a"` | `R` fires at row `i` where `X[i]` and the keyed read are covered: the call's row gate and the selection compose |
| QFld | in `L`; key `C` of the iterated row | as `QLit`, with `C[i]` covered as well |
| QGrp | in `L`; keyed group presence | a match decided from the key column alone, a miss only under the group |
| QLen | in `L`; `Length` of a keyed String | as `QLit` over `K` and `S` |
| QSelf | in `Rows`, keyed read of `Rows` itself | per row of `Rows` over `S[i]`, a row pattern deciding a match it covers |
| QFix | in a fixed group `Fx` beside `L`, on its `Y` | as a root rule, over `Y` and the keyed read |
| QOnce | in `Rows` reporting on `N`, reading only `V` and the keyed `N` | runs once, at the selected row or, on a miss, at the unresolved row |
-/

namespace A12Kernel.Dm.PartialKeyedRowLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("QFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/QFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/request-QFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/artifact-QFix.json" }),
  ("QFld",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/QFld.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/request-QFld.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/artifact-QFld.json" }),
  ("QGrp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/QGrp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/request-QGrp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/artifact-QGrp.json" }),
  ("QLen",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/QLen.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/request-QLen.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/artifact-QLen.json" }),
  ("QLit",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/QLit.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/request-QLit.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/artifact-QLit.json" }),
  ("QOnce",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/QOnce.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/request-QOnce.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/artifact-QOnce.json" }),
  ("QRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/QRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/request-QRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/artifact-QRoot.json" }),
  ("QSelf",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/QSelf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/request-QSelf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/artifact-QSelf.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("QFix", ["none-v", "none-vkn", "none-y", "none-yk", "a-v", "a-vkn", "a-y", "a-yk", "aE-v", "aE-vkn", "aE-y", "aE-yk", "b-v", "b-vkn", "b-y", "b-yk", "ba-v", "ba-vkn", "ba-y", "ba-yk"]),
    ("QFld", ["none-v", "none-vkn", "none-x1", "none-x", "none-x1k", "none-x1kn", "none-xkn", "a-v", "a-vkn", "a-x1", "a-x", "a-x1k", "a-x1kn", "a-xkn", "aE-v", "aE-vkn", "aE-x1", "aE-x", "aE-x1k", "aE-x1kn", "aE-xkn", "b-v", "b-vkn", "b-x1", "b-x", "b-x1k", "b-x1kn", "b-xkn", "ba-v", "ba-vkn", "ba-x1", "ba-x", "ba-x1k", "ba-x1kn", "ba-xkn", "aL0-v", "aL0-vkn", "aL0-x1", "aL0-x", "aL0-x1k", "aL0-x1kn", "aL0-xkn", "aL0-x1c1kn", "aL0-xckn", "aL0-g", "aLE-v", "aLE-vkn"]),
    ("QGrp", ["none-v", "none-vkn", "none-x1", "none-x", "none-x1k", "none-x1kn", "none-xkn", "none-x1c1kn", "none-xckn", "a-v", "a-vkn", "a-x1", "a-x", "aE-v", "aE-vkn", "aE-x1", "aE-x", "b-v", "b-vkn", "b-x1", "b-x", "b-x1k", "b-x1kn", "b-xkn", "b-x1c1kn", "b-xckn", "ba-v", "ba-vkn", "ba-x1", "ba-x", "aL0-v", "aL0-vkn", "aL0-x1", "aL0-x", "aL0-x1k", "aL0-x1kn", "aL0-xkn", "aL0-x1c1kn", "aL0-xckn", "aL0-g", "aLE-v", "aLE-vkn"]),
    ("QLen", ["none-v", "none-vkn", "none-x1", "none-x", "none-x1k", "a-v", "a-vkn", "a-x1", "a-x", "a-x1k", "aE-v", "aE-vkn", "aE-x1", "aE-x", "aE-x1k", "b-v", "b-vkn", "b-x1", "b-x", "b-x1k", "ba-v", "ba-vkn", "ba-x1", "ba-x", "ba-x1k", "aL0-v", "aL0-vkn", "aL0-x1", "aL0-x", "aL0-x1k", "aL0-g", "aL0-x1ks", "aL0-xks", "aLE-v", "aLE-vkn"]),
    ("QLit", ["none-v", "none-vkn", "none-x1", "none-x", "none-x1k", "a-v", "a-vkn", "a-x1", "a-x", "a-x1k", "aE-v", "aE-vkn", "aE-x1", "aE-x", "aE-x1k", "b-v", "b-vkn", "b-x1", "b-x", "b-x1k", "ba-v", "ba-vkn", "ba-x1", "ba-x", "ba-x1k", "aL0-v", "aL0-vkn", "aL0-x1", "aL0-x", "aL0-x1k", "aL0-x1kn", "aL0-xkn", "aL0-x1c1kn", "aL0-xckn", "aL0-g", "aLE-v", "aLE-vkn"]),
    ("QOnce", ["none-v", "none-vn", "none-k1n1", "none-k2n2", "none-r1", "a-v", "a-vn", "a-k2n2", "aE-v", "aE-vn", "aE-k2n2", "b-v", "b-vn", "b-k1n1", "b-k2n2", "b-r1", "ba-v", "ba-vn", "ba-k1n1", "ba-r1", "aL0-v", "aL0-vn", "aL0-k2n2", "aLE-v", "aLE-vn", "aLE-k2n2"]),
    ("QRoot", ["none-v", "none-vkn", "none-x1", "none-x", "none-x1k", "a-v", "a-vkn", "a-x1", "a-x", "a-x1k", "aE-v", "aE-vkn", "aE-x1", "aE-x", "aE-x1k", "b-v", "b-vkn", "b-x1", "b-x", "b-x1k", "ba-v", "ba-vkn", "ba-x1", "ba-x", "ba-x1k", "aL0-v", "aL0-vkn", "aL0-x1", "aL0-x", "aL0-x1k", "aL0-x1kn", "aL0-xkn", "aL0-x1c1kn", "aL0-xckn", "aL0-g", "aLE-v", "aLE-vkn"]),
    ("QSelf", ["none-v", "none-vkn", "none-s1", "none-s", "none-r1", "none-r12", "a-v", "a-vkn", "a-s1", "a-s", "aE-v", "aE-vkn", "aE-s1", "aE-s", "b-v", "b-vkn", "b-s1", "b-s", "b-r1", "b-r12", "ba-v", "ba-vkn", "ba-s1", "ba-s", "ba-r1", "aL0-v", "aL0-vkn", "aL0-s1", "aL0-s", "aLE-v", "aLE-vkn", "aLE-s1", "aLE-s"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row; it accepts exactly the documents without `L`, where
no rule iterating `L` runs, and those only in the controls whose rule iterates `L`. -/
example : controls.map (fun (name, c) => (name, (SampleAcceptanceCapture.agreed c.model c.request c.artifact).map
    fun rows => (rows.filter (·.1)).length)) = [
    ("QFix", some 0), ("QFld", some 10), ("QGrp", some 10), ("QLen", some 8), ("QLit", some 10), ("QOnce", some 0), ("QRoot", some 10),
    ("QSelf", some 0)] := by
  native_decide

/-- Every row's partial messages agree with the Kernel's by code, error pointer and type. -/
example : controls.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

end A12Kernel.Dm.PartialKeyedRowLocks
