module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Keyed reads in rules placed outside a nomination's own root rules under a partial call against kernel 31.3.1

Each [keyed-placement control](../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/MANIFEST.sha256) holds one rule that is a tautology wherever one keyed read, by the
literal `"a"`, is decided, conjoined with a positive read of its error field, beside the nomination's generated checks
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-placements-forcing)).

| Control | Rule placement | What the rows show |
|---|---|---|
| PChainA | in the fixed `A` of the chain `P/A/G`, `G` repeatable and keyed | decided once, as a root rule's read: a match from covered cells, a miss only under `G`'s wildcard |
| PChainG | in the keyed `G` itself, per row | gated by its row's `S`; a covered row decides a match it holds, never a miss |
| PFixRep | in a fixed `Fx` reporting on its repeatable child's `L/X` | gated per `L` row, as a root rule reporting on `L/X` is |
| PRootFix | in `P` reporting on a field of the fixed nominated `N` | a miss decided only with `N`'s own segment wildcarded; an empty key stays silent beside its `mandatoryField` |
| PRootFixG | in `P` reporting on the fixed `N` itself | silent under every set, as a group-target rule is; only the generated check fires |
-/

namespace A12Kernel.Dm.PartialKeyedPlacementLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("PChainA",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/PChainA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/request-PChainA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/artifact-PChainA.json" }),
  ("PChainG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/PChainG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/request-PChainG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/artifact-PChainG.json" }),
  ("PFixRep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/PFixRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/request-PFixRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/artifact-PFixRep.json" }),
  ("PRootFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/PRootFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/request-PRootFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/artifact-PRootFix.json" }),
  ("PRootFixG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/PRootFixG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/request-PRootFixG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/artifact-PRootFixG.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("PChainA", ["a-v", "a-y", "a-yk", "a-yn", "a-ykn2", "aE-v", "aE-y", "aE-yk", "aE-yn", "aE-ykn2", "b-v", "b-y",
      "b-yk", "b-yn", "b-ykn1", "b-ykn2", "ba-v", "ba-y", "ba-yk", "ba-yn", "ba-ykn1", "none-v", "none-y",
      "none-yk", "none-yn", "none-ykn1", "none-ykn2"]),
    ("PChainG", ["a-v", "a-s1", "a-s", "aE-v", "aE-s1", "aE-s", "b-v", "b-s1", "b-s", "b-r1", "b-r12", "ba-v",
      "ba-s1", "ba-s", "ba-r1"]),
    ("PFixRep", ["a-v", "a-vkn", "a-x1", "a-x", "a-xk", "b-v", "b-vkn", "b-x1", "b-x", "b-xk", "none-v",
      "none-vkn", "none-x1", "none-x", "none-xk", "aL0-v", "aL0-vkn", "aL0-x1", "aL0-x", "aL0-x1kn", "aL0-xkn",
      "aL0-xk", "aL0-g"]),
    ("PRootFix", ["a-v", "a-w", "a-wk", "a-wm", "aE-v", "aE-w", "aE-wk", "aE-wm", "b-v", "b-w", "b-wk", "b-wm",
      "b-nc", "b-wkmc", "e-v", "e-w", "e-wm", "w0-v", "w0-w", "w0-wk", "w0-wm", "w0-wkm", "w0-n", "w0-nc",
      "w0-wkmc"]),
    ("PRootFixG", ["a-v", "a-wkm", "a-n", "a-nc", "aE-v", "aE-wkm", "aE-n", "aE-nc", "b-v", "b-wkm", "b-n", "b-nc",
      "e-v", "w0-v", "w0-wkm", "w0-n", "w0-nc"])].map (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row; only an absent `L` in `PFixRep` and an empty `W` in
`PRootFix` accept their documents. -/
example : controls.map (fun (name, c) => (name, (SampleAcceptanceCapture.agreed c.model c.request c.artifact).map
    fun rows => (rows.filter (·.1)).length)) = [
    ("PChainA", some 0), ("PChainG", some 0), ("PFixRep", some 8), ("PRootFix", some 8), ("PRootFixG", some 0)] := by
  native_decide

/-- Every row's partial rule messages and generated findings agree with the Kernel's, and the Kernel reports a
generated finding on some row of the controls with an empty key, so that agreement holds over present findings. -/
example : controls.all fun (name, c) =>
    (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
    (partialGeneratedFindings c.model c.request c.artifact).any fun rows =>
      rows.all (fun (_, lean, kernel) => lean == kernel) &&
        (!["PRootFix", "PRootFixG"].contains name || rows.any fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

end A12Kernel.Dm.PartialKeyedPlacementLocks
