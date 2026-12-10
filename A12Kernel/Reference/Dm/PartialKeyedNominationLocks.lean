module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Keyed reads over nominations with a repeatable ancestor or on a non-repeatable root under a partial call against kernel 31.3.1

Each [keyed-nomination control](../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/MANIFEST.sha256) holds one rule that is a tautology wherever one keyed read, by the literal `"a"`, is decided, conjoined with a positive read of its error field, beside the nomination's generated checks; the [wildcard controls](../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/MANIFEST.sha256) spell one segment concretely and wildcard another ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing)).

| Controls | Nomination and read | What the rows show |
|---|---|---|
| NRootV, NRootVC | a non-repeatable root `P` nominating its own `K`, read from rules in another root | a match decided under its key and target; a miss only with `P`'s own segment wildcarded |
| NRootG, NRootGC | the same root's group presence | a match decided from the key alone; a miss never, under any set |
| NPair | a fixed nomination inside the keyed repeatable `R`, root rules reading `R` | `R`'s reads decide as a sole nomination's; the inner key's `mandatoryField` needs covered content beside it |
| NSib, NSibC | a fixed nomination in an unindexed repeatable `U`, read from `U`'s rule by its row | a match decided at a concrete row; a miss only with `F`'s own segment wildcarded, `U`'s row concrete or not |
| NFixU | a fixed `./K` nomination in `U`, no keyed read | the per-row `mandatoryField` where the key and filled content are covered |
| NBoxC | a fixed `Box` directly below `P`, a root rule | a miss only with `Box`'s own segment wildcarded, `P` concrete or not |
-/

namespace A12Kernel.Dm.PartialKeyedNominationLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("NBoxC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/NBoxC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/request-NBoxC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/artifact-NBoxC.json" }),
  ("NFixU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/NFixU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/request-NFixU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/artifact-NFixU.json" }),
  ("NPair",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/NPair.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/request-NPair.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/artifact-NPair.json" }),
  ("NRootG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/NRootG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/request-NRootG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/artifact-NRootG.json" }),
  ("NRootGC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/NRootGC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/request-NRootGC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/artifact-NRootGC.json" }),
  ("NRootV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/NRootV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/request-NRootV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/artifact-NRootV.json" }),
  ("NRootVC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/NRootVC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/request-NRootVC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/artifact-NRootVC.json" }),
  ("NSib",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/NSib.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/request-NSib.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/artifact-NSib.json" }),
  ("NSibC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/NSibC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/request-NSibC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/artifact-NSibC.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("NBoxC", ["b-kq11", "b-g11", "none-kq11", "none-g11"]),
    ("NFixU", ["kk-v", "kk-k1", "kk-k2", "kk-k", "kk-kw2", "kk-kw", "kk-w2", "kk-g", "ke-v", "ke-k1", "ke-k2", "ke-k", "ke-w2",
      "k0-v", "k0-k1", "k0-k2", "k0-k", "k0-kw2", "k0-kw", "k0-w2", "k0-g"]),
    ("NPair", ["aF-z", "aF-f1", "aF-f", "aF-fw1", "aF-fw", "aFE-z", "aFE-f1", "aFE-f", "aF0-z", "aF0-f1", "aF0-f", "aF0-fw1",
      "aF0-fw", "bFE-aF-z", "bFE-aF-f1", "bFE-aF-f"]),
    ("NRootG", ["a-z", "a-zn", "aE-z", "aE-zn", "b-z", "b-zk", "b-zn", "b-zkn", "b-zp", "e-z", "e-zk", "e-zn", "none-z",
      "none-zk", "none-zn", "none-zkn", "none-zp"]),
    ("NRootGC", ["b-z1kn1", "b-z1p1", "b-z1kn0", "b-z1p0", "none-z1kn1", "none-z1p1", "none-z1kn0", "none-z1p0"]),
    ("NRootV", ["a-z", "a-zk", "a-zn", "aE-z", "aE-zk", "aE-zn", "b-z", "b-zk", "b-zn", "e-z", "e-zk", "e-zn", "none-z",
      "none-zk", "none-zn"]),
    ("NRootVC", ["b-z1kn1", "b-z1p1", "none-z1kn1", "none-z1p1"]),
    ("NSib", ["ac-y", "ac-x1", "ac-x", "ac-x1k1", "ac-b1", "aE-y", "aE-x1", "aE-x", "aE-x1k1", "aE-b1", "eF-y", "eF-x1",
      "eF-x", "eF-x1k1", "eF-b1", "f0-y", "f0-x1", "f0-x", "f0-x1k1", "f0-x1k1n1", "f0-x1f1", "f0-b1", "eB-y", "eB-x1",
      "eB-x", "eB-x1k1"]),
    ("NSibC", ["ac-u2f1", "f0-u1f1"])].map (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row; only `NFixU` accepts documents, those whose
nominated keys are all filled or whose second `N` is absent. -/
example : controls.map (fun (name, c) => (name, (SampleAcceptanceCapture.agreed c.model c.request c.artifact).map
    fun rows => (rows.filter (·.1)).length)) = [
    ("NBoxC", some 0), ("NFixU", some 16), ("NPair", some 0), ("NRootG", some 0), ("NRootGC", some 0), ("NRootV", some 0),
    ("NRootVC", some 0), ("NSib", some 0), ("NSibC", some 0)] := by
  native_decide

/-- Every row's partial rule messages and generated findings agree with the Kernel's, and the Kernel reports a
generated finding on some row of the controls with an empty key, so that agreement holds over present findings. -/
example : controls.all fun (name, c) =>
    (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
    (partialGeneratedFindings c.model c.request c.artifact).any fun rows =>
      rows.all (fun (_, lean, kernel) => lean == kernel) &&
        (!["NFixU", "NPair", "NRootG", "NRootV", "NSib"].contains name || rows.any fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

end A12Kernel.Dm.PartialKeyedNominationLocks
