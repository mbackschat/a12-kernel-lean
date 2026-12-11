module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Keyed reads in rules reporting up a nomination's chain or on a field they select by key, under a partial call against kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/MANIFEST.sha256) holds one rule `J` that is a tautology wherever one keyed
read, by the literal `"a"`, is decided, beside the nomination's generated checks
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-placements-upward)).

| Control | Rule placement | What the rows show |
|---|---|---|
| PUpR, PUpRC | in the keyed repeatable `R` of the chain `P/C/R`, or in the fixed `C`, reporting on the root's `Z` | decided once, as a root rule's read: a miss under `R`'s or `C`'s wildcard |
| PUpF, PUpFC | in the keyed fixed `F` of the chain `P/C/F`, or in `C`, reporting on `Z` | a miss decided only with `F`'s own segment wildcarded; an empty key silent beside its `mandatoryField` |
| PSelR, PSelM | in `P`, or in a fixed sibling `M`, reporting on the keyed `R`'s `X`, which only the keyed read names | fired at the selected row, a match decided from its covered key and `X`, a miss at `R[-5]` under `R`'s wildcard |
| PSelN | in `P` reporting on the keyed fixed `N`'s `X`, which only the keyed read names | a miss fired at the unresolved `N[-5]`, decided only with `N`'s own segment wildcarded |
-/

namespace A12Kernel.Dm.PartialKeyedPlacementUpLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("PUpR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/PUpR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/request-PUpR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/artifact-PUpR.json" }),
  ("PUpRC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/PUpRC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/request-PUpRC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/artifact-PUpRC.json" }),
  ("PUpF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/PUpF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/request-PUpF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/artifact-PUpF.json" }),
  ("PUpFC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/PUpFC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/request-PUpFC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/artifact-PUpFC.json" }),
  ("PSelR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/PSelR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/request-PSelR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/artifact-PSelR.json" }),
  ("PSelM",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/PSelM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/request-PSelM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/artifact-PSelM.json" }),
  ("PSelN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/PSelN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/request-PSelN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/artifact-PSelN.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("PUpR", ["a-v", "a-z", "a-zk", "a-zn", "a-zkn2", "a-kn", "aE-v", "aE-z", "aE-zk", "aE-zn", "aE-zkn2", "aE-kn",
      "b-v", "b-z", "b-zk", "b-zn", "b-zkn1", "b-zkn2", "b-kn", "ba-v", "ba-z", "ba-zk", "ba-zn", "ba-zkn1",
      "ba-kn", "none-v", "none-z", "none-zk", "none-zn", "none-zkn1", "none-zkn2", "none-kn"]),
    ("PUpRC", ["a-v", "a-z", "a-zk", "a-zn", "a-zkn2", "a-kn", "aE-v", "aE-z", "aE-zk", "aE-zn", "aE-zkn2",
      "aE-kn", "b-v", "b-z", "b-zk", "b-zn", "b-zkn1", "b-zkn2", "b-kn", "ba-v", "ba-z", "ba-zk", "ba-zn",
      "ba-zkn1", "ba-kn", "none-v", "none-z", "none-zk", "none-zn", "none-zkn1", "none-zkn2", "none-kn"]),
    ("PUpF", ["a-v", "a-z", "a-zk", "a-zn", "a-kn", "aE-v", "aE-z", "aE-zk", "aE-zn", "aE-kn", "b-v", "b-z",
      "b-zk", "b-zn", "b-zknc", "b-zfc", "b-kn", "e-v", "e-z", "e-zk", "e-zn", "none-v", "none-z", "none-zk",
      "none-zn", "none-zknc", "none-zfc", "none-kn"]),
    ("PUpFC", ["a-v", "a-z", "a-zk", "a-zn", "a-kn", "aE-v", "aE-z", "aE-zk", "aE-zn", "aE-kn", "b-v", "b-z",
      "b-zk", "b-zn", "b-zknc", "b-zfc", "b-kn", "e-v", "e-z", "e-zk", "e-zn", "none-v", "none-z", "none-zk",
      "none-zn", "none-zknc", "none-zfc", "none-kn"]),
    ("PSelR", ["a-v", "a-x", "a-k", "a-kx2", "a-k1x2", "a-k12x2", "aE-v", "aE-x", "aE-k", "aE-kx2", "aE-k1x2",
      "aE-k12x2", "b-v", "b-x", "b-k", "b-kx1", "b-kx2", "b-k1x2", "b-k12x2", "b-g1", "ba-v", "ba-x", "ba-k",
      "ba-kx1", "ba-k1x2", "ba-g1", "none-v", "none-x", "none-k", "none-kx1", "none-kx2", "none-k1x2",
      "none-k12x2", "none-g1"]),
    ("PSelM", ["a-v", "a-x", "a-k", "a-kx2", "a-k1x2", "a-k12x2", "aE-v", "aE-x", "aE-k", "aE-kx2", "aE-k1x2",
      "aE-k12x2", "b-v", "b-x", "b-k", "b-kx1", "b-kx2", "b-k1x2", "b-k12x2", "b-g1", "ba-v", "ba-x", "ba-k",
      "ba-kx1", "ba-k1x2", "ba-g1", "none-v", "none-x", "none-k", "none-kx1", "none-kx2", "none-k1x2",
      "none-k12x2", "none-g1"]),
    ("PSelN", ["a-v", "a-x", "a-k", "aE-v", "aE-x", "aE-k", "b-v", "b-x", "b-k", "b-kxc", "b-gc", "e-v", "e-x",
      "e-k", "none-v", "none-x", "none-k", "none-kxc", "none-gc"])].map (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row. -/
example : controls.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (lean, kernel) => lean == kernel) := by
  native_decide

/-- Every row's partial rule messages, pointers included, and generated findings agree with the Kernel's, and the
Kernel reports a generated finding on some row of each control with an empty key, so that agreement holds over
present findings. -/
example : controls.all fun (name, c) =>
    (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
    (partialGeneratedFindings c.model c.request c.artifact).any fun rows =>
      rows.all (fun (_, lean, kernel) => lean == kernel) &&
        (!["PUpF", "PUpFC", "PSelN"].contains name || rows.any fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

end A12Kernel.Dm.PartialKeyedPlacementUpLocks
