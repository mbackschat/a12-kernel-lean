module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Index defaults under a partial call, forcing controls against kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/MANIFEST.sha256) holds an Enumeration index `K` whose `sValue` is `A`, beside a required String
`Z` in a non-repeatable root `P` ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-defaults)). The
rules report on `Z` beside `FieldFilled(Z)`, so a set leaving the key unavailable accepts every document with `Z` filled:

| Control | Shape | What the rows show |
|---|---|---|
| FDRoot | `K` in a fixed `N` beside a String `V`; `FieldNotFilled(N/K)` and `FieldFilled(N/K)` | an empty key is unavailable where the call covers `N`'s content, empty where it covers only `K` |
| FDRep | `K` in a repeatable `R` of capacity two beside `V`; `AtLeastOneFieldFilled(R*/K)` and `NoFieldFilled(R*/K)` | a lone row's empty key is unavailable under every set; two empty rows draw `mandatoryField` at every key whose own row is not the only touched one |
| FDComp | `K` in `N` and in `R`, copied by computations into `T` and each row's `Echo` | a copy of an empty defaulted key draws no generated finding; a filled key's copy is checked where target and key are covered |
-/

namespace A12Kernel.Dm.PartialKeyedDefaultLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("FDRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/FDRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/request-FDRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/artifact-FDRoot.json" }),
  ("FDRep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/FDRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/request-FDRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/artifact-FDRep.json" }),
  ("FDComp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/FDComp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/request-FDComp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/artifact-FDComp.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("FDRoot", ["vOnly-z", "vOnly-kv", "vOnly-n", "vOnly-v", "vOnly-root", "kA-z", "kA-v", "kB-z", "kB-v", "none-z",
      "none-v"]),
    ("FDRep", ["one-z", "one-k", "one-kv", "one-r", "one-k1", "one-k1v1", "one-k1v2", "one-k12", "one-root", "two-z",
      "two-k1", "two-k1v1", "oneA-z", "none-z", "none-k1", "none-k1v1", "none-k1v2"]),
    ("FDComp", ["vOnly-z", "vOnly-t", "vOnly-tk", "vOnly-tkv", "vOnly-tn", "vOnly-e", "vOnly-ek", "vOnly-ekv",
      "vOnly-r", "vOnly-root", "echoA-z", "echoA-t", "echoA-tk", "echoA-tkv", "echoA-tn", "echoA-e",
      "echoA-ek", "echoA-ekv", "echoA-r", "echoA-root", "echoB-z", "echoB-t", "echoB-tk", "echoB-tkv",
      "echoB-tn", "echoB-e", "echoB-ek", "echoB-ekv", "echoB-r", "echoB-root", "kB-z", "kB-t", "kB-tk",
      "kB-tkv", "kB-tn", "kB-e", "kB-ek", "kB-ekv", "kB-r", "kB-root", "kBwrong-z", "kBwrong-t",
      "kBwrong-e"])].map (fun (name, rows) => (name, some rows)) := by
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

end A12Kernel.Dm.PartialKeyedDefaultLocks
