module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Parallel rules under a partial call against kernel 31.3.1

The [partial parallel controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/MANIFEST.sha256) run one rule per model joining `Demand` and `Supply`,
each of capacity two keyed by a String `Dept` and holding a Number `Head`, reporting on `Demand/Head`, through
`validateFull` and `validatePart` with one relevant set per row
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-parallel)). Every row's document is
rejected by full validation:

| Control | Mechanism | Accepted under the partial call |
|---|---|---|
| PJPair | `FieldFilled(Demand/Head) And FieldNotFilled(Supply/Head)` | without the index fields, without `Supply/Head`, and without `Supply/Dept`, whose side is then unmatched and unknown |
| PJMiss | the same with the sides swapped, firing at `Demand`'s sentinel | with `Demand`'s one row named, or without `Demand/Dept` |
| PJOr | `FieldFilled(Demand/Head) Or FieldFilled(Supply/Head)` | no row: without `Demand/Dept` both keys fire at `Demand`'s sentinel |
-/

namespace A12Kernel.Dm.PartialParallelControlLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("PJPair",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/PJPair.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/request-PJPair.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/artifact-PJPair.json" }),
  ("PJMiss",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/PJMiss.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/request-PJMiss.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/artifact-PJMiss.json" }),
  ("PJOr",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/PJOr.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/request-PJOr.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/artifact-PJOr.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and full validation's too. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("PJPair", some ["noDept", "noSupplyHead", "noSupplyDept"]), ("PJMiss", some ["rows", "noDemandDept"]),
    ("PJOr", some [])] ∧
    controls.all (fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome) := by
  native_decide

/-- Every row's partial messages agree by code, error pointer and type, including the two firings at `Demand`'s
sentinel when only `Supply` supplies keys, and some row of each control fires. -/
example : controls.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all (fun (_, lean, kernel) => lean == kernel) && rows.any (fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

/-! The [parallel forcing control](../../../evidence/kernel-31.3.1/captures/fc10b-parallel-forcing-2026-11-30/MANIFEST.sha256) `PFJoin` forces a `Demand` row (`OneD`), its
`Head` (`HeadReq`) and `V` (`ReqV`), beside the parallel rule `FieldFilled(Demand/Head) And` a read of
`Supply/Head` true wherever decided, so a set covering both groups' keys and targets rejects every document and one
leaving `Supply`'s side or `Demand`'s key uncovered accepts one
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-parallel-forcing)). -/

private def parallelForcing : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-parallel-forcing-2026-11-30/PFJoin.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-parallel-forcing-2026-11-30/request-PFJoin.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-parallel-forcing-2026-11-30/artifact-PFJoin.json" }

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : acceptedPartial parallelForcing.model parallelForcing.request parallelForcing.artifact = some
    ["d-noSD", "ds-noSD", "dsb-noSD", "d-noSH", "ds-noSH", "dsb-noSH",
      "none-noDD", "d-noDD", "ds-noDD", "dsb-noDD", "s-noDD", "empty-noDD"] := by
  native_decide

/-- Every row's partial messages agree with the Kernel's by code, error pointer and type. -/
example : (partialMessages parallelForcing.model parallelForcing.request parallelForcing.artifact).any fun rows =>
    rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

/-! The [sibling forcing control](../../../evidence/kernel-31.3.1/captures/fc10b-parallel-forcing-sibling-2026-11-30/MANIFEST.sha256) `PFJoinIn` is `PFJoin` with its parallel rule
declared in `Demand`, reporting on its own `Head` and reading `/P/Supply/Head` absolutely, the joining shape Q2's
full validation admits; it adds a set without `Demand/Head` and one naming both groups' first rows
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-parallel-forcing)). -/

private def parallelForcingSibling : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-parallel-forcing-sibling-2026-11-30/PFJoinIn.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-parallel-forcing-sibling-2026-11-30/request-PFJoinIn.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-parallel-forcing-sibling-2026-11-30/artifact-PFJoinIn.json" }

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : acceptedPartial parallelForcingSibling.model parallelForcingSibling.request
    parallelForcingSibling.artifact = some
    ["d-noSD", "ds-noSD", "dsb-noSD", "d-noSH", "ds-noSH", "dsb-noSH",
      "none-noDD", "d-noDD", "ds-noDD", "dsb-noDD", "s-noDD", "empty-noDD",
      "none-noDH", "d-noDH", "ds-noDH", "dsb-noDH", "s-noDH", "empty-noDH",
      "none-rows1", "d-rows1", "dsb-rows1", "s-rows1"] := by
  native_decide

/-- Every row's partial messages agree with the Kernel's by code, error pointer and type. -/
example : (partialMessages parallelForcingSibling.model parallelForcingSibling.request
    parallelForcingSibling.artifact).any fun rows => rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

end A12Kernel.Dm.PartialParallelControlLocks
