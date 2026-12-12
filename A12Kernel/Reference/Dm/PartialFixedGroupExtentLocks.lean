module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Extents reached through fixed groups under a partial call against kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/MANIFEST.sha256) declares its rules in a non-repeatable root `P`, each reporting on a String `Z` beside
`FieldFilled(Z)`, and reads a repeatable group of capacity two that holds fixed subgroups, lies below fixed groups, or both
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-fixed-group-extents)). Each operator keeps the
extent predicate it has over a leaf group in the root; a fixed segment is one more covered path segment:

| Control | Shape | What the rows show |
|---|---|---|
| XSub | `R` holding Numbers `A`, `B` and a fixed `N` of `W` | `R*/N/W` under all-rows; `NumberOfFilledGroups(R*)` and `SumOfTerms(R*, …)` need `N/W` covered too; `NoGroupFilled(R*/N)` decided by `N`'s own fields at every declared row |
| XFix, XFix2 | `R` below one or two fixed groups | all-rows, declared slots, group count and ordered prefix as in the root, the fixed segments covered by name, wildcard or an ancestor |
| XSub2 | `U` holding a fixed `N1` and a fixed `F` holding a fixed `N` | all-rows two fixed levels deep; the group count needs every field below `U`, sibling subgroups included |
| XOps | `R` holding a fixed `N`, `Q` below a fixed `F`, `S` below a fixed `G` holding a fixed `M` | value count, per-slot predicates and ordered prefix inside a fixed subgroup and below a fixed group; all-rows and group count with fixed groups on both sides |
| FSubFF, FSubNG, FFixFF, FFixNG | a required `Z` beside `<operand> >= 0` | every document rejected exactly under the sets deciding the operand |
-/

namespace A12Kernel.Dm.PartialFixedGroupExtentLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("XSub",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/XSub.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/request-XSub.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/artifact-XSub.json" }),
  ("XSub2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/XSub2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/request-XSub2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/artifact-XSub2.json" }),
  ("XFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/XFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/request-XFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/artifact-XFix.json" }),
  ("XFix2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/XFix2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/request-XFix2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/artifact-XFix2.json" }),
  ("XOps",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/XOps.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/request-XOps.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/artifact-XOps.json" }),
  ("FSubFF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/FSubFF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/request-FSubFF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/artifact-FSubFF.json" }),
  ("FSubNG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/FSubNG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/request-FSubNG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/artifact-FSubNG.json" }),
  ("FFixFF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/FFixFF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/request-FFixFF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/artifact-FFixFF.json" }),
  ("FFixNG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/FFixNG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/request-FFixNG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/artifact-FFixNG.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("XSub", ["full-z", "full-rnw12", "noW-z", "one9-z", "one9-rnw12"]),
    ("XSub2", ["full-z", "full-k12", "onlyK-z", "onlyK-un1", "onlyK-aw", "onlyK-k12"]),
    ("XFix", ["full-z", "one9-z", "aE-z", "aE-fra1"]),
    ("XFix2", ["full-z", "one-z", "one-f", "one-fgr", "one-fgra", "one-fgr12", "one-root"]),
    ("XOps", ["full-z", "empty-z", "empty-rnw1", "empty-gsmw", "w2-z", "w2-rnw1", "w2-g", "w2-gsmw", "w2-gs12",
      "w2-gscmw"]),
    ("FSubFF", ["full-z", "full-ra", "full-rab", "full-r12", "full-rnw12", "none-z", "none-ra", "none-rab",
      "none-r12", "none-rnw12"]),
    ("FSubNG", ["full-z", "full-rn", "full-rnw", "full-ra", "full-rab", "full-rnw12", "none-z", "none-rn", "none-rnw",
      "none-ra", "none-rab", "none-rnw12"]),
    ("FFixFF", ["full-z", "full-fr12", "full-fra1", "none-z", "none-fr12", "none-fra1"]),
    ("FFixNG", ["full-z", "full-fra", "full-fra1", "none-z", "none-fra", "none-fra1"])].map (fun (name, rows) => (name, some rows)) := by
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

end A12Kernel.Dm.PartialFixedGroupExtentLocks
