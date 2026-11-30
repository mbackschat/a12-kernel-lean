module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Root-target rules, parent-relative requiredness and the root's repetition under a partial call

The [partial structure controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/MANIFEST.sha256) run `validateFull` and `validatePart` with one relevant
set per row on kernel 31.3.1 ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-structure)):

| Control | Mechanism | Silent under the partial call |
|---|---|---|
| SRootT | rules declared in a fixed group below the root `P`, reporting on `P` | every row, `P` itself and every field's wildcard included, where full validation fires |
| SRel | a parent-relative required field in a fixed group below the root and in a fixed group of a repeatable row | each required field named alone, and `F5` beside a filled `H` of its row outside its parent |
| SCur | `FieldFilled(X) And CurrentRepetition(/P) == 1` and its `!= 1` twin | without `X` |

The DSL reader lowers the root's repetition through a supported route; the guarded root leaf whose partial
interpretation is refused is built only by conformance cases.
-/

namespace A12Kernel.Dm.PartialStructureControlLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("SRootT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/SRootT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/request-SRootT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/artifact-SRootT.json" }),
  ("SRel",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/SRel.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/request-SRel.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/artifact-SRel.json" }),
  ("SCur",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/SCur.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/request-SCur.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25/artifact-SCur.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and full validation's too, which fires on
every row of every control. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("SRootT", some ["empty-all", "empty-root", "empty-note", "empty-meta", "email-all", "email-root", "email-note",
      "email-email", "email-ref", "email-noteemail"]),
    ("SRel", some ["F", "F5", "F5H"]), ("SCur", some ["Y"])] ∧
    controls.all (fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any
      (·.all fun (messageFree, _) => !messageFree)) := by
  native_decide

/-- Every row's rule messages agree by code, error pointer and type, among them the authored rule `zr` that fires
where the call covers `F` but leaves `A`'s content outside it, so `F` stays an evaluable empty cell, and its generated findings by
code, field and rows, `SRel`'s on some row. -/
example : controls.all (fun (_, c) =>
      (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
      (partialGeneratedFindings c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel)) &&
    ((controls.lookup "SRel").bind fun c => partialGeneratedFindings c.model c.request c.artifact).any
      (·.any fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

/-! The [structure forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/MANIFEST.sha256) reject every document under full validation:
`PRoot` asks the root content its other rules forbid, through a rule reporting on the root, which a partial call
never runs; `PRel` asks `A/G` filled and forbids `A/F`, required relative to `A`; `PCur` asks `X` filled and
forbids it while `CurrentRepetition(/P)` is 1 ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-structure-forcing)). -/

private def structureForcing : List (String × Capture) := [
  ("PCur",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/PCur.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/request-PCur.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/artifact-PCur.json" }),
  ("PRel",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/PRel.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/request-PRel.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/artifact-PRel.json" }),
  ("PRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/PRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/request-PRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30/artifact-PRoot.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every forcing row, and exactly these rows pass. -/
example : structureForcing.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("PCur", ["none-y", "x-y", "xy-y", "y-y"]),
    ("PRel", ["none-f", "g-f", "g-g", "fg-g"]),
    ("PRoot", ["none-p", "absent-p", "none-all", "absent-all", "none-note", "absent-note", "ref-note"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Every forcing row's partial messages agree with the Kernel's by code, error pointer and type. -/
example : structureForcing.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

end A12Kernel.Dm.PartialStructureControlLocks
