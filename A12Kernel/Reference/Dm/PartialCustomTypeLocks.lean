module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Custom field types that are not keys under a partial call against kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/MANIFEST.sha256) holds custom-typed fields in a non-repeatable root `P` or a repeatable group below it, the request registering
only `Code`, of pattern `[A-Z]+`, and observing `validateFull` and `validatePart` with one relevant set per row
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-custom-types)). A type's verdict, a registered
rejection or an unregistered type's raise, belongs to the call exactly where it covers the cell:

| Control | Mechanism | What the rows show |
|---|---|---|
| TLen | `S` of `Code` with `minLength` 3 and `T` with `maxLength` 3, beside `FieldFilled(V) And FieldFilled(S)` on `V` | each length or pattern rejection only where its own cell is covered; an empty cell rejects nothing |
| TCopy, TRead | a computation copying a String into a `Code` target, and a `Code` cell into a String target | the target's rejection where the target is covered, the operand's where the operand is; the generated rule where both are |
| TUnreg | `S` of the unregistered `Nope` beside `FieldFilled(V) And FieldNotFilled(S)` on `V` | a filled `S` raises the call wherever it is covered, `P` included, and nothing under `V` alone; full validation raises on every row |
| TRows | `S` of `Code` and `U` of `Nope` in a repeatable `R` of capacity two below `P` | row 1's rejection and row 2's raise each only where that row's own cell is covered, by name, wildcard, row or `P` |
| FPat, FCopy, FUnreg | the covered custom cell required and its every admitted value forbidden | every document rejected exactly under the sets covering that cell |
-/

namespace A12Kernel.Dm.PartialCustomTypeLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("TLen",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/TLen.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/request-TLen.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/artifact-TLen.json" }),
  ("TCopy",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/TCopy.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/request-TCopy.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/artifact-TCopy.json" }),
  ("TRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/TRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/request-TRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/artifact-TRead.json" }),
  ("FPat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/FPat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/request-FPat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/artifact-FPat.json" }),
  ("FCopy",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/FCopy.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/request-FCopy.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/artifact-FCopy.json" }),
  ("TUnreg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/TUnreg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/request-TUnreg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/artifact-TUnreg.json" }),
  ("FUnreg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/FUnreg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/request-FUnreg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/artifact-FUnreg.json" }),
  ("TRows",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/TRows.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/request-TRows.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/artifact-TRows.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass; a raise
accepts the row under neither relation. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("TLen", ["short-v", "good-v", "good-s", "good-t", "good-st", "lower-v", "empty-v", "empty-s", "empty-t",
      "empty-st", "empty-vs", "empty-root"]),
    ("TCopy", ["ok-s", "ok-ct", "ok-sct", "ok-root", "badcopy-s", "diff-s", "diff-ct", "noct-s", "noct-ct",
      "noct-sct", "noct-root"]),
    ("TRead", ["ok-c", "ok-st", "ok-cst", "ok-root", "badread-st", "diff-c", "diff-st", "nost-c", "nost-st",
      "nost-cst", "nost-root"]),
    ("FPat", ["v-v", "sa-v", "sA-v"]),
    ("FCopy", ["s-s", "sct-s", "AB-ct"]),
    ("TUnreg", ["filled-v", "empty-v", "empty-s"]),
    ("FUnreg", ["v-v", "vs-v"]),
    ("TRows", ["badS-s2", "badS-u1", "badS-u2", "badS-uAll", "badS-r2", "badS-v", "fillU-s1", "fillU-s2",
      "fillU-sAll", "fillU-u1", "fillU-r1", "fillU-v"])].map (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row, a raise included. -/
example : controls.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (lean, kernel) => lean == kernel) := by
  native_decide

/-- Every row's partial rule messages, pointers included, and generated findings agree with the Kernel's where
no call raises. -/
example : (controls.filter (·.1 ∉ ["TUnreg", "FUnreg", "TRows"])).all fun (_, c) =>
    (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
    (partialGeneratedFindings c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) := by
  native_decide

end A12Kernel.Dm.PartialCustomTypeLocks
