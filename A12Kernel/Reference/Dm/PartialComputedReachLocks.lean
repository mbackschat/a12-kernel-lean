module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Computations writing below fixed groups, reading group predicates and another root, under a partial call against kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/MANIFEST.sha256) holds computations in a fixed root `P`, `RRowFix`'s in a repeatable group below it, each generated rule reporting on its target ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-computed-reach)).
The generated rule is gated by its target and reads operands, preconditions and group predicates as an authored rule does: each holding alternative's mismatch fires where the target and every cell it reads are covered.

| Control | Computation | What the rows show |
|---|---|---|
| RFix | targets one and two fixed levels below `P`, declared in `P`, in the target's group and two levels down | the target covered by its own path or by any group above it, beside the operand |
| RRowFix | a target in a fixed group of each row of a repeatable group | each row decided where its own target and operand are covered |
| RGOwn | `GroupFilled` of a fixed child and of the computation's own root as a precondition | a covered filled field decides the group filled; a filled group none of whose fields is covered fires nothing |
| RGRoot | `GroupFilled` of a second root and of its fixed child, a field of the second root, each beside a fallback, and a fixed child's field read | another root's cells and groups read as the computation's own; a fallback alternative fires on its own cells |
| RTwice, RTwiceRev | a guarded and a plain computation writing one target, in either declaration order | each computation's generated rule judged on its own, whatever the order |
| FFix, FGrp, FTwice | `RFix`'s, `RGRoot`'s and `RTwice`'s computations with their cells required and the target forbidden its computed value | every document rejected exactly under the sets deciding the generated rule |
-/

namespace A12Kernel.Dm.PartialComputedReachLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("RFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/RFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/request-RFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/artifact-RFix.json" }),
  ("RRowFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/RRowFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/request-RRowFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/artifact-RRowFix.json" }),
  ("RGOwn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/RGOwn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/request-RGOwn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/artifact-RGOwn.json" }),
  ("RGRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/RGRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/request-RGRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/artifact-RGRoot.json" }),
  ("RTwice",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/RTwice.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/request-RTwice.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/artifact-RTwice.json" }),
  ("RTwiceRev",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/RTwiceRev.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/request-RTwiceRev.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/artifact-RTwiceRev.json" }),
  ("FFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/FFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/request-FFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/artifact-FFix.json" }),
  ("FGrp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/FGrp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/request-FGrp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/artifact-FGrp.json" }),
  ("FTwice",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/FTwice.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/request-FTwice.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/artifact-FTwice.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("RFix", ["ok-a", "ok-c", "ok-ca", "ok-d", "ok-da", "ok-e", "ok-ea", "ok-na", "ok-fa", "ok-root", "badC-a",
      "badC-c", "badC-d", "badC-da", "badC-e", "badC-ea", "badC-fa", "badD-a", "badD-c", "badD-ca", "badD-d",
      "badD-e", "badD-ea", "badD-fa", "badE-a", "badE-c", "badE-ca", "badE-d", "badE-da", "badE-e", "badE-na"]),
    ("RRowFix", ["ok-c", "ok-ca", "ok-c1a1", "ok-c1a2", "ok-h1a1", "ok-g", "ok-root", "bad1-c", "bad1-c1a2"]),
    ("RGOwn", ["on-t1", "on-t1x", "on-t1n", "on-x", "on-t2", "on-t2a", "on-root", "t1Bad-t1", "t1Bad-x",
      "t1Bad-t2", "t1Bad-t2a", "xOff-t1", "xOff-t1x", "xOff-t1n", "xOff-x", "xOff-t2", "xOff-t2a", "xOff-root",
      "t2Bad-t1", "t2Bad-t1x", "t2Bad-t1n", "t2Bad-x", "aOnly-t1", "aOnly-t1x", "aOnly-t1n", "aOnly-x"]),
    ("RGRoot", ["ok-e", "ok-eq", "ok-ey", "ok-e2y", "ok-e3", "ok-e3s", "ok-e3w", "ok-e4", "ok-e4w", "eBad-e",
      "eBad-ez", "eBad-e2y", "eBad-e3", "eBad-e3s", "eBad-e3w", "eBad-e4", "eBad-e4w", "e2Bad-e", "e2Bad-eq",
      "e2Bad-ey", "e2Bad-e3", "e2Bad-e3s", "e2Bad-e3w", "e2Bad-e4", "e2Bad-e4w", "e3Bad-e", "e3Bad-eq", "e3Bad-ey",
      "e3Bad-e2y", "e3Bad-e3", "e3Bad-e4", "e3Bad-e4w", "e4Bad-e", "e4Bad-eq", "e4Bad-ey", "e4Bad-e2y", "e4Bad-e3",
      "e4Bad-e3s", "e4Bad-e3w", "e4Bad-e4", "qEmpty-e", "qEmpty-ez", "qEmpty-eq", "qEmpty-ey", "qEmpty-ezy",
      "qEmpty-ezq", "qEmpty-e2y", "qEmpty-e2zy", "qEmpty-e3", "qEmpty-e3s", "qEmpty-e3w", "qEmpty-e4",
      "qEmpty-e4w", "qEmpty-root", "qEmpty-both", "qEmptyBad-e", "qEmptyBad-eq", "qEmptyBad-ey", "qEmptyBad-e2y",
      "qEmptyBad-e3", "qEmptyBad-e3s", "qEmptyBad-e3w", "qEmptyBad-e4", "qEmptyBad-e4w"]),
    ("RTwice", ["on-a", "onPlain-y", "onPlain-a", "off-y", "off-ya", "off-a", "off-root", "offGuarded-a", "aE-y",
      "aE-ya", "aE-a", "aE-root", "aEGuarded-a"]),
    ("RTwiceRev", ["on-a", "onPlain-y", "onPlain-a", "off-y", "off-ya", "off-a", "off-root", "offGuarded-a",
      "aE-y", "aE-ya", "aE-a", "aE-root", "aEGuarded-a"]),
    ("FFix", ["match-c", "match-a", "miss-c", "miss-a"]),
    ("FGrp", ["match-w", "miss-e3", "miss-w", "miss-root", "qEmpty-e3", "qEmpty-root"]),
    ("FTwice", ["on-a", "onPlain-a", "off-a", "offGuarded-a"])].map (fun (name, rows) => (name, some rows)) := by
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

end A12Kernel.Dm.PartialComputedReachLocks
