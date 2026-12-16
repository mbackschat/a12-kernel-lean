module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Partial validation where the error field lies below a level the rule does not iterate, on kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/MANIFEST.sha256) nests repeatable groups in a non-repeatable root `P` and runs rules
that report on a field below a level they do not iterate
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-partial-unread-error-levels)).

| Controls | How the rules reach the error field |
|---|---|
| `NKDepth`, `NKSelect` | a key over the outer level, the inner level iterated |
| `NKMid`, `NKEnd` | a key over a middle and over the deepest level, the others iterated |
| `NKBelow` | a key with a star over the level below it |
| `NKTwin` | stars only, beside a root rule that runs once |
| `NKGroup` | a group operand only, beside a root rule that runs once |
| `NKOnce` | a key in rules that run once, which any relevant row admits |
| `NKBeside` | a key beside a read that iterates the keyed level |
-/

namespace A12Kernel.Dm.PartialUnreadErrorLevelLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("NKDepth",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/NKDepth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/request-NKDepth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/artifact-NKDepth.json" }),
  ("NKSelect",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/NKSelect.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/request-NKSelect.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/artifact-NKSelect.json" }),
  ("NKMid",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/NKMid.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/request-NKMid.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/artifact-NKMid.json" }),
  ("NKEnd",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/NKEnd.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/request-NKEnd.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/artifact-NKEnd.json" }),
  ("NKBelow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/NKBelow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/request-NKBelow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/artifact-NKBelow.json" }),
  ("NKTwin",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/NKTwin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/request-NKTwin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/artifact-NKTwin.json" }),
  ("NKGroup",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/NKGroup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/request-NKGroup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/artifact-NKGroup.json" }),
  ("NKOnce",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/NKOnce.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/request-NKOnce.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/artifact-NKOnce.json" }),
  ("NKBeside",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/NKBeside.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/request-NKBeside.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/partial-unread-error-levels-2026-12-16/artifact-NKBeside.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("NKDepth", ["match-n", "match-ok2n2s", "match-ok2n21", "match-okn1s", "match-okns1", "match-o1", "miss-root",
      "miss-o", "miss-okn", "miss-n", "miss-oktvn", "miss-oki", "miss-ok2n2s", "miss-ok2n21",
      "miss-okn1s", "miss-okns1", "miss-okn4", "miss-o1", "miss-o2", "miss-o12", "miss-okt2vn",
      "miss-v", "dup-n", "dup-ok2n2s", "dup-ok2n21"]),
    ("NKSelect", ["a1-base", "a1-N2s", "a1-N3s", "a1-N21", "a1-N22", "a1-N21N22", "a1-o2", "a1-o3", "a2-base", "a2-N2s",
      "a2-N3s", "a2-N21", "a2-N22", "a2-N21N22", "a2-o1", "a2-o2", "a2-o3", "a3-base", "a3-N2s",
      "a3-N3s", "a3-N21", "a3-N22", "a3-N21N22", "a3-o1", "a3-o2", "a3-o3"]),
    ("NKMid", ["ab-base", "ab-Es2s", "ab-E12s", "ab-E22s", "ab-E122", "ab-E12sE22s", "ab-i12", "ab-i22", "ba-base",
      "ba-Es2s", "ba-E12s", "ba-E22s", "ba-E122", "ba-E12sE22s", "ba-i12", "ba-i22"]),
    ("NKEnd", ["ab-base", "ab-Ns2", "ab-N12", "ab-N22", "ba-base", "ba-Ns2", "ba-N12", "ba-N22"]),
    ("NKBelow", ["ab-base", "ab-Es2s", "ab-Ess2", "ab-E112", "ab-E121", "ab-E22s", "ba-base", "ba-Es2s", "ba-Ess2",
      "ba-E112", "ba-E121", "ba-E22s"]),
    ("NKTwin", ["full-base", "full-Ess2", "full-E112", "full-E222"]),
    ("NKGroup", ["full-base", "full-Ess2", "full-E112", "full-E222"]),
    ("NKOnce", ["a1-base", "a2-base", "a3-base"]),
    ("NKBeside", ["a1-base", "a2-base"])].map (fun (name, rows) => (name, some rows)) := by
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

end A12Kernel.Dm.PartialUnreadErrorLevelLocks
