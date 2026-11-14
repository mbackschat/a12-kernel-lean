module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.SampleAcceptanceCapture
public meta import A12Kernel.Reference.Dm.SampleAcceptanceCapture

@[expose] public section

/-! # Sample acceptance over models that declare an index (FC3)

A repeatable group's index field generates its own full-validation findings: `mandatoryField` on an
instantiated row whose index is empty and `uniqueIndex` on every row whose index value another row
repeats ([spec/03](../../../spec/03-empty-and-required.md), [spec/08](../../../spec/08-paths-and-references.md)).
Each is an ERROR built-in message, so it rejects the document under both acceptance relations.

These retained 31.3.1 captures are the ones whose rows separate a document that carries an index finding
and no other message from an accepted one. Each request row is compared with the Kernel's acceptance
where both sides decide it; rows the Kernel's two strategies disagree on stay undecided. -/

namespace A12Kernel.Dm.IndexSampleAcceptanceLocks

open Lean

/-- One retained model, request and artifact. -/
private structure Capture where
  model : String
  request : String
  artifact : String

private def captures : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/peer-ba-computations-2026-10-03/staffing_DM.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/peer-ba-computations-2026-10-03/request-staffing.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/peer-ba-computations-2026-10-03/artifact-staffing.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/indexed-time-components-2026-10-06/IndexedTime_DM.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/indexed-time-components-2026-10-06/request.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/indexed-time-components-2026-10-06/artifact.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/message-cache-collision-2026-10-10/CacheCollision_DM.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/message-cache-collision-2026-10-10/request.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/message-cache-collision-2026-10-10/artifact.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/runtime-open-cells-2026-10-28/R28_DM.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/runtime-open-cells-2026-10-28/request.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/runtime-open-cells-2026-10-28/artifact.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/k22-joined-computations-2026-10-24/K22j_DM.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/k22-joined-computations-2026-10-24/request-k22j.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/k22-joined-computations-2026-10-24/artifact-k22j.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/peer-adapter-diagnostics-2026-10-03/model.dm.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/peer-adapter-diagnostics-2026-10-03/request.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/peer-adapter-diagnostics-2026-10-03/artifact.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/over-limit-computation-target/model.dm.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/over-limit-computation-target/request.three-level.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/over-limit-computation-target/artifact.three-level.json" }]

/-- Per capture: the rows both sides decide, and whether Lean's acceptance equals the Kernel's on each. -/
private def decided (c : Capture) : Option (Nat × Bool) := do
  let rows ← SampleAcceptanceCapture.rows c.model c.request c.artifact
  let both := rows.filterMap fun
    | (some lean, some kernel) => some (lean == kernel)
    | _ => none
  pure (both.length, both.all id)

/-- Every decided row agrees, the index-finding rows among them; the collision capture's 13 undecided rows
are the ones whose two Kernel strategies disagree. -/
example : captures.map decided =
    [some (5, true), some (9, true), some (54, true), some (20, true), some (3, true), some (7, true),
      some (4, true)] := by
  native_decide

end A12Kernel.Dm.IndexSampleAcceptanceLocks
