module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's keyed joins over two indexed repeatable siblings

The [join capture](../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/MANIFEST.sha256) asks, of two repeatable siblings `R1` and `R2` keyed by
`K`, documents that separate an outer join by key from its neighbours. A rule `J` declared in `R1`, reporting
on its `V` and reading `R2`'s `V` unstarred, joins the two groups: `JMatchS` forbids a filled `V` without a
partner holding one, `JOuterU` adds a root rule forbidding `R2` rows, so an unmatched `R1` row still fires,
`JPartnerU` forbids `R1` rows while `J` fires on an empty error side beside a filled partner, so a partner-only
key is visited at the error side's `-5` address, and `JApartS` keys the two groups by disjoint Enumeration
values, so no row ever pairs. `PJoin1` compares the two `V`s, a touching rule outside the first request's
joining shape, which it refuses. Each contradiction control comes with one model per removal of a rule; the
joined groups' index removals fail the model check, as the capture's `model-check.json` records.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexJoinLocks

open Lean CaptureCodes

private def joins : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JMatchS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JMatchS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JMatchS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JOuterU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JOuterU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JOuterU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JOuterU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JOuterU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JOuterU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JOuterU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JOuterU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JOuterU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JOuterU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JOuterU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JOuterU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JPartnerU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JPartnerU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JPartnerU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JPartnerU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JPartnerU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JPartnerU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JPartnerU-without-NeedR2V.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JPartnerU-without-NeedR2V.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JPartnerU-without-NeedR2V.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JPartnerU-without-NoR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JPartnerU-without-NoR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JPartnerU-without-NoR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JApartS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-JApartS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-JApartS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/PJoin1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/request-PJoin1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/artifact-PJoin1.json" } ]

/-- A matched key binds both rows, an unmatched side reads as an empty row on either side, and keys from
disjoint domains never pair, so `JOuterU` and `JPartnerU` reject every row, each removal of a rule accepts
one, and `JApartS` accepts its document. Codes and acceptance agree. -/
example : joins.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("ok", [], true), ("apart", ["J"], true), ("noR2", ["J"], true), ("empty", ["NeedV"], true)],
      [("empty", ["NeedV"], true), ("v", ["J"], true), ("matched", ["NoR2"], true), ("r2Only", ["NeedV", "NoR2"], true)],
      [("empty", ["NeedV"], true), ("v", [], true), ("matched", ["NoR2"], true), ("r2Only", ["NeedV", "NoR2"], true)],
      [("empty", [], true), ("v", ["J"], true), ("matched", ["NoR2"], true), ("r2Only", ["NoR2"], true)],
      [("empty", ["NeedV"], true), ("v", ["J"], true), ("matched", [], true), ("r2Only", ["NeedV"], true)],
      [("empty", ["NeedR2V"], true), ("w", ["J"], true), ("matched", ["NoR1"], true), ("r1Only", ["J", "NoR1"], true)],
      [("empty", ["NeedR2V"], true), ("w", [], true), ("matched", ["NoR1"], true), ("r1Only", ["NoR1"], true)],
      [("empty", [], true), ("w", ["J"], true), ("matched", ["NoR1"], true), ("r1Only", ["J", "NoR1"], true)],
      [("empty", ["NeedR2V"], true), ("w", ["J"], true), ("matched", [], true), ("r1Only", ["J"], true)],
      [("ok", [], true), ("onlyR1", ["NeedR2V"], true), ("empty", ["NeedR2V", "NeedV"], true)],
      [("match", ["J"], true), ("noMatch", [], true)]] := by
  native_decide

example : joins.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexJoinLocks
