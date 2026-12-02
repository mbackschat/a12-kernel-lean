module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Group presence and field-list leaves across a keyed join

The [capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/MANIFEST.sha256) joins two
String-keyed repeatable siblings `R1` and `R2`, each holding a String `V`, below a non-repeatable root `P` holding a
String `Z`, by one rule `J` in `R1` reporting on its `V`, after the retained 30.8.1 `fixed-model`'s rules: `GroupFilled`
and `GroupNotFilled` of either side beside a presence, and the seven field-list leaves over `V` and `/P/R2/V`, the
negative ones beside an equality or a guard. Each `JG…` model reads ten rows pairing, separating or omitting the
two sides' rows and their `V`.

Each control `JG…U` forces `J` with rules in `P` reporting on `Z`, each ending `Or FieldFilled(Z)`, which ask or
forbid a row or a filled `V` on either side, and with `PinK1`, `PinK2`, `PinV1` and `PinV2` holding keys at `a` and
values at `x`. Each control comes with one model per removal of a rule, probed over the same rows, one of which only
that rule rejects, `empty` standing in where that is the empty document, and two check-only models removing one
side's index declaration. Each row's Kernel codes are compared with Lean's and its acceptance under both relations
with `sampleAcceptance`'s; each check-only model's classes with the ones Lean's reader gives its rules. -/

namespace A12Kernel.Dm.IndexJoinListLocks

open Lean CaptureCodes

private def controls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAll.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAny.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGBothGroup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGBothGroup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGBothGroup.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGFncf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGFncf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGFncf.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftGroup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftGroup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftGroup.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftOr.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftOr.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftOr.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissLeft.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissLeft.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissLeft.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissRight.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissRight.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissRight.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMore.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMore.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMore.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNoneEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNoneEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNoneEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNoneG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNoneG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNoneG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllPG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllPG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllPG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGRightGroup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGRightGroup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGRightGroup.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAllU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAllU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAllU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAllU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAllU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAllU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAllU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAllU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAllU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAllU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAllU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAllU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAllU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAllU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAllU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAllU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAllU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAllU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMoreU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMoreU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMoreU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMoreU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMoreU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMoreU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMoreU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMoreU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMoreU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMoreU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMoreU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMoreU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMoreU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMoreU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMoreU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMoreU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMoreU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMoreU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneGU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneGU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneGU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneGU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneGU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneGU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneGU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneGU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneGU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneGU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneGU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneGU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneEqU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneEqU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneEqU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneEqU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneEqU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneEqU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneEqU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneEqU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneEqU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneEqU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneEqU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneEqU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU-without-PinV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneEqU-without-PinV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneEqU-without-PinV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU-without-PinV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotOneEqU-without-PinV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotOneEqU-without-PinV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGBothGroupU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGBothGroupU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGBothGroupU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGBothGroupU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGBothGroupU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGBothGroupU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGBothGroupU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGBothGroupU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGBothGroupU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGBothGroupU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGBothGroupU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGBothGroupU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGBothGroupU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGBothGroupU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGBothGroupU-without-NeedR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGBothGroupU-without-NeedR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGBothGroupU-without-NeedR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGBothGroupU-without-NeedR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftGroupU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftGroupU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftGroupU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftGroupU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftGroupU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftGroupU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftGroupU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftGroupU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftGroupU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftGroupU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftGroupU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftGroupU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftGroupU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftGroupU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftGroupU-without-NeedR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftGroupU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftGroupU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftGroupU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGRightGroupU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGRightGroupU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGRightGroupU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGRightGroupU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGRightGroupU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGRightGroupU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGRightGroupU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGRightGroupU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGRightGroupU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGRightGroupU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGRightGroupU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGRightGroupU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGRightGroupU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGRightGroupU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGRightGroupU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGRightGroupU-without-NeedR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGRightGroupU-without-NeedR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGRightGroupU-without-NeedR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftOrU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftOrU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftOrU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftOrU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftOrU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftOrU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftOrU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGLeftOrU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGLeftOrU-without-NeedR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAnyU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAnyU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAnyU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAnyU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAnyU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAnyU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAnyU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGAnyU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGAnyU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissLeftU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissLeftU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissLeftU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissLeftU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissLeftU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissLeftU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissLeftU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissLeftU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissLeftU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissLeftU-without-NoR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissLeftU-without-NoR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissLeftU-without-NoR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissRightU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissRightU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissRightU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissRightU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissRightU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissRightU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissRightU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissRightU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissRightU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissRightU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGMissRightU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGMissRightU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGFncfU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGFncfU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGFncfU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGFncfU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGFncfU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGFncfU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGFncfU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGFncfU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGFncfU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGFncfU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGFncfU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGFncfU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllGU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllGU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllGU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllGU-without-NoV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllGU-without-NoV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllGU-without-NoV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllPGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllPGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllPGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllPGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllPGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllPGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllPGU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllPGU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllPGU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllPGU-without-NoV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNotAllPGU-without-NoV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNotAllPGU-without-NoV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNoneGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNoneGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNoneGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNoneGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNoneGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNoneGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNoneGU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNoneGU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNoneGU-without-NeedR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNoneGU-without-NoV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNoneGU-without-NoV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNoneGU-without-NoV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNoneGU-without-NoV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/request-JGNoneGU-without-NoV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/artifact-JGNoneGU-without-NoV2.json" } ]

/-- Each side reads as a fixed group at its joined row and an unmatched side as an empty row: each runtime
row fires as the Kernel does, each control rejects every row, and each removal of one rule accepts exactly the
row only that rule rejects. -/
example : controls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("bothV", ["All"], true), ("bothVDiff", ["All"], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", ["Any"], true), ("bothVDiff", ["Any"], true), ("errVOnly", ["Any"], true), ("partVOnly", ["Any"], true), ("keysOnly", [], true), ("errUnmatchedV", ["Any"], true), ("partUnmatchedV", ["Any"], true), ("apartV", ["Any", "Any"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", ["BothGroup"], true), ("bothVDiff", ["BothGroup"], true), ("errVOnly", ["BothGroup"], true), ("partVOnly", ["BothGroup"], true), ("keysOnly", ["BothGroup"], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", ["Fncf"], true), ("partVOnly", ["Fncf"], true), ("keysOnly", [], true), ("errUnmatchedV", ["Fncf"], true), ("partUnmatchedV", ["Fncf"], true), ("apartV", ["Fncf", "Fncf"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", ["LeftGroup"], true), ("bothVDiff", ["LeftGroup"], true), ("errVOnly", [], true), ("partVOnly", ["LeftGroup"], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", ["LeftOr"], true), ("bothVDiff", ["LeftOr"], true), ("errVOnly", ["LeftOr"], true), ("partVOnly", ["LeftOr"], true), ("keysOnly", ["LeftOr"], true), ("errUnmatchedV", ["LeftOr"], true), ("partUnmatchedV", ["LeftOr"], true), ("apartV", ["LeftOr", "LeftOr"], true), ("errUnmatchedKey", ["LeftOr"], true), ("partUnmatchedKey", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", ["MissLeft"], true), ("apartV", ["MissLeft"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", ["MissRight"], true), ("partUnmatchedV", [], true), ("apartV", ["MissRight"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", ["More"], true), ("bothVDiff", ["More"], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", ["NoneG"], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", ["NoneG"], true), ("partUnmatchedKey", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", ["NotAllG"], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", ["NotAllG"], true), ("partUnmatchedV", [], true), ("apartV", ["NotAllG"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", ["NotAllPG"], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", ["NotAllPG"], true), ("apartV", ["NotAllPG"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", ["NotOneEq"], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", ["NotOneG"], true), ("bothVDiff", ["NotOneG"], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("bothV", ["RightGroup"], true), ("bothVDiff", ["RightGroup"], true), ("errVOnly", ["RightGroup"], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forPinV2", ["PinV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forPinV2", ["PinV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forPinV2", ["PinV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forPinV2", ["PinV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forPinV2", ["PinV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true), ("forPinV1", ["PinV1"], true), ("forPinV2", ["PinV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", [], true), ("forPinV2", ["PinV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forPinV2", [], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", [], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", [], true)],
      [("empty", ["NeedR1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedR1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedR1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedR1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedR1", ["NeedR1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedV2", [], true)],
      [("empty", ["NeedR2", "NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR2", "NeedV1"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR2", "NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR2", "NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedR2", [], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedR1"], true), ("forJ", [], true)],
      [("empty", [], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1"], true), ("forJ", [], true)],
      [("empty", [], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forNoR1", ["NoR1"], true)],
      [("empty", ["NeedV2"], true), ("forJ", [], true), ("forNoR1", ["NoR1"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR1", ["NoR1"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forNoR1", [], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", [], true), ("forNoR2", ["NoR2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", [], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", [], true), ("forNoR2", ["NoR2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", [], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoV2", ["NoV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", [], true), ("forNoV2", ["NoV2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoV2", ["NoV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoV2", [], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forNoV1", ["NoV1"], true)],
      [("empty", ["NeedV2"], true), ("forJ", [], true), ("forNoV1", ["NoV1"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoV1", ["NoV1"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forNoV1", [], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forNoV1", ["NoV1"], true), ("forNoV2", ["NoV2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", [], true), ("forNoV1", ["NoV1"], true), ("forNoV2", ["NoV2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoV1", ["NoV1"], true), ("forNoV2", ["NoV2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forNoV1", [], true), ("forNoV2", ["NoV2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forNoV1", ["NoV1"], true), ("forNoV2", [], true)]] := by
  native_decide

example : controls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The 31.3.1 model check's codes per check-only model. -/
private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/model-check.json"

private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter (·.1.endsWith "Idx"))

private def checkOnly : List (String × String) := [
  ("JGAllU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAllU-without-R1Idx.json"),
  ("JGAllU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAllU-without-R2Idx.json"),
  ("JGMoreU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMoreU-without-R1Idx.json"),
  ("JGMoreU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMoreU-without-R2Idx.json"),
  ("JGNotOneGU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneGU-without-R1Idx.json"),
  ("JGNotOneGU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneGU-without-R2Idx.json"),
  ("JGNotOneEqU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU-without-R1Idx.json"),
  ("JGNotOneEqU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotOneEqU-without-R2Idx.json"),
  ("JGBothGroupU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGBothGroupU-without-R1Idx.json"),
  ("JGBothGroupU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGBothGroupU-without-R2Idx.json"),
  ("JGLeftGroupU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftGroupU-without-R1Idx.json"),
  ("JGLeftGroupU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftGroupU-without-R2Idx.json"),
  ("JGRightGroupU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGRightGroupU-without-R1Idx.json"),
  ("JGRightGroupU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGRightGroupU-without-R2Idx.json"),
  ("JGLeftOrU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftOrU-without-R1Idx.json"),
  ("JGLeftOrU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGLeftOrU-without-R2Idx.json"),
  ("JGAnyU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAnyU-without-R1Idx.json"),
  ("JGAnyU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGAnyU-without-R2Idx.json"),
  ("JGMissLeftU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissLeftU-without-R1Idx.json"),
  ("JGMissLeftU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissLeftU-without-R2Idx.json"),
  ("JGMissRightU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissRightU-without-R1Idx.json"),
  ("JGMissRightU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGMissRightU-without-R2Idx.json"),
  ("JGFncfU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGFncfU-without-R1Idx.json"),
  ("JGFncfU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGFncfU-without-R2Idx.json"),
  ("JGNotAllGU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllGU-without-R1Idx.json"),
  ("JGNotAllGU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllGU-without-R2Idx.json"),
  ("JGNotAllPGU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllPGU-without-R1Idx.json"),
  ("JGNotAllPGU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNotAllPGU-without-R2Idx.json"),
  ("JGNoneGU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNoneGU-without-R1Idx.json"),
  ("JGNoneGU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/JGNoneGU-without-R2Idx.json")]

/-- The classes Lean's reader gives a model's rules, each once, in first-refusal order. -/
private def leanClasses : Option (List (String × List String)) :=
  checkOnly.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let classes := dm.rules.flatMap fun rule => match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses
    pure (name, classes.eraseDups)

/-- Removing the error side's index draws `MVK_ERROR_FIELD_NO_INDEX`, and the partner's `MVK_NO_WILDCARD`,
under every control. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (30, true) := by
  native_decide

end A12Kernel.Dm.IndexJoinListLocks
