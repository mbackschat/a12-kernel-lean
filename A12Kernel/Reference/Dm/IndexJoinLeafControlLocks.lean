module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Contradiction controls for the other leaves and key kinds of a keyed join

The [capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/MANIFEST.sha256) builds nine contradiction controls on the
[other-leaves capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/MANIFEST.sha256)'s
siblings, each rule in `P` reporting on a String `Z` and ending `Or FieldFilled(Z)`. Six force a leaf of
`R1` across a String-keyed pair: `PinK1` and `PinK2` hold each side's key at `a`, `Need…` rules ask a filled
operand on each side and `Pin…` rules fix its value, so the two rows pair and `J` fires: `JLEnEqU` and
`JLEnNeU` over Enumerations, `JLBoEqU` over Booleans, `JLDaLtU` over Dates, and `JLListU` over a value list of
the partner's `V`; `JLLenU` instead asks a filled `V` in `R1` and no `R2` row, so the unmatched partner's
`Length` reads `0`. Three force the presence join under Confirm keys (`JKConfU`), custom keys (`JKCustU`) and a
String key beside a custom one (`JKStrCustU`), the latter two pinned to `AB1`.

Each control comes with one model per removal of a rule, probed over the same rows, one of which only that
rule rejects, and two check-only models removing one sibling's index declaration. Each row's Kernel codes are
compared with Lean's and its acceptance under both relations with `sampleAcceptance`'s; each check-only
model's classes with the ones Lean's reader gives its rules. -/

namespace A12Kernel.Dm.IndexJoinLeafControlLocks

open Lean CaptureCodes

private def controls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnEqU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnEqU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnEqU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnEqU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnEqU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnEqU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnEqU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnEqU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU-without-PinE1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnEqU-without-PinE1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnEqU-without-PinE1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU-without-PinE2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnEqU-without-PinE2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnEqU-without-PinE2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU-without-NeedE1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnEqU-without-NeedE1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnEqU-without-NeedE1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU-without-NeedE2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnEqU-without-NeedE2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnEqU-without-NeedE2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnNeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnNeU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnNeU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnNeU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnNeU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnNeU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnNeU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnNeU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU-without-PinE1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnNeU-without-PinE1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnNeU-without-PinE1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU-without-PinE2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnNeU-without-PinE2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnNeU-without-PinE2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU-without-NeedE1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnNeU-without-NeedE1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnNeU-without-NeedE1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU-without-NeedE2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLEnNeU-without-NeedE2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLEnNeU-without-NeedE2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLBoEqU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLBoEqU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLBoEqU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLBoEqU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLBoEqU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLBoEqU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLBoEqU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLBoEqU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU-without-PinB1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLBoEqU-without-PinB1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLBoEqU-without-PinB1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU-without-PinB2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLBoEqU-without-PinB2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLBoEqU-without-PinB2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU-without-NeedB1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLBoEqU-without-NeedB1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLBoEqU-without-NeedB1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU-without-NeedB2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLBoEqU-without-NeedB2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLBoEqU-without-NeedB2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLDaLtU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLDaLtU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLDaLtU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLDaLtU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLDaLtU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLDaLtU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLDaLtU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLDaLtU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU-without-PinD1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLDaLtU-without-PinD1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLDaLtU-without-PinD1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU-without-PinD2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLDaLtU-without-PinD2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLDaLtU-without-PinD2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU-without-NeedD1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLDaLtU-without-NeedD1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLDaLtU-without-NeedD1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU-without-NeedD2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLDaLtU-without-NeedD2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLDaLtU-without-NeedD2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLLenU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLLenU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLLenU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLLenU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLLenU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLLenU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLLenU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLLenU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLLenU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLLenU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLLenU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLLenU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLListU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLListU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLListU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLListU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLListU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLListU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLListU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLListU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLListU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLListU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLListU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLListU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLListU-without-PinV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLListU-without-PinV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLListU-without-PinV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLListU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLListU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLListU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLListU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JLListU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JLListU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKConfU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKConfU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKConfU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKConfU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKConfU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKConfU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKConfU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKConfU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKConfU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKConfU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKConfU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKConfU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKCustU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKCustU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKCustU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKCustU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKCustU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKCustU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKCustU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKCustU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKCustU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKCustU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKCustU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKCustU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKCustU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKCustU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKCustU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKCustU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKCustU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKCustU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKStrCustU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKStrCustU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKStrCustU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKStrCustU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKStrCustU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKStrCustU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKStrCustU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKStrCustU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKStrCustU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKStrCustU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKStrCustU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKStrCustU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKStrCustU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKStrCustU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKStrCustU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKStrCustU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/request-JKStrCustU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/artifact-JKStrCustU-without-NeedV2.json" } ]

/-- Each control rejects every row, and each removal of one rule accepts exactly the row only that rule
rejects: a joined pair compares its pinned values, an unmatched partner's `Length` reads `0`, and Confirm,
custom and String-beside-custom keys pair by equal value. -/
example : controls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", [], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", [], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", [], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", [], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", [], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1", "NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", [], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", [], true), ("forNeedE2", ["NeedE2"], true)],
      [("empty", ["NeedE1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinE1", ["PinE1"], true), ("forPinE2", ["PinE2"], true), ("forNeedE1", ["NeedE1"], true), ("forNeedE2", [], true)],
      [("empty", ["NeedB1", "NeedB2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinB1", ["PinB1"], true), ("forPinB2", ["PinB2"], true), ("forNeedB1", ["NeedB1"], true), ("forNeedB2", ["NeedB2"], true)],
      [("empty", ["NeedB1", "NeedB2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinB1", ["PinB1"], true), ("forPinB2", ["PinB2"], true), ("forNeedB1", ["NeedB1"], true), ("forNeedB2", ["NeedB2"], true)],
      [("empty", ["NeedB1", "NeedB2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forPinB1", ["PinB1"], true), ("forPinB2", ["PinB2"], true), ("forNeedB1", ["NeedB1"], true), ("forNeedB2", ["NeedB2"], true)],
      [("empty", ["NeedB1", "NeedB2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forPinB1", ["PinB1"], true), ("forPinB2", ["PinB2"], true), ("forNeedB1", ["NeedB1"], true), ("forNeedB2", ["NeedB2"], true)],
      [("empty", ["NeedB1", "NeedB2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinB1", [], true), ("forPinB2", ["PinB2"], true), ("forNeedB1", ["NeedB1"], true), ("forNeedB2", ["NeedB2"], true)],
      [("empty", ["NeedB1", "NeedB2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinB1", ["PinB1"], true), ("forPinB2", [], true), ("forNeedB1", ["NeedB1"], true), ("forNeedB2", ["NeedB2"], true)],
      [("empty", ["NeedB2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinB1", ["PinB1"], true), ("forPinB2", ["PinB2"], true), ("forNeedB1", [], true), ("forNeedB2", ["NeedB2"], true)],
      [("empty", ["NeedB1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinB1", ["PinB1"], true), ("forPinB2", ["PinB2"], true), ("forNeedB1", ["NeedB1"], true), ("forNeedB2", [], true)],
      [("empty", ["NeedD1", "NeedD2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinD1", ["PinD1"], true), ("forPinD2", ["PinD2"], true), ("forNeedD1", ["NeedD1"], true), ("forNeedD2", ["NeedD2"], true)],
      [("empty", ["NeedD1", "NeedD2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinD1", ["PinD1"], true), ("forPinD2", ["PinD2"], true), ("forNeedD1", ["NeedD1"], true), ("forNeedD2", ["NeedD2"], true)],
      [("empty", ["NeedD1", "NeedD2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forPinD1", ["PinD1"], true), ("forPinD2", ["PinD2"], true), ("forNeedD1", ["NeedD1"], true), ("forNeedD2", ["NeedD2"], true)],
      [("empty", ["NeedD1", "NeedD2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forPinD1", ["PinD1"], true), ("forPinD2", ["PinD2"], true), ("forNeedD1", ["NeedD1"], true), ("forNeedD2", ["NeedD2"], true)],
      [("empty", ["NeedD1", "NeedD2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinD1", [], true), ("forPinD2", ["PinD2"], true), ("forNeedD1", ["NeedD1"], true), ("forNeedD2", ["NeedD2"], true)],
      [("empty", ["NeedD1", "NeedD2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinD1", ["PinD1"], true), ("forPinD2", [], true), ("forNeedD1", ["NeedD1"], true), ("forNeedD2", ["NeedD2"], true)],
      [("empty", ["NeedD2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinD1", ["PinD1"], true), ("forPinD2", ["PinD2"], true), ("forNeedD1", [], true), ("forNeedD2", ["NeedD2"], true)],
      [("empty", ["NeedD1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinD1", ["PinD1"], true), ("forPinD2", ["PinD2"], true), ("forNeedD1", ["NeedD1"], true), ("forNeedD2", [], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", [], true), ("forNoR2", ["NoR2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinV2", ["PinV2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinV2", ["PinV2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forPinV2", ["PinV2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forPinV2", ["PinV2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinV2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinV2", ["PinV2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forPinV2", ["PinV2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)],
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
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)]] := by
  native_decide

example : controls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The 31.3.1 model check's codes per check-only model. -/
private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/model-check.json"

private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter (·.1.endsWith "Idx"))

private def checkOnly : List (String × String) := [
  ("JLEnEqU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU-without-R1Idx.json"),
  ("JLEnEqU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnEqU-without-R2Idx.json"),
  ("JLEnNeU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU-without-R1Idx.json"),
  ("JLEnNeU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLEnNeU-without-R2Idx.json"),
  ("JLBoEqU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU-without-R1Idx.json"),
  ("JLBoEqU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLBoEqU-without-R2Idx.json"),
  ("JLDaLtU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU-without-R1Idx.json"),
  ("JLDaLtU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLDaLtU-without-R2Idx.json"),
  ("JLLenU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLLenU-without-R1Idx.json"),
  ("JLLenU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLLenU-without-R2Idx.json"),
  ("JLListU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLListU-without-R1Idx.json"),
  ("JLListU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JLListU-without-R2Idx.json"),
  ("JKConfU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKConfU-without-R1Idx.json"),
  ("JKConfU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKConfU-without-R2Idx.json"),
  ("JKCustU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKCustU-without-R1Idx.json"),
  ("JKCustU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKCustU-without-R2Idx.json"),
  ("JKStrCustU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKStrCustU-without-R1Idx.json"),
  ("JKStrCustU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/JKStrCustU-without-R2Idx.json")]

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
    some (18, true) := by
  native_decide

end A12Kernel.Dm.IndexJoinLeafControlLocks
