module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's keyed joins beyond presence leaves and String keys

The [leaf capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/MANIFEST.sha256) joins two indexed repeatable siblings `R1` and `R2` of a
non-repeatable root `P`, each holding a key `K`, a String `V` and a Number `N`, through rules declared in
`R1`: `JWLeaf` compares `V` and `N` with the partner's by `==`, `!=`, `>` and `<`, matched and with either
side unmatched, and the `JK` models join through `FieldFilled(V) And FieldFilled(/P/R2/V)` under Number,
Date, Date in two formats, Boolean and Enumeration keys. The [control capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/MANIFEST.sha256)
builds contradiction and witness controls on both.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexJoinWideLocks

open Lean CaptureCodes

private def leaves : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/JWLeaf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/request-JWLeaf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/artifact-JWLeaf.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/JKNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/request-JKNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/artifact-JKNum.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/JKDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/request-JKDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/artifact-JKDate.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/JKDateFmt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/request-JKDateFmt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/artifact-JKDateFmt.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/JKBool.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/request-JKBool.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/artifact-JKBool.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/JKEnum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/request-JKEnum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/artifact-JKEnum.json" } ]

/-- An unmatched side reads every field as empty: a Number operand as the fillable `0`, so `5 > empty` and,
at the error side's `-5` address, `empty > -2` fire, while a String comparison against an empty operand
fires neither `==` nor `!=`. Number keys pair by value, `5` with `5.00`; Date keys pair by stored text, so
one day in `yyyy-MM-dd` and `dd.MM.yyyy` never pairs; equal Boolean and Enumeration keys pair. -/
example : leaves.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("matchEq", ["JEq", "JGt"], true), ("matchNe", ["JLt", "JNe"], true), ("errorOnly", ["JGt", "JGt"], true), ("errorEmpty", ["JLt"], true), ("partnerEmpty", ["JGt"], true), ("partnerNeg", ["JGt", "JLt"], true)],
      [("scale", ["J"], true), ("other", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("sameDay", [], true), ("other", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("same", ["J"], true), ("other", [], true)]] := by
  native_decide

example : leaves.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- Lean's sorted codes for `JWLeaf` over one matched pair per row, `R1`'s `V` then `R2`'s, keyed `a` with
`N` 1 on both sides. -/
private def pairedTextCodes (pairs : List (String × String)) : Option (List (List String)) := do
  let c ← leaves.head?
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let world ← SampleAcceptanceCapture.requestWorld (← (Json.parse c.request).toOption)
  let codes := prepareCodes world dm
  let row (value : String) := Json.arr #[Json.mkObj [("K", "a"), ("V", Json.str value), ("N", "1")]]
  pairs.mapM fun (left, right) => do
    let found ← codes.bind (·.codesWithIndex (Json.mkObj [("P", Json.mkObj [("R1", row left), ("R2", row right)])]))
    pure (found.toArray.qsort (· < ·)).toList

/-- String operands keep calendar-shaped text: a day and its midnight date-time, in either order, and a day
and the next second all fire `!=` only, and equal text `==` only. The Kernel's codes, both strategies
agreeing, are a12-dmkits' probe of this model on 31.3.1 at `4f11f34adcd63d32fada68065d977d4a7ad8c691` (its
KF695), whose model is the leaf capture's `JWLeaf.json`. -/
example : pairedTextCodes [("2020-01-02", "2020-01-02T00:00:00"), ("2020-01-02", "2020-01-02T00:00:01"),
    ("2020-01-02T00:00:00", "2020-01-02"), ("2020-01-02", "2020-01-02")] =
    some [["JNe"], ["JNe"], ["JNe"], ["JEq"]] := by
  native_decide

private def controls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpOuterU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpOuterU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpOuterU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpOuterU-without-NeedN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpOuterU-without-NeedN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpOuterU-without-NeedN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpOuterU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpOuterU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpOuterU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpOuterU-without-Pos.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpOuterU-without-Pos.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpOuterU-without-Pos.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpOuterU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpOuterU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpOuterU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpPartnerU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpPartnerU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpPartnerU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpPartnerU-without-NeedN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpPartnerU-without-NeedN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpPartnerU-without-NeedN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpPartnerU-without-Neg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpPartnerU-without-Neg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpPartnerU-without-Neg.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpPartnerU-without-NoR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpPartnerU-without-NoR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpPartnerU-without-NoR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpPartnerU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JCmpPartnerU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JCmpPartnerU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKBoolU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKBoolU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKBoolU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKBoolU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKBoolU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKBoolU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKBoolU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKBoolU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKBoolU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKBoolU-without-Pin1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKBoolU-without-Pin1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKBoolU-without-Pin1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKBoolU-without-Pin2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKBoolU-without-Pin2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKBoolU-without-Pin2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKBoolU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKBoolU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKBoolU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKDateFmtS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKDateFmtS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKDateFmtS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKDateU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKDateU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKDateU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKDateU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKDateU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKDateU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKDateU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKDateU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKDateU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKDateU-without-Pin1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKDateU-without-Pin1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKDateU-without-Pin1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKDateU-without-Pin2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKDateU-without-Pin2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKDateU-without-Pin2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKDateU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKDateU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKDateU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKEnumU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKEnumU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKEnumU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKEnumU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKEnumU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKEnumU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKEnumU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKEnumU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKEnumU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKEnumU-without-Pin1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKEnumU-without-Pin1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKEnumU-without-Pin1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKEnumU-without-Pin2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKEnumU-without-Pin2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKEnumU-without-Pin2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKEnumU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKEnumU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKEnumU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKNumU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKNumU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKNumU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKNumU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKNumU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKNumU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKNumU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKNumU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKNumU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKNumU-without-Pin1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKNumU-without-Pin1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKNumU-without-Pin1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKNumU-without-Pin2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKNumU-without-Pin2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKNumU-without-Pin2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKNumU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JKNumU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JKNumU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JStrS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/request-JStrS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/artifact-JStrS.json" } ]

/-- `JCmpOuterU` and `JCmpPartnerU` reject every row by a Number comparison against an unmatched side's `0`;
`JStrS` accepts an `R1` row whose `!=` meets no partner. `JKNumU`, `JKDateU`, `JKEnumU` and `JKBoolU` pin both
keys to one value and ask a filled `V` on each side, so the presence join rejects every row, `JKNumU`'s two-place
`R2` key meeting `R1`'s `5` as `5.00` and firing twice; `JKDateFmtS`
accepts the same day in two formats. Each single removal accepts a row. -/
example : controls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["NeedN"], true), ("outer", [], true), ("matchBig", ["NoR2"], true), ("neg", ["Pos"], true)],
      [("empty", [], true), ("outer", ["J"], true), ("matchBig", ["NoR2"], true), ("neg", ["Pos"], true)],
      [("empty", ["NeedN"], true), ("outer", ["J"], true), ("matchBig", [], true), ("neg", ["Pos"], true)],
      [("empty", ["NeedN"], true), ("outer", ["J"], true), ("matchBig", ["NoR2"], true), ("neg", [], true)],
      [("empty", ["NeedN"], true), ("outer", ["J"], true), ("matchBig", ["NoR2"], true), ("neg", ["Pos"], true)],
      [("empty", ["NeedN"], true), ("partner", [], true), ("matchSmall", ["NoR1"], true), ("pos", ["Neg"], true)],
      [("empty", [], true), ("partner", ["J"], true), ("matchSmall", ["NoR1"], true), ("pos", ["Neg"], true)],
      [("empty", ["NeedN"], true), ("partner", ["J"], true), ("matchSmall", ["NoR1"], true), ("pos", [], true)],
      [("empty", ["NeedN"], true), ("partner", ["J"], true), ("matchSmall", [], true), ("pos", ["Neg"], true)],
      [("empty", ["NeedN"], true), ("partner", ["J"], true), ("matchSmall", ["NoR1"], true), ("pos", ["Neg"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", [], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("same", ["J"], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", [], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("same", ["J"], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", ["J"], true), ("other", ["Pin2"], true), ("otherR1", [], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", ["J"], true), ("other", [], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", ["J"], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("sameDay", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", [], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("same", ["J"], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", [], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("same", ["J"], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", ["J"], true), ("other", ["Pin2"], true), ("otherR1", [], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", ["J"], true), ("other", [], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", ["J"], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", [], true), ("other", ["Pin1", "Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true), ("otherR2", ["Pin2"], true)],
      [("empty", ["NeedV2"], true), ("same", ["J"], true), ("other", ["Pin1", "Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", [], true), ("noV2", ["NeedV2"], true), ("otherR2", ["Pin2"], true)],
      [("empty", ["NeedV1"], true), ("same", ["J"], true), ("other", ["Pin1", "Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", [], true), ("otherR2", ["Pin2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", ["J"], true), ("other", ["Pin2"], true), ("otherR1", [], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true), ("otherR2", ["Pin2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", ["J"], true), ("other", ["Pin1"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true), ("otherR2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("same", ["J"], true), ("other", ["Pin1", "Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true), ("otherR2", ["Pin2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("scale", [], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("scale", ["J", "J"], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", [], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("scale", ["J", "J"], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("scale", ["J", "J"], true), ("other", ["Pin2"], true), ("otherR1", [], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("scale", ["J", "J"], true), ("other", [], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("scale", ["J", "J"], true), ("other", ["Pin2"], true), ("otherR1", ["Pin1"], true), ("noV1", ["NeedV1"], true), ("noV2", ["NeedV2"], true)],
      [("outer", [], true), ("matchDiff", ["J", "NoR2"], true)]] := by
  native_decide

example : controls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexJoinWideLocks
