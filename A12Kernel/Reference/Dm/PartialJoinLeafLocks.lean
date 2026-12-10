module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Leaves over the joined row under a partial call against kernel 31.3.1

The [join-leaf forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/MANIFEST.sha256) are `PFJoinIn`'s String pair with a String `W` beside each side's Number `Head`, the joining rule `R` in `Demand` reading `FieldFilled(Head) And` a tautology over the joined row built from one leaf class and its complement, so full validation rejects every document and a partial call accepts exactly the documents whose leaf the call leaves UNKNOWN ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-join-leaves-forcing)). Rows are named `<document>-<set>`; `dsE` matches a `Supply` row without `Head` or `W`, and the sets are `PFJoinIn`'s seven, `noST` leaving the partner's targets uncovered and `noDT` the error side's.

| Controls | Leaf | What the accepted rows show |
|---|---|---|
| LNumLt, LNumEq, LNumLit, LStrEq | Number and String comparisons, against the partner or a literal | decided where the join and both operands are |
| LAll, LMore, LNotOne, LColl, LLen, LVal | field lists over the two `Head`s, `Length` and a value list over the partner's `W` | as the comparisons |
| LGrp | the partner's group presence | decided from the partner's key column alone, so `noST` decides a match |
| LGrpOwn | the error side's group presence beside a partner presence | as the comparisons |
| LNone | `NoFieldFilled` or `AtLeastOneFieldFilled` of the two `Head`s | the error side's filled `Head` decides `AtLeastOneFieldFilled` while the partner is UNKNOWN |
-/

namespace A12Kernel.Dm.PartialJoinLeafLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("LAll",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LAll.json" }),
  ("LColl",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LColl.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LColl.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LColl.json" }),
  ("LGrp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LGrp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LGrp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LGrp.json" }),
  ("LGrpOwn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LGrpOwn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LGrpOwn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LGrpOwn.json" }),
  ("LLen",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LLen.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LLen.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LLen.json" }),
  ("LMore",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LMore.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LMore.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LMore.json" }),
  ("LNone",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LNone.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LNone.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LNone.json" }),
  ("LNotOne",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LNotOne.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LNotOne.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LNotOne.json" }),
  ("LNumEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LNumEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LNumEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LNumEq.json" }),
  ("LNumLit",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LNumLit.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LNumLit.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LNumLit.json" }),
  ("LNumLt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LNumLt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LNumLt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LNumLt.json" }),
  ("LStrEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LStrEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LStrEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LStrEq.json" }),
  ("LVal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/LVal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/request-LVal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-leaves-forcing-2026-12-10/artifact-LVal.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("LAll", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LColl", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LGrp", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LGrpOwn", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LLen", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LMore", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LNone", ["none-noDD", "none-noDT", "none-rows1", "d-noDD", "d-noDT", "ds-noDD", "ds-noDT", "dsE-noDD", "dsE-noDT", "dsb-noDD", "dsb-noDT", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LNotOne", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LNumEq", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LNumLit", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LNumLt", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LStrEq", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"]),
    ("LVal", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row and rejects every document. -/
example : controls.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (messageFree, _) => !messageFree) := by
  native_decide

/-- Every row's partial messages agree with the Kernel's by code, error pointer and type. -/
example : controls.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

end A12Kernel.Dm.PartialJoinLeafLocks
