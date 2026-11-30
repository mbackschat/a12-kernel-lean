module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Keyed reads and index checks under a partial call against kernel 31.3.1

The [partial keyed controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/MANIFEST.sha256) and the
[touched-row controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-touched-rows-2026-11-25/MANIFEST.sha256)
run `validateFull` and `validatePart` with one relevant set per row ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-keyed)):

| Control | Mechanism | Accepted under the partial call |
|---|---|---|
| KLit | a literal key read over `Rows` keyed by `K` | `V` alone, `Qty` or `K` alone, and row 1's `Qty` beside row 2's key |
| KMiss | a key selecting no row | the concrete rows, and `K` alone: absence needs both wildcards |
| KField | a key read from `Q` | without `Q` |
| KGroup | a keyed group's presence | without `K`: the key column decides it |
| DRoot, DNest, DRootNF | a non-repeatable nomination's S-value | wherever the call covers the group's content: the empty key is silently unavailable, its requirement withheld and no default staged |
| DRootMand | an explicitly required non-repeatable nomination | every row not covering `K` |
| DRep, DRepGate, DRepRows, DRepNF | a repeatable nomination's S-value | where the call sees one row of `R`: its empty key is a lone row's, silently unavailable |
| DNestRep | an index without an S-value below a repeatable parent | where no duplicate's partner is covered: each covered empty key draws its requirement |
| DRep3, DNestS | an S-value over three rows, and below a repeatable parent | where the call touches one row of a parent, a nested group's field touching its row |

A call sees the rows its patterns touch, so the lone-row default of `R` is judged over them: one key named
alone, or beside its own row's fields, leaves the named row a lone row, its key unavailable, while a field of
the other row, or a field's wildcard, makes both rows seen and the named key draws its requirement.
-/

namespace A12Kernel.Dm.PartialKeyedControlLocks

open CaptureCodes PartialMessageCapture Lean

private def controls : List (String × Capture) := [
  ("KLit",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/KLit.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-KLit.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-KLit.json" }),
  ("KMiss",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/KMiss.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-KMiss.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-KMiss.json" }),
  ("KField",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/KField.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-KField.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-KField.json" }),
  ("KGroup",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/KGroup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-KGroup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-KGroup.json" }),
  ("DRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/DRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-DRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-DRoot.json" }),
  ("DRootMand",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/DRootMand.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-DRootMand.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-DRootMand.json" }),
  ("DRep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/DRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-DRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-DRep.json" }),
  ("DNest",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/DNest.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-DNest.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-DNest.json" }),
  ("DRepGate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/DRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-DRepGate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-DRepGate.json" }),
  ("DRepRows",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/DRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-DRepRows.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-DRepRows.json" }),
  ("DNestRep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/DNestRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-DNestRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-DNestRep.json" }),
  ("DRootNF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/DRootNF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-DRootNF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-DRootNF.json" }),
  ("DRepNF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/DRepNF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/request-DRepNF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25/artifact-DRepNF.json" }),
  ("DRep3",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-touched-rows-2026-11-25/DRep3.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-touched-rows-2026-11-25/request-DRep3.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-touched-rows-2026-11-25/artifact-DRep3.json" }),
  ("DNestS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-touched-rows-2026-11-25/DNestS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-touched-rows-2026-11-25/request-DNestS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-touched-rows-2026-11-25/artifact-DNestS.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("KLit", ["v", "qty", "k", "cross"]), ("KMiss", ["rows", "k"]), ("KField", ["kq"]), ("KGroup", ["v", "qty"]),
    ("DRoot", ["empty-k", "empty-v", "empty-n", "empty-none", "oneB-k", "oneB-v", "oneB-n", "oneB-none", "noN-k",
      "noN-v", "noN-n", "noN-none", "emptyN-k", "emptyN-v", "emptyN-n", "emptyN-none"]),
    ("DRootMand", ["empty-v", "filledB-v"]),
    ("DRep", ["oneEmpty-k", "oneEmpty-v", "oneEmpty-r", "oneEmpty-k1", "twoEmpty-v", "twoEmpty-k1", "oneB-k", "oneB-v",
      "oneB-r", "oneB-k1"]),
    ("DNest", ["oneEmpty-k", "oneEmpty-v", "oneEmpty-o", "twoEmpty-k", "twoEmpty-v", "twoEmpty-o", "oneB-k", "oneB-v",
      "oneB-o", "noN-k", "noN-v", "noN-o", "emptyN-k", "emptyN-v", "emptyN-o"]),
    ("DRepGate", ["twoEmpty-k1", "twoEmpty-k2", "twoEmpty-r1", "twoEmpty-v", "twoB-k1", "twoB-k2", "twoB-r1", "twoB-k1v",
      "twoB-v", "emptyB-k1", "emptyB-k2", "emptyB-r1", "emptyB-v"]),
    ("DRepRows", ["twoEmpty-k1v1", "lateV-k1v1", "oneEmpty-k1v1", "oneEmpty-k1v2", "oneEmpty-k1vw", "oneEmpty-r1vw",
      "oneEmpty-k2vw", "oneEmpty-k1r2", "oneEmpty-kwv1"]),
    ("DNestRep", ["dup-k11", "dup-k11v12", "dup-k11k21", "dup-k11w2"]), ("DRootNF", ["n", "kv"]),
    ("DRepNF", ["two-k1", "two-k1v1"]), ("DRep3", ["three-k1"]), ("DNestS", ["k11", "k21", "k11k21"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row, so each partial answer sits beside a full one the
Lean route agrees on. -/
example : controls.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- On every row of every index control Lean's generated findings name the Kernel's codes at the Kernel's rows.
Under a repeatable S-value one key named alone, or beside content in its own row, draws nothing, a field of the
other row or a wildcard draws the named key's requirement, and every key covered draws both rows'; without one,
below a repeatable parent, one key named alone draws its own, and a duplicate draws only beside its covered
partner; a non-repeatable S-value key draws nothing, and an explicitly required one its requirement where covered. -/
example : ["DRoot", "DRootMand", "DRep", "DNest", "DRepGate", "DRepRows", "DNestRep", "DRootNF", "DRepNF", "DRep3",
    "DNestS"].all
    fun name => ((controls.lookup name).bind fun c => partialGeneratedFindings c.model c.request c.artifact).any fun rows =>
      !rows.isEmpty && rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

/-- The comparison is not vacuous: the Kernel's generated findings appear on some row of each control drawing
any, so the agreement above holds over present findings, not only over silence. -/
example : ["DRootMand", "DRep", "DRepGate", "DRepRows", "DNestRep", "DRepNF", "DRep3", "DNestS"].all fun name =>
    ((controls.lookup name).bind fun c => partialGeneratedFindings c.model c.request c.artifact).any (·.any fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

/-! ## A selected list, a fixed indexed group and a repeatable root's index

The [keyed-remaining controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/MANIFEST.sha256)
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-keyed-remaining)):

| Control | Mechanism | Accepted under the partial call |
|---|---|---|
| SSum | `Sum` over the list below a matched key | everything but the key and the list's wildcards, or the group: row 1's key beside both of its slots stays undecided |
| SNone | a list below a key selecting no row | `K` alone and every concrete cell: absence needs the wildcards |
| SFix | a key over a fixed indexed group | the key or the target alone, on a match and a miss |
| SRoot, SRootMiss | a key over a repeatable root's index | where the call covers neither the selected row's key and target nor both wildcards; the root's index checks draw over the covered keys |

The lookup takes only covered index cells, so with row 1 alone covered, a duplicate partner or an empty key in
row 2 neither draws its finding nor leaves the selection unavailable, and `SRoot` fires where full validation
reports only the index findings. -/

private def remaining : List (String × Capture) := [
  ("SSum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/SSum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/request-SSum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/artifact-SSum.json" }),
  ("SNone",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/SNone.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/request-SNone.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/artifact-SNone.json" }),
  ("SFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/SFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/request-SFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/artifact-SFix.json" }),
  ("SRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/SRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/request-SRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/artifact-SRoot.json" }),
  ("SRootMiss",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/SRootMiss.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/request-SRootMiss.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/artifact-SRootMiss.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : remaining.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("SSum", ["v", "row1", "row1part", "cross", "n", "k"]), ("SNone", ["k", "all"]),
    ("SFix", ["match-v", "match-k", "match-amt", "miss-v", "miss-k", "miss-amt"]),
    ("SRoot", ["ab-z", "ab-k", "ab-v", "ab-k2v1", "ab-k1", "ab-k2", "ba-z", "ba-k", "ba-v", "ba-r1", "ba-k2v1", "ba-k1",
      "ba-k2", "dup-z", "dup-v", "dup-k2v1", "dup-k1", "dup-k2", "nokey-z", "nokey-v", "nokey-k1"]),
    ("SRootMiss", ["ab-z", "ab-k", "ab-v", "ab-r1", "ab-k2v1", "ab-k1", "ab-k2", "ba-z", "ba-k", "ba-v", "ba-r1",
      "ba-k2v1", "ba-k1", "ba-k2", "dup-z", "dup-v", "dup-r1", "dup-k2v1", "dup-k1", "dup-k2", "nokey-z", "nokey-v",
      "nokey-r1", "nokey-k1"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row. -/
example : remaining.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- Every row's partial messages agree by code, error pointer and type, the root's index findings included, and
some row of each control fires. -/
example : remaining.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all (fun (_, lean, kernel) => lean == kernel) && rows.any (fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

/-! A keyed read inside a filter has no admitted form among the four spellings measured: after a literal key,
a body reading the keyed path or the field alone, a body carrying the key, and a marked keyed read in an
unkeyed operand's filter each draw `MVK_SEMANTIC_INDEX_NOT_ALLOWED`, so no partial call reaches one. -/

private def filterModels : List (String × String) := [
  ("SFilt", include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/SFilt.json"),
  ("SFiltA", include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/SFiltA.json"),
  ("SFiltC", include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/SFiltC.json"),
  ("SFiltE", include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/SFiltE.json")]

/-- A capture's 31.3.1 model check codes per model. -/
private def kernelClasses (check : String) : Option (List (String × List String)) := do
  let checks ← ((Json.parse check).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)

/-- Lean's static classes of each model's one rule, `[]` when admitted; a refusal the Kernel has no class for keeps
its detail, so it never reads as an admission. -/
private def leanClasses (models : List (String × String)) : Option (List (String × List String)) :=
  models.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let rule ← dm.rules.head?
    pure (name, match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses)

/-- The number of models checked, whether Lean names each one's classes in the model check's order, and the
models refused. -/
private def classesAgree (check : String) (admitted : List (String × Capture)) (refused : List (String × String)) :
    Option (Nat × Bool × List String) := do
  let kernel ← kernelClasses check
  let lean ← leanClasses (admitted.map (fun entry => (entry.1, entry.2.model)) ++ refused)
  pure (kernel.length, kernel.length == lean.length && (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc,
    (kernel.filter (!·.2.isEmpty)).map (·.1))

/-- Every model has the model check's classes: the five controls admitted, the four filters refused. -/
example : classesAgree
      (include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27/model-check.json")
      remaining filterModels =
    some (9, true, ["SFilt", "SFiltA", "SFiltC", "SFiltE"]) := by
  native_decide

/-! ## Group presence below a key

The [keyed-group controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/MANIFEST.sha256)
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-keyed-groups)) read `Items` below
`Rows` keyed `"A"`, over a row whose `Items` holds a filled `N` and one whose `Items` is absent:

| Control | Mechanism | Accepted under the partial call |
|---|---|---|
| GAtl | `AtLeastOneGroupFilled` over the selected row's `Items` | wherever the call covers no filled slot of the selected row beside its key |
| GNo | `NoGroupFilled` over the selected row's `Items` | wherever a declared slot of the selected row, or its key, stays uncovered |
| GNoMiss | `NoGroupFilled` below a key selecting no row | everything but the key and list wildcards, or the group: concrete coverage of row 1 does not replace the wildcard |

`NumberOfFilledGroups` over the same keyed operand is refused `MVK_SEMANTIC_INDEX_NOT_ALLOWED`. -/

private def groups : List (String × Capture) := [
  ("GAtl",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/GAtl.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/request-GAtl.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/artifact-GAtl.json" }),
  ("GNo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/GNo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/request-GNo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/artifact-GNo.json" }),
  ("GNoMiss",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/GNoMiss.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/request-GNoMiss.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/artifact-GNoMiss.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : groups.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("GAtl", ["filled-v", "filled-k", "filled-n", "filled-cross", "emptyA-v", "emptyA-kn", "emptyA-ki", "emptyA-k",
      "emptyA-n", "emptyA-row1", "emptyA-row1first", "emptyA-row1i", "emptyA-cross", "emptyA-group"]),
    ("GNo", ["filled-v", "filled-kn", "filled-ki", "filled-k", "filled-n", "filled-row1", "filled-row1first",
      "filled-row1i", "filled-cross", "filled-group", "emptyA-v", "emptyA-k", "emptyA-n", "emptyA-row1first",
      "emptyA-cross"]),
    ("GNoMiss", ["filled-v", "filled-k", "filled-n", "filled-row1", "filled-row1first", "filled-row1i",
      "filled-cross"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row. -/
example : groups.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- Every row's partial messages agree by code, error pointer and type, and some row of each control fires. -/
example : groups.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all (fun (_, lean, kernel) => lean == kernel) && rows.any (fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

/-- Every model has the model check's classes: the three controls admitted, the keyed count refused. -/
example : classesAgree (include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/model-check.json") groups
      [("GCnt", include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27/GCnt.json")] =
    some (4, true, ["GCnt"]) := by
  native_decide

/-! The [keyed forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/MANIFEST.sha256) hold a rule true wherever its keyed read or
keyed group presence is decided, beside `ReqV` requiring `V`, so a set deciding the selection rejects every
document and one leaving it UNKNOWN accepts one
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-forcing)). Rows are named
`<document>-<set>`. -/

private def keyedForcing : List (String × Capture) := [
  ("GField",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/GField.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/request-GField.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/artifact-GField.json" }),
  ("GGroup",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/GGroup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/request-GGroup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/artifact-GGroup.json" }),
  ("GLit",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/GLit.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/request-GLit.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/artifact-GLit.json" }),
  ("GMiss",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/GMiss.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/request-GMiss.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30/artifact-GMiss.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every keyed forcing row, and exactly these rows pass. -/
example : keyedForcing.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("GField", ["none-kq", "a-kq", "b-kq", "ab-kq", "ba-kq", "bc-kq", "aEmpty-kq", "noneNoQ-kq", "abNoQ-kq"]),
    ("GGroup", ["none-v", "a-v", "b-v", "ab-v", "ba-v", "bc-v", "aEmpty-v", "none-k", "b-k", "bc-k", "none-row1", "b-row1", "ba-row1", "bc-row1"]),
    ("GLit", ["none-v", "a-v", "b-v", "ab-v", "ba-v", "bc-v", "aEmpty-v", "none-k", "a-k", "b-k", "ab-k", "ba-k", "bc-k", "aEmpty-k", "none-row1", "b-row1", "ba-row1", "bc-row1", "none-rows", "b-rows", "bc-rows"]),
    ("GMiss", ["none-v", "a-v", "b-v", "ab-v", "ba-v", "bc-v", "aEmpty-v", "none-k", "a-k", "b-k", "ab-k", "ba-k", "bc-k", "aEmpty-k", "none-row1", "b-row1", "ba-row1", "bc-row1", "none-rows", "b-rows", "bc-rows"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation rejects every keyed forcing document. -/
example : keyedForcing.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (messageFree, _) => !messageFree) := by
  native_decide

/-! The [index forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/MANIFEST.sha256) force two `Rows` rows (`Two`), each filled key
`B` (`KB`) and `V` (`ReqV`), so under a set covering the group, or both rows named as groups, the index's
generated checks reject every document: two `B` keys draw `uniqueIndex`, an empty key `mandatoryField`. Each
single removal, the index declaration's included, accepts a listed document
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-index-forcing)). -/

private def indexForcing : List (String × Capture) := [
  ("GUniq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/GUniq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/request-GUniq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/artifact-GUniq.json" }),
  ("GUniq-noIndex",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/GUniq-noIndex.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/request-GUniq-noIndex.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/artifact-GUniq-noIndex.json" }),
  ("GUniq-noKB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/GUniq-noKB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/request-GUniq-noKB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/artifact-GUniq-noKB.json" }),
  ("GUniq-noReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/GUniq-noReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/request-GUniq-noReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/artifact-GUniq-noReqV.json" }),
  ("GUniq-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/GUniq-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/request-GUniq-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30/artifact-GUniq-noTwo.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every index forcing row, and exactly these rows pass. -/
example : indexForcing.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("GUniq", []),
    ("GUniq-noIndex", ["bb-g", "empty2-g", "eb-g", "bb-rg", "empty2-rg", "eb-rg"]),
    ("GUniq-noKB", ["bc-g", "ab-g", "bc-rg", "ab-rg"]),
    ("GUniq-noReqV", ["noVb-g", "noVb-rg"]),
    ("GUniq-noTwo", ["none-g", "b-g", "none-rg", "b-rg"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Every index forcing row's partial messages agree with the Kernel's by code, error pointer and type. -/
example : indexForcing.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

end A12Kernel.Dm.PartialKeyedControlLocks
