module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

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

open CaptureCodes Lean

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

/-- The rows whose partial call reports no message, or `none` when a row is undecided or Lean disagrees. -/
private def acceptedPartial (c : Capture) : Option (List String) := do
  let acceptance ← SampleAcceptanceCapture.agreedPartial c.model c.request c.artifact
  let request ← (Json.parse c.request).toOption
  let rows ← (request.getObjValAs? (Array Json) "rows").toOption
  let names ← rows.toList.mapM fun row => (row.getObjValAs? String "name").toOption
  pure ((names.zip acceptance).filterMap fun (name, (messageFree, _)) => if messageFree then some name else none)

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c)) = [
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

/-- A Kernel field pointer's repeatable rows under `model`, `P/S/I[2]/K` naming `[1, 2]` where `S` and `I` repeat:
each segment above the field whose path is a repeatable group's, its index or 1; `none` for an unreadable index. -/
private def pointerRows (model : FlatModel) (field : String) : Option (List Nat) := do
  let segments := field.splitOn "/"
  let groups := (List.range (segments.length - 1)).map fun count => segments.take (count + 1)
  groups.filterMapM fun prefixSegments => do
    let names := prefixSegments.map fun segment => (segment.splitOn "[").headD segment
    if model.repeatableGroups.any (·.path == names) then
      match (prefixSegments.getLastD "").splitOn "[" with
      | [_, index] => some <$> (index.dropRight 1).toNat?
      | _ => pure (some 1)
    else pure none

private def sortFindings (findings : List (String × List Nat)) : List (String × List Nat) :=
  findings.mergeSort fun a b => compare (toString (repr a)) (toString (repr b)) != .gt

/-- Per request row its name, and the generated `mandatoryField` and `uniqueIndex` findings of its partial call as
code and repeatable rows, Lean's from its partial preliminary's index findings and requirements and the
Kernel's from its partial messages, each row matched by name; `none` when a byte set does not read or a document
is refused. -/
private def indexFindings (c : Capture) :
    Option (List (String × List (String × List Nat) × List (String × List Nat))) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let artifact ← (Json.parse c.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let rows ← (request.getObjValAs? (List Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (List Json) "rows").toOption
  rows.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let kernel ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let document ← (row.getObjVal? "documentInline").toOption
    let relevant ← SampleAcceptanceCapture.relevantSet row
    let input ← (readDocument dm document).toOption
    if !input.refusals.isEmpty then none
    let checked ← (checkDocument prepared "en_US" input.data).toOption
    let preliminary ← (checked.applyPartialGeneratedPreliminary relevant).toOption
    let lean := (preliminary.index.findings.map (fun (finding : IndexPreliminaryFinding) =>
      (match finding.kind with | .mandatory => "mandatoryField" | .unique => "uniqueIndex",
        finding.address.path)) ++
      (RequiredEvaluation.mandatoryAddresses preliminary.required).map fun (address : CellAddr) =>
        ("mandatoryField", address.path)).eraseDups
    let engines ← (kernel.getObjValAs? (List Json) "engines").toOption
    let messages ← (engines.head?.bind fun engine => (engine.getObjValAs? (List Json) "partialMessages").toOption)
    let generated := messages.filter fun message =>
      ["mandatoryField", "uniqueIndex"].contains ((message.getObjValAs? String "code").toOption.getD "")
    let kernelFindings ← generated.mapM fun message => do
      let field ← (message.getObjValAs? String "field").toOption
      pure ((← (message.getObjValAs? String "code").toOption), ← pointerRows dm.flat field)
    pure (name, sortFindings lean, sortFindings kernelFindings)

/-- On every row of every index control Lean's generated findings name the Kernel's codes at the Kernel's rows.
Under a repeatable S-value one key named alone, or beside content in its own row, draws nothing, a field of the
other row or a wildcard draws the named key's requirement, and every key covered draws both rows'; without one,
below a repeatable parent, one key named alone draws its own, and a duplicate draws only beside its covered
partner; a non-repeatable S-value key draws nothing, and an explicitly required one its requirement where covered. -/
example : ["DRoot", "DRootMand", "DRep", "DNest", "DRepGate", "DRepRows", "DNestRep", "DRootNF", "DRepNF", "DRep3",
    "DNestS"].all
    fun name => ((controls.lookup name).bind indexFindings).any fun rows =>
      !rows.isEmpty && rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

/-- The comparison is not vacuous: the Kernel's generated findings appear on some row of each control drawing
any, so the agreement above holds over present findings, not only over silence. -/
example : ["DRootMand", "DRep", "DRepGate", "DRepRows", "DNestRep", "DRepNF", "DRep3", "DNestS"].all fun name =>
    ((controls.lookup name).bind indexFindings).any (·.any fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

end A12Kernel.Dm.PartialKeyedControlLocks
