import Lean.Data.Json
import A12Kernel.Reference.Dm.TemporalDomainLocks

/-! # FC3's index controls

The [index-control capture](../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/MANIFEST.sha256) holds four controls and the single-removal models of the
two contradictory ones. `IUnique` asks two rows of a group indexed by a one-value Enumeration, so only
the uniqueness check refuses every document; `IMand` asks one row and forbids its index to be filled,
so only the generated mandatory check refuses the empty one. Each removal of a rule or of the index
declaration accepts a document, so `{Two, index R}` and `{One, KFill, index R}` are their irreducible
explanations. `INonRep` nominates an index in a non-repeatable group inside a repeatable one: two outer
rows sharing a key are accepted, since such a nomination arms no uniqueness check. `IRead` asks two
keyed reads that only a correct key lookup satisfies together, and `IKey` reads through an empty key
beside other content.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexSampleControlLocks

open Lean TemporalDomainLocks

private def captures : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IUnique.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IUnique.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IUnique.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IUnique-noTwo.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IUnique-noTwo.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IUnique-noTwo.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IUnique-noIndex.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IUnique-noIndex.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IUnique-noIndex.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IMand.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IMand.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IMand.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IMand-noOne.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IMand-noOne.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IMand-noOne.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IMand-noKFill.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IMand-noKFill.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IMand-noKFill.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IMand-noIndex.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IMand-noIndex.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IMand-noIndex.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/INonRep.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-INonRep.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-INonRep.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IRead.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IRead.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IRead.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IKey.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IKey.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IKey.json" }]

/-- The formal findings, the full index preliminary's findings and the authored rules' messages. -/
private def codes (world : World) (dm : DmModel) (doc : Json) : Option (List String) := do
  let base ← leanCodes world dm doc
  let input ← (readDocument dm doc).toOption
  let locale ← (localeKey "en_US").toOption
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let checked ← (checkDocument prepared locale input.data).toOption
  let validated ← checked.fullValidationDocument.toOption
  let preliminary ← validated.applyFullIndexPreliminary.toOption
  pure (base ++ preliminary.findings.map (·.kind.errorCode))

/-- Per row: its name and its sorted Kernel and Lean codes. -/
private def codeRows (c : Capture) : Option (List (String × List String × List String)) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let artifact ← (Json.parse c.artifact).toOption
  let world := SampleAcceptanceCapture.requestWorld request
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let sort (l : List String) := (l.toArray.qsort (· < ·)).toList
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    pure (name, sort (← kernelCodes kernelRow), sort (← codes world dm doc))

private def allRows : Option (List (List (String × List String × List String))) := captures.mapM codeRows

/-- Every row's codes agree, and so does its acceptance under both relations. -/
example : (allRows.map fun ws => (ws.map List.length, ws.all (·.all fun (_, k, l) => k == l))) =
    some ([4, 2, 1, 3, 2, 1, 1, 3, 7, 4], true) := by
  native_decide

example : captures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The codes of the named rows of the capture at `index`. -/
private def pick (index : Nat) (names : List String) : Option (List (List String)) := do
  let rs ← (← allRows)[index]?
  names.mapM fun name => do
    let (_, codes, _) ← rs.find? (·.1 == name)
    pure codes

/-- `IUnique` refuses the duplicate by uniqueness and one row by its count rule, and each removal accepts;
`IMand` refuses a filled key by its rule and an empty one by the generated mandatory check, and each
removal accepts; `INonRep` accepts two outer rows sharing a key. -/
example : [pick 0 ["dup", "one"], pick 1 ["one"], pick 2 ["dup"], pick 3 ["filledK", "emptyK"], pick 4 ["none"],
      pick 5 ["filledK"], pick 6 ["emptyK"], pick 7 ["sameKey", "emptyK"]] =
    [some [["uniqueIndex", "uniqueIndex"], ["Two"]], some [[]], some [[]], some [["KFill"], ["mandatoryField"]],
      some [[]], some [[]], some [[]], some [[], ["mandatoryField"]]] := by
  native_decide

/-- A keyed read selects its key's row whatever the row order, and reading the first row instead fails
`ReadB`. An unmatched key, and an empty key beside other content, read the Number target's empty value 0;
a duplicated key compromises the column. -/
example : [pick 8 ["witness", "swapped", "firstOnly", "noMatch", "dupKey"], pick 9 ["wOnly", "wRow", "wMatch"]] =
    [some [[], [], ["ReadB"], ["ReadQ", "ZeroQ"], ["uniqueIndex", "uniqueIndex"]],
      some [["ReadQ", "ZeroQ"], ["ReadQ", "ZeroQ"], []]] := by
  native_decide

/-! ## Keyed reads in each consumer family

The [keyed-runtime capture](../../../evidence/kernel-31.3.1/captures/fc3-keyed-runtime-2026-11-14/MANIFEST.sha256) reads a keyed field through a sum, a shift, `Length`,
the Date and Time extractors, the DateTime split, the range start, `FieldNotFilled` and a bracketed read,
under a match, a key no row carries, and each over a column a duplicate or an empty index compromises. -/

private def keyedRuntime : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-keyed-runtime-2026-11-14/KR.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-keyed-runtime-2026-11-14/request-KR.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-keyed-runtime-2026-11-14/artifact-KR.json" }

/-- A matched key reads its row whatever compromises the column elsewhere; a key no row carries reads the
empty target over a clean column, so the presence rules fire on Time, DateTime and DateRange targets, and is
UNKNOWN over a compromised column, as is a duplicated selected key. -/
example : (codeRows keyedRuntime).map (·.map fun (n, k, l) => (n, k == l, k.length)) =
    some [("match", true, 8), ("noMatch", true, 3), ("dupMatch", true, 10), ("dupNoMatch", true, 2),
      ("emptyKeyMatch", true, 9), ("emptyKeyNoMatch", true, 1), ("dupSelected", true, 2)] := by
  native_decide

end A12Kernel.Dm.IndexSampleControlLocks
