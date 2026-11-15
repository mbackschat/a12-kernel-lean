module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Declared custom conditions and custom field types against kernel 31.3.1

The [callback controls](../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/MANIFEST.sha256)
run Q2 sample controls over a root `P` whose host callbacks the request declares in the probe's vocabulary:
a custom condition answers a constant or whether one named cell holds a stored text, and a custom field type
checks a whole-value pattern and its length bounds. Lean reads the same declarations through
[`DeclaredCallbacks`](DeclaredCallbacks.lean), so each control's model, documents and callbacks are the
captured bytes. The [text capture](../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/MANIFEST.sha256)
adds whole-value matching and the text the validator reads, and the
[gate capture](../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/MANIFEST.sha256) the text
`Valid` and `Invalid` hand over and the gates ahead of an unregistered type.

| Control | Mechanism | Accepted |
|---|---|---|
| CcAlways | a constant true condition on every filled, required `V` | none |
| CcNever | the same rule with a constant false condition | `a` |
| CcWhen | a condition true when `Memo` holds a stored text | an absent `Memo` only; a placed empty text counts |
| CcMissing | an unregistered condition reached behind a filled `V` | none; the reached call fails its rule |
| CcEmpty, CcEmptyF | a condition on the left of `Or`, reached on an empty document | none, or the empty document when it answers false |
| CcRows | a repeatable rule reading row 2's `Label` | the rows without a second `Label` |
| CtSat | a registered type with pattern `[A-Z]{2}[0-9]` on a required `S` | `AB1` only |
| CtLenU | the type's minimum 4 beside the field's maximum 3 | none |
| CtUnreg | a field type the host does not register | none; a filled cell fails the whole full validation |
| CtInvalid | `Invalid` over a registered type | `AB` |
| CtValidMissing | `Valid` naming an unregistered type | none; the call fails its rule |
| CtWholeU | CtSat's type beside the field's minimum 4 | none, the pattern matching whole values |
| CtCrlf, CtLf | a type pattern naming CR LF or LF | the stored text that matches it unnormalized |

A removal model drops the requiredness, the rule or the field's own bound; each accepts a listed document, so
every dropped member belongs to its control's explanation. -/

namespace A12Kernel.Dm.CallbackControlLocks

open CaptureCodes

private def controls : List (String × Capture) := [
  ("CcAlways",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcAlways.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcAlways.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcAlways.json" }),
  ("CcAlways-noReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcAlways-noReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcAlways-noReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcAlways-noReqV.json" }),
  ("CcAlways-noR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcAlways-noR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcAlways-noR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcAlways-noR.json" }),
  ("CcNever",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcNever.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcNever.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcNever.json" }),
  ("CcWhen",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcWhen.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcWhen.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcWhen.json" }),
  ("CcMissing",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcMissing.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcMissing.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcMissing.json" }),
  ("CcMissing-noReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcMissing-noReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcMissing-noReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcMissing-noReqV.json" }),
  ("CcMissing-noR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcMissing-noR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcMissing-noR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcMissing-noR.json" }),
  ("CcEmpty",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcEmpty.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcEmpty.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcEmpty.json" }),
  ("CcEmpty-noR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcEmpty-noR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcEmpty-noR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcEmpty-noR.json" }),
  ("CcEmptyF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcEmptyF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcEmptyF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcEmptyF.json" }),
  ("CcRows",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CcRows.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CcRows.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CcRows.json" }),
  ("CtSat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CtSat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CtSat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CtSat.json" }),
  ("CtLenU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CtLenU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CtLenU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CtLenU.json" }),
  ("CtLenU-noReqS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CtLenU-noReqS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CtLenU-noReqS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CtLenU-noReqS.json" }),
  ("CtLenU-noFieldMax",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CtLenU-noFieldMax.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CtLenU-noFieldMax.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CtLenU-noFieldMax.json" }),
  ("CtUnreg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CtUnreg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CtUnreg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CtUnreg.json" }),
  ("CtUnreg-noReqS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CtUnreg-noReqS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CtUnreg-noReqS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CtUnreg-noReqS.json" }),
  ("CtInvalid",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CtInvalid.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CtInvalid.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CtInvalid.json" }),
  ("CtValidMissing",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CtValidMissing.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CtValidMissing.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CtValidMissing.json" }),
  ("CtValidMissing-noReqT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/CtValidMissing-noReqT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/request-CtValidMissing-noReqT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15/artifact-CtValidMissing-noReqT.json" })]

/-- Per control, the rows whose Kernel run reports no message. -/
private def accepted (c : Capture) : Option (List String) := do
  let acceptance ← SampleAcceptanceCapture.agreed c.model c.request c.artifact
  let request ← (Lean.Json.parse c.request).toOption
  let rows ← (request.getObjValAs? (Array Lean.Json) "rows").toOption
  let names ← rows.toList.mapM fun row => (row.getObjValAs? String "name").toOption
  pure ((names.zip acceptance).filterMap fun (name, (messageFree, _)) => if messageFree then some name else none)

/-- Lean's acceptance agrees with the Kernel's on every row of every control, a full validation that raised
accepting under neither relation. -/
example : controls.map (fun (name, c) => (name, accepted c)) = [
    ("CcAlways", []),
    ("CcAlways-noReqV", ["none"]),
    ("CcAlways-noR", ["a"]),
    ("CcNever", ["a"]),
    ("CcWhen", ["absent"]),
    ("CcMissing", []),
    ("CcMissing-noReqV", ["none"]),
    ("CcMissing-noR", ["a"]),
    ("CcEmpty", []),
    ("CcEmpty-noR", ["a", "none"]),
    ("CcEmptyF", ["none"]),
    ("CcRows", ["q1", "l2"]),
    ("CtSat", ["AB1"]),
    ("CtLenU", []),
    ("CtLenU-noReqS", ["none"]),
    ("CtLenU-noFieldMax", ["abcd"]),
    ("CtUnreg", []),
    ("CtUnreg-noReqS", ["none"]),
    ("CtInvalid", ["AB"]),
    ("CtValidMissing", []),
    ("CtValidMissing-noReqT", ["none"])].map fun (name, rows) => (name, some rows) := by
  native_decide

/-- Every row whose full validation returns a message set reports the Kernel's codes: the rule's own code,
a generated requirement, and the declared type's rejection naming its failed gate. The faulting rows of
`CtUnreg` have no message set to compare. -/
example : (controls.filter (!·.1.startsWith "CtUnreg")).all fun (_, c) =>
    ((rows c).map (·.all fun (_, _, k, l) => k == l)) == some true := by
  native_decide

/-- A `whenFilled` pointer names one cell: an index stands only on a repeatable level, closed by its bracket
and at least 1, an omitted one reading `[1]`, and one beyond the group's capacity still names its cell,
which the callback's view reads. Over `CcRows`, whose root `P` is not repeatable and whose `Rows` holds two. -/
example : (((controls.lookup "CcRows").map fun c => (parseModelJson c.model).bind readModel).bind
      (·.toOption)).map (fun dm => ["P/Rows[2]/Label", "P/Rows/Label", "P/Rows[3]/Label", "P[2]/Rows/Label",
        "P[1]/Rows/Label", "P/Rows[2/Label", "P/Rows[0]/Label", "P/Rows/Label[1]", "P/Missing"].map
        fun pointer => (DeclaredCallbacks.pointerCell dm.flat pointer).map (·.path)) =
    some [some [2], some [1], some [3], none, none, none, none, none, none] := by
  native_decide

/-- One run of the [text capture](../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/MANIFEST.sha256). -/
private def text : List (String × Capture) := [
  ("CtWholeU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/CtWholeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/request-CtWholeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/artifact-CtWholeU.json" }),
  ("CtWholeU-noReqS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/CtWholeU-noReqS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/request-CtWholeU-noReqS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/artifact-CtWholeU-noReqS.json" }),
  ("CtWholeU-noFieldMin",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/CtWholeU-noFieldMin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/request-CtWholeU-noFieldMin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/artifact-CtWholeU-noFieldMin.json" }),
  ("CtCrlf",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/CtCrlf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/request-CtCrlf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/artifact-CtCrlf.json" }),
  ("CtLf",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/CtLf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/request-CtLf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15/artifact-CtLf.json" })]

/-- A declared type's pattern matches the whole value, so under `CtWholeU` the field's minimum 4 leaves no
filled value, while `xAB1` would pass a substring match. The validator reads the stored text before any CR LF
normalization, and the Kernel adds no line-break finding ahead of it: `a\r\nb` meets only a CR LF pattern
and `a\nb` only an LF one. -/
example : text.map (fun (name, c) => (name, accepted c)) = [
    ("CtWholeU", []), ("CtWholeU-noReqS", ["none"]), ("CtWholeU-noFieldMin", ["AB1"]),
    ("CtCrlf", ["crlf"]), ("CtLf", ["lf"])].map (fun (name, rows) => (name, some rows)) ∧
    text.all fun (_, c) => ((rows c).map (·.all fun (_, _, k, l) => k == l)) == some true := by
  native_decide

/-- One run of the [gate capture](../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/MANIFEST.sha256). -/
private def gates : List (String × Capture) := [
  ("CtValidBr",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/CtValidBr.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/request-CtValidBr.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/artifact-CtValidBr.json" }),
  ("CtValidLf",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/CtValidLf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/request-CtValidLf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/artifact-CtValidLf.json" }),
  ("CtUnregGate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/CtUnregGate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/request-CtUnregGate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15/artifact-CtUnregGate.json" })]

/-- `Valid` and `Invalid` hand the validator a line-break String's CR LF-normalized read, unlike a Custom
field's own check: under `CtValidBr` only `a\r\r\nb` meets the CR LF pattern, and under `CtValidLf` both CR LF
and LF meet the LF one. A filled cell of an unregistered type behind a failing blank or charset gate reports
that gate's finding beside the other rule's message, and only a cell passing every gate fails the call. -/
example : gates.map (fun (name, c) => (name, accepted c)) =
    [("CtValidBr", ["crcrlf"]), ("CtValidLf", ["crlf", "lf"]), ("CtUnregGate", [])].map
      (fun (name, rows) => (name, some rows)) ∧
    (gates.filter (·.1 != "CtUnregGate")).all (fun (_, c) =>
      ((rows c).map (·.all fun (_, _, k, l) => k == l)) == some true) := by
  native_decide

/-- Per row of `c`, its Kernel codes, `none` where full validation raised, beside Lean's codes with every
unregistered type stood in as `sampleAcceptance` stands it in. -/
private def standInCodes (c : Capture) : Option (List (String × Option (List String) × List String)) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Lean.Json.parse c.request).toOption
  let artifact ← (Lean.Json.parse c.artifact).toOption
  let declared := SampleAcceptanceCapture.requestWorld request
  let unregistered : RegisteredCustomFieldValidator := fun _ _ => some { projectCode := unregisteredMarker }
  let lookup := fun name => (declared.customFieldValidator? name).getD unregistered
  let world : World := { declared with customFieldValidator? := fun name => some (lookup name) }
  let requested ← (request.getObjValAs? (Array Lean.Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Lean.Json) "rows").toOption
  let sort (codes : List String) := (codes.toArray.qsort (· < ·)).toList
  let codes := prepareCodes world dm
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    pure (name, (kernelCodes kernelRow).map sort, sort (← codes.bind (·.codes doc)))

/-- `CtUnregGate`'s gate-failing rows keep the other rule's message beside the gate's finding, as Lean
reports them, and its one faulting row is the one where Lean's stand-in validator is reached. -/
example : ((gates.lookup "CtUnregGate").bind standInCodes).map (·.map fun (name, kernel, lean) =>
      (name, match kernel with
        | some codes => codes == lean
        | none => lean.contains unregisteredMarker)) =
    some [("lead", true), ("trail", true), ("astral", true), ("plain", true), ("none", true)] := by
  native_decide

/-- One run of the [empty capture](../../../evidence/kernel-31.3.1/captures/fc9-callback-empty-2026-11-15/MANIFEST.sha256). -/
private def empty : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-empty-2026-11-15/CtUnregEmpty.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-empty-2026-11-15/request-CtUnregEmpty.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9-callback-empty-2026-11-15/artifact-CtUnregEmpty.json" }

/-- A placed empty text in a cell of an unregistered type never reaches the lookup, so it is accepted as an
absent cell is, while a filled one fails the call. -/
example : accepted empty = some ["emptyV", "absentV"] ∧
    (standInCodes empty).map (·.map fun (name, kernel, lean) =>
      (name, match kernel with
        | some codes => codes == lean
        | none => lean.contains unregisteredMarker)) =
    some [("emptyV", true), ("absentV", true), ("plainV", true)] := by
  native_decide

end A12Kernel.Dm.CallbackControlLocks
