module

public import Lean.Data.Json
public import A12Kernel.Reference.Dm.SampleAcceptanceCapture
public import A12Kernel.Reference.Dm.ComputeCapture

@[expose] public section

/-! # Comparing a retained capture's rows with the Lean document route

Lock modules that compare a `kernelProbe` capture row by row share these readers: a capture's retained
bytes, one document validated on the Lean document route, the codes Lean and the Kernel report for it,
and the per-row pairing. They live apart from every lock so that a lock importing them neither waits for
another lock's evaluation nor reruns when another lock's fixtures change.

Lean names one cause for a leading or a trailing blank where the Kernel names `fuehrendesBlank` or
`nachfolgendesBlank`; both readers fold them into `blank`, which decides no acceptance. -/

namespace A12Kernel.Dm.CaptureCodes

open Lean

/-- One captured model, request and artifact, as their retained bytes. -/
structure Capture where
  model : String
  request : String
  artifact : String

/-- One document fully validated on the Lean document route, with the String context it was checked
against; `none` where Lean refuses it. -/
def validatedDocument (world : World) (dm : DmModel) (doc : Json) :
    Option (PreparedFlatStringContext dm.flat builtinStringPatternCompiler × CheckedDocument dm.flat) := do
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let locale ← (localeKey "en_US").toOption
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let checked ← (checkDocument prepared locale input.data).toOption
  pure (prepared, ← checked.fullValidationDocument.toOption)

/-- The formal finding codes and then the message codes of the authored rules and of each computation's
generated rule for one document on the Lean document route, a blank as `blank` and a generated requirement
as its `mandatoryField` message, as `sampleAcceptance` runs full validation with the host's custom conditions `registry`. -/
@[no_expose] def leanCodes (world : World) (dm : DmModel) (doc : Json)
    (registry : CustomValidationRegistry dm.flat := {}) : Option (List String) := do
  let language ← Language.ofCode? dm.conditionLanguage
  let (prepared, validated) ← validatedDocument world dm doc
  let findings ← validated.checkedCells.flatMapM fun placement => placement.cell.findings.mapM fun finding =>
    match finding with
    | .leadingOrTrailingSpace => some "blank"
    | .required => some "mandatoryField"
    | other => other.fixedFormalErrorCode? <|>
        recomputedFormalCode dm.flat prepared.patterns placement other
  let generated ← dm.computations.mapM (·.generatedRule? language)
  let messages ← (dm.rules ++ generated).flatMapM fun rule => do
    let checkedRule ← (checkValidationRule dm language rule world).toOption
    (runValidationRule world validated checkedRule (registry := registry)).toOption
  pure (findings ++ messages.map (·.errorCode))

/-- `leanCodes` with the full index preliminary's generated `mandatoryField` and `uniqueIndex` findings
added, which `leanCodes` leaves out. -/
@[no_expose] def leanCodesWithIndex (world : World) (dm : DmModel) (doc : Json) : Option (List String) := do
  let base ← leanCodes world dm doc
  let (_, validated) ← validatedDocument world dm doc
  let preliminary ← validated.applyFullIndexPreliminary.toOption
  pure (base ++ preliminary.findings.map (·.kind.errorCode))

/-- The codes of one artifact row's first engine, both blank codes as `blank`; `none` when the engines
disagree. -/
def kernelCodes (row : Json) : Option (List String) := do
  if (row.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engine ← (row.getObjValAs? (Array Json) "engines").toOption >>= (·[0]?)
  let messages ← (engine.getObjValAs? (Array Json) "messages").toOption
  messages.toList.mapM fun message => do
    let code ← (message.getObjValAs? String "code").toOption
    pure (if code == "fuehrendesBlank" || code == "nachfolgendesBlank" then "blank" else code)

/-- Per row: its name, its one stored value's text (empty for an empty row) and its Kernel and Lean codes,
each sorted, in request order, under the custom conditions and field types the request declares. -/
def rows (w : Capture) : Option (List (String × String × List String × List String)) := do
  let dm ← ((parseModelJson w.model).bind (readModel ·)).toOption
  let request ← (Json.parse w.request).toOption
  let artifact ← (Json.parse w.artifact).toOption
  let world := SampleAcceptanceCapture.requestWorld request
  let registry ← (DeclaredCallbacks.conditions dm.flat request).toOption
  let _ ← (DeclaredCallbacks.fieldTypes request).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let .obj cells ← (doc.getObjVal? "P").toOption | none
    let text := match cells.toList with
      | [(_, .str text)] => text
      | [(_, value)] => value.compress
      | _ => ""
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let sort (codes : List String) := (codes.toArray.qsort (· < ·)).toList
    pure (name, text, sort (← kernelCodes kernelRow), sort (← leanCodes world dm doc registry))

end A12Kernel.Dm.CaptureCodes
