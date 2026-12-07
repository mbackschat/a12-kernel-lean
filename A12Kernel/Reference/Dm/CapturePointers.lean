module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.Validate
public meta import A12Kernel.Reference.Dm.Validate

@[expose] public section

/-! # Comparing a one-rule capture's firings at their error pointers

Code rows ([`CaptureCodes`](CaptureCodes.lean)) cannot tell a message at one row of a repeatable level
from the same code at another, so a lock whose claim is the error address compares `code@pointer` pairs.
It runs the model's first rule alone, so it fits captures of one rule per model. It lives apart from
`CaptureCodes` so that the many code-only locks do not import the rule-running route. -/

namespace A12Kernel.Dm.CapturePointers

open Lean CaptureCodes

/-- Per row of a one-rule capture, in request order: its firings as `code@pointer`, the Kernel's and
Lean's, both sorted; `none` where the engines disagree or Lean refuses the model or a document. -/
def pointerRows (capture : Capture) : Option (List (List String × List String)) := do
  let sorted (l : List String) : List String := (l.toArray.qsort (· < ·)).toList
  let dm ← ((parseModelJson capture.model).bind (readModel ·)).toOption
  let request ← (Json.parse capture.request).toOption
  let artifact ← (Json.parse capture.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let language ← Language.ofCode? dm.conditionLanguage
  let rule ← (checkValidationRule dm language (← dm.rules.head?) world).toOption
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    if (kernelRow.getObjValAs? Bool "enginesAgree").toOption != some true then none
    let engine ← (kernelRow.getObjValAs? (Array Json) "engines").toOption >>= (·[0]?)
    let messages ← (engine.getObjValAs? (Array Json) "messages").toOption
    let kernel ← messages.toList.mapM fun message => do
      pure s!"{← (message.getObjValAs? String "code").toOption}@{← (message.getObjValAs? String "field").toOption}"
    let input ← (readDocument dm (← (row.getObjVal? "documentInline").toOption)).toOption
    let validated ← ((checkDocument prepared "en_US" input.data).toOption >>= (·.fullValidationDocument.toOption))
    let fired ← (runValidationRule world validated rule).toOption
    pure (sorted kernel, sorted (fired.map fun message => let o := observe dm.flat message; s!"{o.code}@{o.pointer}"))

end A12Kernel.Dm.CapturePointers
