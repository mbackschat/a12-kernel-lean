module

public import Lean.Data.Json
public import A12Kernel.Reference.Dm.SampleAcceptanceCapture
public import A12Kernel.Reference.Dm.ComputeMessages

@[expose] public section

/-! # Comparing a model's computations with a retained `compute` capture

A `:adapter:kernelProbe` request observing `compute` retains per row the Kernel's computed outcomes and
its formal-error channel. These readers put Lean's run of the model's computations and the Kernel's row
into one spelling, `ComputedOutcome` and `ComputedMessage` sorted, so a lock compares whole rows. The
Kernel reports a poisoned target and a cleanly unselected one alike, by its absence from the outcomes, and
so does this spelling; a lock that needs the difference reads it off probe computations. -/

namespace A12Kernel.Dm.ComputeCapture

open Lean

/-- The world of a document run outside a capture: the epoch clock and no model-zone rules. -/
def fixedWorld : World := { now := { epochMillis := 0 } }

private def sorted [Ord α] (entries : List α) : List α := entries.mergeSort (compare · · != Ordering.gt)

/-- The model's computations lowered once, for running many documents; `none` when the model is not
represented. -/
def lowered? (dm : DmModel) : Option (List (LoweredComputation dm.flat)) := do
  if !dm.refusals.isEmpty then none
  (lowerModelComputations dm .english).toOption

/-- The computed outcomes of `doc` under already lowered computations and the call's formal-error channel,
each sorted, in `world`; `none` when the document is not represented. -/
@[no_expose] def leanOutcomesLowered (dm : DmModel) (lowered : List (LoweredComputation dm.flat)) (doc : Json)
    (world : World := fixedWorld) : Option (List ComputedOutcome × List ComputedMessage) := do
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let checked ← (checkDocument prepared "en_US" input.data).toOption
  let (outcomes, messages) ← (runLoweredComputationsWithMessages dm world prepared checked lowered).toOption
  pure (sorted outcomes, sorted messages)

/-- The computed outcomes of `doc` and the call's formal-error channel, each sorted; `none` when the model
or document is not represented. -/
def leanOutcomes (dm : DmModel) (doc : Json) : Option (List ComputedOutcome × List ComputedMessage) := do
  leanOutcomesLowered dm (← lowered? dm) doc

/-- One artifact row's computed outcomes in `ComputedOutcome`'s spelling and its formal-error channel by
pointer and code, each sorted; `none` when the engines disagree. -/
@[no_expose] def kernelOutcomes (row : Json) : Option (List ComputedOutcome × List ComputedMessage) := do
  if (row.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engines ← (row.getObjValAs? (Array Json) "engines").toOption
  let engine ← engines[0]?
  let computations ← (engine.getObjVal? "computations").toOption
  let formal ← (computations.getObjValAs? (Array Json) "formalErrorsInOperands").toOption
  let channel ← formal.toList.mapM fun entry => do
    pure ({ pointer := ← (entry.getObjValAs? String "field").toOption
            code := ← (entry.getObjValAs? String "code").toOption } : ComputedMessage)
  let outcomes ← (computations.getObjValAs? (Array Json) "outcomes").toOption
  let spelled ← outcomes.toList.mapM fun outcome => do
    let pointer ← (outcome.getObjValAs? String "field").toOption
    let cleared ← (outcome.getObjValAs? Bool "cleared").toOption
    let errored ← (outcome.getObjValAs? Bool "errored").toOption
    let value := (outcome.getObjValAs? String "value").toOption.getD ""
    pure ({ pointer, outcome := if cleared then "cleared" else if errored then s!"errored {value}"
      else s!"value {value}" } : ComputedOutcome)
  pure (sorted spelled, sorted channel)

/-- Lean's computed outcomes per request row, in request order, when they and the formal-error channel equal
the Kernel's on every row, and `none` otherwise. Lean runs in the request's world, its clock and the model
zone's rules, as the Kernel's run did. A lock judging answers over these outcomes reuses this one run of the
model rather than running it again per check, which dominates such a module's build. -/
def agreedOutcomes (modelText requestText artifactText : String) : Option (List (List ComputedOutcome)) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let lowered ← lowered? dm
  let world := SampleAcceptanceCapture.requestWorld request
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let document ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let lean ← leanOutcomesLowered dm lowered document world
    if lean != (← kernelOutcomes kernelRow) then none
    pure lean.1

/-- Whether Lean's computed outcomes and formal-error channel equal the Kernel's on every request row. -/
def agreed (modelText requestText artifactText : String) : Bool :=
  (agreedOutcomes modelText requestText artifactText).isSome

end A12Kernel.Dm.ComputeCapture
