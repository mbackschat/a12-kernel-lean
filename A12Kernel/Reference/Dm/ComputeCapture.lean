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
def lowered? (dm : DmModel) [FlatModel.Validity dm.flat] : Option (List (LoweredComputation dm.flat)) := do
  if !dm.refusals.isEmpty then none
  (lowerModelComputations dm .english).toOption

/-- A model's computations lowered and planned, and its string context prepared, once for one world: none of
them depends on the document, and making them per document dominated a many-document run
([performance programme](../../../docs/PLAN.md#performance-and-scalability)). -/
structure PlannedComputations (dm : DmModel) where
  world : World
  prepared : PreparedFlatStringContext dm.flat builtinStringPatternCompiler
  /-- `none` when the model computes nothing. -/
  plan : Option (PreparedMixedComputationPlan dm.flat builtinStringPatternCompiler)

/-- Plan the model's computations in `world`; `none` when the model is not represented. A capture's caller
passes its request's world, since the clock and zone decide `Today`, `BaseYear` bounds and zoned reads. -/
def planned? (dm : DmModel) (world : World) : Option (PlannedComputations dm) := do
  -- Check the model once for everything elaborated below (`FlatModel.Validity`). The outcome is bound
  -- before the instance so that the compiler cannot copy the check into a loop (LF229).
  let validity := dm.flat.checkValidity
  have : FlatModel.Validity dm.flat := ⟨.pure validity, rfl⟩
  let lowered ← lowered? dm
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let plan ← if lowered.isEmpty then pure none else some <$> (planLoweredComputations lowered).toOption
  pure { world, prepared, plan }

/-- The computed outcomes of `doc` and the call's formal-error channel, each sorted, under a plan made
once; `none` when the document is not represented. -/
@[no_expose] def leanOutcomesPlanned (dm : DmModel) (planned : PlannedComputations dm) (doc : Json) :
    Option (List ComputedOutcome × List ComputedMessage) := do
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let checked ← (checkDocument planned.prepared "en_US" input.data).toOption
  let some plan := planned.plan | pure ([], [])
  let (outcomes, messages) ← (runPreparedComputationsWithMessages dm planned.world planned.prepared checked
    plan).toOption
  pure (sorted outcomes, sorted messages)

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
  let planned ← planned? dm (← SampleAcceptanceCapture.requestWorld request)
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let document ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let lean ← leanOutcomesPlanned dm planned document
    if lean != (← kernelOutcomes kernelRow) then none
    pure lean.1

/-- Whether one artifact row's `compute` observation failed as a whole call; `none` when the engines
disagree or another observation faulted. -/
@[no_expose] def kernelRaised? (row : Json) : Option Bool := do
  if (row.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engine ← (← (row.getObjValAs? (Array Json) "engines").toOption)[0]?
  match engine.getObjVal? "fault" with
  | .ok fault => if (fault.getObjValAs? String "observation").toOption == some "compute" then some true else none
  | .error _ => some false

/-- Whether Lean's run of `doc` fails as a whole call, a target drawing a second diagnostic at its own
pointer, which A12's assembly of the call's findings cannot hold (spec/05 §2.7); `none` where Lean refuses
the document or its run fails otherwise. -/
@[no_expose] def leanRaises? (dm : DmModel) (planned : PlannedComputations dm) (doc : Json) : Option Bool := do
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let checked ← (checkDocument planned.prepared "en_US" input.data).toOption
  let some plan := planned.plan | pure false
  match plan.executeResult planned.world planned.prepared.patterns checked with
  | .error (.assembly _ (.duplicatePointer _)) => pure true
  | .error _ => none
  | .ok _ => pure false

/-- `agreedOutcomes` over a capture some of whose rows fail as a whole call: per request row in order, `none`
where the Kernel's `compute` observation and Lean's run both fail so, and otherwise Lean's computed outcomes,
which with the formal-error channel equal the Kernel's; `none` overall at any other row. -/
def agreedOrRaised (modelText requestText artifactText : String) :
    Option (List (Option (List ComputedOutcome))) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let planned ← planned? dm (← SampleAcceptanceCapture.requestWorld request)
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let document ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let raised ← kernelRaised? kernelRow
    if raised != (← leanRaises? dm planned document) then none
    if raised then pure none else
    let lean ← leanOutcomesPlanned dm planned document
    if lean != (← kernelOutcomes kernelRow) then none
    pure (some lean.1)

/-- Whether Lean's computed outcomes and formal-error channel equal the Kernel's on every request row. -/
def agreed (modelText requestText artifactText : String) : Bool :=
  (agreedOutcomes modelText requestText artifactText).isSome

end A12Kernel.Dm.ComputeCapture
