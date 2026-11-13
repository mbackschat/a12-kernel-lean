import Lean.Data.Json
import A12Kernel.Reference.Dm.SampleAcceptanceCapture
import A12Kernel.Reference.Dm.ComputeMessages

/-! # The computation-table controls (Q3) against retained Kernel rows

[Q3](../../../docs/PLAN.md#q2-preparation-checklist) asks five questions of the table that computes one
target, over documents: whether a common precondition of it can hold at all; whether each alternative is
ever selected, an alternative known-true only where an earlier one is being shadowed; whether two of its
alternatives can both be known-true (an overlap, which selection resolves for the earlier one); whether a
common precondition can hold while every alternative falls through (a gap, which leaves the target without
a value); and whether its scan can abort on a poisoned read. Selection is
[spec/09 §5.3](../../../spec/09-computations.md#53-selection-across-alternatives-and-declarations): the
declarations for one target form one combined table, each distributing its common precondition into its
alternatives; alternatives are scanned top to bottom; a known-true precondition selects, a false or
UNKNOWN one falls through, and a poisoned read aborts the scan
([§3.2](../../../spec/09-computations.md#32-an-invalidity-clear-poisons)).

The [capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13/MANIFEST.sha256) holds one
model, `QTable`, over every cell state of its inputs: the bounded Number `A` (0 to 9, scale 0) absent,
empty and at each value, crossed with the Boolean `B` absent, empty, `true` and `false`, and the root
missing. The computed Number `Src` is `RoundAccounting(0 / {[A] - 3}, 0)`, 0 except at `A` 3, where its
division by zero poisons it. Each table `X` computes `XT`. Beside it, the probe `XGuard` computes 1 under
some declaration's common precondition, by one sole unconditional alternative per declaration, and each
probe `XAlt<i>` computes 1 under alternative `i`'s distributed precondition, numbered across declarations.
Each probe `P` has a status probe `PS` computing `[P] + 1`: 2 when `P` computed 1, 1 when `P` fell through
cleanly and read as empty, and no value when `P` was poisoned. So each precondition's state at a document,
known-true, falling through or poisoned, is observable as a computed value.

| Table | Common precondition | Alternatives | Answer |
|---|---|---|---|
| `Disabled` | `[A] > 9` | `[A] > 1` → 1, `[A] > 2` → 2 | never guarded |
| `Gap` | `[A] > 0` | `[A] < 3` → 1, `[A] > 5` → 2 | gap at 3 to 5 |
| `Overlap` | `[A] > 0` | `[A] > 0` → 1, `[A] > 4` → 2 | overlap from 5, where the first selects, so the second is never selected |
| `Unknown` | none | `[B] == True` → 1, `[B] == False` → 2 | gap where `B` is unfilled, the root missing included |
| `Split` | `[A] > 0`, then `[A] > 3` | `[A] < 5` → 1, then `[A] > 3` → 2 | overlap at 4, where the first selects; no gap |
| `PoisonRead` | `[A] > 0` | `[Src] > 100` → 1, `[A] > 0` → 2 | aborts at 3, leaving no value though the second holds; the first is never selected |
| `Short` | none | `[A] > 5 And [Src] > 100` → 1, `[A] > 0` → 2 | no abort: up to 5 the `And` never reads `Src`; gap where `A` is not positive; the first is never selected |
| `Joined` | `[A] > 5` | `[Src] > 100` → 1, `[A] > 5` → 2 | no abort: the common precondition is read first, so up to 5 `Src` is never read; the first is never selected |
| `EmptyZero` | none | `[A] < 3` → 1, `[A] >= 3` → 2 | no gap: an unfilled `A`, the root missing included, reads as 0 and selects the first |
| `PoisonDirect` | `[A] > 0` | `0 / {[A] - 3} > 100` → 1, `[A] > 0` → 2 | the division in the precondition falls through at 3, so the second selects |

`Unknown`'s gap is UNKNOWN falling through, not a false precondition: no Boolean value leaves both
alternatives false. `EmptyZero` separates computation's empty
account from validation's: a Number comparison in a precondition reads a clean empty field as 0
([spec/09 §2](../../../spec/09-computations.md#2-separate-operations-and-the-three-outcomes)), so an
encoding that reads it UNKNOWN reports a gap the table never has. `Split` separates the combined table from its declarations: its first declaration alone
leaves 5 to 9 unselected under its guard, a gap the target never has. `PoisonRead` separates an abort from
a fall-through, `Short` short-circuiting from eager evaluation, `Joined` a common precondition read before
the alternative's own from the reverse order, and `PoisonDirect` a poisoned operand read from a division by zero the precondition's own
comparison reaches, which does not hold there
([spec/09 §2](../../../spec/09-computations.md#2-separate-operations-and-the-three-outcomes)).
Every answer depends only on the listed cell classes, since `A`'s bounds make every other filled value a
formal finding. The rows agree with the Kernel's computed outcomes and formal-error channel on both
strategies, and each table's answers are then judged by Lean alone. -/

namespace A12Kernel.Dm.ComputationTableControlLocks

open Lean SampleAcceptanceCapture

private def world : World := { now := { epochMillis := 0 } }

private def sorted [Ord α] (entries : List α) : List α := entries.mergeSort (compare · · != Ordering.gt)

/-- The computed outcomes of `doc` and the call's formal-error channel, each sorted; `none` when the model
or document is not represented. -/
def leanOutcomes (dm : DmModel) (doc : Json) : Option (List ComputedOutcome × List ComputedMessage) := do
  if !dm.refusals.isEmpty then none
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let checked ← (checkDocument prepared "en_US" input.data).toOption
  let (outcomes, messages) ← (runModelComputationsWithMessages dm .english world prepared checked).toOption
  pure (sorted outcomes, sorted messages)

/-- One artifact row's computed outcomes in `ComputedOutcome`'s spelling and its formal-error channel by
pointer and code, each sorted; `none` when the engines disagree. -/
def kernelOutcomes (row : Json) : Option (List ComputedOutcome × List ComputedMessage) := do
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

/-- Whether Lean's computed outcomes and formal-error channel equal the Kernel's on every request row. -/
def agreed (modelText requestText artifactText : String) : Bool := Option.isSome do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  requested.toList.forM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let document ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    if (← leanOutcomes dm document) != (← kernelOutcomes kernelRow) then none

/-- A precondition's state at one document, read off its probe's status probe. -/
inductive PreconditionState where
  | knownTrue
  | fallsThrough
  | poisoned
  deriving BEq, Repr

/-- What a table's scan does at one document. -/
inductive ScanResult where
  | selects (alternative : Nat)
  | aborts
  | noSelection
  deriving BEq, Repr

private def computedValue (outcomes : List ComputedOutcome) (field : String) : Option String :=
  (outcomes.find? (·.pointer == s!"Probe/{field}")).map (·.outcome)

/-- The state of the precondition the probe `field` computes under; `none` for a status no probe yields. -/
private def stateOf (outcomes : List ComputedOutcome) (field : String) : Option PreconditionState :=
  match computedValue outcomes s!"{field}S" with
  | some "value 2" => some .knownTrue
  | some "value 1" => some .fallsThrough
  | none => some .poisoned
  | some _ => none

/-- Top-to-bottom selection over the alternatives' states: the first that is not falling through decides. -/
def scan (states : List PreconditionState) : ScanResult :=
  match states.zipIdx.find? (·.1 != .fallsThrough) with
  | some (.knownTrue, i) => .selects (i + 1)
  | some (_, _) => .aborts
  | none => .noSelection

/-- One document's guard state and alternative states for `table`'s two alternatives. -/
private def statesAt (outcomes : List ComputedOutcome) (table : String) :
    Option (PreconditionState × List PreconditionState) := do
  pure (← stateOf outcomes s!"{table}Guard", ← [1, 2].mapM fun i => stateOf outcomes s!"{table}Alt{i}")

/-- A table's answers over the listed documents, judged by Lean alone. -/
structure Answers where
  /-- Some document's scan of the declarations' common preconditions in table order, an absent one
  being true, reaches a known-true one before any poisoned read: the `XGuard` probe's own scan. -/
  guarded : Bool
  /-- Per alternative, in table order: some document's scan selects it. -/
  selected : List Bool
  /-- Some document makes both alternatives known-true. -/
  overlap : Bool
  /-- Some document is guarded while every alternative falls through cleanly, no poisoned read reached. -/
  gap : Bool
  /-- Some document's scan aborts. -/
  aborts : Bool
  deriving BEq, Repr

/-- `table`'s answers over the documents' computed outcomes; `none` when a probe reports a status no
probe yields. -/
def answersOver (outcomes : List (List ComputedOutcome)) (table : String) : Option Answers := do
  let states ← outcomes.mapM (statesAt · table)
  pure {
    guarded := states.any (·.1 == .knownTrue)
    selected := [1, 2].map fun i => states.any (scan ·.2 == .selects i)
    overlap := states.any (·.2.all (· == .knownTrue))
    gap := states.any fun (guard, alternatives) => guard == .knownTrue && scan alternatives == .noSelection
    aborts := states.any (scan ·.2 == .aborts) }

/-- Whether each document's table target holds the scan's selected operation, the alternative's number in
these controls, and no value when the scan aborts or selects nothing. -/
def followsScanOver (outcomes : List (List ComputedOutcome)) (table : String) : Option Bool := do
  let checks ← outcomes.mapM fun outcomes => do
    let (_, alternatives) ← statesAt outcomes table
    pure <| computedValue outcomes s!"{table}T" == match scan alternatives with
      | .selects i => some s!"value {i}"
      | _ => none
  pure (checks.all id)

/-- Each table's answers and whether its target follows its scan on every request document, judged by Lean
alone; every document is computed once. -/
def judged (modelText requestText : String) (tables : List String) : Option (List (Answers × Bool)) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let documents ← requestDocuments requestText
  let outcomes ← documents.mapM fun doc => (·.1) <$> leanOutcomes dm doc
  tables.mapM fun table => do pure (← answersOver outcomes table, ← followsScanOver outcomes table)

private def capturedModel : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13/QTable.json"

private def capturedRequest : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13/request-QTable.json"

private def tables : List String :=
  ["Disabled", "Gap", "Overlap", "Unknown", "Split", "PoisonRead", "Short", "Joined", "EmptyZero",
    "PoisonDirect"]

/-- `QTable.json` agrees with the Kernel's computed outcomes and formal-error channel on every row. -/
example : agreed capturedModel capturedRequest
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13/artifact-QTable.json") = true := by
  native_decide

private def answer (guarded : Bool) (selected : List Bool) (overlap gap aborts : Bool) : Answers :=
  { guarded, selected, overlap, gap, aborts }

/-- Each table's answers, judged by Lean alone over the listed documents, and its target following the scan
its probes report on every one of them. -/
example : judged capturedModel capturedRequest tables == some ([
    answer false [false, false] false false false,
    answer true [true, true] false true false,
    answer true [true, false] true false false,
    answer true [true, true] false true false,
    answer true [true, true] true false false,
    answer true [false, true] false false true,
    answer true [false, true] false true false,
    answer true [false, true] false false false,
    answer true [true, true] false false false,
    answer true [false, true] false false false].map (·, true)) := by
  native_decide

end A12Kernel.Dm.ComputationTableControlLocks
