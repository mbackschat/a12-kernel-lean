module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks
public import A12Kernel.Reference.Dm.TemporalDomainLocks
public meta import A12Kernel.Reference.Dm.TemporalDomainLocks

@[expose] public section

/-! # The computation-table controls over the target and construct classes Q3 refuses

[FC1](../../../docs/PLAN.md#q2-full-coverage-programme)'s second request widens Q3's analysis past
`QTable`'s nonrepeatable Number targets and Number arithmetic. The
[capture](../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/MANIFEST.sha256) holds four models.
`QTable2` ranges over a Number `A` (0 to 9) absent, empty and at each value, a String `S` absent, empty, `ab` and `x`,
and a repeatable `R` of two slots absent, with one blank row, one row `X` 0, one row `X` 5 and two rows
`X` 0 and 5, and the root missing. Its tables use `QTable`'s probes, each precondition's state read off a
status probe:

| Table | Reads | Answer |
|---|---|---|
| `StrRead`, `EnRead`, `BoRead` | a computed String, Enumeration and Boolean, each set only above `A` 5, against its value with `==` and `!=` | gap wherever the target is unset: neither comparison holds on an unfilled non-Number operand |
| `StrEq` | the String `S` against `ab` with `==` and `!=` | gap where `S` is unfilled, and `x` selects `!=` |
| `ExactRead`, `UpRead`, `DownRead` | `A` halved into a one-digit field and copied into whole-number targets beside a tolerance band, `Exact`, `RoundUp` and `RoundDown` | `Exact` and `RoundDown` floor and `RoundUp` ceils, so odd `A` selects the second alternative |
| `TolGap` | `QTable`'s `Gap` beside a tolerance band | `Gap`'s answers: a band changes no precondition |
| `LenRead`, `CountRead` | `Length(S)` and `NumberOfFilledFields(A, S)` against 0 | no gap: an unfilled `S` has length 0 and adds no count |
| `RowT` | `[X] > 0` and `[X] < 0` in each row of `R` | gap per row where `X` is 0 or unfilled, a blank row included |
| `Cross` | one root target computed by a declaration in the child group `G`, `[A] > 3` → 2, and by one in the root, `[A] > 0` → 1 | the combined table takes `G`'s declaration first, as the model lists `G` first, so 4 to 9 compute 2 |

`QTable3` ranges over the same `A`, and a String `S` absent, empty, `a`, `ab` and `b`:

| Table | Reads | Answer |
|---|---|---|
| `OT1` | a root declaration `[A] > 0`, listed first and named to sort last, then one in the child group `H`, `[A] > 3` | the root's is alternative 1, so the second is never selected |
| `OT2` | a declaration in the child group `K`, `[A] > 3`, listed first and named to sort last, then one in the root, `[A] > 0` | `K`'s is alternative 1: the table follows the element walk, not the names or the nesting |
| `SpRead` | `Sp`, a one-character String copying `S`, against `a` with `==` and `!=` | aborts at `ab`, a rejected attempt read as poison, a gap where `S` is unfilled, and `b` selects `!=` |

`QValue` reads a Number `N` absent, empty, 0, −1.5, 2.5 and −0.4 through `AbsValue`, `RoundDownValue`,
`RoundUpValue` and `RoundAccountingValue`, each in an operation, in preconditions against 0 and in rules against 0:
every form reads an empty `N` as 0, and a rule over an instance without content stays silent.

`QAnd` puts an unfilled String or Boolean comparison on the left of `And` and of `Or`, beside a right operand reading
`QTable`'s `Src`, poisoned at `A` 3: a left operand that does not hold, false or unfilled, leaves `And`'s right
operand unread, so its alternative falls through, and makes `Or` read it, so its scan aborts.

Every row agrees with the Kernel's computed outcomes and formal-error channel on both strategies, after
Lean stopped applying the scale gate to a banded alternative, and `QValue`'s with its validation codes; each
answer is then judged by Lean alone over the same run of the model, which each check below evaluates once. -/

namespace A12Kernel.Dm.ComputationTableClassLocks

open Lean SampleAcceptanceCapture ComputeCapture ComputationTableControlLocks

/-- The outcomes at one row of `R`, renamed to the root's spelling, for each document holding that row. -/
private def rowOutcomes (all : List (List ComputedOutcome)) (row : String) : List (List ComputedOutcome) :=
  all.filterMap fun outcomes =>
    let renamed := outcomes.filterMap fun o =>
      if o.pointer.startsWith s!"Probe/{row}/" then
        some { o with pointer := "Probe/" ++ (o.pointer.drop s!"Probe/{row}/".length).toString }
      else none
    if renamed.any (·.pointer == "Probe/RowTGuardS") then some renamed else none

private def answer (guarded : Bool) (selected : List Bool) (overlap gap aborts : Bool) : Answers :=
  { guarded, selected, overlap, gap, aborts }

/-- Only the first alternative is ever selected, and some document falls through both. -/
private def firstWithGap : Answers × Bool := (answer true [true, false] false true false, true)

/-- Both alternatives are selected and nothing falls through. -/
private def bothNoGap : Answers × Bool := (answer true [true, true] false false false, true)

/-- Both alternatives are selected, and some document falls through both. -/
private def bothWithGap : Answers × Bool := (answer true [true, true] false true false, true)

private def tables : List String :=
  ["StrRead", "EnRead", "BoRead", "StrEq", "ExactRead", "UpRead", "DownRead", "TolGap", "LenRead", "CountRead"]

/-- Whether `CrossT` holds what a scan taking `G`'s declaration (→ 2) before the root's (→ 1) yields. -/
private def crossFollowsScan (o : List ComputedOutcome) : Option Bool := do
  let first ← stateOf o "CrossAlt1"
  let second ← stateOf o "CrossAlt2"
  let target := (o.find? (·.pointer == "Probe/CrossT")).map (·.outcome)
  pure <| target == match scan [first, second] with
    | .selects 1 => some "value 2"
    | .selects 2 => some "value 1"
    | _ => none

/-- `Cross`'s answers: each declaration holds one unconditional alternative, so its guard is that
alternative's precondition and the table is guarded exactly where it selects, leaving no gap. -/
private def crossAnswers (all : List (List ComputedOutcome)) : Option Answers := do
  let states ← all.mapM fun o => do pure [← stateOf o "CrossAlt1", ← stateOf o "CrossAlt2"]
  let selected := [1, 2].map fun i => states.any (scan · == .selects i)
  pure (answer (selected.any id) selected (states.any (·.all (· == .knownTrue))) false
    (states.any (scan · == .aborts)))

/-- `QTable2`'s root tables, `RowT` in each row of `R`, and `Cross`'s answers and target, over one agreeing run. -/
private def table2 : Option (List (Answers × Bool) × List (Answers × Bool) × Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/QTable2.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/request-QTable2.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/artifact-QTable2.json")
  let root ← tables.mapM fun t => do pure (← answersOver all t, ← followsScanOver all t)
  let rows ← ["R", "R[2]"].mapM fun row =>
    do pure (← answersOver (rowOutcomes all row) "RowT", ← followsScanOver (rowOutcomes all row) "RowT")
  let cross ← all.mapM crossFollowsScan
  pure (root, rows, ← crossAnswers all, cross.all id)

/-- `QTable2.json` agrees with the Kernel on every row; each root table's answers and target follow its scan;
`RowT`'s second row only ever holds `X` 5, so it never falls through; and `Cross` takes the child group's
declaration first, both alternatives selected and overlapping. -/
example : table2 == some (
    [firstWithGap, firstWithGap, firstWithGap, bothWithGap, bothNoGap, bothNoGap, bothNoGap,
      bothWithGap, bothNoGap, bothNoGap],
    [firstWithGap, (answer true [true, false] false false false, true)],
    answer true [true, true] true false false, true) := by
  native_decide

/-- `QTable3`'s tables over one agreeing run. -/
private def table3 : Option (List (Answers × Bool)) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/QTable3.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/request-QTable3.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/artifact-QTable3.json")
  ["OT1", "OT2", "SpRead"].mapM fun t => do pure (← answersOver all t, ← followsScanOver all t)

/-- `QTable3.json` agrees with the Kernel on every row, and its answers number alternatives in the element walk:
a by-name or child-first order would select `OT1`'s second alternative, and a declaring-group-first order would
never select `OT2`'s. -/
example : table3 == some [
    (answer true [true, false] true false false, true),
    (answer true [true, true] true false false, true),
    (answer true [true, true] false true true, true)] := by
  native_decide

private def valueModel : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/QValue.json"

private def valueRequest : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/request-QValue.json"

private def valueArtifact : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/artifact-QValue.json"

/-- Per `QValue` row, its Kernel and Lean validation codes, each sorted. -/
private def valueCodes : Option (List (List String × List String)) := do
  let dm ← ((parseModelJson valueModel).bind (readModel ·)).toOption
  let request ← (Json.parse valueRequest).toOption
  let artifact ← (Json.parse valueArtifact).toOption
  let world := SampleAcceptanceCapture.requestWorld request
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let sort (codes : List String) := (codes.toArray.qsort (· < ·)).toList
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    pure (sort (← TemporalDomainLocks.kernelCodes kernelRow), sort (← TemporalDomainLocks.leanCodes world dm doc))

/-- `QValue.json` agrees with the Kernel's computed outcomes and formal-error channel on every row, and its
validation codes on each of its 8 rows: an empty field reads as 0 in every field form, and the four `== 0`
rules fire on an empty `N` only beside content. -/
example : agreed valueModel valueRequest valueArtifact &&
    (valueCodes.map fun rows => (rows.length, rows.all fun (k, l) => k == l)) == some (8, true) := by
  native_decide

/-- `QAnd.json` agrees with the Kernel's computed outcomes and formal-error channel on every row, its status probes
included, so Lean reads `And`'s and `Or`'s right operand after an unfilled left one exactly where the Kernel does. -/
example : ComputeCapture.agreed
    (include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/QAnd.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/request-QAnd.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/artifact-QAnd.json") = true := by
  native_decide

end A12Kernel.Dm.ComputationTableClassLocks
