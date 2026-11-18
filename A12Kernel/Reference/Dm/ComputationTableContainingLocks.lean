module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls reading group presence over a group that holds their target

The [containing capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/MANIFEST.sha256)
runs FC1b's `containing` controls. `QContain` has a root `Probe` holding a stored Number `X`, a fixed `Box` and
a two-slot repeatable `Rows`. Each table computes a Number target from two alternatives: a group-presence read
giving 1, then `[/Probe/X] >= 0`, giving 2, which holds on every document, every Number being bounded 0 to 9
and an empty `X` read as 0. So the target's own value shows whether its first alternative was known-true, with
no probe beside it:

| Target, in | First alternative | What it separates |
|---|---|---|
| `T`, `Box` | `GroupFilled(/Probe/Box)` | the target's own pending cell is no content; `N`, unprotected under `FieldFilled(/Probe/X)`, fills `Box` before `T` reads it; `P` and `K`, protected under `GroupFilled(/Probe/Box)`, cannot fill an empty `Box`, `K` reading `T` |
| `W`, `Probe` | `AtLeastOneGroupFilled(/Probe)` | `T`, unprotected for `Probe` through its second alternative, fills `Probe` on every document, so `W` never selects its second alternative |
| `U`, `Rows` | `GroupFilled(/Probe/Rows)` | an instantiated row is content |
| `U2`, `Rows` | `AtLeastOneGroupFilled(/Probe)` | the fixed root's presence read from a row |
| `V`, `Rows/Inner` | `GroupFilled(/Probe/Rows/Inner)` | a fixed group inside a row, filled by a stored `Q` only |
| `V2`, `Rows/Inner2` | `GroupFilled(/Probe/Rows)` | the row's presence read from a fixed group inside it |
| `F`, `Out`, declared in a two-slot repeatable `Rows2` of a stored `S` | `NumberOfFilledGroups(/Probe/Rows2*) >= 1` | a count of a group holding the declaration, not the target |
| `F2`, `Out`, declared in a fixed `Decl` of a stored `D` | `GroupFilled(/Probe/Decl)` | presence of a fixed group holding the declaration, not the target |
| `GAny` and `GNone`, `Out`, declared in `Rows2` | `AtLeastOneGroupFilled(/Probe/Rows2*)`, `NoGroupFilled(/Probe/Rows2*)` | the group-list quantifiers over a starred group holding the declaration |
| `GAll`, `GNotAll` and `GNcf`, `Out`, declared in `Decl` | `AllGroupsFilled`, `NotAllGroupsFilled` and `GroupsNotCollectivelyFilled` of `/Probe/Decl` and a fixed `/Probe/Decl2` of a stored `E` | the quantifiers that refuse a star, over fixed groups, one holding the declaration |
| `GNot`, `Out`, declared in `Decl` | `GroupNotFilled(/Probe/Decl)` | absence of a fixed group holding the declaration |

FC1b's `containing` request admits only the reads of a group not holding their table's target, here `F`, `F2`,
the `G…` targets, `QElse`'s `E` and `QElse2`'s `E` and `E3`, replayed as FC1 `tables` declares them; the reads of a group holding their
table's target wait for its `self-group` request, for which the other replays measure a candidate placement.
`QContain<t>` for `t` among `T`, `W`, `U`, `U2`, `V` and `V2` replays `t` with its computation dropped, and the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probes `<t>Guard`,
`<t>Alt<i>` and their status probes `…S`, with `<t>Copy`, a copy of `t`'s table, and its status probe `<t>TgtS`,
declared with absolute paths in a second root group `Tdg` for a nonrepeatable `t` and directly in `Rows`
otherwise. There a probe is content of no group a table reads, or is protected by its implicit row guard
([spec/09 §1.1](../../../spec/09-computations.md#11-group-derived-scheduling-dependencies)). The retained
`QContainTcur` declares `T`'s probes beside `T` in `Box`, as the replay of FC1's `tables` request does; the
Kernel refuses it with `MVK_ERROR_CALC_CYCLE`: `T`'s `Box` read retains the unconditional status probe `TAlt1S`,
which reads `TAlt1`, whose own `Box` read retains `T`, so it holds no run. The replays of `F`, `F2` and the `G…`
targets follow that request, probe fields beside the target in `Out` and probe computations in its declaration's
group, which they leave without content. `AllGroupsFilled`, `NotAllGroupsFilled` and
`GroupsNotCollectivelyFilled` refuse every starred operand
([spec/02 A.4.9](../../../spec/02-logic-and-formal-errors.md#a49-static-admission-of-group-and-field-slot-operands)), so those read fixed groups.
Two mutants separate the replay's conditions: `QContainTkept` keeps `T`'s table beside its probes, and `QSplit`
with its replay `QSplitX` adds a producer the read skips although an unconditional declaration lets it fill an
empty group.

Every row of each model agrees with the Kernel's computed outcomes and formal-error channel on both strategies.
Each replay's probes then read, document by document and row by row, the state `QContain`'s own target shows,
and its copy holds that target's value; the answers are judged by Lean alone over the replay's run. -/

namespace A12Kernel.Dm.ComputationTableContainingLocks

open Lean ComputeCapture ComputationTableControlLocks

/-- One document's outcome at `pointer`, if any. -/
def valueAt (outcomes : List ComputedOutcome) (pointer : String) : Option String :=
  (outcomes.find? (·.pointer == pointer)).map (·.outcome)

/-- Each document's outcomes below `root`, renamed below `Probe/`, as the control judge reads its probes. -/
def under (all : List (List ComputedOutcome)) (root : String) : List (List ComputedOutcome) :=
  all.map (·.filterMap fun o =>
    if o.pointer.startsWith root then some { o with pointer := "Probe/" ++ (o.pointer.drop root.length).toString }
    else none)

/-- Whether a replay's probes read, document by document, what the original target at `truth` shows: its
guard and every later alternative known-true, its first known-true exactly where the target holds 1, its status
probe reporting the target filled where it holds a value, and, for a replay that drops the target, its copy
holding the target's value. -/
def faithful (original replay : List (List ComputedOutcome)) (target truth : String) (copied : Bool)
    (alternatives : Nat := 2) : Bool :=
  original.length == replay.length && (original.zip replay).all fun (o, r) =>
    stateOf r s!"{target}Guard" == some .knownTrue &&
    stateOf r s!"{target}Alt1" == some (if valueAt o truth == some "value 1" then .knownTrue else .fallsThrough) &&
    (List.range (alternatives - 1)).all (fun i => stateOf r s!"{target}Alt{i + 2}" == some .knownTrue) &&
    (!copied || valueAt r s!"Probe/{target}Copy" == valueAt o truth) &&
    valueAt r s!"Probe/{target}TgtS" == some (if (valueAt o truth).isSome then "value 2" else "value 1")

/-- One agreeing run of `QContain` or of a target's replay. -/
private def capture : String → Option (List (List ComputedOutcome))
  | "QContain" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContain.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContain.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContain.json")
  | "T" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainT.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainT.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainT.json")
  | "W" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainW.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainW.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainW.json")
  | "U" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainU.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainU.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainU.json")
  | "U2" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainU2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainU2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainU2.json")
  | "V" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainV.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainV.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainV.json")
  | "V2" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainV2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainV2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainV2.json")
  | "F" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainF.json")
  | "F2" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainF2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainF2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainF2.json")
  | "GAny" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainGAny.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainGAny.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainGAny.json")
  | "GNone" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainGNone.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainGNone.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainGNone.json")
  | "GAll" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainGAll.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainGAll.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainGAll.json")
  | "GNotAll" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainGNotAll.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainGNotAll.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainGNotAll.json")
  | "GNcf" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainGNcf.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainGNcf.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainGNcf.json")
  | "GNot" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainGNot.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainGNot.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainGNot.json")
  | "Tkept" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContainTkept.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QContainTkept.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QContainTkept.json")
  | "Split" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QSplit.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QSplit.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QSplit.json")
  | "SplitX" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QSplitX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QSplitX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QSplitX.json")
  | "Else" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElse.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QElse.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QElse.json")
  | "ElseE" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElseE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QElseE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QElseE.json")
  | "Else2" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElse2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QElse2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QElse2.json")
  | "Else2E" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElse2E.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QElse2E.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QElse2E.json")
  | "Else2E3" => agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElse2E3.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/request-QElse2E3.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/artifact-QElse2E3.json")
  | _ => none

/-- Each fixed target with its cell in `QContain`, the root its replay's probes lie below, and whether that
replay drops the target for a copy; then the row targets with their cells relative to a row. -/
private def fixedTargets : List (String × String × String × Bool) :=
  [("T", "Probe/Box/T", "Tdg/", true), ("W", "Probe/W", "Tdg/", true),
   ("F", "Probe/Out/F", "Probe/Out/", false), ("F2", "Probe/Out/F2", "Probe/Out/", false)] ++
  ["GAny", "GNone", "GAll", "GNotAll", "GNcf", "GNot"].map fun t => (t, s!"Probe/Out/{t}", "Probe/Out/", false)
private def rowTargets : List (String × String) :=
  [("U", "Probe/U"), ("U2", "Probe/U2"), ("V", "Probe/Inner/V"), ("V2", "Probe/Inner2/V2")]

/-- The fixed targets' answers, then each row target's at `Rows` and at `Rows[2]`, and whether every replay
reads what `QContain` shows, each model run once. -/
private def containing : Option (List Answers × Bool) := do
  let original ← capture "QContain"
  let fixed ← fixedTargets.mapM fun (t, truth, root, copied) => do
    let replay := under (← capture t) root
    pure (← answersOver replay t, faithful original replay t truth copied)
  let rowRuns ← rowTargets.mapM fun (t, truth) => do pure (t, truth, ← capture t)
  let rows ← ["Rows", "Rows[2]"].mapM fun row => rowRuns.mapM fun (t, truth, run) => do
    let replay := rowOutcomes run row s!"{t}GuardS"
    let shown := rowOutcomes original row (truth.drop "Probe/".length).toString
    pure (← answersOver replay t, faithful shown replay t truth true)
  let all := fixed ++ rows.flatten
  pure (all.map (·.1), all.all (·.2))

/-- Every model agrees with the Kernel on every row, and every replay reads what `QContain` shows. `T`, `V` and the
targets in `Out` select either alternative; `W`, `U`, `U2` and `V2` never select their second, `W` because `T`
fills `Probe` on every document and the rest because an instantiated row is content. No table has a gap or
aborts. -/
example : containing == some (
    [answer true [true, true] true false false, answer true [true, false] true false false] ++
    List.replicate 8 (answer true [true, true] true false false) ++ [
    answer true [true, false] true false false, answer true [true, false] true false false,
    answer true [true, true] true false false, answer true [true, false] true false false] ++
    List.replicate 4 (answer true [true, false] true false false), true) := by
  native_decide

/-- The mutant keeping `T`'s table beside its replay reads what `QContain` shows nowhere it falls through: `T`
fills `Box` before the probe's ordinary read, so `TAlt1` is known-true on every document. -/
example : (do pure (faithful (← capture "QContain") (under (← capture "Tkept") "Tdg/") "T" "Probe/Box/T" true)) ==
    some false := by
  native_decide

/-- `QSplit`'s `Y` has a guarded declaration reading `X` and an unconditional one, so `X`'s read of `Probe`
retains no producer while `X` precedes `Y`: `X` falls through where `Probe` holds no stored content. Its
replay `QSplitX` puts `X`'s probes in `Tdg`, whose ordinary read of `Probe` waits for `Y`'s unconditional
declaration, so `XAlt1` is known-true on every document: the replay is unfaithful, which is why FC1b's
`containing` refuses such a producer. -/
example : (do pure (faithful (← capture "Split") (under (← capture "SplitX") "Tdg/") "X" "Probe/X" true)) ==
    some false := by
  native_decide

/-- `QElse`'s `E` in root `Dst` reads `GroupFilled(/Src)` of the other root, which retains `Src`'s unconditional
producer `B`, so `B` fills `Src` on every document, the root absent included, and `E` never selects its second
alternative. Its replay as FC1 `tables` declares it, probes beside `E` with its table kept, reads the same. -/
example : (do
    let replay := under (← capture "ElseE") "Dst/"
    pure (← answersOver replay "E", faithful (← capture "Else") replay "E" "Dst/E" false)) ==
    some (answer true [true, false] true false false, true) := by
  native_decide

/-- `QElse2` declares the reading root `Dst` before `Src`, so `E`, holding 1 on every document, shows its read of
`Src` waiting for `B` declared after it, not model order. `E3` reads `Src2`, which `B2` fills only beside a
stored `A2`, so it selects either alternative. Both replays, probes beside the target with its table kept, read
the same. -/
example : (do
    let original ← capture "Else2"
    let e := under (← capture "Else2E") "Dst/"
    let e3 := under (← capture "Else2E3") "Dst/"
    pure (← answersOver e "E", faithful original e "E" "Dst/E" false,
      ← answersOver e3 "E3", faithful original e3 "E3" "Dst/E3" false)) ==
    some (answer true [true, false] true false false, true, answer true [true, true] true false false, true) := by
  native_decide

end A12Kernel.Dm.ComputationTableContainingLocks
