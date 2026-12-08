module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks
public import A12Kernel.Reference.Dm.ComputationCheck
public meta import A12Kernel.Reference.Dm.ComputationCheck
public import A12Kernel.Reference.Dm.CheckOnlyClasses
public meta import A12Kernel.Reference.Dm.CheckOnlyClasses

@[expose] public section

/-! # Keyed, nominated and nested computation tables

The [capture](../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/MANIFEST.sha256) runs the
tables FC1b's keyed-tables request needs, each in the [control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s
probe scheme, a guard probe and one probe per alternative, each with its status probe
([checkpoint](../../../docs/sources/fc1b-computation-table-probes.md#src-fc1b-keyed-tables)):

| Model | Tables |
|---|---|
| `QKey` | root tables over a two-slot `R` nominated by a String `K`, read by the key `"a"`: a gap, an empty read, a poisoned computed `Src`, presence, a String comparison and a keyed operand |
| `QNest` | tables in a two-slot `I` inside an unindexed two-slot `O`, reading `O`'s `X` and poisoned `Src`, and a table in `O` summing its own `I` rows |
| `QNestKey` | tables in `O` reading `I`'s row keyed `"a"`, `I` nominating `IK` |
| `QKeyField`, `QKeyNum`, `QKeyEnum`, `QKeyGroup`, `QKeyRoot` | a field-valued key, a Number key read as `"05"`, an Enumeration key, keyed group and starred operands below the key, and a repeatable root's key |
| `QKeySelf`, `QNestSelf` | a first alternative that only a positional reading of the key, or a key searched below another row of `O`, could select |

The layouts `LRoot`, `LDepth`, `LDepthFix`, `LNest`, `LSib`, `LDate` and `LSpell` place a nomination, beside a field
computed from a referenced one, at each layout the index profiles admit, and each holds an empty key, an
unreferenced filled field beside one, an empty row and a duplicate. `QKeyU` is a contradiction only a keyed
computation's no-match explains: `TComp` computes `T` as `[R/Y For "a"]`, `T5` asks `T` to be 5, and `NoY5` forbids
`Y` 5 in every row, so a document without the key reads 0. Its index removal draws `MVK_NO_INDEX_FIELD` from the
computation. Lean needed no change: every row's validation codes, acceptance, computed outcomes and compute-call
formal-error channel agree with the Kernel's on both strategies. -/

namespace A12Kernel.Dm.ComputationTableKeyedLocks

open Lean CaptureCodes ComputeCapture ComputationTableControlLocks

private def tables : List (String × Capture) := [
  ("QKey",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKey.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKey.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKey.json" }),
  ("QNest",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QNest.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QNest.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QNest.json" }),
  ("QNestKey",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QNestKey.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QNestKey.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QNestKey.json" }),
  ("QKeyField",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyField.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeyField.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeyField.json" }),
  ("QKeyNum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeyNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeyNum.json" }),
  ("QKeyEnum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyEnum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeyEnum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeyEnum.json" }),
  ("QKeyGroup",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyGroup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeyGroup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeyGroup.json" }),
  ("QKeyRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeyRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeyRoot.json" }),
  ("QKeySelf",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeySelf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeySelf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeySelf.json" }),
  ("QNestSelf",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QNestSelf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QNestSelf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QNestSelf.json" })]

private def layouts : List (String × Capture) := [
  ("LRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/LRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-LRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-LRoot.json" }),
  ("LDepth",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/LDepth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-LDepth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-LDepth.json" }),
  ("LDepthFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/LDepthFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-LDepthFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-LDepthFix.json" }),
  ("LNest",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/LNest.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-LNest.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-LNest.json" }),
  ("LSib",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/LSib.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-LSib.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-LSib.json" }),
  ("LDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/LDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-LDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-LDate.json" }),
  ("LSpell",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/LSpell.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-LSpell.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-LSpell.json" })]

private def controls : List (String × Capture) := [
  ("QKeyU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeyU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeyU.json" }),
  ("QKeyU-without-TComp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyU-without-TComp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeyU-without-TComp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeyU-without-TComp.json" }),
  ("QKeyU-without-T5",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyU-without-T5.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeyU-without-T5.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeyU-without-T5.json" }),
  ("QKeyU-without-NoY5",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyU-without-NoY5.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/request-QKeyU-without-NoY5.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/artifact-QKeyU-without-NoY5.json" })]

/-- Lean's validation codes and acceptance equal the Kernel's on every row. -/
example : (tables ++ layouts ++ controls).all fun (_, c) =>
    (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) &&
      (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- Lean's computed outcomes and formal-error channel equal the Kernel's on every layout and control row; the
tables' rows are compared once, below, where their answers are judged. -/
example : (layouts ++ controls).all fun (_, c) => agreed c.model c.request c.artifact := by
  native_decide

/-- The outcomes of `name`'s documents, once, when Lean agrees with the Kernel on every row. -/
private def outcomesOf (name : String) : Option (List (List ComputedOutcome)) := do
  let c ← tables.lookup name
  agreedOutcomes c.model c.request c.artifact

/-- The outcomes at each named row of a repeatable group, pooled, each renamed to the root's spelling. -/
private def pooled (all : List (List ComputedOutcome)) (rows : List String) (marker : String) :
    List (List ComputedOutcome) :=
  rows.flatMap (rowOutcomes all · marker)

private def valueAt (outcomes : List ComputedOutcome) (field : String) : Option String :=
  (outcomes.find? (·.pointer == s!"Probe/{field}")).map (·.outcome)

/-- The outcomes outside `R`, a root table's own. -/
private def rootSide (outcomes : List ComputedOutcome) : List ComputedOutcome :=
  outcomes.filter (!·.pointer.startsWith "Probe/R")

/-- `QKey`'s, `QNest`'s and `QNestKey`'s tables' answers, each pooled over every row it computes at, and the
separating values: `QKey`'s root tables read alike wherever the keyed row sits (`ba.y7` as `a.y7`, `ba.y3` as
`a.y3`) and wherever no row carries the key (`b.y2`, `noR` and `noRoot` as `a.yNone`, whose keyed row holds no `Y`
or `L`), `KOpT` reading 8 at `a.y7` and 2 at `a.yNone`; `QNest`'s `NMixT` reads 1 below `O`'s first row and 2 below
its second in `two.x1x5`, `NPoisonT` aborts below `O`'s first row only in `two.x3x1`, and `NSumT` sums its own row's
`I` (2 at `x1.y4-5`, 1 with no `I` row); `QNestKey`'s `NKGapT` finds no key below `O`'s first row and 2 below its
second in `split`, a gap at `b7a4`, where the key's row is the second, and 1 and 2 in `both`. -/
private def nestedAndKeyed : Option (List Answers × List Bool) := do
  let key ← outcomesOf "QKey"
  let nest ← outcomesOf "QNest"
  let nestKey ← outcomesOf "QNestKey"
  let inner := ["O/I", "O/I[2]", "O[2]/I", "O[2]/I[2]"]
  let answers ← [("KGap", key), ("KEmpty", key), ("KPoison", key), ("KFill", key), ("KStr", key), ("KOp", key),
      ("NOut", pooled nest inner "NOutGuardS"), ("NPoison", pooled nest inner "NPoisonGuardS"),
      ("NMix", pooled nest inner "NMixGuardS"), ("NSum", pooled nest ["O", "O[2]"] "NSumGuardS"),
      ("NKGap", pooled nestKey ["O", "O[2]"] "NKGapGuardS"), ("NKEmpty", pooled nestKey ["O", "O[2]"] "NKEmptyGuardS")
    ].mapM fun (table, rows) => answersOver rows table
  let at_ (docs : List (List ComputedOutcome)) (i : Nat) (field : String) : Option (Option String) :=
    (valueAt · field) <$> docs[i]?
  let same (i j : Nat) : Option Bool := do pure (rootSide (← key[i]?) == rootSide (← key[j]?))
  let facts : List Bool := [
    ← same 8 6, ← same 9 3, ← same 7 0, ← same 10 0, ← same 11 0,
    (← at_ key 6 "KOpT") == some "value 8", (← at_ key 0 "KOpT") == some "value 2",
    (← at_ nest 25 "O/I/NMixT") == some "value 1", (← at_ nest 25 "O[2]/I/NMixT") == some "value 2",
    (← at_ nest 26 "O/I/NPoisonT") == none, (← at_ nest 26 "O[2]/I/NPoisonT") == some "value 2",
    (← at_ nest 13 "O/NSumT") == some "value 2", (← at_ nest 27 "O/NSumT") == some "value 1",
    (← at_ nestKey 5 "O/NKGapT") == none, (← at_ nestKey 5 "O[2]/NKGapT") == some "value 2",
    (← at_ nestKey 3 "O/NKGapT") == none,
    (← at_ nestKey 6 "O/NKGapT") == some "value 1", (← at_ nestKey 6 "O[2]/NKGapT") == some "value 2"]
  pure (answers, facts)

/-- Every keyed table has a gap where its guard holds and neither alternative does, `KPoison` and `NPoison` never
select their first alternative and abort where the read `Src` is poisoned, and the rest of the separating values
hold. -/
example : nestedAndKeyed.map (fun (answers, facts) => (answers, facts.all id)) == some ([
    answer true [true, true] false true false, answer true [true, true] false false false,
    answer true [false, true] false true true, answer true [true, true] false false false,
    answer true [true, true] false true false, answer true [true, true] false false false,
    answer true [true, true] false true false, answer true [false, true] false true true,
    answer true [true, true] false true false, answer true [true, true] false false false,
    answer true [true, true] false true false, answer true [true, true] false false false], true) := by
  native_decide

/-- The remaining key forms' answers and separating values: an empty field key reads as a key no row carries
(`Fnone.a7` as `Fb.a7`); `"05"` selects the Number key 5 (`NGapT` 2 at `k5.y7`); a keyed count reads the selected
row's key and items (`GCntT` 1 at `a.2.5`), a keyed starred `Sum` its items alone (`GSumT` 2 at `a.2.5` and 1 at
`ba.4`, whose other row's 9 is not summed), and keyed group presence fails without the key (`GPresT` 2 at `b.2.5`); a
repeatable root's key selects as a group's does. -/
private def keyForms : Option (List Answers × List Bool) := do
  let field ← outcomesOf "QKeyField"
  let num ← outcomesOf "QKeyNum"
  let enum ← outcomesOf "QKeyEnum"
  let group ← outcomesOf "QKeyGroup"
  let root ← outcomesOf "QKeyRoot"
  let rootRenamed := root.map (·.map fun o => { o with pointer := "Probe/" ++ (o.pointer.drop 2).toString })
  let answers ← [("FGap", field), ("FEmpty", field), ("NGap", num), ("EGap", enum), ("GCnt", group),
      ("GSum", group), ("GPres", group), ("RGap", rootRenamed)].mapM fun (table, rows) => answersOver rows table
  let at_ (docs : List (List ComputedOutcome)) (i : Nat) (f : String) : Option (Option String) := (valueAt · f) <$> docs[i]?
  let facts : List Bool := [
    (← field[4]?) == (← field[3]?), (← at_ num 1 "NGapT") == some "value 2",
    (← at_ group 0 "GCntT") == some "value 1", (← at_ group 0 "GSumT") == some "value 2",
    (← at_ group 4 "GSumT") == some "value 1", (← at_ group 3 "GPresT") == some "value 2"]
  pure (answers, facts)

example : keyForms.map (fun (answers, facts) => (answers, facts.all id)) == some ([
    answer true [true, true] false true false, answer true [true, true] false false false,
    answer true [true, true] false true false, answer true [true, true] false true false,
    answer true [true, true] false false false, answer true [true, true] false false false,
    answer true [true, true] false false false, answer true [true, true] false true false], true) := by
  native_decide

/-- A key selects by value below the firing row: `KSelf`'s and `NKPos`'s first alternative, `[K For "a"] == "b"`,
never holds, though a reading of the first row would select it at `ba`, and `NKWide`'s, the key's `Y` filled while
no `I` row below the firing `O` row holds one, never holds, though a key searched below every row of `O` would
select it at `split`'s first row. -/
example : (do
    let self ← outcomesOf "QKeySelf"
    let nest ← outcomesOf "QNestSelf"
    [("KSelf", self), ("NKPos", pooled nest ["O", "O[2]"] "NKPosGuardS"),
      ("NKWide", pooled nest ["O", "O[2]"] "NKWideGuardS")].mapM fun (table, rows) => answersOver rows table) ==
    some [answer true [false, true] false true false, answer true [false, true] false true false,
      answer true [false, true] false true false] := by
  native_decide

/-- Whether every finding of each row's compute call is among its full validation's messages, by field and code,
and how many rows' compute calls draw one. -/
private def computeWithinValidation (artifact : String) : Option (Bool × Nat) := do
  let rows ← ((Json.parse artifact).toOption >>= (·.getObjValAs? (Array Json) "rows" |>.toOption))
  let pairs (entries : Array Json) : List (String × String) := entries.toList.filterMap fun e => do
    pure (← (e.getObjValAs? String "field").toOption, ← (e.getObjValAs? String "code").toOption)
  let checks ← rows.toList.mapM fun row => do
    let engine ← (← (row.getObjValAs? (Array Json) "engines").toOption)[0]?
    let messages := pairs (← (engine.getObjValAs? (Array Json) "messages").toOption)
    let formal := pairs (← ((← (engine.getObjVal? "computations").toOption).getObjValAs? (Array Json)
      "formalErrorsInOperands").toOption)
    pure (formal.all messages.contains, !formal.isEmpty)
  pure (checks.all (·.1), (checks.filter (·.2)).length)

/-- At every layout, the compute call's index findings lie within full validation's, so it counts no more content
than validation does; 33 rows draw one. -/
example : (layouts.mapM fun ((_, c) : String × Capture) => computeWithinValidation c.artifact).map
    (fun (checks : List (Bool × Nat)) => (checks.all (·.1), (checks.map Prod.snd).sum)) == some (true, 33) := by
  native_decide

private def accepted (name : String) : Option (List String) :=
  ((controls.lookup name).bind codeRows).map (·.filterMap fun (row, kernel, _) => if kernel.isEmpty then some row else none)

/-- `QKeyU` rejects every row, and each removal accepts exactly the rows its member alone rejected: without `TComp`
`T` 5 with no keyed row, without `T5` every `T` the keyed read computes, and without `NoY5` the keyed row holding 5. -/
example : controls.map (accepted ·.1) == [some [], some ["t5.none"], some ["t0.none", "empty", "t4.a4"],
    some ["t5.a5"]] := by
  native_decide

private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/model-check.json"
private def withoutIdx : String := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/QKeyU-without-Idx.json"

/-- Without `R`'s index, `TComp`'s keyed read draws `MVK_NO_INDEX_FIELD`, in the Kernel's model check and in Lean's
computation check alike, so the index declaration is fixed by admission. -/
example : (do
    let kernel ← CheckOnlyClasses.kernelClasses modelCheck (· == "QKeyU-without-Idx")
    let dm ← ((parseModelJson withoutIdx).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let lean := dm.computations.flatMap fun c => match checkComputation dm language c with
      | .ok _ => []
      | .error refusal => refusal.kernelClasses
    pure (kernel, lean)) == some ([("QKeyU-without-Idx", ["MVK_NO_INDEX_FIELD"])], ["MVK_NO_INDEX_FIELD"]) := by
  native_decide

/-! The [generated-rule capture](../../../docs/sources/fc1b-computation-table-probes.md#src-fc1b-generated-keyed-rules)
reruns `QKey` and `QKeyGroup` with each document storing one keyed target, so the computation's generated rule
compares that seed with the keyed alternative's value. -/
private def seeded : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-generated-keyed-rules-2026-12-07/QKey.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-generated-keyed-rules-2026-12-07/request-QKey-seeded.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-generated-keyed-rules-2026-12-07/artifact-QKey-seeded.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-generated-keyed-rules-2026-12-07/QKeyGroup.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-generated-keyed-rules-2026-12-07/request-QKeyGroup-seeded.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-generated-keyed-rules-2026-12-07/artifact-QKeyGroup-seeded.json" }]

/-- Lean's codes and computed outcomes agree with the Kernel's on every seeded row. -/
example : seeded.all fun c => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) &&
    ComputeCapture.agreed c.model c.request c.artifact := by
  native_decide

/-- The rows each seeded model rejects: a generated rule fires exactly where the seed differs from the keyed
alternative's value, `b3.t4` and `sumMiss.t2` reading a key no row carries as an empty row, and `aDup.t4`'s
duplicated key clearing `KOpT`, so only `uniqueIndex` fires there. -/
example : seeded.map (fun c => (codeRows c).map (·.filterMap fun (row, kernel, _) =>
      if kernel.isEmpty then none else some (row, kernel))) ==
    [some [("a3.t5", ["KOpComp"]), ("aNone.t3", ["KOpComp"]), ("b3.t4", ["KOpComp"]),
        ("aDup.t4", ["uniqueIndex", "uniqueIndex"])],
      some [("cntKeyOnly.t1", ["GCntComp"]), ("cntThree.t2", ["GCntComp"]), ("sumLow.t2", ["GSumComp"]),
        ("sumHigh.t1", ["GSumComp"]), ("sumMiss.t2", ["GSumComp"])]] := by
  native_decide

end A12Kernel.Dm.ComputationTableKeyedLocks
