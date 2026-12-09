module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # The computation-table controls of Q3's residue models

The [first](../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/MANIFEST.sha256) and
[second](../../../evidence/kernel-31.3.1/captures/q3-m2c2-2026-12-09/MANIFEST.sha256) captures run the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout under UTC over
four models the [remaining classes](ComputationTableRemainingClassesLocks.lean) leave, each refusing as the
residue model it stands for. Each table `X` computes `XT`; a table declared inside a row declares its probes there, as the
[completeness controls](ComputationTableCompletenessLocks.lean)' do:

| Model | Table | Alternatives | What it separates |
|---|---|---|---|
| `QGrpList` | `FA2`, `FN2`, `GN2`, `FA7`, `FN7`, `GA7`, `GN7`, `FA8`, `FN8`, `GA8`, `GN8` | a field or group quantifier over a list (at-least-one and none), then `[A] > 5` | a group-list quantifier beside a filtered or row-ranging star |
| `QEnumCp` | `Ek`, `Fg` | `[A] > 5` → a keyed column copy or the first filled value of a star, `[A] > 0` → a literal, into an Enumeration under the suppressed enumeration gate | a literal-keyed String column copy and a String star copy into an Enumeration |
| `QJoinMix` | `Sup/Jl`, `Sup/Jb` | `GroupFilled` of a group keyed by a partner field, `[Head] > 0`; `FieldFilled(Head)` → `[/Probe/Dem/Base] + [Head]` | a guard keyed by a non-key partner field inside a String-keyed join |
| the same | `NA/Nw`, `NA/Nv` | `[/Jn/NB/W] > 5`, `[V] > 0`; `FieldFilled(V)` → `[/Jn/NB/W] + [V]` | a second root whose Number keys of scales 0 and 2 join by numeric value, `1` pairing with `1.00` |
| `QR28` | `Lines/Slots/Sl`, `Lines/Slots/Sk`, `Gr`, `Ho`, `Ix` | `[Total] > 5`, `FieldFilled(TName)`; `[KindCopy] == "A"`, `DayFromDate(OnNext) > 5`; `[Grand] > 8`, `[Grand] > 5`; `[Out] > 5`, `[Out2] > 5`; `[Cover/CAmt] > 0`, `[Cover/CAmt] == 0` | `R28_DM` under UTC: authored keyed reads over a self-nominating root and a fixed nomination, beside a nested join's copies of each kind and their dependents, a two-level sum over a computed field and a fixed Number-keyed nomination |

`QR28`'s row tables read `Join`'s nested `Slots` rows, `Sk`'s second alternative holding only where a copied day shifted by one day exceeds 5 and, among the captured rows, `Gr`'s first only where the sum reaches the second `Lines` row. `QJoinMix`'s documents fill either root, never both. The lock judges answers over the documents full validation leaves
without a finding and whose compute call does not fail as a whole. Q3 also searches a document drawing only an
authored rule's finding; `QR28`'s four such `ix` rows change no answer, each table's answers holding at other
rows too, and its six `hold` rows drawing a generated finding lie outside both domains. Every row agrees with the Kernel's computed
outcomes and formal-error channel on both strategies, and with its validation codes, and each answer is then
judged by Lean alone over the same run. -/

namespace A12Kernel.Dm.ComputationTableResidueLocks

open Lean SampleAcceptanceCapture ComputeCapture ComputationTableControlLocks

private def capture (name : String) (model request artifact : String) : String × CaptureCodes.Capture :=
  (name, ({ model, request, artifact } : CaptureCodes.Capture))

private def captures : List (String × CaptureCodes.Capture) := [
  capture "QGrpList"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/QGrpList.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/request-QGrpList.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/artifact-QGrpList.json"),
  capture "QEnumCp"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/QEnumCp.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/request-QEnumCp.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/artifact-QEnumCp.json"),
  capture "QJoinMix"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/QJoinMix.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/request-QJoinMix.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c-2026-12-09/artifact-QJoinMix.json"),
  capture "QR28"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c2-2026-12-09/QR28.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c2-2026-12-09/request-QR28.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2c2-2026-12-09/artifact-QR28.json")]

private def runs : Option (List (String × CaptureCodes.Run)) :=
  captures.mapM fun (name, c) => do pure (name, ← CaptureCodes.run c)

/-- The outcomes with the root group `root` read as `Probe`, where the judged probes live. -/
private def underRoot (root : String) (all : List (List ComputedOutcome)) : List (List ComputedOutcome) :=
  all.map (·.map fun o =>
    if o.pointer.startsWith s!"{root}/" then { o with pointer := "Probe/" ++ (o.pointer.drop (root.length + 1)).toString }
    else o)

private def answers (r : CaptureCodes.Run) (tables : List (String × Nat)) : Option (List Answers) :=
  tables.mapM fun (t, n) => answersOver r.searched t n

/-- A table declared inside a row, judged at that `row` of `outcomes` over the documents whose row holds its
guard's status probe. -/
private def rowAnswers (outcomes : List (List ComputedOutcome)) (row table : String) (n : Nat := 2) :
    Option Answers :=
  answersOver (rowOutcomes outcomes row s!"{table}GuardS") table n

/-- Every row's validation codes agree with the Kernel's, and no compute call fails as a whole. -/
example : runs.map (·.map fun (name, r) => (name, r.codesAgree, r.raised)) == some [
    ("QGrpList", true, []), ("QEnumCp", true, []), ("QJoinMix", true, []), ("QR28", true, [])] := by
  native_decide

private def shape (guarded : Bool) (selected : List Bool) (overlap gap aborts : Bool) : Answers :=
  { guarded, selected, overlap, gap, aborts }

/-- The answers over the searched documents. Every `QGrpList` and `QEnumCp` table selects each of its two
alternatives, overlaps and leaves a gap, and none aborts. In `QJoinMix` the `Sup` row and the first `NA` row answer
alike, `Jb` and `Nv` having one alternative; no document holds a second `Sup` row, and in the second `NA` row the
first alternative of `Nw` never selects. These expected answers are derived by hand over each table's whole
searched domain, which is **unverified**: Lean judges only the captured rows, which hold a witness of each
answer's class. -/
example : (do
    let rs ← runs
    rs.mapM fun (name, r) => do pure (name, ← match name with
      | "QGrpList" => answers r [("FA2", 2), ("FN2", 2), ("GN2", 2), ("FA7", 2), ("FN7", 2), ("GA7", 2),
          ("GN7", 2), ("FA8", 2), ("FN8", 2), ("GA8", 2), ("GN8", 2)]
      | "QEnumCp" => answers r [("Ek", 2), ("Fg", 2)]
      | "QR28" =>
        let join := underRoot "Join" r.searched
        let rows := ["Lines/Slots", "Lines/Slots[2]", "Lines[2]/Slots"]
        do pure ((← rows.mapM (rowAnswers join · "Sl")) ++ (← rows.mapM (rowAnswers join · "Sk")) ++
          [← answersOver join "Gr" 2, ← answersOver (underRoot "Hold" r.searched) "Ho" 2,
            ← answersOver (underRoot "IxRoot" r.searched) "Ix" 2])
      | _ =>
        let jn := underRoot "Jn" r.searched
        pure [← rowAnswers r.searched "Sup" "Jl", ← rowAnswers r.searched "Sup" "Jb" 1,
          ← rowAnswers jn "NA" "Nw", ← rowAnswers jn "NA" "Nv" 1,
          ← rowAnswers jn "NA[2]" "Nw", ← rowAnswers jn "NA[2]" "Nv" 1])) == some [
    ("QGrpList", List.replicate 11 (shape true [true, true] true true false)),
    ("QEnumCp", List.replicate 2 (shape true [true, true] true true false)),
    ("QJoinMix", [shape true [true, true] true true false, shape true [true] false true false,
      shape true [true, true] true true false, shape true [true] false true false,
      shape true [false, true] false false false, shape true [true] false false false]),
    ("QR28", [shape true [true, true] true true false, shape true [false, true] false true false,
      shape true [true, true] true true false, shape true [true, false] true true true,
      shape true [false, true] false true false, shape true [true, true] true true false,
      shape true [true, true] true true true, shape true [true, true] true true false,
      shape true [true, true] false true false])] := by
  native_decide

/-- The answers of `XTS`, the status table reading a copy's target `XT` by `FieldFilled(XT)` and then
`FieldNotFilled(XT)`, with no common precondition, from its own value alone: 2 selects the first, 1 the second,
and no value is a poisoned first read, since the two reads leave no clean gap over a target the copy does not
make invalid. -/
private def statusAnswers (all : List (List ComputedOutcome)) (target : String) : Answers :=
  let states := all.map fun os =>
    match (os.find? (·.pointer == s!"Probe/{target}S")).map (·.outcome) with
    | some "value 2" => [PreconditionState.knownTrue, .fallsThrough]
    | some "value 1" => [.fallsThrough, .knownTrue]
    | _ => [.poisoned, .poisoned]
  { guarded := true
    selected := [states.any (scan · == .selects 1), states.any (scan · == .selects 2)]
    overlap := states.any (·.all (· == .knownTrue))
    gap := states.any (scan · == .noSelection)
    aborts := states.any (scan · == .aborts) }

/-- A table reading an Enumeration copy's target reads a label or an undeclared text copied into it as an
invalid computed target, so its first read is poisoned and its scan aborts, while the copy's own scan does not. -/
example : (do
    let rs ← runs
    let r ← rs.lookup "QEnumCp"
    pure [statusAnswers r.searched "EkT", statusAnswers r.searched "FgT"]) ==
    some (List.replicate 2 (shape true [true, true] false false true)) := by
  native_decide

end A12Kernel.Dm.ComputationTableResidueLocks
