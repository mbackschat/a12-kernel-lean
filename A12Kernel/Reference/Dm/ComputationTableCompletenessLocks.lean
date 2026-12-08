module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # The computation-table controls of Q3's completeness classes

The [capture](../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/MANIFEST.sha256) runs the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout under UTC over
the constructs Q3 still refuses after its real-model admissions, each table alone in what it refuses. Each
table `X` computes `XT`; a table declared inside a row declares its probes there, as `QIdxRep`'s does:

| Model | Table | Alternatives | What it separates |
|---|---|---|---|
| `QByCtl`, `QByM1`, `QByZ`, `QByBig`, `QByFar` | `Cmp` | `[Full] > BaseYear`, `[Full] > EndOfDateRange(BaseYear)`, behind `[A] > 0` | the Base Year 2000, −1, 0, 10000 and 1000000000 read as a Date |
| the same | `Num` | `BaseYear > 0`, `[A] > 5` | the Base Year read as a Number |
| the same | `Dm` | `[A] > 5` → `Date("15", "6")`, `[A] > 0` → `AddDays(BaseYear, 1)` | a Date target completed from the Base Year |
| the same | `Diff` | `[A] > 0` → `DifferenceInYears(BaseYear, Full)` | a Number target read from it |
| the same | `Omit` | `[Full] > "13.07."`, `[A] > 0` | an omitted-year constant completed from it |
| `QDayMonth` | `Dm` | `[A] > 5` → `[Full]`, `[A] > 0` → `AddDays(Full, 1)`, into an `MM-dd` target under the Base Year 2023 | a 29 February landing fails the whole call |
| `QIdxPad`, `QIdxBreak` | `Key`, `Val` | `[N/K] == "A"`, `FieldFilled(N/K)`, behind `[A] > 0`; `FieldFilled(N/V)` | the untypeable `sValue` ` A` and the line-break `sValue` staged once `Val` reads `V` |
| `QIdxDeep` | `Key` | `[N/K] == "A"`, `[N/K] == "B"`, behind `[A] > 0` | a nomination holding a repeatable group whose own computation is content |
| `QKeyTime` | `Kt`, `Kh` | `[A] > 5` → `Time(G/Hour For Key)`, `[A] > 0` → two components; `HoursFromTime(Time(G/Hour For Key, G/Minute For Key)) > 5`, `[A] > 0` | keyed Time components, an empty component falling through |
| `QStarFilt` | `NoF`, `AnyF`, `AnyG`, `ListF`, `ListG`, `More` | a filtered or row-ranging star alone or beside a field or group operand, then `[A] > 0` | the list shapes Q3 refuses, `AnyF` the admitted neighbour |
| `QStarFilt` | `MaxD`, `FfT`, `Ndv`, `HavD` | `MaxValue` and `MinValue` of a Date star, `FirstFilledValue` and `NumberOfDifferentValues` of a String star, a Date filter | a row-ranging star over a Date or String field |
| `QJoinTwo`, `QJoinThree` | `Sup/J`, `Sup/Jv` | `[/Probe/Dem/Base] > 5`, `[Head] > 0`; `FieldFilled(Head)` → `[/Probe/Dem/Base] + [Head]` | a key join of `Sup` to `Dem` by `Dept`, beside a third nominating group `Oth` in `QJoinThree` alone |
| `QJoinThree` | `Kd`, `Sup/Jg` | `[Oth/Code For "x"] == "x"`, `[A] > 0`; `GroupFilled(/Probe/Oth For /Probe/Dem/Dept)`, `[Head] > 0` | a relative keyed read, and a group keyed by a partner field, read clean where no partner matches |
| `QNestJoin` | `Lines/Slots/Nj` | `[/Probe/Refs/Amount] > 5`, `[Y] > 0`, `Slots` nominating `Key` inside a repeatable `Lines` | a key join from a row of a row |
| `QScaleTol` | `Sup`, `Tol` | `[A] > 5` → `[S] * [S]`, `[A] > 0` → `[S] / 3`, each with a tolerance band, `Sup` suppressing the decimal-places gate | the suppression changes no answer |

The documents Q3 searches are those full validation leaves without a finding and whose compute call does not
fail as a whole. Every row agrees with the Kernel's computed outcomes and formal-error channel on both
strategies, or fails as a whole call on both sides, and with its validation codes; each answer is then judged by
Lean alone over the same run. `QJoinThree`'s agreement is the guard of the partner row's clean empty reads
(`CheckedDocument.parallelGuardContextAt`): read as malformed, its `Jg` poisons in every row without a partner. -/

namespace A12Kernel.Dm.ComputationTableCompletenessLocks

open Lean SampleAcceptanceCapture ComputeCapture ComputationTableControlLocks

private def capture (name : String) (model request artifact : String) : String × CaptureCodes.Capture :=
  (name, ({ model, request, artifact } : CaptureCodes.Capture))

private def captures : List (String × CaptureCodes.Capture) := [
  capture "QByCtl"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QByCtl.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QByCtl.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QByCtl.json"),
  capture "QByM1"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QByM1.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QByM1.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QByM1.json"),
  capture "QByZ"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QByZ.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QByZ.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QByZ.json"),
  capture "QByBig"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QByBig.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QByBig.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QByBig.json"),
  capture "QByFar"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QByFar.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QByFar.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QByFar.json"),
  capture "QDayMonth"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QDayMonth.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QDayMonth.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QDayMonth.json"),
  capture "QIdxPad"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QIdxPad.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QIdxPad.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QIdxPad.json"),
  capture "QIdxBreak"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QIdxBreak.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QIdxBreak.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QIdxBreak.json"),
  capture "QIdxDeep"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QIdxDeep.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QIdxDeep.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QIdxDeep.json"),
  capture "QKeyTime"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QKeyTime.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QKeyTime.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QKeyTime.json"),
  capture "QStarFilt"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QStarFilt.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QStarFilt.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QStarFilt.json"),
  capture "QJoinTwo"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QJoinTwo.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QJoinTwo.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QJoinTwo.json"),
  capture "QJoinThree"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QJoinThree.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QJoinThree.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QJoinThree.json"),
  capture "QNestJoin"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QNestJoin.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QNestJoin.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QNestJoin.json"),
  capture "QScaleTol"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/QScaleTol.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/request-QScaleTol.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2-2026-12-08/artifact-QScaleTol.json")]

private def runs : Option (List (String × CaptureCodes.Run)) :=
  captures.mapM fun (name, c) => do pure (name, ← CaptureCodes.run c)

private def answers (r : CaptureCodes.Run) (tables : List (String × Nat)) : Option (List Answers) :=
  tables.mapM fun (t, n) => answersOver r.searched t n

/-- A table declared inside a row, judged at each of `rows` over the documents whose row holds its guard's
status probe. -/
private def rowAnswers (r : CaptureCodes.Run) (rows : List String) (table : String) (n : Nat := 2) :
    Option (List Answers) :=
  rows.mapM fun row => answersOver (rowOutcomes r.searched row s!"{table}GuardS") table n

/-- Every row's validation codes agree with the Kernel's, and only `QDayMonth`'s two 29 February landings fail
as a whole call on both sides: `AddDays` of 28 February 2024 and the copy of 29 February 2024. -/
example : runs.map (·.map fun (name, r) => (name, r.codesAgree, r.raised)) == some [
    ("QByCtl", true, []), ("QByM1", true, []), ("QByZ", true, []), ("QByBig", true, []), ("QByFar", true, []),
    ("QDayMonth", true, ["A=3,Full=2024-02-28", "A=7,Full=2024-02-29"]),
    ("QIdxPad", true, []), ("QIdxBreak", true, []), ("QIdxDeep", true, []), ("QKeyTime", true, []),
    ("QStarFilt", true, []), ("QJoinTwo", true, []), ("QJoinThree", true, []), ("QNestJoin", true, []),
    ("QScaleTol", true, [])] := by
  native_decide

private def shape (guarded : Bool) (selected : List Bool) (overlap gap aborts : Bool) : Answers :=
  { guarded, selected, overlap, gap, aborts }

private def byTables : List (String × Nat) := [("Cmp", 2), ("Num", 2), ("Dm", 2), ("Diff", 1), ("Omit", 2)]

/-- The answers over the searched documents. Under the Base Year 2000 every Base Year read answers; under −1
and 0 `EndOfDateRange(BaseYear)` and the omitted-year constant abort, and `BaseYear > 0` never selects; under
10000 neither aborts and no stored `Full` exceeds the Base Year; under 1000000000 both abort. The untypeable
and line-break defaults stage as filled values other than `A`. Over a Sup row without a partner, `Jg` falls
through cleanly to `[Head] > 0`. A third nominating group, and the suppressed gate, change no answer. These
expected answers are derived by hand over each table's whole searched domain, which is **unverified**: Lean
judges only the captured rows, which hold a witness of each answer's class. -/
example : (do
    let rs ← runs
    rs.mapM fun (name, r) => do pure (name, ← match name with
      | "QDayMonth" => answers r [("Dm", 2)]
      | "QIdxPad" | "QIdxBreak" => answers r [("Key", 2), ("Val", 1)]
      | "QIdxDeep" => answers r [("Key", 2)]
      | "QKeyTime" => answers r [("Kt", 2), ("Kh", 2)]
      | "QStarFilt" => answers r [("NoF", 2), ("AnyF", 2), ("AnyG", 2), ("ListF", 2), ("ListG", 2), ("More", 2),
          ("MaxD", 2), ("FfT", 1), ("Ndv", 2), ("HavD", 1)]
      | "QJoinTwo" => do pure ((← rowAnswers r ["Sup", "Sup[2]"] "J") ++ (← rowAnswers r ["Sup", "Sup[2]"] "Jv" 1))
      | "QJoinThree" => do pure ((← rowAnswers r ["Sup", "Sup[2]"] "J") ++ (← rowAnswers r ["Sup", "Sup[2]"] "Jv" 1) ++
          (← rowAnswers r ["Sup", "Sup[2]"] "Jg") ++ (← answers r [("Kd", 2)]))
      | "QNestJoin" => rowAnswers r ["Lines/Slots", "Lines/Slots[2]", "Lines[2]/Slots"] "Nj"
      | "QScaleTol" => answers r [("Sup", 2), ("Tol", 2)]
      | _ => answers r byTables)) == some [
    ("QByCtl", [shape true [true, false] true true false, shape true [true, false] true false false,
      shape true [true, true] true true false, shape true [true] false true false,
      shape true [true, true] true true false]),
    ("QByM1", [shape true [true, false] false false true, shape true [false, true] false true false,
      shape true [true, true] true true false, shape true [true] false true false,
      shape true [false, false] false false true]),
    ("QByZ", [shape true [true, false] false false true, shape true [false, true] false true false,
      shape true [true, true] true true false, shape true [true] false true false,
      shape true [false, false] false false true]),
    ("QByBig", [shape true [false, false] false true false, shape true [true, false] true false false,
      shape true [true, true] true true false, shape true [true] false true false,
      shape true [false, true] false true false]),
    ("QByFar", [shape true [false, false] false false true, shape true [true, false] true false false,
      shape true [true, true] true true false, shape true [true] false true false,
      shape true [false, false] false false true]),
    ("QDayMonth", [shape true [true, true] true true false]),
    ("QIdxPad", [shape true [true, true] true true false, shape true [true] false true false]),
    ("QIdxBreak", [shape true [true, true] true true false, shape true [true] false true false]),
    ("QIdxDeep", [shape true [true, true] false true false]),
    ("QKeyTime", [shape true [true, false] true true false, shape true [true, true] true true false]),
    ("QStarFilt", [shape true [true, true] true true false, shape true [true, true] true true false,
      shape true [true, true] true true false, shape true [true, true] true true false,
      shape true [true, true] true true false, shape true [true, true] true true false,
      shape true [true, false] true true false, shape true [true] false true false,
      shape true [true, true] true true false, shape true [true] false true false]),
    ("QJoinTwo", [shape true [true, true] true true false, shape true [true, true] true false false,
      shape true [true] false true false, shape true [true] false false false]),
    ("QJoinThree", [shape true [true, true] true true false, shape true [true, true] true false false,
      shape true [true] false true false, shape true [true] false false false,
      shape true [true, true] true true false, shape true [true, true] true false false,
      shape true [true, true] true true false]),
    ("QNestJoin", [shape true [true, true] false true false, shape true [true, true] true false false,
      shape true [true, false] false true false]),
    ("QScaleTol", [shape true [true, true] true true false, shape true [true, true] true true false])] := by
  native_decide

end A12Kernel.Dm.ComputationTableCompletenessLocks
