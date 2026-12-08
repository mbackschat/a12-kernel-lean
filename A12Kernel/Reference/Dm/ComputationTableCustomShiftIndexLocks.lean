module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # The computation-table controls over custom types, Date shifts and index nominations

The [capture](../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/MANIFEST.sha256) runs the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout under UTC over
three constructs Q3 refuses whole or per target: a custom field type under a declared registry, a Date target
computed through a shift by a negative or field amount, and an index nomination beside a computation reading its
key. Each table `X` computes `XT`:

| Model | Table | Alternatives | What it separates |
|---|---|---|---|
| `QCust` | `Cust` | `[A] > 5` → `[S]`, `[A] > 0` → `"ab"`, into the Custom `CustT` | a value the type rejects leaves the precondition's state alone |
| `QCust` | `Valid` | `Valid(S, "Code")`, `Invalid(S, "Code")` | complementary over a filled `S`; neither over an empty one, a gap |
| `QCust` | `Unreg` | `Valid(S, "Nope")`, `[A] > 0`, behind `[A] > 0` | an unregistered type aborts over a filled `S` and falls through over an empty one |
| `QCust` | `Read` | `[C] == "ab"`, `FieldFilled(C)` | a Custom operand read in a precondition |
| `QCust` | `Copy` | `[A] > 0` → `[C]`, into the String `CopyT` | a Custom value copied out |
| `QShiftDays`, `QShiftMonths`, `QShiftYears` | `Shift` | `[A] > 5` → `Add…(Start, [K])`, `[A] > 0` → `Add…(Start, -1)` | landings below the floor error, and a 29 February landing whose year of era is common fails the whole call |
| `QShiftEra` | `Days`, `Months` | `[A] > 0` → `AddDays(Start, [K])`, `AddMonths(Start, [M])` | a landing in year −2000 stores its year of era; one on 29 February of year 0 fails the call |
| `QIdxDefault` | `Key` | `[N/K] == "A"`, `[N/K] == "B"`, behind `[A] > 0` | the `sValue` `A` is not staged where no computation reads the nomination's other field |
| `QIdxDefault` | `Pres` | `FieldFilled(N/K)`, `FieldNotFilled(N/K)` | the presence of a nominated key |
| `QIdxDefaultRef` | `Key`, `Val` | `Key` as above; `FieldFilled(N/V)` | where `Val` reads `V`, a filled `V` gives `N` content and stages `A` |
| `QIdxRoot` | `Key` | `[K] == "a"`, `FieldFilled(V)`, behind `[A] > 0`, the root nominating the String `K` | an empty key poisons, in a document its own check rejects |
| `QIdxInside` | `N/In`, declared in `N` | `[K] == "a"`, `[A] > 0`, `N` nominating the String `K` beside an unreferenced `U` | a reader inside its own nomination reads the empty key as clean where only `U` is filled |
| `QIdxRep` | `R/Rk`, declared in a two-slot `R` | `[K] == "A"`, `[K] == "B"`, `R` nominating `K` with the `sValue` `A` | a lone row stages `A`; a second row's empty key poisons, in a document its own check rejects |

The documents Q3 searches are those full validation leaves without a finding, the index's generated checks
included, and whose compute call does not fail as a whole. Every row agrees with the Kernel's computed outcomes
and formal-error channel on both strategies, or fails as a whole call on both sides, and with its validation
codes; each answer is then judged by Lean alone over the same run of the model. -/

namespace A12Kernel.Dm.ComputationTableCustomShiftIndexLocks

open Lean SampleAcceptanceCapture ComputeCapture ComputationTableControlLocks

private def capture (name : String) (model request artifact : String) : String × CaptureCodes.Capture :=
  (name, ({ model, request, artifact } : CaptureCodes.Capture))

private def captures : List (String × CaptureCodes.Capture) := [
  capture "QCust"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QCust.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QCust.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QCust.json"),
  capture "QShiftDays"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QShiftDays.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QShiftDays.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QShiftDays.json"),
  capture "QShiftMonths"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QShiftMonths.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QShiftMonths.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QShiftMonths.json"),
  capture "QShiftYears"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QShiftYears.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QShiftYears.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QShiftYears.json"),
  capture "QShiftEra"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QShiftEra.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QShiftEra.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QShiftEra.json"),
  capture "QIdxDefault"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QIdxDefault.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QIdxDefault.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QIdxDefault.json"),
  capture "QIdxDefaultRef"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QIdxDefaultRef.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QIdxDefaultRef.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QIdxDefaultRef.json"),
  capture "QIdxRoot"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QIdxRoot.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QIdxRoot.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QIdxRoot.json"),
  capture "QIdxInside"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QIdxInside.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QIdxInside.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QIdxInside.json"),
  capture "QIdxRep"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/QIdxRep.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/request-QIdxRep.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m1-2026-12-08/artifact-QIdxRep.json")]

/-- One capture's run, from one Lean run of its model: the names of the rows failing as a whole call; the
non-failing rows' outcomes, all of them and the searched ones; and whether every row's validation codes equal
the Kernel's. `none` unless every row agrees or fails on both sides. -/
private structure Run where
  raised : List String
  all : List (List ComputedOutcome)
  searched : List (List ComputedOutcome)
  codesAgree : Bool

private def run (c : CaptureCodes.Capture) : Option Run := do
  let rows ← agreedOrRaised c.model c.request c.artifact
  let codes ← CaptureCodes.codeRows c
  let named := codes.zip rows
  pure {
    raised := named.filterMap fun ((name, _, _), row) => if row.isNone then some name else none
    all := rows.filterMap id
    searched := named.filterMap fun ((_, kernel, _), row) => if kernel.isEmpty then row else none
    codesAgree := codes.all fun (_, kernel, lean) => kernel == lean }

private def runs : Option (List (String × Run)) :=
  captures.mapM fun (name, c) => do pure (name, ← run c)

private def answers (r : Run) (tables : List (String × Nat)) : Option (List Answers) :=
  tables.mapM fun (t, n) => answersOver r.searched t n

/-- Every row's validation codes agree with the Kernel's, and exactly the predicted rows fail as a whole
call on both sides: the 29 February landings whose year of era is common, `K` months of −600000 and
−300000000 from either 29 February, `K` years of −2024, −20000 and −600000, and the two era rows. No day shift
of `QShiftDays` lands on such a day. -/
example : runs.map (·.map fun (name, r) => (name, r.codesAgree, r.raised)) == some [
    ("QCust", true, []), ("QShiftDays", true, []),
    ("QShiftMonths", true, ["A=7,Start=1600-02-29,K=-600000", "A=7,Start=1600-02-29,K=-300000000",
      "A=7,Start=2024-02-29,K=-600000", "A=7,Start=2024-02-29,K=-300000000"]),
    ("QShiftYears", true, ["A=7,Start=1600-02-29,K=-2024", "A=7,Start=1600-02-29,K=-600000",
      "A=7,Start=1600-02-29,K=-20000", "A=7,Start=2024-02-29,K=-2024", "A=7,Start=2024-02-29,K=-600000",
      "A=7,Start=2024-02-29,K=-20000"]),
    ("QShiftEra", true, ["days-0229", "months-0229"]),
    ("QIdxDefault", true, []), ("QIdxDefaultRef", true, []), ("QIdxRoot", true, []), ("QIdxInside", true, []),
    ("QIdxRep", true, [])] := by
  native_decide

private def shape (guarded : Bool) (selected : List Bool) (overlap gap aborts : Bool) : Answers :=
  { guarded, selected, overlap, gap, aborts }

/-- The answers over the searched documents. `Cust` overlaps and gaps on `A` alone, whatever `CustT`'s value
does; `Valid` gaps where `S` is empty; `Unreg` aborts on every filled `S` and never selects its first
alternative; `Read` selects `FieldFilled(C)` on a filled `C` other than `"ab"`; each `Shift` reads `A` alone;
each era table gaps where `A` is not positive; `QIdxDefault`'s `Key` gaps over an unstaged empty key, and `QIdxDefaultRef`'s selects `A` with no
row typing it; `QIdxRoot`'s scan never aborts over the searched, its empty key failing the index check;
`N/In` reads its own nomination's key; `QIdxRep`'s lone row selects the staged `A`, and its second row selects
`A` beside a first `B`. These expected answers are derived by hand over each table's whole searched domain, which
is **unverified**: Lean judges only the captured rows, which hold a witness of each answer's class. -/
example : (do
    let rs ← runs
    rs.mapM fun (name, r) => do pure (name, ← match name with
      | "QCust" => answers r [("Cust", 2), ("Valid", 2), ("Unreg", 2), ("Read", 2), ("Copy", 1)]
      | "QShiftEra" => answers r [("Days", 1), ("Months", 1)]
      | "QIdxDefault" => answers r [("Key", 2), ("Pres", 2)]
      | "QIdxDefaultRef" => answers r [("Key", 2), ("Val", 1)]
      | "QIdxRoot" => answers r [("Key", 2)]
      | "QIdxInside" => answers r [("N/In", 2)]
      | "QIdxRep" => ["R", "R[2]"].mapM fun row => answersOver (rowOutcomes r.searched row "RkGuardS") "Rk"
      | _ => answers r [("Shift", 2)])) == some [
    ("QCust", [shape true [true, true] true true false, shape true [true, true] false true false,
      shape true [false, true] false false true, shape true [true, true] true true false,
      shape true [true] false true false]),
    ("QShiftDays", [shape true [true, true] true true false]),
    ("QShiftMonths", [shape true [true, true] true true false]),
    ("QShiftYears", [shape true [true, true] true true false]),
    ("QShiftEra", [shape true [true] false true false, shape true [true] false true false]),
    ("QIdxDefault", [shape true [true, true] false true false, shape true [true, true] false false false]),
    ("QIdxDefaultRef", [shape true [true, true] false true false, shape true [true] false true false]),
    ("QIdxRoot", [shape true [true, true] true true false]),
    ("QIdxInside", [shape true [true, true] true true false]),
    ("QIdxRep", [shape true [true, true] false false false, shape true [true, true] false false false])] := by
  native_decide

/-- Over every non-failing row, `QIdxRoot`'s scan and `QIdxRep`'s second row's abort where the key is empty, while
`N/In`'s never does, its empty key read clean where only the unreferenced `U` is filled; each Number target follows
its scan. -/
example : (do
    let rs ← runs
    let root ← rs.lookup "QIdxRoot"
    let inside ← rs.lookup "QIdxInside"
    let rep ← rs.lookup "QIdxRep"
    let cust ← rs.lookup "QCust"
    let dflt ← rs.lookup "QIdxDefaultRef"
    let second := rowOutcomes rep.all "R[2]" "RkGuardS"
    pure ([(← answersOver root.all "Key").aborts, (← answersOver second "Rk").aborts,
        (← answersOver inside.all "N/In").aborts],
      ← (["Valid", "Unreg", "Read"].map (followsScanOver cust.all ·) ++
        [followsScanOver root.all "Key", followsScanOver dflt.all "Key", followsScanOver inside.all "N/In",
          followsScanOver second "Rk"]).mapM id)) ==
    some ([true, true, false], [true, true, true, true, true, true, true]) := by
  native_decide

end A12Kernel.Dm.ComputationTableCustomShiftIndexLocks
