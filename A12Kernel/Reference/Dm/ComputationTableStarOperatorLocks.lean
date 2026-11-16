module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls of the operators over a star

The [star-operator capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15/MANIFEST.sha256)
runs the controls that let FC1b's `star-operators` request admit, over a star over a repeatable group's rows, the
operators the `rows` and `filters` requests leave refused. `QStarOps` holds a root Number `A` and DateRange `RDR`;
a two-slot repeatable `R` of Numbers `X` and `K`, a Date `W`, Enumerations `G` (`A`) and `H` (`A`, `B`) and a
DateRange `DR`; a three-slot repeatable `T` of a Number `X` with the computed `Z`, `0` at rows 1 and 2 and
`[X] + [X]` at row 3, `Y`, `0` at row 1, nothing at row 2 and `[X] + [X]` at row 3, and `L`, nothing at rows 1
and 2 and `[X] + [X]` at row 3, each bounded to 9, so only row 3 can hold a rejected attempt; and a two-slot
repeatable `U` of Numbers `P` and `Q` and a fixed `V` holding `N`, inside which nothing is computed or declared.
Each table follows the [control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s
probe layout, its target at the root but `WMinMax`'s, which lies in `R`:

| Tables | Alternatives | What they separate |
|---|---|---|
| `NoX`, `NotOneX`, `ValNo`, `GrpAll`, `GrpNo` | the operator conjoined with a count it contradicts, then always | never first: a first-row, instantiated or partial expansion holds it |
| `MoreX`, `UniqX`, `CountVal`, `Diff`, `DROver`, `DRAny`, `GrpCount`, `GrpSum`, `GrpRow` | the operator, then always | first only through a second row, field or nested field |
| `NotAllT`, `FncT`, `ValAny`, `ValNotAll`, `GrpAny` | the operator, then a count or quantifier implying it | never second: a first-row, instantiated or partial expansion falls through |
| `NoStop`, `MoreStop`, `NotOneStop`, `UniqStop`, `ValAnyStop`, `ValNoStop`, `NotAllStop`, `AllStop`, `FncStop` | the operator over `T*/Z` or `T*/Y`, then always | never aborts: the scan decides before row 3 |
| `MoreReach`, `FncReach`, `ValNotAllReach`, `CountValReach`, `DiffReach` | the operator over `T*/Z` or `T*/Y`, then always | aborts: the scan reaches row 3 |
| `AllCoord`, `NotAllCoord`, `FncCoord` | the operator filtered by `CurrentRepetition(T) <= 2`, against a count | the declared filter keeps a missing slot |
| `AllVal` | `AllFieldsFilled(T*/X Having [T/X] < 5) And NumberOfFilledFields(T*/X) < 3`, then always | never first: the declared filter keeps a missing slot, whose empty `X` passes `< 5` |
| `Mix…Last`: `Any`, `More`, `All`, `NotAll`, `No`, `NotOne`, `Fnc`, `Uniq` | the operator over a star of `T` and then `A`, then always | aborts: the star is scanned before the later `A` |
| `Mix…First`, the same eight | the same with `A` first, then always | never aborts: the earlier `A` decides, or decides with row 1 |
| `MixVal` | `FirstFilledValue(A, T*/X) > 4 And [A] < 5`, then always | never first: the earlier `A` is the first filled value |
| `MinFilt` | `MinValue` over `R*/X` filtered by `[R/K] > 4`, then by `<= 4` | an overlap only through two rows kept by different filters |
| `WMinMax` | `MaxValue(R*/W) < [W]`, then `MinValue(R*/W) > [W]` | never, at either row: a one-row extremum holds one |

`ValAnyStop`, `ValNoStop` and `ValNotAllReach` hold `A`'s common precondition `FieldFilled(A) And [A] == 0` and read
`T*/Z In A`. The `Mix` tables read `L` for `AtLeastOneFieldFilled` and `NoFieldFilled`, `Y` for
`MoreThanOneFieldFilled`, `NotExactlyOneFieldFilled` and `FieldValuesNotUnique`, and `Z` for the rest; they hold
`FieldFilled(A)`, `FieldNotFilled(A)` for `AllFieldsFilled`, `NotAllFieldsFilled` and `FieldsNotCollectivelyFilled`,
or, for `FieldValuesNotUnique`, `A`'s common precondition. Full validation draws no finding on any row, so Q3
searches every document. Every row agrees with the Kernel's computed outcomes and formal-error channel on both
strategies; each answer is then judged by Lean alone over the same run of the model. -/

namespace A12Kernel.Dm.ComputationTableStarOperatorLocks

open Lean ComputeCapture ComputationTableControlLocks

private def rootTables : List String :=
  ["NoX", "NoStop", "MoreX", "MoreStop", "MoreReach", "NotOneX", "NotOneStop", "NotAllT", "NotAllStop", "AllStop",
    "FncT", "FncStop", "FncReach", "AllCoord", "NotAllCoord", "FncCoord", "MinFilt", "ValAny", "ValNo", "ValNotAll",
    "ValAnyStop", "ValNoStop", "ValNotAllReach", "UniqX", "UniqStop", "CountVal", "CountValReach", "Diff",
    "DiffReach", "DROver", "DRAny", "AllVal", "MixAnyLast", "MixAnyFirst", "MixMoreLast", "MixMoreFirst", "MixVal",
    "MixAllLast", "MixAllFirst", "MixNotAllLast", "MixNotAllFirst", "MixNoLast", "MixNoFirst", "MixNotOneLast",
    "MixNotOneFirst", "MixFncLast", "MixFncFirst", "MixUniqLast", "MixUniqFirst", "GrpCount", "GrpAny", "GrpAll",
    "GrpNo", "GrpSum", "GrpRow"]

/-- The root tables' answers, then `WMinMax`'s at `R` and at `R[2]`, and whether every target follows its scan,
from one agreeing run. -/
private def starOperators : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15/QStarOps.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15/request-QStarOps.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15/artifact-QStarOps.json")
  let root ← rootTables.mapM (answersOver all ·)
  let perRow ← ["R", "R[2]"].mapM fun row => answersOver (rowOutcomes all row "WMinMaxGuardS") "WMinMax"
  let follows ← (rootTables.map (followsScanOver all ·) ++
    ["R", "R[2]"].map fun row => followsScanOver (rowOutcomes all row "WMinMaxGuardS") "WMinMax").mapM id
  pure (root ++ perRow, follows.all id)

/-- `QStarOps.json` agrees with the Kernel on every row. The never-first tables never select their first
alternative, since `X` and `G`'s filled values are what the conjoined counts count and `U`'s six fields what
`GrpAll` needs; the never-second tables never select their second; the stop tables never abort, since `Z` and `Y`
are filled at row 1, both `Z`s at rows 1 and 2 match `A` and duplicate each other, and `Y` is empty at row 2; the
reach tables abort, `ValNotAllReach` and `CountValReach` through `Z`'s rejected row 3 after two matches; the
declared filter scans and `MinFilt` behave as their rows state; each `Mix` table follows its authored order; and
`WMinMax` selects neither alternative at either row. -/
example : starOperators == some ([
    answer true [false, true] false false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false true, answer true [false, true] false false false,
    answer true [true, true] true false false, answer true [true, false] true true false,
    answer true [true, false] true false false, answer true [false, true] false false false,
    answer true [true, false] true true false, answer true [true, true] true false false,
    answer true [true, true] true false true, answer true [false, true] false false false,
    answer true [true, false] true true false, answer true [true, false] true true false,
    answer true [true, true] true true false, answer true [true, false] true true false,
    answer true [false, true] false false false, answer true [true, false] true true false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [false, true] false false false,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [false, true] false false true,
    answer true [false, true] false false false, answer true [true, false] true false true,
    answer true [true, false] true false false, answer true [false, true] false false true,
    answer true [false, true] false false false, answer true [true, true] true false true,
    answer true [true, true] true false false, answer true [true, true] true false true,
    answer true [true, true] true false false, answer true [true, true] true false true,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, false] true true false, answer true [false, true] false false false,
    answer true [false, true] false false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [false, false] false true false,
    answer true [false, false] false true false],
    true) := by
  native_decide

end A12Kernel.Dm.ComputationTableStarOperatorLocks
