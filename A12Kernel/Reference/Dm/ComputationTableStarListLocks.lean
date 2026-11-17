module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls of a field list holding a star beside other operands

The [star-list capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/MANIFEST.sha256)
runs the controls FC1b's `lists` request needs beside the [star-operator locks](ComputationTableStarOperatorLocks.lean)'
`Mix` tables: `FirstFilledValue`'s own scan of an unfiltered star, a list holding a filtered star, a list holding two
row-ranging stars, and the operators reading every cell. `QStarLists` holds a root Number `A`, a two-slot repeatable
`R` of Numbers `X` and `K`, and `QStarOps`' three-slot `T`, whose `Z`, `Y` and `L` hold `0`, `0` and nothing at row 1,
`0`, nothing and nothing at row 2, and `[X] + [X]` at row 3, bounded to 9, so only row 3 can hold a rejected cell.
`KEEP` stands for `T*/L Having [T/X] > 4`, which keeps a row 3 whose `X` rejects `L`, and `DROP` for
`T*/L Having [T/X] < 5`, which drops it. Each table follows the star-operator locks' layout, its operator then always,
under `FieldFilled(A)`:

| Tables | Operator | What they separate |
|---|---|---|
| `FfStop`, `FfReach` | `FirstFilledValue(T*/Y) == 0`, `FirstFilledValue(T*/L) > 4` | the scan stops at its first filled row: never aborts over `Y`, aborts over `L` |
| `FfMixLast`, `FfMixFirst` | `FirstFilledValue` over `T*/L` and `A`, either first | the star first aborts, `A` first never does |
| `Filt{Any,Ff}KeepLast`, `…DropLast`, `…KeepFirst` | `AtLeastOneFieldFilled` or `FirstFilledValue` over `KEEP` or `DROP` and `A` | a kept row 3 aborts the star first; a dropped one never, nor `A` first |
| `FiltMoreKeepLast`, `FiltMoreKeepFirst` | `MoreThanOneFieldFilled` over `KEEP` and `A` | both abort: `A` is one filled cell, so the scan reaches row 3 either way |
| `Two{Any,More,Ff,No,NotOne,Uniq}SameLast`, `…First` | `T*/L` then `T*/Z`, or `T*/Z` then `T*/L` | star by star: `L` first reaches its row 3 before `Z`'s row 1 and aborts; a row-by-row scan would decide at `Z`'s row 1 |
| `TwoFncSameLast`, `TwoFncSameFirst` | the same under `FieldsNotCollectivelyFilled` | both abort: the second scan starts afresh over every declared slot of both stars |
| `Two{All,NotAll}SameLast`, `…First` | `T*/Z` then `T*/Y`, or `T*/Y` then `T*/Z` | star by star: `Z` first reaches its row 3 before `Y`'s empty row 2 and aborts; row by row would stop at `Y`'s row 2 |
| `Two{Any,Ff}OtherLast`, `…First` | `T*/L` and `R*/X`, either first | both abort, `R*/X` first only where `R` holds no filled `X` |
| `{Sum,Count,Min,Max,Diff}MixFirst`, `SumTwoOther` | `Sum`, `NumberOfFilledFields`, `MinValue`, `MaxValue` or `NumberOfDifferentValues` over `A` then `T*/L`; `Sum(R*/X, T*/L)` | each reads every cell, so each aborts behind a decided earlier operand |
| `Filt{Sum,Count,Min,Max}KeepFirst`, `…DropFirst` | the same four over `A` then `KEEP` or `DROP` | a kept row 3 aborts, a dropped one never |
| `ThreeAnyMid`, `ThreeAnyLast` | `AtLeastOneFieldFilled` over `R*/X`, `T*/L` and `A`, or `R*/X`, `A` and `T*/L` | three operands: only `A` after `T*/L` lets the scan reach row 3 |
| `FiltTwoKeep`, `FiltTwoDrop` | `AtLeastOneFieldFilled` over `KEEP` or `DROP`, then `T*/Z` | a filtered star before an unfiltered one: only a kept row 3 is reached |

The value targets `VFfL`, `VFfX`, `VFfMix`, `VFfFilt`, `VFfTwoSame` and `VFfTwoOther` compute first-filled lists
themselves.

`QStarSlots` places a declared-range scan's missing slots: beside `A`, a three-slot `S` whose `F` is `0` in rows 1
and 2 and empty in row 3, and whose `W` is `[X] + [X]` bounded to 9, so a row whose `X` is 9 rejects `W`. Its `Slot{All,NotAll,Fnc}First`
tables read `S*/F` then `S*/W` under `AllFieldsFilled`, `NotAllFieldsFilled` and `FieldsNotCollectivelyFilled`, and
`SlotAllLast` reads `S*/W` then `S*/F` under `AllFieldsFilled`. `F`'s empty row 3 or its first missing slot decides
every `…First` scan before any `W`, over every document; missing slots read after the whole stream would instead let
a rejected `W` abort over fewer than three rows. Full validation draws no finding on any row. Every row agrees with the Kernel's computed outcomes and
formal-error channel on both strategies; each answer is then judged by Lean alone over the same run of the
model. -/

namespace A12Kernel.Dm.ComputationTableStarListLocks

open Lean ComputeCapture ComputationTableControlLocks

private def tables : List String :=
  ["FfStop", "FfReach", "FfMixLast", "FfMixFirst", "FiltAnyKeepLast", "FiltAnyDropLast", "FiltAnyKeepFirst",
    "FiltMoreKeepLast", "FiltMoreKeepFirst", "FiltFfKeepLast", "FiltFfDropLast", "FiltFfKeepFirst",
    "TwoAnySameLast", "TwoAnySameFirst", "TwoMoreSameLast", "TwoMoreSameFirst", "TwoFfSameLast", "TwoFfSameFirst",
    "TwoAnyOtherLast", "TwoAnyOtherFirst", "TwoFfOtherLast", "TwoFfOtherFirst", "TwoNoSameLast", "TwoNoSameFirst",
    "TwoNotOneSameLast", "TwoNotOneSameFirst", "TwoFncSameLast", "TwoFncSameFirst", "TwoAllSameLast",
    "TwoAllSameFirst", "TwoNotAllSameLast", "TwoNotAllSameFirst", "TwoUniqSameLast", "TwoUniqSameFirst",
    "SumMixFirst", "CountMixFirst", "MinMixFirst", "MaxMixFirst", "DiffMixFirst", "SumTwoOther",
    "FiltSumKeepFirst", "FiltSumDropFirst", "FiltCountKeepFirst", "FiltCountDropFirst", "FiltMinKeepFirst",
    "FiltMinDropFirst", "FiltMaxKeepFirst", "FiltMaxDropFirst", "ThreeAnyMid", "ThreeAnyLast", "FiltTwoKeep",
    "FiltTwoDrop"]

/-- The tables' answers, and whether every target follows its scan, from one agreeing run. -/
private def starLists : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/QStarLists.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/request-QStarLists.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/artifact-QStarLists.json")
  let answers ← tables.mapM (answersOver all ·)
  let follows ← (tables.map (followsScanOver all ·)).mapM id
  pure (answers, follows.all id)

private def slotTables : List String := ["SlotAllFirst", "SlotNotAllFirst", "SlotFncFirst", "SlotAllLast"]

/-- `QStarSlots`' answers, and whether every target follows its scan, from one agreeing run. -/
private def starSlots : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/QStarSlots.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/request-QStarSlots.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/artifact-QStarSlots.json")
  let answers ← slotTables.mapM (answersOver all ·)
  let follows ← (slotTables.map (followsScanOver all ·)).mapM id
  pure (answers, follows.all id)

/-- `QStarSlots.json` agrees with the Kernel on every row. A star's missing declared slots follow its own rows
before the next operand: no `…First` table aborts, though a rejected `W` lies in the stream behind `F`'s missing
slots, and `SlotAllLast`, reading `W` first, does. `F` is never filled in all three slots, so `AllFieldsFilled`
never selects its first alternative and `NotAllFieldsFilled` always does. -/
example : starSlots == some ([
    answer true [false, true] false false false, answer true [true, false] true false false,
    answer true [true, true] true false false, answer true [false, true] false false true], true) := by
  native_decide

/-- `QStarLists.json` agrees with the Kernel on every row. Each list is scanned in authored order, each star in
row order and one star after the other: a `…Last` table whose star of `T` reaches row 3 first aborts and its
`…First` twin does not, unless the earlier operand cannot decide, as `MoreThanOneFieldFilled` after `A`, `R*/X`
over an `R` without a filled `X`, or `FieldsNotCollectivelyFilled`'s fresh second scan; an operator reading every
cell aborts in either order; a filter dropping row 3 keeps every scan from it, a third operand and an unfiltered star after it included. An absent `T` leaves `FfStop`'s first
alternative holding, so it never selects its second. -/
example : starLists == some ([
    answer true [true, false] true false false, answer true [true, true] true false true,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, false] true false false, answer true [false, true] false false true,
    answer true [false, true] false false true, answer true [true, false] true false true,
    answer true [true, false] true false false, answer true [true, false] true false false,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, true] true false true, answer true [true, true] true false true,
    answer true [true, false] true false true, answer true [true, false] true false true,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [true, true] true false true, answer true [true, true] true false true,
    answer true [false, true] false false true, answer true [false, true] false false false,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [true, false] true false true, answer true [true, false] true false true,
    answer true [true, false] true false true, answer true [true, false] true false true,
    answer true [true, false] true false true, answer true [true, false] true false true,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, false] true false true, answer true [true, false] true false false,
    answer true [true, true] true false true, answer true [true, true] true false false],
    true) := by
  native_decide

end A12Kernel.Dm.ComputationTableStarListLocks
