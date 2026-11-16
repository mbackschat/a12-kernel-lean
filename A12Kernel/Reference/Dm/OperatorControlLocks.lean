module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Sample controls for the operator shapes FC7 admits

The [control capture](../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/MANIFEST.sha256)
holds, over a root `P` whose String `K` a rule `ReqK` requires, one control per seam of the shapes FC7
admits into the test data generator. Each rule but `ReqK` ends in `Or FieldFilled(T)`, so that it reads
its error field `T` and holds only with `T` empty:

| Control | Shape | Accepted |
|---|---|---|
| GqNo, GqAlo | a filtered starred field in `NoGroupFilled` and `AtLeastOneGroupFilled`, beside a ban on every `Y` | none, since the filter reads every banned `Y` as 0 and keeps no row; and a row with `X` but no `Y`, which the same false filter drops |
| SotF | a filtered `SumOfTerms` that must equal 1, `X` banned and `Y` nonnegative | one instantiated row, as three declared slots would sum at least 3 |
| SopU | `SumOfProducts` that must equal 6, every `Qty` banned | none, an absent factor reading 0 |
| CatSat, CatU, CatFirst | the starred category read under the value-list quantifiers and `FirstFilledValue` | a `b` row, none once `b` is banned too, and a `Low` row before a `High` one |
| DrSat, DrEmpty | the `DateRange` constructor against a stored range | the exact range, and an empty start leaving both polarities silent |
| VadSat, VadEmpty | `ValueAsDate` with `FirstDay` and `LastDay` | an omitted day with the month's first day, and an empty source leaving both comparisons silent |
| FvRound, FvAbs, FvEmpty | the four `…Value` field forms | an amount from 1.5 below 2, the amount -1.5, and none, an empty amount reading 0 |
| FvnSat, FvnCat, FvnEmpty | `FieldValueAsNumber` over an Enumeration, stored and by category | `12`, `b`, and none, an empty source reading 0 |

Each removal model, a contradictory control without one rule, shows whether that rule belongs to the
irreducible explanation: each does but `ReqK` beside `GqNo` and `CatU`, whose `No` quantifiers fire on an
empty root. The mixed-list models measure the group-list pair beside its field-fill twin over
the same list: a starred field beside a fixed group, a plain field, a starred group or another group's
starred field, filtered or not. The pair and its twin agree in codes, types and both pointer lists on
every document. L_BigCap repeats the filtered pair, its twin and the filtered `SumOfTerms` over a
capacity-150 group, above the reopened product of 100 where a filter may skip unoccupied slots. The eight computation models carry the same shapes as computation operations and
preconditions. Every row agrees with the Kernel on its codes through the Lean document route, and every
computation row on its computed outcomes, both strategies agreeing. -/

namespace A12Kernel.Dm.OperatorControlLocks

open Lean CaptureCodes

private def admitted : List (String × Capture) := [
  ("CatFirst",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/CatFirst.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-CatFirst.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-CatFirst.json" }),
  ("CatSat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/CatSat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-CatSat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-CatSat.json" }),
  ("CatU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/CatU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-CatU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-CatU.json" }),
  ("CatU-noForbidA",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/CatU-noForbidA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-CatU-noForbidA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-CatU-noForbidA.json" }),
  ("CatU-noForbidB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/CatU-noForbidB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-CatU-noForbidB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-CatU-noForbidB.json" }),
  ("CatU-noNeedHigh",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/CatU-noNeedHigh.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-CatU-noNeedHigh.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-CatU-noNeedHigh.json" }),
  ("CatU-noReqK",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/CatU-noReqK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-CatU-noReqK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-CatU-noReqK.json" }),
  ("DrEmpty",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/DrEmpty.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-DrEmpty.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-DrEmpty.json" }),
  ("DrSat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/DrSat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-DrSat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-DrSat.json" }),
  ("FvAbs",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvAbs.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvAbs.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvAbs.json" }),
  ("FvEmpty",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvEmpty.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvEmpty.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvEmpty.json" }),
  ("FvEmpty-noForbidAmt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvEmpty-noForbidAmt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvEmpty-noForbidAmt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvEmpty-noForbidAmt.json" }),
  ("FvEmpty-noReqK",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvEmpty-noReqK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvEmpty-noReqK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvEmpty-noReqK.json" }),
  ("FvEmpty-noZero",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvEmpty-noZero.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvEmpty-noZero.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvEmpty-noZero.json" }),
  ("FvRound",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvRound.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvRound.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvRound.json" }),
  ("FvnCat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvnCat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvnCat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvnCat.json" }),
  ("FvnEmpty",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvnEmpty.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvnEmpty.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvnEmpty.json" }),
  ("FvnEmpty-noForbidNE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvnEmpty-noForbidNE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvnEmpty-noForbidNE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvnEmpty-noForbidNE.json" }),
  ("FvnEmpty-noReqK",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvnEmpty-noReqK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvnEmpty-noReqK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvnEmpty-noReqK.json" }),
  ("FvnEmpty-noZero",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvnEmpty-noZero.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvnEmpty-noZero.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvnEmpty-noZero.json" }),
  ("FvnSat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/FvnSat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-FvnSat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-FvnSat.json" }),
  ("GqAlo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/GqAlo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-GqAlo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-GqAlo.json" }),
  ("GqNo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/GqNo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-GqNo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-GqNo.json" }),
  ("GqNo-noForbidY",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/GqNo-noForbidY.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-GqNo-noForbidY.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-GqNo-noForbidY.json" }),
  ("GqNo-noNeedX",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/GqNo-noNeedX.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-GqNo-noNeedX.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-GqNo-noNeedX.json" }),
  ("GqNo-noReqK",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/GqNo-noReqK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-GqNo-noReqK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-GqNo-noReqK.json" }),
  ("SopU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/SopU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-SopU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-SopU.json" }),
  ("SopU-noForbidQty",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/SopU-noForbidQty.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-SopU-noForbidQty.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-SopU-noForbidQty.json" }),
  ("SopU-noReqK",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/SopU-noReqK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-SopU-noReqK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-SopU-noReqK.json" }),
  ("SopU-noSopNe",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/SopU-noSopNe.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-SopU-noSopNe.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-SopU-noSopNe.json" }),
  ("SotF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/SotF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-SotF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-SotF.json" }),
  ("VadEmpty",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/VadEmpty.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-VadEmpty.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-VadEmpty.json" }),
  ("VadSat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/VadSat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-VadSat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-VadSat.json" }),
  ("L_BigCap",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/L_BigCap.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-L_BigCap.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-L_BigCap.json" }),
  ("M_ALOFmix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_ALOFmix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_ALOFmix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_ALOFmix.json" }),
  ("M_ALOFmixU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_ALOFmixU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_ALOFmixU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_ALOFmixU.json" }),
  ("M_ALOFsg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_ALOFsg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_ALOFsg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_ALOFsg.json" }),
  ("M_ALOmix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_ALOmix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_ALOmix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_ALOmix.json" }),
  ("M_ALOmixU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_ALOmixU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_ALOmixU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_ALOmixU.json" }),
  ("M_ALOsg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_ALOsg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_ALOsg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_ALOsg.json" }),
  ("M_NFF2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NFF2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NFF2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_NFF2.json" }),
  ("M_NFFmix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NFFmix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NFFmix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_NFFmix.json" }),
  ("M_NFFmixU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NFFmixU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NFFmixU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_NFFmixU.json" }),
  ("M_NFFsg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NFFsg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NFFsg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_NFFsg.json" }),
  ("M_NGF2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NGF2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NGF2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_NGF2.json" }),
  ("M_NGFmix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NGFmix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NGFmix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_NGFmix.json" }),
  ("M_NGFmixU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NGFmixU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NGFmixU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_NGFmixU.json" }),
  ("M_NGFseal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NGFseal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NGFseal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_NGFseal.json" }),
  ("M_NGFsg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NGFsg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NGFsg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-M_NGFsg.json" })]

private def allRows : Option (List (String × List (String × String × List String × List String))) :=
  admitted.mapM fun (name, capture) => (rows capture).map (name, ·)

/-- Every row of the 49 rule models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.map (·.2.length), ms.all (·.2.all fun (_, _, k, l) => k == l))) =
    some ([8, 8, 8, 8, 8, 8, 8, 6, 6, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 5, 5, 5, 5, 7, 6, 6, 7, 7, 7, 5, 7, 7, 5, 5, 7, 7, 5, 5, 7, 7, 7, 5], true) := by
  native_decide

/-- The names of each control's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.filterMap fun (model, rs) =>
    if model.startsWith "M_" || model.startsWith "L_" then none
    else some (model, rs.filterMap fun (name, _, codes, _) => if codes.isEmpty then some name else none))

/-- Each contradictory control accepts no listed document, each removal of an explanation member accepts
one, and each satisfiable control accepts only its intended documents. -/
example : accepted = some [
    ("CatFirst", ["cb"]),
    ("CatSat", ["b", "cb", "bc", "zb"]),
    ("CatU", []),
    ("CatU-noForbidA", ["a"]),
    ("CatU-noForbidB", ["b", "cb", "bc", "zb"]),
    ("CatU-noNeedHigh", ["c", "kOnly"]),
    ("CatU-noReqK", []),
    ("DrEmpty", ["sEmpty"]),
    ("DrSat", ["match"]),
    ("FvAbs", ["aNeg1_5"]),
    ("FvEmpty", []),
    ("FvEmpty-noForbidAmt", ["a1_5", "a1_99", "a1_49", "a1", "a2", "aNeg1_5"]),
    ("FvEmpty-noReqK", ["none"]),
    ("FvEmpty-noZero", ["kOnly"]),
    ("FvRound", ["a1_5", "a1_99"]),
    ("FvnCat", ["cb"]),
    ("FvnEmpty", []),
    ("FvnEmpty-noForbidNE", ["n1", "n12", "n30"]),
    ("FvnEmpty-noReqK", ["none"]),
    ("FvnEmpty-noZero", ["ca", "cb", "kOnly"]),
    ("FvnSat", ["n12"]),
    ("GqAlo", ["xOnly"]),
    ("GqNo", []),
    ("GqNo-noForbidY", ["xY1"]),
    ("GqNo-noNeedX", ["xOnly", "kOnly"]),
    ("GqNo-noReqK", []),
    ("SopU", []),
    ("SopU-noForbidQty", ["a2q3", "a6q1"]),
    ("SopU-noReqK", ["none"]),
    ("SopU-noSopNe", ["a6", "kOnly"]),
    ("SotF", ["y0", "zOnly"]),
    ("VadEmpty", ["pdEmpty"]),
    ("VadSat", ["partialFirst"])] := by
  native_decide

/-- The Kernel codes of every row of one model. -/
private def codesOf (model : String) : Option (List (List String)) := do
  let (_, rs) ← (← allRows).find? (·.1 == model)
  pure (rs.map (·.2.2.1))

/-- The group-list pair holding a starred field fires exactly where its field-fill twin does. -/
example : [("NGFmix", "NFFmix"), ("ALOmix", "ALOFmix"), ("NGFmixU", "NFFmixU"), ("ALOmixU", "ALOFmixU"),
    ("NGFsg", "NFFsg"), ("ALOsg", "ALOFsg"), ("NGF2", "NFF2")].all
    (fun (pair, twin) => (codesOf ("M_" ++ pair)).isSome && codesOf ("M_" ++ pair) == codesOf ("M_" ++ twin)) := by
  native_decide

/-- Per row of the capacity-150 model, its name and Kernel codes. -/
private def bigRows : Option (List (String × List String)) := do
  let (_, rs) ← (← allRows).find? (·.1 == "L_BigCap")
  pure (rs.map fun (name, _, codes, _) => (name, codes))

/-- Above a reopened product of 100 the pair still fires exactly where its twin does, and the filtered
`SumOfTerms` adds only instantiated rows: one row with `Y` 0 sums 1, where 150 slots would sum 150. -/
example : (bigRows.map fun rs => (rs.all fun (_, k) =>
      k.contains "NGF" == k.contains "NFF" && k.contains "ALOG" == k.contains "ALOF",
    rs.map fun (name, k) => (name, k.contains "SotF"))) =
    some (true, [("empty", false), ("oneY0", false), ("oneZ", false), ("x", false), ("xY", false),
      ("row120x", true), ("row120xy", true)]) := by
  native_decide

private def computations : List (String × Capture) := [
  ("C_CAT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/C_CAT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-C_CAT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-C_CAT.json" }),
  ("C_DR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/C_DR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-C_DR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-C_DR.json" }),
  ("C_FIRST",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/C_FIRST.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-C_FIRST.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-C_FIRST.json" }),
  ("C_FVN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/C_FVN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-C_FVN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-C_FVN.json" }),
  ("C_GQ",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/C_GQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-C_GQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-C_GQ.json" }),
  ("C_SOP",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/C_SOP.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-C_SOP.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-C_SOP.json" }),
  ("C_SOT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/C_SOT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-C_SOT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-C_SOT.json" }),
  ("C_VAD",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/C_VAD.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-C_VAD.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/artifact-C_VAD.json" })]

/-- Every computation model agrees with the Kernel's computed outcomes and formal-error channel on every
row, and its validation codes too. -/
example : computations.all (fun (_, c) =>
    ComputeCapture.agreed c.model c.request c.artifact &&
      ((rows c).map (·.all fun (_, _, k, l) => k == l)) == some true) := by
  native_decide

private def refused : List (String × String × String) := [
  ("CatOne", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/CatOne.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-CatOne.json"),
  ("CatOneNot", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/CatOneNot.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-CatOneNot.json"),
  ("M_ALOgrp", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_ALOgrp.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_ALOgrp.json"),
  ("M_ALOsealF", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_ALOsealF.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_ALOsealF.json"),
  ("M_NGFgrp", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/M_NGFgrp.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-M_NGFgrp.json"),
  ("S_AGFfilt", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/S_AGFfilt.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-S_AGFfilt.json"),
  ("S_AGFseal", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/S_AGFseal.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-S_AGFseal.json"),
  ("S_GFfilt", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/S_GFfilt.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-S_GFfilt.json"),
  ("S_GNCFseal", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/S_GNCFseal.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-S_GNCFseal.json"),
  ("S_GNFfilt", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/S_GNFfilt.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-S_GNFfilt.json"),
  ("S_NAGFseal", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/S_NAGFseal.json",
    include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14/request-S_NAGFseal.json")]

/-- Whether Lean's rule check admits every rule of a model; `none` where the model does not read. -/
private def leanAdmitsAll (model request : String) : Option Bool := do
  let dm ← ((parseModelJson model).bind (readModel ·)).toOption
  let world := SampleAcceptanceCapture.requestWorld (← (Json.parse request).toOption)
  let language ← Language.ofCode? dm.conditionLanguage
  pure (dm.rules.all fun rule => match checkValidationRule dm language rule world with | .ok _ => true | .error _ => false)

/-- Lean's rule check refuses each model the Kernel's model check refuses: a filter on a starred group, a
starred fixed group in the multi-operand trio and a starred subject of the singular value-list forms. -/
example : refused.all (fun (_, model, request) => leanAdmitsAll model request == some false) := by
  native_decide

end A12Kernel.Dm.OperatorControlLocks
