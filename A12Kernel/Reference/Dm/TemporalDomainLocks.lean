module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # The stored-text domain of every temporal declaration, and the fixed world (FC2)

The [domain capture](../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/MANIFEST.sha256)
declares one field per admitted Date format, per Time and DateTime carrier of the clock, complete-date
and date-time formats, per DateFragment format, per partial precision on each complete-date format, per
admitted DateRange pair and for three interpreted ranges, and stores one boundary text per row. It runs
in seven worlds: `Europe/Berlin` without a Base Year and with 2023, 2024, 1583 and 1500, and UTC without
one and with 1500. Each row's Kernel codes are compared with the formal findings of the Lean document
route, which reads the same model through the DM reader and converts each DateRange as the Kernel's
document deserializer does.

The [fixed-world capture](../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/MANIFEST.sha256)
runs `Today`, `Now` and `BaseYear` rules under `Europe/Berlin` and UTC, each at a request clock half an
hour before UTC midnight, which is after Berlin midnight, and at one carrying a millisecond remainder.
Its rows add the rules' codes on both sides, the Lean world being the request's clock and the model
zone's rules ([`requestWorld`](SampleAcceptanceCapture.lean)). The comparison is [`CaptureCodes.rows`](CaptureCodes.lean). -/

namespace A12Kernel.Dm.TemporalDomainLocks

open Lean CaptureCodes

private def worlds : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/DomB.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/request-DomB.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/artifact-DomB.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/DomB23.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/request-DomB23.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/artifact-DomB23.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/DomB24.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/request-DomB24.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/artifact-DomB24.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/DomB1583.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/request-DomB1583.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/artifact-DomB1583.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/DomB1500.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/request-DomB1500.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/artifact-DomB1500.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/DomU.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/request-DomU.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/artifact-DomU.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/DomU1500.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/request-DomU1500.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/artifact-DomU1500.json" }]

private def allRows : Option (List (List (String × String × List String × List String))) :=
  worlds.mapM rows

/-- Every one of the 1,614 rows in the seven worlds has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ws => (ws.map List.length, ws.all (·.all fun (_, _, k, l) => k == l))) =
    some ([681, 137, 137, 137, 137, 248, 137], true) := by
  native_decide

/-- Every row's acceptance agrees with the Kernel's under both relations too. -/
example : worlds.all (fun w => (SampleAcceptanceCapture.agreed w.model w.request w.artifact).isSome) := by
  native_decide

/-- The codes of the named rows in the world at `index`, as `(text, codes)`. -/
private def pick (index : Nat) (names : List String) : Option (List (String × List String)) := do
  let ws ← allRows
  let rs ← ws[index]?
  names.mapM fun name => do
    let (_, text, codes, _) ← rs.find? (·.1 == name)
    pure (text, codes)

/-- Separating rows, each against the neighbour that differs in one respect. A blank around a valid Date
or clock is the universal blank check, not a format failure. A wall time Berlin skips is admitted. A
range whose first two pieces convert is stored as their rendering, so a third piece is ignored and an
inverted first pair stays inverted, while a malformed second piece fails. -/
example : pick 0 ["D_iso#22", "D_iso#23", "T_clock#9", "DT_stamp#0", "DT_stamp#2",
      "R_dot_s#6", "R_dot_s#15", "R_dot_s#20", "R_dot_s#16", "R_dot_s#19", "R_iso_s#9", "R_y_s#7",
      "R_m_s#7", "R_md_s#6"] =
    some [(" 2024-03-05", ["blank"]), ("2024-03-05 ", ["blank"]), (" 12:30:00", ["blank"]),
      ("2024-03-31T02:30:00", []), ("2024-03-31T01:59:59", []),
      ("01.01.2024-31.12.2024-01.01.2025", []), ("01.01.2024-31.12.2024-x", []),
      ("31.12.2024-01.01.2024-01.01.2025", ["datumBereichNichtGueltig"]),
      ("01.01.2024-31.12.2024x", ["datumBereichFormatFalsch"]),
      ("01.01.2024--31.12.2024", ["datumBereichFormatFalsch"]),
      ("2024-01-01/2024-12-31/2025-01-01", []), ("2024/2025/2026", []), ("06/09/10", []),
      ("01-01/12-31/01-01", [])] := by
  native_decide

/-- An uninterpreted wrapping day-and-month range stays in the Base Year, where its reality is asked
before its order: under 2023 an end of 29 February is a format failure, under 2024 the pair is inverted. -/
example : [pick 1 ["R_dd_s#3", "R_md_s#3", "R_dd_s#2"], pick 2 ["R_dd_s#3", "R_md_s#3", "R_dd_s#2"]] =
    [some [("01.03-29.02", ["datumBereichFormatFalsch"]), ("03-01/02-29", ["datumBereichFormatFalsch"]),
        ("29.02-01.03", ["datumBereichFormatFalsch"])],
      some [("01.03-29.02", ["datumBereichNichtGueltig"]), ("03-01/02-29", ["datumBereichNichtGueltig"]),
        ("29.02-01.03", [])]] := by
  native_decide

/-- Under UTC a Julian leap day is real and reads as its Julian instant's proleptic date, under Berlin it
is unreal. So a stored 29 February 1500 is below the floor under UTC and a format failure under Berlin;
the range `29.02.1500-01.03.1500` reads as 10 March to 1 March and is inverted under UTC; and under Base
Year 1500 a yearless `02-29` is below the floor under UTC and a format failure under Berlin, while the
ordered pair `29.02-01.03` is inverted under UTC and the wrapping `01.03-29.02` ordered, so floored. -/
example : [pick 0 ["D_iso#6", "R_dot_s#13"], pick 5 ["D_iso#6", "R_dot_s#13"],
      pick 4 ["D_md#0", "R_dd_s#2", "R_dd_s#3"], pick 6 ["D_md#0", "R_dd_s#2", "R_dd_s#3"]] =
    [some [("1500-02-29", ["datumFormatFalsch"]), ("29.02.1500-01.03.1500", ["datumBereichFormatFalsch"])],
      some [("1500-02-29", ["datumFalsch"]), ("29.02.1500-01.03.1500", ["datumBereichNichtGueltig"])],
      some [("02-29", ["datumFormatFalsch"]), ("29.02-01.03", ["datumBereichFormatFalsch"]),
        ("01.03-29.02", ["datumBereichFormatFalsch"])],
      some [("02-29", ["datumFalsch"]), ("29.02-01.03", ["datumBereichNichtGueltig"]),
        ("01.03-29.02", ["datumBereichDatumFalsch"])]] := by
  native_decide

/-! ## The effective spelling of an interpreted range

The [effective-spelling capture](../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/MANIFEST.sha256)
declares a dotted and a month-only `FROM` range in both orders under `Europe/Berlin` (`XDot`, `XMm`), with
a Date and a complete-date range holding Berlin's skipped midnight of 1893-04-01, and two same-class fields
whose endpoint rules fire when two spellings read differently (`YDot`, `YMm`). FC2's control `TSpell` asks
for a month-only field behind a dotted leader whose end day is 20, which only the leader's spelling writes. -/

private def spellingCaptures : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/XDot.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/request-XDot.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/artifact-XDot.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/XMm.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/request-XMm.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/artifact-XMm.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/YDot.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/request-YDot.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/artifact-YDot.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/YMm.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/request-YMm.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/artifact-YMm.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/TSpell.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/request-TSpell.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/artifact-TSpell.json" }]

private def spellingRows : Option (List (List (String × String × List String × List String))) :=
  spellingCaptures.mapM rows

/-- Every row of the five models, rule messages included, has the Kernel's codes on the Lean route. -/
example : (spellingRows.map fun ws => (ws.map List.length, ws.all (·.all fun (_, _, k, l) => k == l))) =
    some ([18, 11, 5, 4, 6], true) := by
  native_decide

/-- The codes of the named rows in the spelling model at `index`. -/
private def pickSpelling (index : Nat) (names : List String) : Option (List (List String)) := do
  let rs ← (← spellingRows)[index]?
  names.mapM fun name => do
    let (_, _, codes, _) ← rs.find? (·.1 == name)
    pure codes

/-- A month-only field behind a dotted leader accepts the leader's spelling `15.03-20.10`, which carries
days its own format cannot write, and refuses it as leader. Its own `03/10` reads the endpoints of the
leader's rendering `01.03-01.10` and not those of `01.03-31.10`; behind a month-only leader a dotted
`15.03-20.10` reads as `03/10`. Berlin's skipped midnight is a stored Date and a range endpoint. `TSpell`
accepts the leader's spelling and refuses the field's own `03/10`, whose end day is 1. -/
example : [pickSpelling 0 ["R_mfrom#0", "D#0", "R#0", "R#1"], pickSpelling 1 ["R_mfrom#0"],
      pickSpelling 2 ["p0", "p3"], pickSpelling 3 ["p0"], pickSpelling 4 ["leader", "own", "empty"]] =
    [some [[], [], [], []], some [["datumBereichTrennerFehlt"]], some [[], ["EDiff"]], some [[]],
      some [[], ["MDay"], ["MFilled"]]] := by
  native_decide

/-! ## A format-less declaration and a Date-valued computation

The [format-less capture](../../../evidence/kernel-31.3.1/captures/fc2-format-less-2026-11-14/MANIFEST.sha256) stores texts in a DATE, TIME and
DATE_TIME declared without a format, each beside its twin declared with the kind's default and a rule
firing when the two read differently. FC2's control `TDateComp` in the
[Date-computation capture](../../../evidence/kernel-31.3.1/captures/fc2-date-computation-2026-11-14/MANIFEST.sha256) computes `E` as
`AddDays(D, 1)` and asks `E` to be 1 March 2024, which leaves `D` only the leap day; its twin drops the
computation. -/

private def defaultCaptures : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-format-less-2026-11-14/FLess.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-format-less-2026-11-14/request-FLess.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-format-less-2026-11-14/artifact-FLess.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-date-computation-2026-11-14/TDateComp.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-date-computation-2026-11-14/request-TDateComp.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-date-computation-2026-11-14/artifact-TDateComp.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-date-computation-2026-11-14/TDateComp-noEComp.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-date-computation-2026-11-14/request-TDateComp-noEComp.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-date-computation-2026-11-14/artifact-TDateComp-noEComp.json" }]

private def defaultRows : Option (List (List (String × String × List String × List String))) :=
  defaultCaptures.mapM rows

/-- Every row of the three requests, generated computation messages included, has the Kernel's codes on
the Lean route. -/
example : (defaultRows.map fun ws => (ws.map List.length, ws.all (·.all fun (_, _, k, l) => k == l))) =
    some ([23, 6, 6], true) := by
  native_decide

/-- The codes of the named rows in the request at `index`. -/
private def pickDefault (index : Nat) (names : List String) : Option (List (List String)) := do
  let rs ← (← defaultRows)[index]?
  names.mapM fun name => do
    let (_, _, codes, _) ← rs.find? (·.1 == name)
    pure codes

/-- A format-less field stores its kind's default spelling alone and reads as its default-format twin,
a skipped wall label one gap later included; `05.03.2024` and `12:30` are format failures. The
computation refuses a stored `E` that is not `D` plus one day, and without it `2024-02-28` is accepted. -/
example : [pickDefault 0 ["FD 2024-03-05", "FD 05.03.2024", "FT 12:30", "FS 2024-03-31T02:30:00",
      "FD!=D", "FSgap"], pickDefault 1 ["leap", "feb28"], pickDefault 2 ["feb28"]] =
    [some [[], ["datumFormatFalsch"], ["datumFormatFalsch"], [], ["DDiff"], []],
      some [[], ["EComp"]], some [[]]] := by
  native_decide

/-! ## The fixed world -/

private def fixedWorlds : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/WB.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/request-WB-mid.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/artifact-WB-mid.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/WB.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/request-WB-ms.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/artifact-WB-ms.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/WU.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/request-WU-mid.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/artifact-WU-mid.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/WU.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/request-WU-ms.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/artifact-WU-ms.json" }]

private def fixedRows : Option (List (List (String × String × List String × List String))) :=
  fixedWorlds.mapM rows

/-- Every row of the four (zone, clock) requests has the Kernel's codes on the Lean document route. -/
example : (fixedRows.map fun ws => (ws.map List.length, ws.all (·.all fun (_, _, k, l) => k == l))) =
    some ([13, 13, 13, 13], true) := by
  native_decide

/-- The codes of the named rows in the fixed-world request at `index`. -/
private def pickFixed (index : Nat) (names : List String) : Option (List (String × List String)) := do
  let rs ← (← fixedRows)[index]?
  names.mapM fun name => do
    let (_, text, codes, _) ← rs.find? (·.1 == name)
    pure (text, codes)

/-- At 23:30 UTC `Today` is the next day under Berlin and the same day under UTC, and `Now` equals the
wall label of its own zone. With a 700-millisecond remainder `Now` lies after a whole second's label and
before the next one. `BaseYear` against a Date reads as its first day, against a Number as the year. -/
example : [pickFixed 0 ["D#1", "D#2", "DT#5"], pickFixed 2 ["D#1", "D#2", "DT#6"],
      pickFixed 3 ["DT#8", "DT#9", "D#3", "D#4", "N#10", "N#11"]] =
    [some [("2026-11-14", ["ByDate", "NwDate", "TdDiff", "TdLt"]), ("2026-11-15", ["ByDate", "NwDate", "TdEq"]),
        ("2026-11-15T00:30:00", ["NwEq", "NwGe"])],
      some [("2026-11-14", ["ByDate", "NwDate", "TdEq"]), ("2026-11-15", ["ByDate"]),
        ("2026-11-14T23:30:00", ["NwEq", "NwGe"])],
      some [("2026-11-14T10:00:00", ["NwLt"]), ("2026-11-14T10:00:01", ["NwGe"]),
        ("2019-12-31", ["NwDate", "TdLt"]), ("2020-01-01", ["ByDate", "NwDate", "TdLt"]),
        ("2020", ["ByNum"]), ("2019", [])]] := by
  native_decide

/-! ## Base Year bounds

The [Base Year bounds capture](../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/MANIFEST.sha256)
declares under UTC a month-only Date `Month`, a month-only DateRange `Window`, a `MM-dd` Date `DM`, Number
targets computed as the year of `Month`, of each `Window` endpoint and of `DM`, and the rule
`YearFromDate(Month) > 5`, at the Base Years -1, 0, 1, 1500, 9999 and 10000. -/

private def baseYears : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/BY_m1.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/request-BY_m1.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/artifact-BY_m1.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/BY_z.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/request-BY_z.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/artifact-BY_z.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/BY_one.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/request-BY_one.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/artifact-BY_one.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/BY_y1500.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/request-BY_y1500.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/artifact-BY_y1500.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/BY_top.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/request-BY_top.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/artifact-BY_top.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/BY_big.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/request-BY_big.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/artifact-BY_big.json" }]

/-- Per row: its name, whether the validation codes agree and whether the computed outcomes and the
computation's formal-error channel agree; `none` where Lean does not represent the document. -/
private def baseYearRows (c : Capture) : Option (List (String × Option Bool × Bool)) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let artifact ← (Json.parse c.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let sort (codes : List String) := (codes.toArray.qsort (· < ·)).toList
  let codes := prepareCodes world dm
  let planned := ComputeCapture.planned? dm world
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let kernel ← kernelCodes kernelRow
    pure (name, (codes.bind (·.codes doc)).map (sort · == sort kernel),
      planned.bind (ComputeCapture.leanOutcomesPlanned dm · doc) == ComputeCapture.kernelOutcomes kernelRow)

/-- From Base Year 1 to 9999 every row agrees, codes and computations, and a stored `MM-dd` draws the
format error under 10000 as under -1 and 0. Under a Base Year below 1 Lean does not represent a document
filling `Month` or `Window`, which the Kernel admits while each read completing its year faults, the
residual the carriers lock below also shows. Under 10000 the formally invalid `DM` reads as empty, so a
computation reading it stores 0 on both. -/
example : baseYears.mapM baseYearRows =
    some [
      [("seeded", none, false), ("unseeded", none, false), ("dayMonth", some true, true), ("monthOnly", none, false)],
      [("seeded", none, false), ("unseeded", none, false), ("dayMonth", some true, true), ("monthOnly", none, false)],
      [("seeded", some true, true), ("unseeded", some true, true), ("dayMonth", some true, true), ("monthOnly", some true, true)],
      [("seeded", some true, true), ("unseeded", some true, true), ("dayMonth", some true, true), ("monthOnly", some true, true)],
      [("seeded", some true, true), ("unseeded", some true, true), ("dayMonth", some true, true), ("monthOnly", some true, true)],
      [("seeded", some true, true), ("unseeded", some true, true), ("dayMonth", some true, true), ("monthOnly", some true, true)]] := by
  native_decide

/-! ## Year shifts past the first year and past the millisecond range

The [boundary capture](../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/MANIFEST.sha256)
shifts the UTC Date `2024-06-01` by `AddYears` amounts 0, -2024, -2025, 300000000, -300000000 and
2147483647, computes `YearFromDate` of the landing into a Number target seeded 99, and fires one rule per
year 0, 1, 2 and 2024 it compares that extraction with. -/

private def yearShifts : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/shift-0.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-shift-0.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-shift-0.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/shift--2024.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-shift--2024.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-shift--2024.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/shift--2025.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-shift--2025.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-shift--2025.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/shift-300000000.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-shift-300000000.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-shift-300000000.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/shift--300000000.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-shift--300000000.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-shift--300000000.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/shift-2147483647.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-shift-2147483647.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-shift-2147483647.json" }]

/-- The year extractor reads the landing's year of era, so year 0 reads 1 and year -1 reads 2, and a landing
outside the signed 64-bit millisecond range is an evaluation failure: every rule reaching it fires, and the
computation clears its target with `berechnungsWertFehler`. -/
example : yearShifts.mapM baseYearRows =
    some [[("shift-0", some true, true)], [("shift--2024", some true, true)], [("shift--2025", some true, true)],
      [("shift-300000000", some true, true)], [("shift--300000000", some true, true)],
      [("shift-2147483647", some true, true)]] := by
  native_decide

/-! The same capture's era models shift `2024-02-29` and `2024-06-01` by `AddYears` amounts 0, -1000,
-2023, -2024, -2025, -2028, -4024 and -400000 under UTC and `Europe/Berlin`, computing the day, month and
year of the landing and its year and day differences from the source, with rules on the landing being
earlier and on a 29th; and, in separate models, compute the landing into a `yyyy-MM-dd` Date target. -/

private def eraShifts : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/EraU.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-EraU.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-EraU.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/EraB.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-EraB.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-EraB.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/EraTU.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-EraTU.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-EraTU.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/EraTB.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/request-EraTB.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-boundary-2026-11-14/artifact-EraTB.json" }]

/-- Year 0 and every fourth year below it are leap years, the year reads as its year of era, the
differences count proleptic years and days, and a Date target renders and judges the year of era, so a
landing at year -2000 stores `2001-06-01` and one at year 0 errors as year 1. -/
example : (eraShifts.mapM baseYearRows).map (·.map fun rows => (rows.length, rows.all fun (_, codes, outcomes) =>
      codes == some true && outcomes)) =
    some [(16, true), (16, true), (8, true), (8, true)] := by
  native_decide


/-! ## Date construction past the first year and past the millisecond range

The [constructor capture](../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/MANIFEST.sha256)
constructs, under UTC, `Date("01", "01", Year)` at years 0 and 1, and a Date whose year is that of
`2024-06-01` shifted by 292276970 years, 292278994, on December 31 under `<`, `Valid` and `Invalid`, on
August 17 and 18, the last day whose midnight fits the millisecond `Date` and the first that does not, and
on the unreal September 31. -/

private def constructions : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/year-0-true.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-year-0-true.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-year-0-true.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/year-0-false.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-year-0-false.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-year-0-false.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/year-1-true.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-year-1-true.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-year-1-true.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/year-1-false.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-year-1-false.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-year-1-false.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/boundary-less.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-boundary-less.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-boundary-less.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/boundary-valid.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-boundary-valid.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-boundary-valid.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/boundary-invalid.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-boundary-invalid.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-boundary-invalid.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/edge-in.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-edge-in.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-edge-in.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/edge-out.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-edge-out.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-edge-out.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/unreal-past.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/request-unreal-past.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-constructor-boundaries-2026-11-14/artifact-unreal-past.json" }]

/-- Per row: its name and the authored rules' messages on the Kernel and in Lean, each as its code and
whether it reports a runtime failure. The Kernel reports one with empty reference and fill lists, and
every captured condition reads a field, which a message of the condition names. -/
private def constructionRows (c : Capture) :
    Option (List (String × List (String × Bool) × List (String × Bool))) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let artifact ← (Json.parse c.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let language ← Language.ofCode? dm.conditionLanguage
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let codes := prepareCodes world dm
  let checkedRules := dm.rules.mapM fun rule => (checkValidationRule dm language rule world).toOption
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    if (kernelRow.getObjValAs? Bool "enginesAgree").toOption != some true then none
    let engine ← (kernelRow.getObjValAs? (Array Json) "engines").toOption >>= (·[0]?)
    let kernel ← (engine.getObjValAs? (Array Json) "messages").toOption >>= (·.toList.mapM fun message => do
      let referenced ← (message.getObjValAs? (Array Json) "referenced").toOption
      let fill ← (message.getObjValAs? (Array Json) "fillToFix").toOption
      pure ((← (message.getObjValAs? String "code").toOption), referenced.isEmpty && fill.isEmpty))
    let validated ← codes.bind (·.validated doc)
    let lean ← (← checkedRules).flatMapM fun checkedRule => do
      let messages ← (runValidationRule world validated checkedRule).toOption
      pure (messages.map fun message => (message.errorCode, message.origin == .runtimeFailure))
    pure (name, kernel, lean)

/-- Year 0 is unreal and year 1 real; a real label whose midnight leaves the millisecond `Date` fails every
rule reaching it, whatever the operator, while the day before it is real and an unreal label past it stays
unreal, so reality is judged before the range. -/
example : (constructions.mapM constructionRows == some [
    [("year-0-true", [], [])],
    [("year-0-false", [("DATE_REALITY", false)], [("DATE_REALITY", false)])],
    [("year-1-true", [("DATE_REALITY", false)], [("DATE_REALITY", false)])],
    [("year-1-false", [], [])],
    [("boundary-less", [("RANGE_BOUNDARY", true)], [("RANGE_BOUNDARY", true)])],
    [("boundary-valid", [("RANGE_BOUNDARY", true)], [("RANGE_BOUNDARY", true)])],
    [("boundary-invalid", [("RANGE_BOUNDARY", true)], [("RANGE_BOUNDARY", true)])],
    [("edge-in", [("RANGE_BOUNDARY", false)], [("RANGE_BOUNDARY", false)])],
    [("edge-out", [("RANGE_BOUNDARY", true)], [("RANGE_BOUNDARY", true)])],
    [("unreal-past", [], [])]]) = true := by
  native_decide

/-! ## Yearless carriers beyond the Base Years 1 to 9999 (FC2b)

The [carrier capture](../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/MANIFEST.sha256)
reads stored `MM` and `MM-dd` Dates, `MM` DateRanges, omitted-year constants and both `BaseYear` sources
under UTC at Base Years from -2147483648 to 2147483647, and keeps five models whose Kernel runtime fails to
load. Each row compares the codes and computed outcomes as above, and each authored rule's message as its
code and whether it is a runtime fault, the Kernel's carrying no references. -/

private def carriers : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ymin.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Ymin.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Ymin.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ynldout.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Ynldout.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Ynldout.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ynmsin.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Ynmsin.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Ynmsin.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Yn5.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Yn5.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Yn5.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ym1.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Ym1.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Ym1.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Yz.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Yz.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Yz.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Yctl.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Yctl.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Yctl.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ytop.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Ytop.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Ytop.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ybig.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Ybig.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Ybig.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Y5.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Y5.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Y5.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ymsok.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Ymsok.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Ymsok.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Yldout.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Yldout.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Yldout.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ymax.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/request-BB_Ymax.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/artifact-BB_Ymax.json" }]

private def unrunnable : List String := [
  include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ynld.json",
  include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ynmsout.json",
  include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ynms.json",
  include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ymsout.json",
  include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Yld.json"]

/-- Per row: its name, whether the codes agree, whether the computed outcomes agree, and whether the
authored rules' messages agree as code and fault; `none` where Lean does not represent the document. -/
private def carrierRows (c : Capture) : Option (List (String × Option Bool × Bool × Option Bool)) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let artifact ← (Json.parse c.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let language ← Language.ofCode? dm.conditionLanguage
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let sort (codes : List String) := (codes.toArray.qsort (· < ·)).toList
  let sortPairs (pairs : List (String × Bool)) :=
    (pairs.toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && !a.2 && b.2))).toList
  let ruleCodes := dm.rules.map (·.errorCode)
  let codes := prepareCodes world dm
  let planned := ComputeCapture.planned? dm world
  let checkedRules := dm.rules.mapM fun rule => (checkValidationRule dm language rule world).toOption
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let kernel ← kernelCodes kernelRow
    let engine ← (kernelRow.getObjValAs? (Array Json) "engines").toOption >>= (·[0]?)
    let kernelRules ← (engine.getObjValAs? (Array Json) "messages").toOption >>= (·.toList.filterMapM fun message => do
      let code ← (message.getObjValAs? String "code").toOption
      let referenced ← (message.getObjValAs? (Array Json) "referenced").toOption
      pure (if ruleCodes.contains code then some (code, referenced.isEmpty) else none))
    let leanRules := (codes.bind (·.validated doc)).bind fun validated => checkedRules.bind fun rules =>
      (rules.flatMapM fun checkedRule => do
        let messages ← (runValidationRule world validated checkedRule).toOption
        pure (messages.map fun message => (message.errorCode, message.origin == .runtimeFailure)))
    pure (name, (codes.bind (·.codes doc)).map (sort · == sort kernel),
      planned.bind (ComputeCapture.leanOutcomesPlanned dm · doc) == ComputeCapture.kernelOutcomes kernelRow,
      leanRules.map (sortPairs · == sortPairs kernelRules))

/-- Every `empty` row agrees: an omitted-year constant faults where its completion leaves year 1 or the
millisecond range, and the date-typed `BaseYear` reads 0 beyond ±999999999, as the Kernel's do. From 1 to
9999, and from 10000 where a stored `MM-dd` reads as empty, every row agrees. Every other row is refused:
Lean has no cell for a stored `MM` Date or month-only range completed below year 1 or past the millisecond
range, which the Kernel admits while every read completing it faults. So are the five models whose Kernel
runtime fails to load. -/
example : ((carriers.mapM carrierRows, unrunnable.map fun m => ((parseModelJson m).bind (readModel ·)).toOption.isNone) ==
    (some [
      [("filled", none, false, none), ("seeded", none, false, none), ("empty", some true, true, some true)],
      [("filled", none, false, none), ("seeded", none, false, none), ("empty", some true, true, some true)],
      [("filled", none, false, none), ("seeded", none, false, none), ("empty", some true, true, some true)],
      [("filled", none, false, none), ("seeded", none, false, none), ("empty", some true, true, some true)],
      [("filled", none, false, none), ("seeded", none, false, none), ("empty", some true, true, some true)],
      [("filled", none, false, none), ("seeded", none, false, none), ("empty", some true, true, some true)],
      [("filled", some true, true, some true), ("seeded", some true, true, some true), ("empty", some true, true, some true)],
      [("filled", some true, true, some true), ("seeded", some true, true, some true), ("empty", some true, true, some true)],
      [("filled", some true, true, some true), ("seeded", some true, true, some true), ("empty", some true, true, some true)],
      [("filled", some true, true, some true), ("seeded", some true, true, some true), ("empty", some true, true, some true)],
      [("filled", none, false, none), ("seeded", none, false, none), ("empty", some true, true, some true),
        ("late", none, false, none), ("lateDM", some true, true, some true)],
      [("filled", none, false, none), ("seeded", none, false, none), ("empty", some true, true, some true)],
      [("filled", none, false, none), ("seeded", none, false, none), ("empty", some true, true, some true)]],
     [true, true, true, true, true])) = true := by
  native_decide

/-! ## Comparisons, filters and day-month spellings beyond the Base Years 1 to 9999 (FC2b)

The [reads capture](../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/MANIFEST.sha256)
compares a year-bearing Date with omitted-year constants directly, in a precondition and in a `Having`
filter, reads a stored `MM-dd` through `FieldNotFilled`, and computes an `MM-dd` target and its readers; its
second set stores the `MMdd`, `ddMM` and `dd.MM.` Dates, the `MM` and `MM-dd` fragments and the `MM-dd` and
`dd.MM` DateRanges, all under UTC at the Base Years -1, 2000, 10000, 292278994 and 1000000000. -/

private def reads : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BR_Ym1.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BR_Ym1.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BR_Ym1.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BR_Yctl.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BR_Yctl.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BR_Yctl.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BR_Ybig.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BR_Ybig.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BR_Ybig.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BR_Ymsok.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BR_Ymsok.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BR_Ymsok.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BR_Yfar.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BR_Yfar.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BR_Yfar.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BS_Ym1.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BS_Ym1.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BS_Ym1.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BS_Yctl.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BS_Yctl.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BS_Yctl.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BS_Ybig.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BS_Ybig.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BS_Ybig.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BS_Ymsok.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BS_Ymsok.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BS_Ymsok.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BS_Yfar.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BS_Yfar.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BS_Yfar.json" }]

/-- Every row agrees but the `frags` rows under -1 and 1000000000, whose `MM` fragment is the stored
month-only cell the carriers lock refuses. A reached unreachable constant faults on every route, a
computation's even where its field is empty, a day-month Date or fragment reads as empty from 10000 and
as unknown below 1 and beyond ±999999999, a day-month DateRange is a range format failure at every Base
Year outside 1 to 9999, and a computed `MM-dd` target from 10000 errors while the call completes. -/
example : (reads.mapM carrierRows ==
    some [
      [("filled", some true, true, some true), ("nodm", some true, true, some true), ("empty", some true, true, some true)],
      [("filled", some true, true, some true), ("nodm", some true, true, some true), ("empty", some true, true, some true)],
      [("filled", some true, true, some true), ("nodm", some true, true, some true), ("empty", some true, true, some true)],
      [("filled", some true, true, some true), ("nodm", some true, true, some true), ("empty", some true, true, some true)],
      [("filled", some true, true, some true), ("nodm", some true, true, some true), ("empty", some true, true, some true)],
      [("days", some true, true, some true), ("frags", none, false, none), ("ranges", some true, true, some true), ("empty", some true, true, some true)],
      [("days", some true, true, some true), ("frags", some true, true, some true), ("ranges", some true, true, some true), ("empty", some true, true, some true)],
      [("days", some true, true, some true), ("frags", some true, true, some true), ("ranges", some true, true, some true), ("empty", some true, true, some true)],
      [("days", some true, true, some true), ("frags", some true, true, some true), ("ranges", some true, true, some true), ("empty", some true, true, some true)],
      [("days", some true, true, some true), ("frags", none, false, none), ("ranges", some true, true, some true), ("empty", some true, true, some true)]]) = true := by
  native_decide

private def bounds : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BM_Yn5.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BM_Yn5.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BM_Yn5.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BM_Ym1.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BM_Ym1.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BM_Ym1.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BM_Yctl.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BM_Yctl.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BM_Yctl.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BM_Ybig.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BM_Ybig.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BM_Ybig.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BM_Y5.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BM_Y5.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BM_Y5.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/BM_Yfar.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/request-BM_Yfar.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/artifact-BM_Yfar.json" }]

/-- The capture's third set reads the `BaseYear` range bounds, `AddYears` and `AddMonths` of an
omitted-year constant, `DateTime` over one, and an `MM` Date against an `MM-dd` and a full Date, at the
Base Years -10000, -1, 2000, 10000, 99999 and 1000000000. Every row agrees but the `month` rows below 1
and beyond ±999999999, the stored `MM` cell the carriers lock refuses. There every read of
`StartOfDateRange(BaseYear)` and `EndOfDateRange(BaseYear)` faults, as an omitted-year constant completed
there does: their extractors and comparisons, in a computation over an empty field too. -/
example : (bounds.mapM carrierRows ==
    some [
      [("full", some true, true, some true), ("month", none, false, none), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("month", none, false, none), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("month", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("month", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("month", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("month", none, false, none), ("empty", some true, true, some true)]]) = true := by
  native_decide

private def boundRoutes : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/BN_Ym1.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/request-BN_Ym1.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/artifact-BN_Ym1.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/BN_Yctl.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/request-BN_Yctl.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/artifact-BN_Yctl.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/BN_Ybig.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/request-BN_Ybig.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/artifact-BN_Ybig.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/BN_Yfar.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/request-BN_Yfar.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/artifact-BN_Yfar.json" }]

/-- The [bound routes capture](../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/MANIFEST.sha256)
reads the `BaseYear` range bounds on the remaining routes at the Base Years -1, 2000, 10000 and
1000000000: a `Having` comparison and a `Having` numeric atom in a computation and a rule, a repeatable
row's extractor, a constructed Date, two Date targets, a validation extractor and a day difference.
Below 1 and beyond ±999999999 every one faults, the `Having` computations over no row too, and Lean
agrees on every row. Three extractors read the bound's component through its atom, which carries no model
zone to decide the fault with: the validation extractor, the `Having` numeric atom and the constructed
Date's component. Their elaborators therefore take the temporal route, which carries the zone, whenever
the model's Base Year makes the bound fault, as a computation's extractor does; the scalar validation
carriers refuse such an extractor so that the entity carrier reads it. -/
example : (boundRoutes.mapM carrierRows ==
    some [
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)]]) = true := by
  native_decide

private def dateReaders : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/BP_Ym1.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/request-BP_Ym1.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/artifact-BP_Ym1.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/BP_Yctl.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/request-BP_Yctl.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/artifact-BP_Yctl.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/BP_Ybig.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/request-BP_Ybig.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/artifact-BP_Ybig.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/BP_Yfar.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/request-BP_Yfar.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/artifact-BP_Yfar.json" }]

/-- The [date readers capture](../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/MANIFEST.sha256)
reads the date-typed `BaseYear` by comparison, `DifferenceInDays`, `AddDays`, a `Having` filter and
`DayFromDate`, and as a Date target, at -1, 2000, 10000 and 1000000000. Lean agrees on every row. The
date-typed `BaseYear` is a temporal source of its own, not `StartOfDateRange(BaseYear)`, which faults below
1 and beyond ±999999999. Within ±999999999 it is the model zone's 1 January of the year to every reader,
below 1 too, and a Date target renders it by year of era. Beyond ±999999999 it is no date and reads as an
empty Date does: no comparison fires, `DifferenceInDays` stores 0 and a Date target stores nothing. -/
example : (dateReaders.mapM carrierRows ==
    some [
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)]]) = true := by
  native_decide

private def completion : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/BA_Ym1.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/request-BA_Ym1.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/artifact-BA_Ym1.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/BA_Yctl.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/request-BA_Yctl.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/artifact-BA_Yctl.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/BA_Ybig.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/request-BA_Ybig.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/artifact-BA_Ybig.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/BA_Yfar.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/request-BA_Yfar.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/artifact-BA_Yfar.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/BB_Ym1.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/request-BB_Ym1.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/artifact-BB_Ym1.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/BB_Yctl.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/request-BB_Yctl.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/artifact-BB_Yctl.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/BB_Ybig.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/request-BB_Ybig.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/artifact-BB_Ybig.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/BB_Yfar.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/request-BB_Yfar.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/artifact-BB_Yfar.json" }]

/-- The [completion capture](../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/MANIFEST.sha256)
reads a shift amount over a `BaseYear` bound's component, both calendar-unit differences over a bound, the
date-typed `BaseYear` in both and the two-argument Date `Date("15", "6")` at the Base Years -1, 2000, 10000
and 1000000000, and Lean agrees on every row. Below 1 and beyond ±999999999 the shift amount and each
difference over a bound fail their computation with a value error, the empty row too, since the bound is
reached whatever the other operand holds. The amount takes the temporal route at elaboration, as a bound's
extractor does, and a calendar-unit difference reads the bound through the reach check a day difference
uses. The date-typed `BaseYear` is year -1's 1 January below 1 and no date beyond ±999999999, where a
difference reads it as an empty Date and stores 0. Within ±999999999 the two-argument Date completes to the
Base Year's day and month, below year 1 too, where an authored year needs the positive era; beyond it
nothing is stored and nothing fires. -/
example : (completion.mapM carrierRows ==
    some [
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)],
      [("full", some true, true, some true), ("empty", some true, true, some true)]]) = true := by
  native_decide

/-- A clock as a12-dmkits captures it, the year signed beyond 0000 to 9999, reads as its exact epoch
millisecond: Java's minimum instant is `Long.MIN_VALUE`, and its first midnight follows it by the rest of
that day. -/
example : [SampleAcceptanceCapture.clockMillis? "-292275055-05-16T16:47:04.192Z",
    SampleAcceptanceCapture.clockMillis? "-292275055-05-17T00:00:00Z",
    SampleAcceptanceCapture.clockMillis? "+10000-01-01T00:00:00Z",
    SampleAcceptanceCapture.clockMillis? "1970-01-01T00:00:00Z"] =
    [some (-9223372036854775808), some (-9223372036828800000), some 253402300800000, some 0] := by
  native_decide

/-- A request naming no clock runs at the epoch, as 346 retained requests did on 2026-11-19, while one
naming a clock this reader cannot parse, malformed text or a non-string, has no world: reading it as the
epoch compared a capture against another instant than the one its Kernel run used. -/
example : [SampleAcceptanceCapture.requestWorld (Json.mkObj []),
    SampleAcceptanceCapture.requestWorld (Json.mkObj [("clock", Json.str "not-a-clock")]),
    SampleAcceptanceCapture.requestWorld (Json.mkObj [("clock", Json.num 5)])].map
      (·.map (·.now.epochMillis)) = [some 0, none, none] := by
  native_decide

private def firstDay : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/Today.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/request-Today-edge.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/artifact-Today-edge.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/Today.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/request-Today-before-midnight.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/artifact-Today-before-midnight.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/Today.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/request-Today-midnight.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/artifact-Today-midnight.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/Today.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/request-Today-control.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/artifact-Today-control.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/Now.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/request-Now-edge.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/artifact-Now-edge.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/Now.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/request-Now-before-midnight.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/artifact-Now-before-midnight.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/Now.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/request-Now-midnight.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/artifact-Now-midnight.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/Now.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/request-Now-control.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/artifact-Now-control.json" }]

/-- The [first representable day capture](../../../evidence/kernel-31.3.1/captures/fc1b-first-representable-day-2026-11-19/MANIFEST.sha256)
computes `Code := 1` under the precondition `Today < [Filed]` and under `DateFromDateTime(Now) < [Filed]`
at Java's minimum instant, a millisecond before the first UTC midnight, at that midnight and at the epoch.
Before the midnight the day's own midnight precedes the millisecond range, and the Kernel fails the
computation with `berechnungsWertFehler` whether `Filed` is filled or empty; from the midnight on it
computes. Lean agrees on every row's codes and computed outcomes. -/
example : firstDay.all (fun c => ComputeCapture.agreed c.model c.request c.artifact &&
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome) = true := by
  native_decide

private def storedYearless : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/SY_ctl.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/request-SY_ctl.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/artifact-SY_ctl.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/SY_z.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/request-SY_z.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/artifact-SY_z.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/SY_big.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/request-SY_big.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/artifact-SY_big.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/SY_top.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/request-SY_top.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/artifact-SY_top.json" }]

/-- The [stored yearless readers capture](../../../evidence/kernel-31.3.1/captures/fc2c-stored-yearless-readers-2026-12-05/MANIFEST.sha256)
reads a stored `MM` Date and a repeatable group's `MM` cells through uniqueness, extremum, first-filled,
distinct-count and `Having` readers at the Base Years 2000, 0, 1000000000 and 292278994. Lean agrees on
every row it represents: the control, every `empty` row, and the rows under 292278994 whose months all
complete. It refuses every row holding a month whose completion is unreached, `mixed`, `mixedRev` and
`bothLate` included, where the Kernel faults some readers and not others; SG6 owns that cell. -/
example : (storedYearless.mapM carrierRows ==
    some [
      [("dup", some true, true, some true), ("distinct", some true, true, some true),
        ("seeded", some true, true, some true), ("empty", some true, true, some true)],
      [("dup", none, false, none), ("distinct", none, false, none),
        ("seeded", none, false, none), ("empty", some true, true, some true)],
      [("dup", none, false, none), ("distinct", none, false, none),
        ("seeded", none, false, none), ("empty", some true, true, some true)],
      [("dup", some true, true, some true), ("distinct", some true, true, some true),
        ("seeded", some true, true, some true), ("empty", some true, true, some true),
        ("mixed", none, false, none), ("mixedRev", none, false, none), ("bothLate", none, false, none)]]) = true := by
  native_decide

end A12Kernel.Dm.TemporalDomainLocks

