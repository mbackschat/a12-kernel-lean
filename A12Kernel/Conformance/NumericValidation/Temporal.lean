module

public import A12Kernel.Conformance.NumericValidation.Support
public meta import A12Kernel.Conformance.NumericValidation.Support

@[expose] public section

/-! # Checked numeric-validation temporal locks -/

namespace A12Kernel.Conformance.NumericValidation.Temporal

open A12Kernel
open A12Kernel.Conformance.NumericValidation.Support

private def dateLiteral (year : Option Int) (month day : Nat) : SurfaceDateDifferenceOperand :=
  .literal { year, month, day }

private def literalDateCell (year : Int) (month day : Nat) : RawCell :=
  let parts : DateParts := { year, month, day }
  match CalendarDayDifferenceOperand.ofParts .utc parts with
  | .value _ instant => .parsed (.temporal (.date { instant, parts }))
  | _ => .rejected .malformed

/- The retained Base-Year ladder separates authored year presence from runtime completion; swapping
endpoints must reverse the signed result (yearless-anchor-base-year, spec/05 §1). -/
example :
    let left := dateLiteral none 2 28
    let right := dateLiteral none 3 1
    let result (year : Option Int) (value : Rat) :=
      verdictOf (comparison .equal (dayDifference left right) value) raw true { model with baseYear := year }
    [result none 2, result (some 2023) 1, result (some 2024) 2,
      verdictOf (comparison .equal (dayDifference right left) (-1)) raw true
        { model with baseYear := some 2023 }] = List.replicate 4 (some (.fired .value)) := by
  native_decide

example :
    let literal := dateLiteral none 1 1
    let mixed := dayDifference literal (dateOperand "NoYear")
    verdictOf (comparison .equal mixed 59)
        (temporalRaw 11 (literalDateCell 2023 3 1)) true { model with baseYear := some 2023 } =
        some (.fired .value) ∧
      verdictOf (comparison .less mixed 1) (temporalRaw 11 .empty) = some (.fired .omission) ∧
      verdictOf (comparison .equal mixed 0) (temporalRaw 11 (.rejected .malformed)) = some .unknown ∧
      errorOf (comparison .equal (dayDifference literal (dateLiteral (some 2024) 3 1)) 60) =
        some .incompatibleDateDifference ∧
      verdictOf (comparison .equal (dayDifference literal (dateLiteral (some 2024) 3 1)) 60)
        raw true { model with baseYear := some 2024 } = some (.fired .value) := by
  native_decide

example :
    let invalid := dateLiteral none 2 29
    errorOf (comparison .equal (dayDifference invalid (dateLiteral none 3 1)) 1)
        { model with baseYear := some 2024 } = some .incompatibleDateDifference ∧
      verdictOf (comparison .equal
        (dateDifference .months (dateLiteral (some 2024) 1 1) (dateLiteral (some 2024) 3 1)) 2) =
        some (.fired .value) ∧
      verdictOf (comparison .equal
        (dateDifference .years (dateLiteral (some 2023) 3 1) (dateLiteral (some 2024) 3 1)) 1) =
        some (.fired .value) := by
  native_decide

example :
    let literal : AuthoredDateLiteral := { year := none, month := 3, day := 1 }
    let admitted (anchor : Int) := NumericValidationAtom.admitted
      { model with baseYear := some 2023 } ["Order"] .sameGroup
      (.dayDifference .utc (.literal literal anchor .utc) (.literal literal anchor .utc))
    admitted 2023 = true ∧ admitted 2024 = false ∧
      (.literal literal 2023 .utc : ResolvedDateDifferenceOperand).references 11 = false := by
  native_decide

private def fullDateField : FlatFieldDecl := {
  id := 24
  groupPath := ["Order"]
  name := "Date"
  policy := { kind := .temporal .date TemporalComponents.fullDate } }

private def dateCarrierModel : FlatModel :=
  { model with fields := fullDateField :: model.fields }

/-- A DATE-declared carrier whose format is a bare clock, beside a TIME-declared one whose format is
    a complete date. Both are legal declarations, and the pair is what makes the operand gate's
    keying observable: each kind sits on both sides of both outcomes, so no single row is consistent
    with "TIME is permissive" or "DATE is permissive". -/
private def dateAsClockField : FlatFieldDecl := {
  id := 25
  groupPath := ["Order"]
  name := "DateAsClock"
  policy := { kind := .temporal .date timeComponents } }

private def timeAsDateField : FlatFieldDecl := {
  id := 26
  groupPath := ["Order"]
  name := "TimeAsDate"
  policy := { kind := .temporal .time TemporalComponents.fullDate } }

/-- The same idea one family further: a DATE- and a TIME-declared carrier whose formats are a
    complete instant, beside a DATE_TIME-declared one whose format is a bare date. These are the
    witnesses the sub-day and day gates had no way to see, since every earlier row declared DATE or
    TIME with a date- or clock-only format and so left kind and format agreeing on the answer. -/
private def dateAsStampField : FlatFieldDecl := {
  id := 27
  groupPath := ["Order"]
  name := "DateAsStamp"
  policy := { kind := .temporal .date TemporalComponents.now } }

private def timeAsStampField : FlatFieldDecl := {
  id := 28
  groupPath := ["Order"]
  name := "TimeAsStamp"
  policy := { kind := .temporal .time TemporalComponents.now } }

private def stampAsDateField : FlatFieldDecl := {
  id := 29
  groupPath := ["Order"]
  name := "StampAsDate"
  policy := { kind := .temporal .dateTime TemporalComponents.fullDate } }

/-- A DATE_TIME-declared carrier whose format is a bare clock, the clock-side partner of
    `StampAsDate`. -/
private def stampAsClockField : FlatFieldDecl := {
  id := 34
  groupPath := ["Order"]
  name := "StampAsClock"
  policy := { kind := .temporal .dateTime timeComponents } }

private def crossCarrierModel : FlatModel :=
  { dateCarrierModel with
    fields :=
      dateAsClockField :: timeAsDateField :: dateAsStampField ::
        timeAsStampField :: stampAsDateField :: stampAsClockField :: dateCarrierModel.fields }

private def temporalPartDiagnostic? (surface : SurfaceNumericComparison)
    (sourceModel : FlatModel := model) : Option KernelStaticDiagnostic :=
  (errorOf surface sourceModel).bind
    NumericValidationElabError.temporalFieldPartDiagnostic?

/- Direct temporal component functions enter the same checked scale-0 numeric tree. DateTime supplies either half, while empty remains the symmetric numeric zero. -/
example :
    verdictOf (comparison .equal (dateFieldPart "DateTime" .day) 25)
        (temporalRaw 9 (.parsed dateTimeValue)) = some (.fired .value) ∧
      verdictOf (comparison .equal (dateFieldPart "DateTime" .quarter) 2)
        (temporalRaw 9 (.parsed dateTimeValue)) = some (.fired .value) ∧
      verdictOf (comparison .equal (timeFieldPart "DateTime" .minute) 21)
        (temporalRaw 9 (.parsed dateTimeValue)) = some (.fired .value) ∧
      verdictOf (comparison .less (timeFieldPart "Time" .hour) 3)
        (temporalRaw 8 .empty) = some (.fired .omission) := by
  native_decide

/- Component presence, family compatibility, and the Base-Year year supplement are checked before runtime reads. The exact diagnostic projection distinguishes the measured non-temporal `YearFromDate` carrier and full-Date `HoursFromTime` control while leaving adjacent unmeasured pairs unmapped. -/
example :
    errorOf (comparison .equal (dateFieldPart "Time" .day) 1) =
        some (.temporalFieldPartNotExposed ["Order", "Time"] (.date .day)
          .time timeComponents) ∧
      errorOf (comparison .equal (timeFieldPart "NoYear" .hour) 1) =
        some (.temporalFieldPartNotExposed ["Order", "NoYear"] (.time .hour)
          .date monthDayComponents) ∧
      errorOf (comparison .equal (dateFieldPart "NoYear" .year) 2024) =
        some (.temporalFieldPartNotExposed ["Order", "NoYear"] (.date .year)
          .date monthDayComponents) ∧
      errorOf (comparison .equal (dateFieldPart "NoYear" .year) 2024)
        baseYearModel = none ∧
      temporalPartDiagnostic?
        (comparison .equal (dateFieldPart "Code" .year) 2024) =
          some .noDate ∧
      temporalPartDiagnostic?
        (comparison .equal (timeFieldPart "Date" .hour) 1)
        dateCarrierModel = some .wrongDateFormatForOp ∧
      temporalPartDiagnostic?
        (comparison .equal (timeFieldPart "NoYear" .hour) 1) = none ∧
      temporalPartDiagnostic?
        (comparison .equal (dateFieldPart "Time" .day) 1) = none ∧
      temporalPartDiagnostic?
        (comparison .equal (dateFieldPart "Code" .day) 1) = none := by
  native_decide

/- A temporal **operand's** admitted family is its declared format's and not its declared kind's,
which is the rule the store and comparison already followed
([checkpoint](../../../docs/sources/computation-placement-and-constant-probes.md#src-temporal-operand-family-is-the-formats-not-the-kinds)).
Extractors and the completed-period difference all read the component set: the kind conjunct these
rows replaced refused the two admissions here, a wrong refusal rather than a wrong message. The
`DateAsClock` difference stays refused because a clock carries no date at all, so the widening
reaches the format's family and nothing wider, and the refused `YearFromDate` claims no Kernel code
because that half of the pair was not measured. -/
example :
    errorOf (comparison .equal (timeFieldPart "DateAsClock" .hour) 1)
        crossCarrierModel = none ∧
      errorOf (comparison .equal (dateFieldPart "TimeAsDate" .year) 2024)
        crossCarrierModel = none ∧
      temporalPartDiagnostic?
        (comparison .equal (timeFieldPart "TimeAsDate" .hour) 1)
        crossCarrierModel = some .wrongDateFormatForOp ∧
      errorOf (comparison .equal (dateFieldPart "DateAsClock" .year) 2024)
          crossCarrierModel =
        some (.temporalFieldPartNotExposed ["Order", "DateAsClock"]
          (.date .year) .date timeComponents) ∧
      errorOf (comparison .equal
          (dateDifference .years (dateOperand "TimeAsDate")
            (dateOperand "Date")) 0)
        crossCarrierModel = none ∧
      errorOf (comparison .equal
          (dateDifference .years (dateOperand "DateAsClock")
            (dateOperand "Date")) 0)
          crossCarrierModel =
        some (.incompatibleTemporalSource ["Order", "DateAsClock"]) := by
  native_decide

/- Direct temporal components admit both numeric operation-form wrappers. Rounding preserves symmetric missingness, while `Abs` makes missing zero unable to shrink. -/
example :
    verdictOf (comparison .equal (.abs (dateFieldPart "DateTime" .day)) 25)
        (temporalRaw 9 (.parsed dateTimeValue)) = some (.fired .value) ∧
      verdictOf (comparison .greaterEqual
        (.round .halfUp omittedRoundingPlaces
          (dateFieldPart "DateTime" .day)) 0)
        (temporalRaw 9 .empty) = some (.fired .omission) ∧
      verdictOf (comparison .greaterEqual
        (.abs (dateFieldPart "DateTime" .day)) 0)
        (temporalRaw 9 .empty) = some (.fired .value) ∧
      verdictOf (comparison .less
        (.round .floor omittedRoundingPlaces
          (dateFieldPart "DateTime" .day)) 1)
        (temporalRaw 9 (.rejected .malformed)) = some .unknown ∧
      (elaborateNumericComparison model ["Order"]
        (twoSided .equal
          (.round .halfUp ⟨2, by decide⟩
            (dateFieldPart "DateTime" .day))
          (atom "Scale2"))).isOk = true ∧
      verdictOf (comparison .equal
        (.binary .add (dateFieldPart "DateTime" .day) (atom "U")) 26)
        (let context := temporalRaw 9 (.parsed dateTimeValue)
         { read := fun id => if id == 0 then .parsed (.num 1) else context.read id }) =
        some (.fired .value) := by
  native_decide

/- Field/Base-Year differences reuse the decoded Date payload and admit both scale-0 wrappers. A DateTime source stays refused statically. -/
example :
    let mixed := dateDifference .months (.baseYear .direct) (dateOperand "NoYear")
    let reverse := dateDifference .months (dateOperand "NoYear") (.baseYear .direct)
    errorOf (comparison .equal mixed 1) = some .baseYearNotDeclared ∧
      verdictOf (comparison .equal mixed 1)
        (temporalRaw 11 (.parsed (dateValue 2020 2 29))) true baseYearModel =
          some (.fired .value) ∧
      verdictOf (comparison .equal (.abs reverse) 1)
        (temporalRaw 11 (.parsed (dateValue 2020 2 29))) true baseYearModel =
          some (.fired .value) ∧
      verdictOf (comparison .less mixed 3)
        (temporalRaw 11 .empty) true baseYearModel = some (.fired .omission) ∧
      verdictOf (comparison .greaterEqual
        (.round .halfUp omittedRoundingPlaces mixed) 0)
        (temporalRaw 11 .empty) true baseYearModel = some (.fired .omission) ∧
      verdictOf (comparison .greaterEqual (.abs mixed) 0)
        (temporalRaw 11 .empty) true baseYearModel = some (.fired .value) ∧
      verdictOf (comparison .less mixed 3)
        (temporalRaw 11 (.rejected .malformed)) true baseYearModel = some .unknown ∧
      verdictOf (comparison .less (.abs mixed) 3)
        (temporalRaw 11 (.rejected .malformed)) true baseYearModel = some .unknown ∧
      errorOf (comparison .equal
        (dateDifference .years (dateOperand "DateTime") (.baseYear .direct)) 0)
        baseYearModel = some (.incompatibleTemporalSource ["Order", "DateTime"]) := by
  native_decide

/- Checked calendar-day differences read the model zone's wall clocks from the exact instants: 30 to 31 March 2024 at noon is one wall day under Berlin although 23 instant hours elapse, and zero under UTC (spec/05 §2.5, a12-dmkits `CalendarStepDifferenceInDaysDiffTest`). -/
example :
    let spring := dayDifference
      (dateOperand "DateTime") (dateOperand "LaterDateTime")
    let springInput := temporalPairRaw
      (.parsed (berlinDateTimeValue 2024 3 30 12 0 0
        (by native_decide) (by native_decide)))
      (.parsed (berlinDateTimeValue 2024 3 31 12 0 0
        (by native_decide) (by native_decide)))
    verdictOf (comparison .equal spring 1) springInput true berlinModel =
        some (.fired .value) ∧
      verdictOf (comparison .equal spring 0) springInput =
        some (.fired .value) ∧
      verdictOf (comparison .equal spring 0)
        (temporalPairRaw
          (.parsed (berlinDateTimeValue 2024 10 26 2 30 0
            (by native_decide) (by native_decide)))
          (.parsed berlinDaylightFoldValue))
        true berlinModel = some (.fired .value) ∧
      verdictOf (comparison .less spring 2)
        (temporalPairRaw .empty
          (.parsed (berlinDateTimeValue 2024 3 31 1 45 0
            (by native_decide) (by native_decide))))
        true berlinModel = some (.fired .omission) ∧
      verdictOf (comparison .equal spring 0)
        (temporalPairRaw (.rejected .malformed)
          (.parsed (berlinDateTimeValue 2024 3 31 1 45 0
            (by native_decide) (by native_decide))))
        true berlinModel = some .unknown := by
  native_decide

/- Checked sub-day differences admit only two DateTime fields, preserve authored order, and reuse the exact-millisecond operand boundary. -/
example :
    let elapsed := dateTimeDifference .hours
      (dateOperand "DateTime") (dateOperand "LaterDateTime")
    let reverse := dateTimeDifference .hours
      (dateOperand "LaterDateTime") (dateOperand "DateTime")
    let input := temporalPairRaw
      (.parsed (dateTimeValueAt 19815000))
      (.parsed (dateTimeValueAt 0))
    verdictOf (comparison .equal elapsed (-5)) input =
        some (.fired .value) ∧
      verdictOf (comparison .equal reverse 5) input =
        some (.fired .value) ∧
      verdictOf (comparison .less elapsed 1)
        (temporalPairRaw .empty (.parsed (dateTimeValueAt 0))) =
          some (.fired .omission) ∧
      verdictOf (comparison .equal elapsed 0)
        (temporalPairRaw (.rejected .malformed)
          (.parsed (dateTimeValueAt 0))) = some .unknown ∧
      errorOf (comparison .equal
        (dateTimeDifference .hours
          (dateOperand "NoYear") (dateOperand "DateTime")) 0) =
          some (.incompatibleTemporalSource ["Order", "NoYear"]) ∧
      errorOf (comparison .equal
        (dateTimeDifference .seconds
          (.baseYear .direct) (dateOperand "DateTime")) 0) =
          some .incompatibleDateDifference := by
  native_decide

/- Day admission permits mixed Date/DateTime and rejects Time or an unavailable concrete profile before evaluation. -/
example :
    let mixed := dayDifference (.baseYear .direct) (dateOperand "DateTime")
    errorOf (comparison .equal mixed 0) baseYearModel = none ∧
      errorOf (comparison .equal
        (dayDifference (dateOperand "Time") (dateOperand "DateTime")) 0) =
          some (.incompatibleTemporalSource ["Order", "Time"]) ∧
      errorOf (comparison .equal
        (dayDifference (dateOperand "DateTime")
          (dateOperand "LaterDateTime")) 0) unsupportedZoneModel =
          some (.unsupportedCalendarProfile "Pacific/Apia") := by
  native_decide

/- The sub-day and day gates read the declared **format** and never the declared kind, which is the
same rule the completed-period difference above already followed
([checkpoint](../../../docs/sources/computation-placement-and-constant-probes.md#src-temporal-difference-gates-read-the-format)).
Each kind appears on both sides of both outcomes, so no row here is consistent with one kind simply
being permissive: a DATE- or TIME-declared instant is admitted at `DifferenceInHours` where a
DATE_TIME-declared bare clock is refused, and a DATE_TIME- or TIME-declared complete date is
admitted at `DifferenceInDays` where a DATE-declared bare clock is refused. The kind conjuncts these
rows replaced refused every admission here — a wrong refusal, not a wrong message. -/
example :
    errorOf (comparison .equal
        (dateTimeDifference .hours (dateOperand "DateAsStamp")
          (dateOperand "DateTime")) 0)
        crossCarrierModel = none ∧
      errorOf (comparison .equal
          (dateTimeDifference .hours (dateOperand "TimeAsStamp")
            (dateOperand "DateTime")) 0)
        crossCarrierModel = none ∧
      errorOf (comparison .equal
          (dayDifference (dateOperand "TimeAsDate") (dateOperand "Date")) 0)
        crossCarrierModel = none ∧
      errorOf (comparison .equal
          (dayDifference (dateOperand "StampAsDate") (dateOperand "Date")) 0)
        crossCarrierModel = none ∧
      errorOf (comparison .equal
          (dayDifference (dateOperand "DateAsClock") (dateOperand "Date")) 0)
          crossCarrierModel =
        some (.incompatibleTemporalSource ["Order", "DateAsClock"]) := by
  native_decide

example : errorOf
    (comparison .equal (.atom (.field (path ["Order", "Items"] "Item"))) 0) =
      some (.resolve (.unboundOperandLevel ["Order", "Items", "Item"]
        { level := 10, placement := .contained, parallel := false, indexKeyed := false })) := by
  native_decide

example : errorOf
    (comparison .equal (.atom (.field (path ["Reference"] "Other"))) 0) =
      some (.fieldOutsideRowGroup ["Reference", "Other"] ["Order"]) := by
  native_decide


/- A cross-kind carrier holds its format's value, and extraction reads that value whatever the declared
kind: `HoursFromTime` of a DATE- or DATE_TIME-declared clock and `YearFromDate` of a TIME- or
DATE_TIME-declared date fire on the matching row of the
[cross-kind grid](../../../docs/sources/temporal-runtime-fold-probes.md#src-cross-kind-temporal-reads)
and not on the other. A declared-kind test would leave all four unknown. -/
example :
    let clock (hour : Nat) : RawCell :=
      match TimeOfDay.ofHms? hour 30 0 with
      | some value => .parsed (.temporal (.time { epochMillis := 0 } value))
      | none => .empty
    [(25, "DateAsClock"), (34, "StampAsClock")].map (fun (id, name) =>
      [10, 11].map fun hour =>
        verdictOf (comparison .equal (timeFieldPart name .hour) 10)
          (temporalRaw id (clock hour)) true crossCarrierModel) =
      List.replicate 2 [some (.fired .value), some .notFired] ∧
    [(26, "TimeAsDate"), (29, "StampAsDate")].map (fun (id, name) =>
      [2024, 2023].map fun year =>
        verdictOf (comparison .equal (dateFieldPart name .year) 2024)
          (temporalRaw id (.parsed (dateValue year 3 4))) true crossCarrierModel) =
      List.replicate 2 [some (.fired .value), some .notFired] := by
  native_decide

private def todayVerdict (expression : AuthoredNumericExpr SurfaceNumericAtom) (expected : Rat)
    (input : RawFlatContext := raw) : Option Verdict := do
  let fixture := { model with timeZoneId := "Europe/Berlin" }
  let prepared ← (prepareFlatStringContext { now := { epochMillis := 1711924200000 } }
    compileValidationPattern fixture).toOption
  (elaborateAndEvalNumericComparison prepared "en_US" ["Order"] input true
    (comparison .equal expression expected)).toOption

example : todayVerdict (dateTimeDifference .seconds .now .now) 0 = some (.fired .value) := by native_decide

example : todayVerdict (dayDifference (dateLiteral (some 2024) 3 31) .today) 1 = some (.fired .value) ∧
    todayVerdict (dateDifference .months (dateLiteral (some 2023) 4 1) .today) 12 = some (.fired .value) ∧
    todayVerdict (dateDifference .years .today (dateLiteral (some 2023) 4 1)) (-1) = some (.fired .value) := by native_decide

example :
    (ResolvedDateDifferenceOperand.today .utc).validationOperand .utc { read := fun _ => malformedCheckedCell } =
      .unavailable .malformed ∧
    (.today .utc : ResolvedDateDifferenceOperand).references 1 = false ∧
    NumericValidationAtom.admitted model ["Order"] .sameGroup
      (.dayDifference .utc (.today .europeBerlin) (.today .utc)) = false ∧
    errorOf (comparison .equal (dateTimeDifference .seconds .today .now) 0) =
      some .incompatibleDateDifference := by native_decide

end A12Kernel.Conformance.NumericValidation.Temporal
