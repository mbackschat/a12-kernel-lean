module

public import A12Kernel.Conformance.NumericComputation.Support
public meta import A12Kernel.Conformance.NumericComputation.Support

@[expose] public section

/-! # Numeric-computation temporal locks -/

namespace A12Kernel.Conformance.NumericComputation.Temporal

open A12Kernel
open A12Kernel.Conformance.NumericComputation.Support

example :
    let expression := surfaceDayDifference (.literal { year := some 2024, month := 6, day := 24 }) .today
    let input : ScalarComputationContext := { context with
      world := some { now := { epochMillis := 1719268200000 } } }
    checkedResultOfIn { model with timeZoneId := "Europe/Berlin" } expression input = some (.value 1) ∧
      checkedResultOfIn { model with timeZoneId := "UTC" } expression input = some (.value 0) := by native_decide


private def faultIn (sourceModel : FlatModel)
    (expression : AuthoredNumericExpr SurfaceNumericAtom) : Option NumericComputationFault :=
  match elaborateNumericComputationOperation sourceModel ["Root"] targetId expression with
  | .error _ => none
  | .ok checked => match checked.evaluate context with
    | .ok _ => none
    | .error fault => some fault

/- A date constant the model zone gives no instant fails the computation when it is reached, as an operand
   of a day, month or year difference alike (spec/05 §1). Under UTC the Julian leap day `29.02.1500` is its
   Julian instant, the proleptic 10 March 1500, which reads zero days and months from that day. Derived from
   §1's statement and unmeasured on 31.1.1. -/
example :
    let leapDay : SurfaceDateDifferenceOperand := .literal { year := some 1500, month := 2, day := 29 }
    let march : SurfaceDateDifferenceOperand := .literal { year := some 1500, month := 3, day := 10 }
    let berlin := { model with timeZoneId := "Europe/Berlin" }
    faultIn berlin (surfaceDayDifference leapDay march) = some (.temporalExpression .temporalValueFailure) ∧
      faultIn berlin (surfaceDayDifference march leapDay) = some (.temporalExpression .temporalValueFailure) ∧
      faultIn berlin (surfaceDateDifference .months leapDay march) =
        some (.temporalExpression .temporalValueFailure) ∧
      faultIn berlin (surfaceDateDifference .years march leapDay) =
        some (.temporalExpression .temporalValueFailure) ∧
      faultIn { model with timeZoneId := "UTC" } (surfaceDayDifference leapDay march) = none ∧
      checkedResultOfIn { model with timeZoneId := "UTC" } (surfaceDayDifference leapDay march) = some (.value 0) ∧
      checkedResultOfIn { model with timeZoneId := "UTC" } (surfaceDateDifference .months leapDay march) =
        some (.value 0) := by
  native_decide

example :
    let first : SurfaceDateDifferenceOperand := .literal { year := none, month := 2, day := 28 }
    let second : SurfaceDateDifferenceOperand := .literal { year := none, month := 3, day := 1 }
    checkedResultOfIn { model with baseYear := some 2023 }
        (surfaceDayDifference first second) = some (.value 1) ∧
      checkedResultOfIn { model with baseYear := some 2024 }
        (surfaceDayDifference second first) = some (.value (-2)) ∧
      checkedResultOfIn noBaseYearModel (surfaceDayDifference first second) = some (.value 2) ∧
      checkedResultOf (surfaceDateDifference .months
        (.literal { year := some 2024, month := 1, day := 1 })
        (.literal { year := some 2024, month := 3, day := 1 })) = some (.value 2) := by
  native_decide

/- Stored Date fields count completed years on exact model-zone instants, so 1915-10-01 to 1916-10-01 straddles Europe/Berlin's repeated midnight and is incomplete there, while UTC counts the year. Unmeasured on 31.1.1. Basis: spec/05 §2.4, §2.7. -/
example :
    let laterDateId : FieldId := 15
    let zoned (zone : String) : FlatModel :=
      { model with
        timeZoneId := zone
        fields := model.fields ++
          [temporalDeclaration laterDateId "LaterDate" .date TemporalComponents.fullDate] }
    let stored (year : Int) (month day : Nat) : CheckedCell :=
      checkedTemporal .date TemporalComponents.fullDate (.parsed (dateValue year month day))
    let input : ScalarComputationContext :=
      { context (date := stored 1915 10 1) with
        read := fun field =>
          if field == laterDateId then stored 1916 10 1
          else (context (date := stored 1915 10 1)).read field }
    let years := surfaceDateDifference .years
      (surfaceDateOperand "Date") (surfaceDateOperand "LaterDate")
    checkedResultOfIn (zoned "Europe/Berlin") years input = some (.value 0) ∧
      checkedResultOfIn (zoned "UTC") years input = some (.value 1) := by
  native_decide

/- Checked computation shares the temporal component source seam and admits both direct operation-form wrappers. -/
example :
    checkedResultOf (surfaceDateFieldPart "DateTime" .day)
        (context (dateTime := checkedTemporal .dateTime dateTimeComponents
          (.parsed dateTimeValue))) = some (.value 25) ∧
      checkedResultOf (.abs (surfaceDateFieldPart "DateTime" .day))
        (context (dateTime := checkedTemporal .dateTime dateTimeComponents
          (.parsed dateTimeValue))) = some (.value 25) ∧
      checkedResultOf
        (.round .floor omittedRoundingPlaces
          (surfaceTimeFieldPart "DateTime" .second))
        (context (dateTime := checkedTemporal .dateTime dateTimeComponents
          (.parsed dateTimeValue))) = some (.value 7) ∧
      checkedResultOf (surfaceTimeFieldPart "DateTime" .second)
        (context (dateTime := checkedTemporal .dateTime dateTimeComponents
          (.parsed dateTimeValue))) = some (.value 7) ∧
      checkedResultOf (surfaceTimeFieldPart "Time" .hour) = some (.value 0) ∧
      checkedResultOf (.abs (surfaceTimeFieldPart "Time" .hour)) =
        some (.value 0) ∧
      checkedResultOf (.round .halfUp omittedRoundingPlaces
        (surfaceDateFieldPart "DateTime" .year))
        (context (dateTime := checkedTemporal .dateTime dateTimeComponents
          (.rejected .malformed))) = some (.poison .malformed) := by
  native_decide

/- Checked computation consumes the same mixed date-difference source: filled fields produce scale-0 values, empty is zero, and formal invalidity remains poison. -/
example :
    let mixedMonths := surfaceDateDifference .months
      (.baseYear .direct) (surfaceDateOperand "Date")
    let reverseMonths := surfaceDateDifference .months
      (surfaceDateOperand "Date") (.baseYear .direct)
    checkedResultOf mixedMonths (context
        (date := checkedTemporal .date TemporalComponents.fullDate
          (.parsed (dateValue 2020 2 29)))) = some (.value 1) ∧
      checkedResultOf (.abs reverseMonths) (context
        (date := checkedTemporal .date TemporalComponents.fullDate
          (.parsed (dateValue 2020 2 29)))) = some (.value 1) ∧
      checkedResultOf (.round .halfUp omittedRoundingPlaces mixedMonths) (context
        (date := checkedTemporal .date TemporalComponents.fullDate
          (.parsed (dateValue 2020 2 29)))) = some (.value 1) ∧
      checkedResultOf mixedMonths = some (.value 0) ∧
      checkedResultOf (.abs mixedMonths) = some (.value 0) ∧
      checkedResultOf (.abs mixedMonths)
        (context (date := checkedTemporal .date TemporalComponents.fullDate
          (.rejected .malformed))) = some (.poison .malformed) := by
  native_decide

/- Month/year differences reject DateTime statically, and a `Today` whose clock lies outside the runtime `Date`, and so decodes to no calendar date, raises the structural calendar fault. Every runtime instant decodes, so a stored Date never does. Unmeasured on 31.1.1. -/
example :
    checkedErrorOf (surfaceDateDifference .years
      (surfaceDateOperand "DateTime") (.baseYear .direct)) =
        some (.incompatibleTemporalSource ["Root", "DateTime"]) ∧
      checkedFaultOf
        (surfaceDateDifference .months .today (surfaceDateOperand "Date"))
        { (context (date := checkedTemporal .date TemporalComponents.fullDate
          (.parsed (dateValue 2020 2 29)))) with world := some undecodableClock } =
          some .unsupportedDateCalendar := by
  native_decide

/- Checked calendar-day computation preserves exact overlap identity and concrete model-zone selection through the shared numeric tree. -/
example :
    let spring := surfaceDayDifference
      (surfaceDateOperand "DateTime") (surfaceDateOperand "LaterDateTime")
    let springInput := context
      (dateTime := checkedTemporal .dateTime dateTimeComponents
        (.parsed (berlinDateTimeValue 2024 3 30 12 0 0
          (by native_decide) (by native_decide))))
      (laterDateTime := checkedTemporal .dateTime dateTimeComponents
        (.parsed (berlinDateTimeValue 2024 3 31 12 0 0
          (by native_decide) (by native_decide))))
    checkedResultOfIn berlinModel spring springInput = some (.value 1) ∧
      checkedResultOf spring springInput = some (.value 0) ∧
      checkedResultOfIn berlinModel spring
        (context
          (dateTime := checkedTemporal .dateTime dateTimeComponents
            (.parsed (berlinDateTimeValue 2024 10 26 2 30 0
              (by native_decide) (by native_decide))))
          (laterDateTime := checkedTemporal .dateTime dateTimeComponents
            (.parsed berlinDaylightFoldValue))) = some (.value 0) ∧
      checkedResultOfIn berlinModel spring
        (context
          (dateTime := checkedTemporal .dateTime dateTimeComponents .empty)
          (laterDateTime := checkedTemporal .dateTime dateTimeComponents
            (.parsed (berlinDateTimeValue 2024 3 31 1 45 0
              (by native_decide) (by native_decide))))) = some (.value 0) ∧
      checkedResultOfIn berlinModel spring
        (context
          (dateTime := checkedTemporal .dateTime dateTimeComponents
            (.rejected .malformed))
          (laterDateTime := checkedTemporal .dateTime dateTimeComponents
            (.parsed (berlinDateTimeValue 2024 3 31 1 45 0
              (by native_decide) (by native_decide))))) =
        some (.poison .malformed) := by
  native_decide

/- Checked computation consumes the same exact-instant sub-day source, including authored-order truncation, symmetric empty zero, and computation poison. -/
example :
    let elapsed := surfaceDateTimeDifference .hours
      (surfaceDateOperand "DateTime") (surfaceDateOperand "LaterDateTime")
    let input := context
      (dateTime := checkedTemporal .dateTime dateTimeComponents
        (.parsed (dateTimeValueAt 19815000)))
      (laterDateTime := checkedTemporal .dateTime dateTimeComponents
        (.parsed (dateTimeValueAt 0)))
    checkedResultOf elapsed input = some (.value (-5)) ∧
      checkedResultOf
        (surfaceDateTimeDifference .minutes
          (surfaceDateOperand "LaterDateTime")
          (surfaceDateOperand "DateTime")) input = some (.value 330) ∧
      checkedResultOf elapsed = some (.value 0) ∧
      checkedResultOf elapsed
        (context
          (dateTime := checkedTemporal .dateTime dateTimeComponents
            (.rejected .malformed))) = some (.poison .malformed) ∧
      checkedErrorOf
        (surfaceDateTimeDifference .seconds
          (surfaceDateOperand "Date") (surfaceDateOperand "DateTime")) =
          some (.incompatibleTemporalSource ["Root", "Date"]) ∧
      checkedErrorOf
        (surfaceDateTimeDifference .seconds
          (.baseYear .direct) (surfaceDateOperand "DateTime")) =
          some .incompatibleDateDifference := by
  native_decide

/- The checked sub-day source samples `Now` only from the explicit evaluation world. Reusing the checked expression under another world changes the exact quotient, while omitting the world is a structural fault rather than field poison or zero. -/
example :
    let elapsed := surfaceDateTimeDifference .seconds
      (surfaceDateOperand "DateTime") .now
    let input := context
      (dateTime := checkedTemporal .dateTime dateTimeComponents
        (.parsed (dateTimeValueAt 0)))
    checkedResultOf elapsed
        (input.withWorld { now := { epochMillis := 999 } }) =
          some (.value 0) ∧
      checkedResultOf elapsed
        (input.withWorld { now := { epochMillis := 1000 } }) =
          some (.value 1) ∧
      checkedFaultOf elapsed input = some .worldRequired := by
  native_decide

/- Day admission accepts Date/DateTime mixing, rejects Time, and reports unsupported profile selection before runtime. -/
example :
    let mixed := surfaceDayDifference
      (.baseYear .direct) (surfaceDateOperand "DateTime")
    checkedErrorOfIn berlinModel mixed = none ∧
      checkedErrorOfIn model
        (surfaceDayDifference
          (surfaceDateOperand "Time") (surfaceDateOperand "DateTime")) =
          some (.incompatibleTemporalSource ["Root", "Time"]) ∧
      checkedErrorOfIn unsupportedZoneModel
        (surfaceDayDifference
          (surfaceDateOperand "DateTime")
          (surfaceDateOperand "LaterDateTime")) =
          some (.unsupportedCalendarProfile "Pacific/Apia") := by
  native_decide

/- Checked source admission rejects the wrong temporal family while admitting numeric `BaseYear` under the ordinary wrappers. -/
example :
    checkedErrorOf (surfaceDateFieldPart "Time" .day) =
        some (.incompatibleTemporalSource ["Root", "Time"]) ∧
      checkedResultOf (.round .halfUp omittedRoundingPlaces surfaceBaseYear) =
        some (.value 2020) := by
  native_decide

example : resultOf (divide (literal 6) (literal 3)) = some (.value 2) := by
  native_decide


/-- The cross-kind carriers of the [cross-kind grid](../../../docs/sources/temporal-runtime-fold-probes.md#src-cross-kind-computation-reads):
    a clock declared DATE and DATE_TIME, and a date declared TIME and DATE_TIME. -/
private def crossKindModel : FlatModel :=
  { model with
    fields := model.fields ++ [
      temporalDeclaration 30 "DateAsClock" .date timeComponents,
      temporalDeclaration 31 "StampAsClock" .dateTime timeComponents,
      temporalDeclaration 32 "TimeAsDate" .time TemporalComponents.fullDate,
      temporalDeclaration 33 "StampAsDate" .dateTime TemporalComponents.fullDate] }

private def crossKindContext (hour : Nat) (year : Int) : ScalarComputationContext where
  read field :=
    let clock : RawCell :=
      match TimeOfDay.ofHms? hour 30 0 with
      | some value => .parsed (.temporal (.time { epochMillis := 0 } value))
      | none => .empty
    if field == 30 then checkedTemporal .date timeComponents clock
    else if field == 31 then checkedTemporal .dateTime timeComponents clock
    else if field == 32 then checkedTemporal .time TemporalComponents.fullDate (.parsed (dateValue year 3 4))
    else if field == 33 then checkedTemporal .dateTime TemporalComponents.fullDate (.parsed (dateValue year 3 4))
    else checkedNumber .empty

/- A computation extracts a cross-kind carrier's component by its format's family, as the Kernel
computes `10` and `2024` on the grid's `hit` row and `11` and `2023` on its `miss` row
([checkpoint](../../../docs/sources/temporal-runtime-fold-probes.md#src-cross-kind-computation-reads)).
A declared-kind test would refuse all four reads. -/
example :
    [10, 11].map (fun hour =>
      ["DateAsClock", "StampAsClock"].map fun name =>
        checkedResultOfIn crossKindModel (surfaceTimeFieldPart name .hour) (crossKindContext hour 2024)) =
      [[some (.value 10), some (.value 10)], [some (.value 11), some (.value 11)]] ∧
    [2024, 2023].map (fun year =>
      ["TimeAsDate", "StampAsDate"].map fun name =>
        checkedResultOfIn crossKindModel (surfaceDateFieldPart name .year) (crossKindContext 10 year)) =
      [[some (.value 2024), some (.value 2024)], [some (.value 2023), some (.value 2023)]] := by
  native_decide

private def todayInput (now : Int) (cell : RawCell := .empty) : ScalarComputationContext := {
  (context (date := checkedTemporal .date TemporalComponents.fullDate cell)) with
  world := some { now := { epochMillis := now } } }

example : (do
    let expression := surfaceDayDifference (.literal { year := some 2024, month := 3, day := 31 }) .today
    let checked ← (elaborateNumericComputationOperation { model with timeZoneId := "Europe/Berlin" }
      ["Root"] targetId expression).toOption
    [1711924200000, 1712010600000].mapM fun now => (checked.evaluate (todayInput now)).toOption) =
      some [.value 1, .value 2] := by native_decide

example : checkedResultOf (surfaceDateDifference .months
      (.literal { year := some 2023, month := 6, day := 24 }) .today) (todayInput 1719268200000) = some (.value 12) ∧
    checkedResultOf (surfaceDateDifference .years .today
      (.literal { year := some 2023, month := 6, day := 24 })) (todayInput 1719268200000) = some (.value (-1)) ∧
    checkedFaultOf (surfaceDayDifference (surfaceDateOperand "Date") .today) = some .worldRequired := by native_decide

example :
    let expression := surfaceDayDifference (surfaceDateOperand "Date") .today
    checkedResultOf expression (todayInput 1719268200000) = some (.value 0) ∧
    checkedResultOf expression (todayInput 1719268200000 (.rejected .malformed)) = some (.poison .malformed) ∧
    checkedErrorOf (surfaceDateTimeDifference .hours (surfaceDateOperand "DateTime") .today) =
      some .incompatibleDateDifference := by native_decide

end A12Kernel.Conformance.NumericComputation.Temporal
