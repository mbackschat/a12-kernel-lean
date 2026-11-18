module

public import A12Kernel.Semantics.BaseYearDateSource
import all A12Kernel.Semantics.BaseYearDateSource

@[expose] public section

/-! # Base-Year Date source laws

These laws characterize the resolved calendar labels used by direct date extraction and date-range extraction. They do not prove authored checking, model-zone instant resolution, stored-value legality, or a complete range consumer.
-/

namespace A12Kernel

/-- The direct Base-Year date source exposes January 1 and the expected four numeric components.

    A Base Year below 1 is excluded, since the extractor reads its year of era, and one past
    `calendarMaxYear`, since the Base Year is then no date and every component reads 0
    ([Base Year carriers](../../docs/sources/kernel-31-calibration-probes.md#src-fc2b-base-year-carriers)). -/
theorem baseYearDateSource_components (year : Int) (positive : 0 < year)
    (bounded : year ≤ calendarMaxYear) :
    baseYearDateParts year = { year, month := 1, day := 1 } ∧
      baseYearNumericPart year .day = 1 ∧
      baseYearNumericPart year .month = 1 ∧
      baseYearNumericPart year .quarter = 1 ∧
      baseYearNumericPart year .year = year := by
  have isDate : baseYearIsDate year = true :=
    decide_eq_true ⟨by unfold calendarMaxYear at bounded ⊢; omega, bounded⟩
  simp [baseYearDateParts, baseYearNumericPart,
    BaseYearDateSource.parts, baseYearDateSourceNumericPart, isDate,
    DateNumericPart.extract, DateParts.yearOfEra, positive]

/-- Range extraction exposes the exact first and final calendar labels of the configured year. -/
theorem baseYearRangeParts_endpoints (year : Int) :
    baseYearRangeParts year .start = { year, month := 1, day := 1 } ∧
      baseYearRangeParts year .finish = { year, month := 12, day := 31 } := by
  simp [baseYearRangeParts, BaseYearDateSource.parts]

/-- Start and finish remain distinct; a consumer must not collapse both range positions to the direct January 1 source. -/
theorem baseYearRangeParts_start_ne_finish (year : Int) :
    baseYearRangeParts year .start ≠ baseYearRangeParts year .finish := by
  simp [baseYearRangeParts, BaseYearDateSource.parts]

/-- Selecting the range start before numeric extraction is extensionally the direct January 1 Base-Year source for every component. -/
theorem baseYearRangeNumericPart_start_eq_direct
    (year : Int) (part : DateNumericPart) :
    baseYearRangeNumericPart year .start part =
      baseYearNumericPart year part := by
  rfl

/-- The selected finish label exposes the final day, month, quarter, and configured year, for a Base
    Year from 1 to `calendarMaxYear` as above. -/
theorem baseYearRangeFinish_numericParts (year : Int) (positive : 0 < year)
    (bounded : year ≤ calendarMaxYear) :
    baseYearRangeNumericPart year .finish .day = 31 ∧
      baseYearRangeNumericPart year .finish .month = 12 ∧
      baseYearRangeNumericPart year .finish .quarter = 4 ∧
      baseYearRangeNumericPart year .finish .year = year := by
  have isDate : baseYearIsDate year = true :=
    decide_eq_true ⟨by unfold calendarMaxYear at bounded ⊢; omega, bounded⟩
  simp [baseYearRangeNumericPart, baseYearDateSourceNumericPart, isDate,
    BaseYearDateSource.parts, DateNumericPart.extract, DateParts.yearOfEra, positive]

end A12Kernel
