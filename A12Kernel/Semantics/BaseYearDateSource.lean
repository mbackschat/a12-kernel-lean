module

public import A12Kernel.Semantics.DateConstructionNumeric
public import A12Kernel.Semantics.ModelZone
public import A12Kernel.Semantics.CalendarExpression

@[expose] public section

/-! # Base-Year Date source projection

This capsule resolves the configured Base Year after authored source checking has established that the model contains it and that a date-extraction or date-range-extraction position consumes it. A direct date source is January 1; the two range endpoints are January 1 and December 31.

The result deliberately remains decoded `DateParts`. It is model configuration rather than a stored or computed field value, so applying the separate 1583-10-16 `FullDate` value floor here would reject legal configured years before the consuming operation sees them. Exact-instant comparison, model-zone resolution, missing-configuration checking, authored wrappers, and range comparison remain separate consumers.
-/

namespace A12Kernel

/-- The endpoint selected by a date-range extraction over Base Year. -/
inductive BaseYearRangeEndpoint where
  | start
  | finish
  deriving Repr, DecidableEq

/-- The two authored source shapes from which a direct numeric date component may be extracted. -/
inductive BaseYearDateSource where
  | direct
  | range (endpoint : BaseYearRangeEndpoint)
  deriving Repr, DecidableEq

namespace BaseYearDateSource

/-- Select the floor-free calendar label denoted by an already-checked Base-Year source. -/
def parts (year : Int) : BaseYearDateSource → DateParts
  | .direct => { year, month := 1, day := 1 }
  | .range .start => { year, month := 1, day := 1 }
  | .range .finish => { year, month := 12, day := 31 }

end BaseYearDateSource

/-- Resolve Base Year as the January 1 calendar label used by direct date consumers. -/
def baseYearDateParts (year : Int) : DateParts :=
  BaseYearDateSource.direct.parts year

/-- Resolve Base Year as the full-year endpoint selected by a range extraction. -/
def baseYearRangeParts (year : Int) : BaseYearRangeEndpoint → DateParts
  | endpoint => (BaseYearDateSource.range endpoint).parts year

/-- The runtime calendar's largest year in magnitude, refused before any instant is formed. A constructed
Date of a later year is unreal, measured on the Kernel's conversion helper (spec/05 §3.1). The date-typed
Base Year is no date beyond either sign of it, measured through `YearFromDate(BaseYear)` at ±1000000000
([Base Year carriers](../../docs/sources/kernel-31-calibration-probes.md#src-fc2b-base-year-carriers)). -/
def calendarMaxYear : Int := 999999999

/-- Whether the date-typed Base Year is a date at all: within the runtime calendar's years. -/
def baseYearIsDate (year : Int) : Bool :=
  decide (-calendarMaxYear ≤ year ∧ year ≤ calendarMaxYear)

/-- Apply one direct numeric date-component extractor after selecting its Base-Year source label. Where the
Base Year is no date every component reads 0, as an empty Date's does
([Base Year carriers](../../docs/sources/kernel-31-calibration-probes.md#src-fc2b-base-year-carriers)). -/
def baseYearDateSourceNumericPart (year : Int) (source : BaseYearDateSource)
    (part : DateNumericPart) : Rat :=
  if baseYearIsDate year then part.extract (source.parts year) else 0

/-- Whether the Kernel's runtime fails to load a model declaring `year`: its 1 January is a date whose
midnight in the model zone lies outside the millisecond `Date`, which the runtime's metadata construction
converts and overflows, before any row is validated. The model check admits such a model. Measured under
UTC at 292278995, 999999999, -292275055, -292275056 and -999999999, against 292278994, -292275054 and
±1000000000, which load
([Base Year carriers](../../docs/sources/kernel-31-calibration-probes.md#src-fc2b-base-year-carriers)). -/
def baseYearLoadFails (profile : ModelZone.ConcreteProfile) (year : Int) : Bool :=
  baseYearIsDate year &&
    match profile.resolveCalendarLabel? (.midnight (baseYearDateParts year)) with
    | some instant => !instant.fitsRuntimeDate
    | none => false

/-- Whether a `BaseYear` range bound is a runtime date when read. `StartOfDateRange(BaseYear)` and
`EndOfDateRange(BaseYear)` complete as the omitted-year constants of their day and month do, unlike the
date-typed `BaseYear`, which reads its year of era: every Kernel read of either faults below year 1 and
beyond ±999999999 ([Base Year reads](../../docs/sources/kernel-31-calibration-probes.md#src-fc2b-base-year-reads)). -/
def ModelZone.ConcreteProfile.baseYearBoundReached (profile : ModelZone.ConcreteProfile) (year : Int)
    (endpoint : BaseYearRangeEndpoint) : Bool :=
  profile.constantReached (baseYearRangeParts year endpoint) false

/-- Whether reading `source` under the model zone `zoneId` faults: only a range bound can, and an
unknown zone decides nothing here, its consumers refusing it themselves. -/
def BaseYearDateSource.faultsAt (zoneId : String) (year : Int) : BaseYearDateSource → Bool
  | .direct => false
  | .range endpoint =>
      (ModelZone.ConcreteProfile.ofId? zoneId).any (!·.baseYearBoundReached year endpoint)

/-- Apply one direct date component extractor to the Base-Year date source. -/
def baseYearNumericPart (year : Int) (part : DateNumericPart) : Rat :=
  baseYearDateSourceNumericPart year .direct part

/-- Apply one direct numeric date-component extractor to a selected Base-Year range endpoint. -/
def baseYearRangeNumericPart (year : Int) (endpoint : BaseYearRangeEndpoint)
    (part : DateNumericPart) : Rat :=
  baseYearDateSourceNumericPart year (.range endpoint) part

end A12Kernel
