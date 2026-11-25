module

public import A12Kernel.Semantics.TemporalFormat
public import A12Kernel.Semantics.FlatComparisonInputs
public import A12Kernel.Semantics.DateDifference

@[expose] public section

namespace A12Kernel

/-- A date literal keeps written year presence apart from its model-dependent completion.
A written year is judged on the legacy hybrid calendar, so `29.02.1500` is real and `14.10.1582` is
not (2026-10-21 letter §2.15, KF588); the omitted-year gate uses a common year (spec/05 §1), even in
a leap Base Year. -/
structure AuthoredDateLiteral where
  year : Option Int
  month : Nat
  day : Nat
  deriving Repr, DecidableEq

namespace AuthoredDateLiteral

def valid (literal : AuthoredDateLiteral) : Bool :=
  match literal.year with
  | some year => DateParts.LegacyHybrid.isReal { year, month := literal.month, day := literal.day }
  | none => (CivilDate.ofYmd? 2023 literal.month literal.day).isSome

def components (literal : AuthoredDateLiteral) : TemporalComponents :=
  { TemporalComponents.fullDate with year := literal.year.isSome }

def parts (literal : AuthoredDateLiteral) (anchorYear : Int) : DateParts :=
  { year := literal.year.getD anchorYear, month := literal.month, day := literal.day }

end AuthoredDateLiteral

/-- One checked operand of a calendar difference. `clock` admits `Now`, which only the day difference
accepts: `DifferenceInMonths` and `DifferenceInYears` refuse it with `MVK_WRONG_DATE_FORMAT_FOR_OP` on
every route, as they refuse a DateTime field
([checkpoint](../../docs/sources/having-filter-probes.md#src-having-now-day-difference)). -/
inductive ResolvedDateDifferenceOperand (Field : Type := FlatTemporalField) (clock : Bool := false) where
  /-- A date constant read in the model zone's profile, which decides what a Julian leap day the proleptic calendar lacks denotes when the constant is reached (spec/05 §1). -/
  | literal (source : AuthoredDateLiteral) (anchorYear : Int) (profile : ModelZone.ConcreteProfile)
  | field (source : Field)
  | baseYear (year : Int) (source : BaseYearDateSource)
  | today (profile : ModelZone.ConcreteProfile)
  | now (profile : ModelZone.ConcreteProfile) (admitted : clock = true)
  deriving Repr, DecidableEq

namespace ResolvedDateDifferenceOperand

/-- Read the model-local proleptic day from this evaluation's clock, as required by spec/05 §7.
No instant is cached in the checked operand. -/
def todayParts? (profile : ModelZone.ConcreteProfile) (world? : Option World) : Option DateParts := do
  let world ← world?
  pure (← profile.todayLabel? world.now).1


def fields : ResolvedDateDifferenceOperand Field clock → List Field
  | .field source => [source]
  | .literal _ _ _ | .baseYear _ _ | .today _ | .now _ _ => []

def componentsWith (fieldComponents : Field → TemporalComponents) :
    ResolvedDateDifferenceOperand Field clock → TemporalComponents
  | .literal source _ _ => source.components
  | .field source => fieldComponents source
  | .baseYear _ _ => TemporalComponents.baseYear
  | .today _ => TemporalComponents.fullDate
  | .now _ _ => TemporalComponents.now

def readDateOperand [Monad m] (profile : ModelZone.ConcreteProfile) (read : Field → m CellObservation)
    (today : ModelZone.ConcreteProfile → m DateDifferenceOperand) :
    ResolvedDateDifferenceOperand Field → m DateDifferenceOperand
  | .literal source year sourceProfile => pure (.ofConstant sourceProfile (source.parts year) source.year.isSome)
  | .field source => DateDifferenceOperand.ofObservation <$> read source
  | .baseYear year source => pure (.ofBaseYear profile year source)
  | .today profile => today profile
  | .now _ admitted => nomatch admitted

/-- `Now` is the evaluation's exact instant, read at its local wall label in the model zone. -/
def readDayOperand [Monad m] (profile : ModelZone.ConcreteProfile)
    (read : Field → m CellObservation) (today : ModelZone.ConcreteProfile → m CalendarDayDifferenceOperand)
    (now : ModelZone.ConcreteProfile → m CalendarDayDifferenceOperand) :
    ResolvedDateDifferenceOperand Field clock → m CalendarDayDifferenceOperand
  | .literal source year sourceProfile => pure (.ofConstant sourceProfile (source.parts year) source.year.isSome)
  | .field source => CalendarDayDifferenceOperand.ofObservation <$> read source
  | .baseYear year source => pure (.ofBaseYear profile year source)
  | .today sourceProfile => today sourceProfile
  | .now sourceProfile _ => now sourceProfile

end ResolvedDateDifferenceOperand

end A12Kernel
