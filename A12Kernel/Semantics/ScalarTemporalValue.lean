module

public import A12Kernel.Semantics.TimeConstruction
public import A12Kernel.Semantics.ConstructedDateInputs
public import A12Kernel.Semantics.DateAggregate
public import A12Kernel.Semantics.DateTimeAggregate
public import A12Kernel.Semantics.TimeAggregate
public import A12Kernel.Semantics.CalendarExpression
public import A12Kernel.Semantics.FlatValidation
public import A12Kernel.Semantics.NumericExpression

@[expose] public section

namespace A12Kernel

inductive ScalarTemporalValue where
  /-- Payload absence and non-relevance are independent of the enclosing operand's missing flag.
  Date, Time and DateTime constructors share this domain (stamp-construction grid, 2026-10-04). -/
  | noValue
  | nonRelevant
  | date (value : DateValue)
  /-- A yearless read keeps its month/day `key` and the whole years `carry` a calendar shift has moved it
  past its anchor year: a day shift keeps the year it reaches, so `12-31` plus one day is not the stored
  `01-01`; a month shift carries its year the same way by assumption, unmeasured ([yearless shift anchor](../../docs/sources/temporal-constant-and-base-year-probes.md#src-yearless-shift-anchor)). -/
  | yearless (value : DateValue) (key : MonthDayValue) (carry : Int)
  | time (value : TimeOfDay)
  | instant (value : Instant)
  deriving Repr, DecidableEq

namespace ScalarTemporalValue

/-- Calendar order on carried yearless reads: the carried year first, then the month/day label. -/
def yearlessBefore (left right : Int × MonthDayValue) : Bool :=
  left.1 < right.1 || (left.1 == right.1 && left.2.before right.2)

def select (operator : TemporalExtremumOp) : ScalarTemporalValue → ScalarTemporalValue → ScalarTemporalValue
  | .nonRelevant, _ | _, .nonRelevant => .nonRelevant
  | .noValue, right => right
  | left, .noValue => left
  | .date left, .date right =>
      .date (match operator with
        | .minimum => if right.instant.epochMillis < left.instant.epochMillis then right else left
        | .maximum => if left.instant.epochMillis < right.instant.epochMillis then right else left)
  | .yearless left leftKey leftCarry, .yearless right rightKey rightCarry =>
      let leftValue := ScalarTemporalValue.yearless left leftKey leftCarry
      let rightValue := ScalarTemporalValue.yearless right rightKey rightCarry
      match operator with
      | .minimum => if yearlessBefore (rightCarry, rightKey) (leftCarry, leftKey) then rightValue else leftValue
      | .maximum => if yearlessBefore (leftCarry, leftKey) (rightCarry, rightKey) then rightValue else leftValue
  | .time left, .time right => .time (operator.selectTime left right)
  | .instant left, .instant right => .instant (operator.selectInstant left right)
  | left, _ => left

def holds (operator : TemporalComparisonOp) : ScalarTemporalValue → ScalarTemporalValue → Bool
  | .date left, .date right => operator.holdsInstant left.instant right.instant
  | .yearless _ left leftCarry, .yearless _ right rightCarry =>
      operator.holdsOrdered yearlessBefore (leftCarry, left) (rightCarry, right)
  | .time left, .time right => operator.holdsTime left right
  | .instant left, .instant right => operator.holdsInstant left right
  | _, _ => false

end ScalarTemporalValue

def TimeConstructionResult.asScalarTemporalOperand : TimeConstructionResult → SimpleComparisonOperand ScalarTemporalValue
  | .value time => .value (.time time) true
  | .unavailable cause => .unknown cause
  | .incomplete => .value .noValue false
  | .unreal => .value .noValue true
  | .nonRelevant => .value .nonRelevant true

inductive ScalarTemporalPrimitiveFault where
  /-- The theory represents no calendar for this value: a structural limit, not a Kernel outcome. -/
  | calendarUnavailable
  /-- A reached value the runtime cannot produce: a label naming no instant in the model zone, or a
      shift landing outside the millisecond `Date`. The Kernel raises it, so a rule reaching it fails. -/
  | temporalValueFailure
  deriving Repr, DecidableEq

private def liftScalarTemporal (wrap : α → ScalarTemporalValue) :
    SimpleComparisonOperand α → SimpleComparisonOperand ScalarTemporalValue
  | .value value given => .value (wrap value) given
  | .notEvaluated => .notEvaluated
  | .unknown cause => .unknown cause

/-- Preserve each declaration's precision before model Base Year completion (LF163). Both direct
and expanded operands use this projection, so a row-set cannot borrow another field's components. -/
@[no_expose] def projectScalarTemporalObservationWith (baseYear : Option Int) (profile : Option ModelZone.ConcreteProfile)
    (field : FlatTemporalField)
    (observation : CellObservation) : SimpleComparisonOperand ScalarTemporalValue :=
  let components := if field.components.hasDate then field.components.withBaseYear baseYear.isSome else field.components
  if components == TemporalComponents.now then
    liftScalarTemporal .instant observation.asDateTimeExtremumOperand
  else if components == TemporalComponents.time then
    liftScalarTemporal .time observation.asTimeExtremumOperand
  else if components.year then
    match observation with
    | .empty => .notEvaluated
    | .unknown cause | .poison cause => .unknown cause
    | .value (.temporal (.date stored)) =>
        let (year, month, day) := maskedDateComponents field.components baseYear stored.parts
        let parts : DateParts := { year, month, day }
        if stored.parts == parts then .value (.date stored) true
        else match profile.bind
            (fun profile => profile.resolveCompletedDateParts? parts) with
          | some value => .value (.date value) true
          | none => .unknown .malformed
    | _ => .unknown .malformed
  else match observation.asYearlessDateExtremumOperand field.components, observation with
    | .value key given, .value (.temporal (.date value)) => .value (.yearless value key 0) given
    | .notEvaluated, _ => .notEvaluated
    | .unknown cause, _ => .unknown cause
    | _, _ => .unknown .malformed

def TemporalNumericPart.admitsComponents (part : TemporalNumericPart)
    (components : TemporalComponents) (hasBaseYear : Bool) : Bool :=
  match part with
  | .date part => part.admittedBy hasBaseYear components
  | .time part => part.admittedBy components

def TemporalNumericPart.projectScalarCore (part : TemporalNumericPart) (profile : ModelZone.ConcreteProfile) :
    ScalarTemporalValue → Except ScalarTemporalPrimitiveFault Rat
  | .date value | .yearless value _ _ =>
      match part with
      | .date part => pure (part.extract value.parts)
      | .time _ => throw .calendarUnavailable
  | .time value =>
      match part with
      | .time part => pure (part.extract value)
      -- Time construction and TimeFromDateTime retain a 1970 anchor; Base Year only
      -- enables the year-extractor's static gate here (spec/05 §3).
      | .date .year => pure 1970
      | .date _ => throw .calendarUnavailable
  | .instant instant => do
      let some label := profile.calendarLabel? instant | throw .calendarUnavailable
      match part with
      | .date part => pure (part.extract label.parts)
      | .time part => pure (part.extract label.time)
  | .noValue | .nonRelevant => throw .calendarUnavailable

/-- The Kernel's numeric extraction preserves non-relevance and symmetric missingness separately
from the projected amount (BedingungsOperatorHelper.getDatumsTeil; recursive-temporal grid, 2026-10-04).
A missing payload contributes zero, while a formally unavailable source keeps its cause. -/
def TemporalNumericPart.observeScalarCore (part : TemporalNumericPart) (profile : ModelZone.ConcreteProfile)
    (source : SimpleComparisonOperand ScalarTemporalValue)
    (formal : FormalCause → Unavailable) (nonRelevant : Unavailable) : Except ScalarTemporalPrimitiveFault
      (Except Unavailable NumericArithmeticOutcome) := do
  match source with
  | .unknown cause => pure (.error (formal cause))
  | .notEvaluated => pure (.ok (.value 0 .both))
  | .value .nonRelevant _ => pure (.error nonRelevant)
  | .value .noValue given => pure (.ok (.value 0 (if given then .fixed else .both)))
  | .value value given =>
      pure (.ok (.value (← part.projectScalarCore profile value) (if given then .fixed else .both)))

/-- Truncate like `BigDecimal.intValue`, then retain the low signed 32 bits rather than saturating or rejecting a large temporal-shift amount. -/
def temporalShiftAmountToInt32 (value : Rat) : Int :=
  let truncated := if value < 0 then value.ceil else value.floor
  let modulus : Int := 4294967296
  let signBit : Int := 2147483648
  let lowBits := truncated % modulus
  if lowBits < signBit then lowBits else lowBits - modulus

/-- Both shift families preserve source missingness when arithmetic has no value. Relevance is
independent of that payload, while reached formal causes remain unavailable (BedingungsOperatorHelper.addTime;
temporal numeric effects grid, 2026-10-04). The caller reaches the amount before this pure classification. -/
def applyScalarTemporalShift
    (source : SimpleComparisonOperand ScalarTemporalValue)
    (amount : Except NumericValidationUnavailable NumericArithmeticOutcome)
    (shift : ScalarTemporalValue → Rat → Except ScalarTemporalPrimitiveFault ScalarTemporalValue) :
    Except ScalarTemporalPrimitiveFault (SimpleComparisonOperand ScalarTemporalValue) := do
  match source, amount with
  | .unknown cause, _ | _, .error (.formal cause) => pure (.unknown cause)
  | .value .nonRelevant _, _ | _, .error .nonRelevant => pure (.value .nonRelevant true)
  -- An undecided group-count amount, a counted group holding a malformed member, leaves the shifted
  -- value unknown: a `>` twin and a `<=` twin both stay silent, on the ordinary and the filter route
  -- (expanded-shift-amount supplementary capture, rows `s01`–`s04`). The operand domain demands a
  -- formal cause that `Verdict.unknown` then discards; `malformed` names that measured trigger.
  | _, .error .groupState => pure (.unknown .malformed)
  | _, .error _ => throw .calendarUnavailable
  | .notEvaluated, .ok .notEvaluated => pure (.value .noValue false)
  | .value _ given, .ok .notEvaluated => pure (.value .noValue given)
  | .notEvaluated, .ok (.value _ _) => pure .notEvaluated
  | .value value given, .ok (.value amount fillability) =>
      let given := given && !fillability.canGrow && !fillability.canShrink
      match value with
      | .noValue => pure (.value .noValue given)
      | value => pure (.value (← shift value amount) given)


/-- Calendar units mutate the model-zone calendar; sub-day units translate the exact instant
(spec/05 §2 and the calendar-expression checkpoint). No stored-value floor or range applies here. -/
private def shiftScalarTemporalValueUnbounded (profile : ModelZone.ConcreteProfile) (unit : TemporalOperationUnit)
    (value : ScalarTemporalValue) (amount : Rat) : Except ScalarTemporalPrimitiveFault ScalarTemporalValue := do
  match unit with
  | .hours | .minutes | .seconds =>
      let unit : DateTimeSubdayUnit := match unit with | .hours => .hours | .minutes => .minutes | _ => .seconds
      match value with
      | .instant instant => pure (.instant (instant.shift unit (temporalShiftAmountToInt32 amount)))
      | _ => throw .calendarUnavailable
  | .days | .months | .years =>
      let unit : DateShiftUnit := match unit with | .days => .days | .months => .months | _ => .years
      let instant ← match value with
        | .date value | .yearless value _ _ => pure value.instant
        | .instant instant => pure instant
        | _ => throw .calendarUnavailable
      let some (label, shifted) := profile.shiftCalendar? unit instant (temporalShiftAmountToInt32 amount)
        | throw .calendarUnavailable
      match value with
      | .date _ => pure (.date { instant := shifted, parts := label.parts })
      | .yearless source _ carry => pure (.yearless { instant := shifted, parts := label.parts }
          { month := label.parts.month, day := label.parts.day } (carry + (label.parts.year - source.parts.year)))
      | .instant _ => pure (.instant shifted)
      | _ => throw .calendarUnavailable

/-- A shift whose landing leaves the runtime's millisecond `Date` is a reached value failure, as the Kernel's
conversion of every shifted date-time back to one is (spec/05 §2.7). -/
@[no_expose] def shiftScalarTemporalValue (profile : ModelZone.ConcreteProfile) (unit : TemporalOperationUnit)
    (value : ScalarTemporalValue) (amount : Rat) : Except ScalarTemporalPrimitiveFault ScalarTemporalValue := do
  let shifted ← shiftScalarTemporalValueUnbounded profile unit value amount
  let landing := match shifted with
    | .date value | .yearless value _ _ => some value.instant
    | .instant instant => some instant
    | _ => none
  if landing.all Instant.fitsRuntimeDate then pure shifted else throw .temporalValueFailure

/-- Constructor projections preserve fillability and cause-free non-relevance before the
Date or Time constructor selects its result domain (spec/05 §§3,6). -/
def constructorComponentOfNumeric : Except (Option FormalCause) NumericArithmeticOutcome → TimeConstructionComponent
  | .error (some cause) => .unavailable cause
  | .error none => .nonRelevant
  | .ok .notEvaluated => .empty
  | .ok (.value value fillability) =>
      if fillability.canGrow || fillability.canShrink then .empty else .value (temporalShiftAmountToInt32 value)

/-- A later poison dominates an earlier cause-free non-relevant Date component
(Date-component ordering probe, 2026-10-06; spec/05 §3). -/
inductive DateComponentRelevance where
  | relevant
  | nonRelevant
  deriving DecidableEq

def TimeConstructionComponent.asDateComponent [Monad m] :
    TimeConstructionComponent → StateT DateComponentRelevance m CheckedConstructedDateComponent
  | .value amount => pure (.value amount)
  | .empty => pure .empty
  | .unavailable cause => pure (.unavailable cause)
  | .nonRelevant => set DateComponentRelevance.nonRelevant *> pure .empty

inductive ScalarTemporalConstructorOp where
  | dateTime
  | dateFromDateTime
  | timeFromDateTime
  deriving Repr, DecidableEq

/-- Resolve already-read constructor arguments without collapsing payload absence, formal
unavailability or the retained instant (spec/05; stamp-construction grid, 2026-10-04). -/
def ScalarTemporalConstructorOp.apply (operation : ScalarTemporalConstructorOp)
    (profile : ModelZone.ConcreteProfile) (operands : List (SimpleComparisonOperand ScalarTemporalValue)) :
    Except ScalarTemporalPrimitiveFault (SimpleComparisonOperand ScalarTemporalValue) := do
  match operation, operands with
  | .dateTime, [date, time] =>
      match date, time with
      | .unknown cause, _ | _, .unknown cause => pure (.unknown cause)
      | .value .nonRelevant _, _ | _, .value .nonRelevant _ => pure (.value .nonRelevant true)
      | .value (.date date) dateGiven, .value (.time time) timeGiven => do
          let some label := profile.calendarLabel? date.instant | throw .calendarUnavailable
          let instant := profile.resolveCalendarLabel? { label with time }
          pure (.value (instant.map ScalarTemporalValue.instant |>.getD .noValue) (dateGiven && timeGiven))
      | .notEvaluated, _ | _, .notEvaluated | .value .noValue _, _ | _, .value .noValue _ =>
          let given : SimpleComparisonOperand ScalarTemporalValue → Bool
            | .value _ given => given
            | _ => false
          pure (.value .noValue (given date && given time))
      | _, _ => throw .calendarUnavailable
  | .dateFromDateTime, [source] =>
      match source with
      | .value (.instant instant) given =>
          let some label := profile.calendarLabel? instant | throw .calendarUnavailable
          let midnight := { label with time := { hour := 0, minute := 0, second := 0, valid := by decide } }
          let some instant := profile.resolveCalendarLabel? midnight | throw .temporalValueFailure
          -- On the first representable UTC day the midnight precedes the millisecond range, and the
          -- Kernel's conversion fails as `Today`'s does (spec/05 §7).
          if !instant.fitsRuntimeDate then throw .temporalValueFailure
          pure (.value (.date { instant, parts := label.parts }) given)
      | .value .noValue given => pure (.value .noValue given)
      | .value .nonRelevant _ => pure (.value .nonRelevant true)
      | .notEvaluated => pure .notEvaluated
      | .unknown cause => pure (.unknown cause)
      | _ => throw .calendarUnavailable
  | .timeFromDateTime, [source] =>
      match source with
      | .value (.instant instant) given =>
          let some label := profile.calendarLabel? instant | throw .calendarUnavailable
          pure (.value (.time label.time) given)
      | .value .noValue given => pure (.value .noValue given)
      | .value .nonRelevant _ => pure (.value .nonRelevant true)
      | .notEvaluated => pure .notEvaluated
      | .unknown cause => pure (.unknown cause)
      | _ => throw .calendarUnavailable
  | _, _ => throw .calendarUnavailable

/-- Endpoint selection preserves the declaration's exact/yearless runtime carrier, including
position-dependent fragment completion (spec/05 §8 and KF201). -/
def projectScalarRangeBoundObservation (profile : ModelZone.ConcreteProfile)
    (yearless : Bool) (bound : DateRangeBound) : CellObservation →
    Except ScalarTemporalPrimitiveFault (SimpleComparisonOperand ScalarTemporalValue)
  | .empty => .ok .notEvaluated
  | .unknown cause | .poison cause => .ok (.unknown cause)
  | .value (.dateRange range) => do
      match range.selectBoundObservation bound with
      | .exact value =>
          if yearless then throw .calendarUnavailable
          pure (.value (.date value) true)
      | .yearless label =>
          if !yearless then throw .calendarUnavailable
          let key := label.completed bound
          let some value := profile.resolveCompletedDateParts? {
            year := 2000, month := key.month, day := key.day } | throw .calendarUnavailable
          pure (.value (.yearless value key 0) true)
  | .value _ => .error .calendarUnavailable

def ConstructedDateValue.asScalarTemporalOperand :
    ConstructedDateValue → SimpleComparisonOperand ScalarTemporalValue
  | .value instant parts notGiven => .value (.date { instant, parts }) (!notGiven)
  | .noValue notGiven => .value .noValue (!notGiven)
  | .unavailable cause => .unknown cause

end A12Kernel
