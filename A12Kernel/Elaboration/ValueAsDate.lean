module

public import A12Kernel.Elaboration.PartialDateInput
public import A12Kernel.Elaboration.TemporalTargetPolicy
public import A12Kernel.Elaboration.TemporalShiftAmount
public import A12Kernel.Semantics.DateComparison
public import A12Kernel.Semantics.DateDifference
public import A12Kernel.Semantics.DateShift
public import A12Kernel.Semantics.NumericComputationResult
public import A12Kernel.Semantics.Observation
public import A12Kernel.Semantics.TimeConstruction

@[expose] public section

/-! # Checked partial-Date `ValueAsDate`

This capsule retains every admitted stored Date omission and resolves a known-year interval only after `FirstDay` or `LastDay` is selected. Direct comparison delegates the resulting full Date to the existing evaluator. Day/month/year shifting converts the reached numeric amount with Java `BigDecimal.intValue` semantics and retains a real civil landing below the universal Date floor for the later target check. Month/year difference delegates completed-period counting to the existing Date-difference core while retaining authored operand order. A shared checked zoned source supplies both bounded DateTime construction and the separate calendar-day-difference composition without allowing either consumer to replace the model-owned profile. DateTime construction combines the endpoint with one direct typed Time observation and distinguishes missing input from a present but unresolvable wall label. An unknown year remains cause-free non-relevance rather than acquiring a fabricated year. The bounded raw adapter accepts the two exact declaration formats already owned by temporal targets. Wider format syntax, detailed formal-error codes, wider Time expressions and target effects remain separate. Bound source certificates retain the reading scope for ordinary validation composition.
-/

namespace A12Kernel

/-- One phase read after endpoint completion. Non-relevance is not a formal cause and therefore must not be forged into `CellObservation.unknown` or collapsed into ordinary emptiness. -/
inductive ValueAsDateObservation where
  | empty
  | date (value : FullDate)
  | nonRelevant
  | unavailable (cause : FormalCause)
  deriving Repr, DecidableEq


namespace AdmittedPartiallyKnownDate

private def ofValue? (mode : TemporalPartialMode)
    (value : PartiallyKnownDateValue) :
    Option (AdmittedPartiallyKnownDate mode) :=
  if h : mode.admitsPartiallyKnownValue value = true then
    some { value, admitted := h }
  else
    none

/-- Admit a fully known value under any partial precision. -/
@[no_expose] def ofFull? (mode : TemporalPartialMode) (date : FullDate) :
    Option (AdmittedPartiallyKnownDate mode) :=
  ofValue? mode (.full date)

/-- Admit a literal omitted day only under a precision that permits it. -/
@[no_expose] def ofOmittedDay? (mode : TemporalPartialMode)
    (year : Int) (month : Nat) : Option (AdmittedPartiallyKnownDate mode) := do
  let date ← OmittedDayDate.ofYearMonth? year month
  ofValue? mode (.omittedDay date)

/-- Admit a literal omitted month-and-day only under `MONTH_OPTIONAL` or `YEAR_OPTIONAL`. -/
@[no_expose] def ofOmittedMonth? (mode : TemporalPartialMode)
    (year : Int) : Option (AdmittedPartiallyKnownDate mode) := do
  let date ← OmittedMonthDate.ofYear? year
  ofValue? mode (.omittedMonth date)

/-- Admit the all-zero unknown-year shape only under `YEAR_OPTIONAL`. -/
@[no_expose] def unknownYear? (mode : TemporalPartialMode) :
    Option (AdmittedPartiallyKnownDate mode) :=
  ofValue? mode .omittedYear

/-- Resolve the certified stored shape after selecting the authored endpoint. -/
def resolve (date : AdmittedPartiallyKnownDate mode)
    (endpoint : ValueAsDateEndpoint) : ValueAsDateResolution :=
  date.value.resolve endpoint

end AdmittedPartiallyKnownDate

namespace CellObservation

/-- Resolve a present partial value while retaining unknown-year non-relevance outside the formal-cause domain. Validation and computation consumers choose their own projection of that cause-free state. -/
def resolvePartiallyKnownDate
    (observation : CellObservation (AdmittedPartiallyKnownDate mode))
    (endpoint : ValueAsDateEndpoint) : ValueAsDateObservation :=
  match observation with
  | .empty => .empty
  | .value date =>
      match date.resolve endpoint with
      | .date resolved => .date resolved
      | .nonRelevant => .nonRelevant
  | .unknown cause | .poison cause => .unavailable cause

end CellObservation

/-- Static refusal before the bounded partial-Date direct-comparison consumer can execute. -/
inductive ValueAsDateElabError where
  | sourcePolicy (error : TemporalTargetElabError)
  | sourceKind (source : FieldId) (actual : TemporalKind)
  | unsupportedPartialMode (source : FieldId) (actual : TemporalPartialMode)
  | unsupportedFormat (source : FieldId) (format : String)
  /-- The source's stored text is judged under the model zone's calendar reality (spec/05 §4), which
  only a concrete profile decides. -/
  | unsupportedZone (zoneId : String)
  deriving Repr, DecidableEq

/-- Project only the full-precision source refusal established by the [partial-Date operand checkpoint](../../docs/sources/repeatable-temporal-computation-probes.md#src-partial-date-precision-operand-gate). Other local boundary errors carry no inferred Kernel class. -/
def ValueAsDateElabError.partialSourceDiagnostic? :
    ValueAsDateElabError → Option KernelStaticDiagnostic
  | .unsupportedPartialMode _ .full => some .invalidDateTypeForOp
  | _ => none

/-- One checked partial-Date source whose declaration policy, interval endpoint, and raw format cannot be replaced independently after elaboration. Comparison and calendar shifting share this exact admission boundary. -/
structure CheckedValueAsDateSource (model : FlatModel) where
  source : CheckedTemporalTargetPolicy model
  endpoint : ValueAsDateEndpoint
  format : FullDateTargetFormat
  profile : ModelZone.ConcreteProfile
  /-- The admission's own kind rule; `elaborateValueAsDateSourceIn` states why it reads the kind. -/
  sourceIsDate : source.target.kind = .date
  sourceIsPartial : source.policy.partialMode ≠ .full
  formatMatches :
    FullDateTargetFormat.ofSource? source.policy.format = some format
  profileMatches :
    ModelZone.ConcreteProfile.ofId? source.timeZoneId = some profile

/-- Structural failure while reading a bound partial-Date source. Neither arm is reachable for a source
read at the document root: the environment arm needs a level to be unbound, and the document arm needs an
address the model rejects. -/
inductive ValueAsDateReadFault where
  | document (error : CheckedDocumentError)
  | environment (error : EnvBindingError)
  deriving Repr, DecidableEq

namespace CheckedValueAsDateSource

/-- Project raw stored text through the checked declaration policy, delegating the whole decision to the single partial-Date input owner so the cause cannot drift from the measured one. Each failure keeps its own cause: a wrong width or an unreal present component is the date-format finding, while a non-suffix zero pattern, a suffix deeper than the precision admits, and a below-floor completion are the date finding. This replaced a uniform malformed finding, which was measurably wrong for every one of those inputs. -/
def checkSourceRaw (checked : CheckedValueAsDateSource model)
    (raw : RawCell String) :
    CheckedCell (AdmittedPartiallyKnownDate checked.source.policy.partialMode) :=
  checkRawCellWith (fun text =>
    match classifyPartialDateStored checked.format checked.profile
        checked.source.policy.partialMode text with
    | .presentEmpty => .ok none
    | .rejected cause => .error cause
    | .admitted value => .ok (some value)) raw

/-- Project an already-checked stored-text cell through this source's own classifier.

The text cell's **existing** findings win: a placement the document already rejected, and a row beyond
the declared repetition, must not be reclassified into a different cause by a later stage. Otherwise the
one measured classifier decides, so this route and the direct raw route cannot disagree. -/
def checkSourceText (checked : CheckedValueAsDateSource model)
    (cell : CheckedCell String) :
    CheckedCell (AdmittedPartiallyKnownDate checked.source.policy.partialMode) :=
  match cell.findings with
  | [] =>
      match cell.parsed with
      | none => { rawPresent := cell.rawPresent, parsed := none, findings := [] }
      | some text => checked.checkSourceRaw (.parsed text)
  | causes =>
      { rawPresent := cell.rawPresent, parsed := none, findings := causes }

/-- Read this source's stored text at the row `environment` binds. A declaration crossing no repeatable
level addresses identically at every environment, so the root read stays a plain root read rather than
routing through this one. -/
def readAt (checked : CheckedValueAsDateSource model) (environment : Env)
    (input : CheckedDocument model) :
    Except ValueAsDateReadFault
      (CheckedCell (AdmittedPartiallyKnownDate checked.source.policy.partialMode)) := do
  let path ←
    (environment.pathForScope checked.source.declaration.repeatableScope)
      |>.mapError .environment
  let cell ← input.readStoredText
    { field := checked.source.declaration.id, path } |>.mapError .document
  pure (checked.checkSourceText cell)

/-- Resolve one parser-admitted checked cell at the selected interval endpoint for an operation-specific consumer. -/
def observe (checked : CheckedValueAsDateSource model)
    (phase : Phase)
    (cell : CheckedCell
      (AdmittedPartiallyKnownDate checked.source.policy.partialMode)) :
    ValueAsDateObservation :=
  (observeCell phase cell).resolvePartiallyKnownDate checked.endpoint

end CheckedValueAsDateSource

/-- Resolve and certify one partial-Date source read by a rule iterating `scope`, for every partial
precision.

**The reading locus is the whole content of `scope`.** Measured at kernel 30.8.1, a partial-Date
operand inside a repeatable group is admitted exactly when the reading rule's own iteration scope binds
that group: the same absolute operand path is accepted by a rule whose group is the repeatable one and
refused by a rule at the parent, where the Kernel demands an asterisk instead. A *starred* operand is
refused outright, at `ValueAsDate` itself rather than at the enclosing comparison, so no scope admits
one and this signature cannot express it.

Only the direct-comparison carrier was measured. The shift and difference carriers below keep the
nonrepeatable locus deliberately: in this family a locus verdict does not transfer between carriers. -/
def elaborateValueAsDateSourceIn
    (model : FlatModel) [FlatModel.Validity model] (scope : List RepeatableLevel) (sourceField : FieldId)
    (endpoint : ValueAsDateEndpoint) :
    Except ValueAsDateElabError (CheckedValueAsDateSource model) := do
  let source ←
    elaborateTemporalTargetPolicyIn model scope sourceField
      |>.mapError .sourcePolicy
  -- The admission's own kind rule rather than a re-check of the formal one (LF203). It refuses nothing
  -- reachable: `TemporalTargetPolicy.errorFor?` already refuses a non-full partial mode on a Time or
  -- DateTime declaration, so a partial source of another kind never arrives here.
  if hKind : source.target.kind = .date then
    if hMode : source.policy.partialMode ≠ .full then
      match hFormat :
          FullDateTargetFormat.ofSource? source.policy.format with
      | none => throw (.unsupportedFormat sourceField source.policy.format)
      | some format =>
          match hProfile : ModelZone.ConcreteProfile.ofId? source.timeZoneId with
          | none => throw (.unsupportedZone source.timeZoneId)
          | some profile =>
              pure {
                source
                endpoint
                format
                profile
                sourceIsDate := hKind
                sourceIsPartial := hMode
                formatMatches := hFormat
                profileMatches := hProfile }
    else
      throw (.unsupportedPartialMode sourceField source.policy.partialMode)
  else
    throw (.sourceKind sourceField source.target.kind)

/-- Resolve and certify one **nonrepeatable** partial-Date source: the `scope = []` case of the one
locus gate, retained because most consumers read at the document root. -/
def elaborateValueAsDateSource
    (model : FlatModel) (sourceField : FieldId)
    (endpoint : ValueAsDateEndpoint) :
    Except ValueAsDateElabError (CheckedValueAsDateSource model) :=
  elaborateValueAsDateSourceIn model [] sourceField endpoint

/-- One checked direct comparison that specializes the shared partial-Date source admission. -/
structure CheckedValueAsDateComparison (model : FlatModel)
    extends CheckedValueAsDateSource model where
  comparison : TemporalComparisonOp
  expected : FullDate

namespace CheckedValueAsDateComparison

/-- Shared raw-source projection retained at the comparison boundary for existing direct consumers. -/
def checkSourceRaw (checked : CheckedValueAsDateComparison model)
    (raw : RawCell String) :
    CheckedCell (AdmittedPartiallyKnownDate checked.source.policy.partialMode) :=
  checked.toCheckedValueAsDateSource.checkSourceRaw raw

/-- Shared endpoint observation retained at the comparison boundary for its direct laws. -/
def observe (checked : CheckedValueAsDateComparison model)
    (phase : Phase)
    (cell : CheckedCell
      (AdmittedPartiallyKnownDate checked.source.policy.partialMode)) :
    ValueAsDateObservation :=
  checked.toCheckedValueAsDateSource.observe phase cell

/-- Evaluate one already parser-admitted stored value through the existing checked-cell observation and full-Date comparison paths. -/
def evaluate (checked : CheckedValueAsDateComparison model)
    (cell : CheckedCell
      (AdmittedPartiallyKnownDate checked.source.policy.partialMode)) : Verdict :=
  match checked.observe Phase.validation cell with
  | .empty => .notFired
  | .nonRelevant | .unavailable _ => .unknown
  | .date resolved =>
      checked.comparison.eval
        (.value resolved true) (.value checked.expected true)

/-- Check and evaluate one exact stored-text input without exposing an unchecked partial-Date constructor. -/
def evaluateRaw (checked : CheckedValueAsDateComparison model)
    (raw : RawCell String) : Verdict :=
  checked.evaluate (checked.checkSourceRaw raw)

/-- Read and evaluate this comparison at the row `environment` binds. The verdict is the same function of
the cell that the root route applies, so a bound read changes which cell is read and nothing else. -/
def evaluateAt (checked : CheckedValueAsDateComparison model)
    (environment : Env) (input : CheckedDocument model) :
    Except ValueAsDateReadFault Verdict := do
  let cell ← checked.toCheckedValueAsDateSource.readAt environment input
  pure (checked.evaluate cell)

end CheckedValueAsDateComparison

/-- Resolve and certify the direct-comparison `ValueAsDate` slice for a rule iterating `scope`. The
comparison adds no locus decision of its own: admission is exactly the source's, which is the measured
account — the Kernel refuses the unbound operand at the operand, not at the comparison ([locus
checkpoint](../../docs/sources/temporal-and-message-probes.md#src-value-as-date-locus)). -/
def elaborateValueAsDateComparisonIn
    (model : FlatModel) (scope : List RepeatableLevel) (sourceField : FieldId)
    (endpoint : ValueAsDateEndpoint)
    (comparison : TemporalComparisonOp) (expected : FullDate) :
    Except ValueAsDateElabError (CheckedValueAsDateComparison model) := do
  let source ← elaborateValueAsDateSourceIn model scope sourceField endpoint
  pure { source with comparison, expected }

/-- The nonrepeatable direct comparison: the `scope = []` case of the one gate above. -/
def elaborateValueAsDateComparison
    (model : FlatModel) (sourceField : FieldId)
    (endpoint : ValueAsDateEndpoint)
    (comparison : TemporalComparisonOp) (expected : FullDate) :
    Except ValueAsDateElabError (CheckedValueAsDateComparison model) :=
  elaborateValueAsDateComparisonIn model [] sourceField endpoint comparison
    expected

namespace DateShiftUnit

/-- Apply the selected calendar rule without imposing the A12 full-Date floor on the landing. -/
def shift? (unit : DateShiftUnit)
    (date : FullDate) (offset : Int) : Option CivilDate :=
  match unit with
  | .days => date.civil.addDays? offset
  | .months => date.civil.addMonths? offset
  | .years => date.civil.addYears? offset

end DateShiftUnit

/-- One nested partial-Date calendar-shift result before any computed-target policy is applied. A civil landing can precede the A12 value floor and must remain an attempted value for the later target check. -/
inductive ValueAsDateShiftResult where
  | noValue
  | value (date : CivilDate)
  | nonRelevant
  | poison (cause : FormalCause)
  deriving Repr, DecidableEq

/-- Structural failure after both operation operands are semantically available. -/
inductive ValueAsDateShiftFault where
  | landingUnavailable
      (unit : DateShiftUnit) (source : FullDate) (offset : Int)
  deriving Repr, DecidableEq

/-- One checked nested calendar shift that specializes the shared partial-Date source admission. -/
structure CheckedValueAsDateShift (model : FlatModel)
    extends CheckedValueAsDateSource model where
  unit : DateShiftUnit

namespace CheckedValueAsDateShift

/-- Evaluate the source first and the numeric amount second, matching generated Java argument order. A reached formal poison therefore ends evaluation at its own operand; ordinary numeric domain failure reaches the calendar helper as no-value. -/
def evaluate (checked : CheckedValueAsDateShift model)
    (cell : CheckedCell
      (AdmittedPartiallyKnownDate checked.source.policy.partialMode))
    (amount : NumericComputationResult) :
    Except ValueAsDateShiftFault ValueAsDateShiftResult :=
  match checked.toCheckedValueAsDateSource.observe Phase.computation cell with
  | .unavailable cause => pure (.poison cause)
  | .empty =>
      match amount with
      | .poison cause => pure (.poison cause)
      | .domainFailure | .value _ => pure .noValue
  | .nonRelevant =>
      match amount with
      | .poison cause => pure (.poison cause)
      | .domainFailure | .value _ => pure .nonRelevant
  | .date date =>
      match amount with
      | .poison cause => pure (.poison cause)
      | .domainFailure => pure .noValue
      | .value value =>
          let offset := temporalShiftAmountToInt32 value
          match checked.unit.shift? date offset with
          | some landing => pure (.value landing)
          | none =>
              throw (.landingUnavailable checked.unit date offset)

/-- Check an exact stored-text source and evaluate it with one already reached numeric amount. -/
def evaluateRaw (checked : CheckedValueAsDateShift model)
    (raw : RawCell String) (amount : NumericComputationResult) :
    Except ValueAsDateShiftFault ValueAsDateShiftResult :=
  checked.evaluate
    (checked.toCheckedValueAsDateSource.checkSourceRaw raw) amount

end CheckedValueAsDateShift

/-- Resolve and certify one nonrepeatable nested partial-Date calendar shift. -/
def elaborateValueAsDateShift
    (model : FlatModel) (sourceField : FieldId)
    (endpoint : ValueAsDateEndpoint) (unit : DateShiftUnit) :
    Except ValueAsDateElabError (CheckedValueAsDateShift model) := do
  let source ← elaborateValueAsDateSource model sourceField endpoint
  pure { source with unit }

/-- Which authored Date-difference operand is supplied by the partial-Date expression. Generated argument evaluation follows this order before the calendar helper runs. -/
inductive ValueAsDateDifferencePlacement where
  | left
  | right
  deriving Repr, DecidableEq

/-- One nested partial-Date month/year difference result. Cause-free non-relevance stays separate from the established numeric operand because fabricating a `FormalCause` would make it indistinguishable from a rejected read. -/
inductive ValueAsDateDifferenceResult where
  | operand (value : NumericOperand)
  | nonRelevant
  /-- The ordinary operand is a date constant the model zone gives no instant, a Julian leap day under Europe/Berlin (spec/05 §1). Reaching it is a value failure, ahead of every other state of the pair; the ordering is unmeasured on 31.1.1. -/
  | constantFailure
  deriving Repr, DecidableEq

namespace ValueAsDateDifferenceResult

/-- Consume the nested result in a fixed-right numeric validation without collapsing non-relevance into a formal cause. -/
def evalFixedRight (result : ValueAsDateDifferenceResult)
    (op : NumericComparisonOp) (expected : Rat) : Verdict :=
  match result with
  | .operand value => op.evalFixedRight value expected
  | .nonRelevant => .unknown
  | .constantFailure => .fired .value

end ValueAsDateDifferenceResult

/-- Structural refusal after both authored operands have been read and neither empty substitution nor non-relevance masks an unsupported calendar, raised by a calendar difference when a concrete endpoint resolves to no instant. -/
inductive ValueAsDateDifferenceFault where
  | unsupportedCalendar
  deriving Repr, DecidableEq

/-- One checked partial-Date placement in a completed-month or completed-year difference. The ordinary operand has already passed its existing Date-difference admission boundary. -/
structure CheckedValueAsDateDifference (model : FlatModel)
    extends CheckedValueAsDateSource model where
  unit : DateDifferenceUnit
  placement : ValueAsDateDifferencePlacement

namespace CheckedValueAsDateDifference

private def evaluateAvailable (checked : CheckedValueAsDateDifference model)
    (sourceObservation : ValueAsDateObservation)
    (other : DateDifferenceOperand) :
    Except ValueAsDateDifferenceFault ValueAsDateDifferenceResult :=
  match sourceObservation, other with
  | _, .noInstantConstant => pure .constantFailure
  | .nonRelevant, _ => pure .nonRelevant
  | .empty, _ | .date _, .empty =>
      pure (.operand (.value 0 .both))
  | .date partialDate, .value otherDate =>
      let counted :=
        match checked.placement with
        | .left =>
            checked.unit.betweenIn? checked.profile partialDate.civil.parts otherDate
        | .right =>
            checked.unit.betweenIn? checked.profile otherDate partialDate.civil.parts
      match counted with
      | some value => pure (.operand (.value value .fixed))
      | none => throw .unsupportedCalendar
  | .unavailable cause, _ | _, .unavailable cause =>
      pure (.operand (.unknown cause))

/-- Evaluate formal reads in authored order, then apply the runtime helper's non-relevant, empty, and completed-period precedence. A formally unavailable first operand in computation stops the evaluation before a constant without an instant in second position is reached, while validation still reaches it (spec/05 §2.8). -/
@[no_expose] def evaluate (checked : CheckedValueAsDateDifference model)
    (phase : Phase)
    (cell : CheckedCell
      (AdmittedPartiallyKnownDate checked.source.policy.partialMode))
    (other : DateDifferenceOperand) :
    Except ValueAsDateDifferenceFault ValueAsDateDifferenceResult :=
  let sourceObservation :=
    checked.toCheckedValueAsDateSource.observe phase cell
  match checked.placement, phase, sourceObservation with
  | .left, .computation, .unavailable cause => pure (.operand (.unknown cause))
  | _, _, _ =>
  match other with
  | .noInstantConstant => pure .constantFailure
  | _ =>
  match checked.placement with
  | .left =>
      match sourceObservation with
      | .unavailable cause => pure (.operand (.unknown cause))
      | _ =>
          match other with
          | .unavailable cause => pure (.operand (.unknown cause))
          | _ => checked.evaluateAvailable sourceObservation other
  | .right =>
      match other with
      | .unavailable cause => pure (.operand (.unknown cause))
      | _ =>
          match sourceObservation with
          | .unavailable cause => pure (.operand (.unknown cause))
          | _ => checked.evaluateAvailable sourceObservation other

/-- Check one exact stored-text partial source and preserve the already resolved ordinary operand. -/
def evaluateRaw (checked : CheckedValueAsDateDifference model)
    (phase : Phase) (raw : RawCell String)
    (other : DateDifferenceOperand) :
    Except ValueAsDateDifferenceFault ValueAsDateDifferenceResult :=
  checked.evaluate phase
    (checked.toCheckedValueAsDateSource.checkSourceRaw raw) other

end CheckedValueAsDateDifference

/-- Resolve and certify one partial-Date operand in a nonrepeatable month/year difference. -/
def elaborateValueAsDateDifference
    (model : FlatModel) (sourceField : FieldId)
    (endpoint : ValueAsDateEndpoint) (unit : DateDifferenceUnit)
    (placement : ValueAsDateDifferencePlacement) :
    Except ValueAsDateElabError (CheckedValueAsDateDifference model) := do
  let source ← elaborateValueAsDateSource model sourceField endpoint
  pure { source with unit, placement }

/-- Static refusal before a partial-Date consumer can select the model's concrete zone profile. -/
inductive ValueAsDateZonedElabError where
  | source (error : ValueAsDateElabError)
  | unsupportedZone (zoneId : String)
  deriving Repr, DecidableEq

/-- The checked partial-Date source whose model-owned concrete zone profile DateTime construction and calendar-day difference share; neither may substitute a caller-selected zone. The source itself already carries that profile, because its stored text is judged under the zone's calendar reality (spec/05 §4). -/
structure CheckedZonedValueAsDateSource (model : FlatModel)
    extends CheckedValueAsDateSource model

/-- Resolve one partial-Date endpoint and its model-owned concrete profile. -/
def elaborateZonedValueAsDateSource
    (model : FlatModel) [FlatModel.Validity model] (sourceField : FieldId)
    (endpoint : ValueAsDateEndpoint) (scope : List RepeatableLevel := []) :
    Except ValueAsDateZonedElabError
      (CheckedZonedValueAsDateSource model) := do
  let source ←
    elaborateValueAsDateSourceIn model scope sourceField endpoint |>.mapError fun
      | .unsupportedZone zoneId => .unsupportedZone zoneId
      | error => .source error
  pure { source with }

/-- Result of combining one resolved partial-Date endpoint with an already checked Time observation. A real value retains whether an input was missing, because the kernel may construct a value that still produces omission polarity. A missing input and a present wall label rejected by the model zone both have no value, but only the former is not-given. -/
inductive ValueAsDateTimeResult where
  | noValue (notGiven : Bool)
  | value (localDateTime : LocalDateTime) (instant : Instant) (notGiven : Bool)
  | nonRelevant
  | unavailable (cause : FormalCause)
  deriving Repr, DecidableEq

/-- The Time-side reason domain shared by a checked field and resolved Time expression. A value retains missing provenance because date arithmetic can return a concrete clock while an empty numeric input still makes the result not-given. `noValue false` retains a fully present but impossible clock. -/
inductive ValueAsDateTimeTimeOperand where
  | noValue (notGiven : Bool)
  | value (time : TimeOfDay) (notGiven : Bool)
  | nonRelevant
  | unavailable (cause : FormalCause)
  deriving Repr, DecidableEq

namespace ValueAsDateTimeTimeOperand

/-- Project one direct checked Time field without losing its empty or formal state. -/
def ofObservation : CellObservation TimeOfDay → ValueAsDateTimeTimeOperand
  | .empty => .noValue true
  | .value time => .value time false
  | .unknown cause | .poison cause => .unavailable cause

end ValueAsDateTimeTimeOperand

namespace TimeConstructionResult

/-- Preserve resolved Time-construction reasons at the shared DateTime operand seam. -/
def asDateTimeOperand : TimeConstructionResult → ValueAsDateTimeTimeOperand
  | .value time => .value time false
  | .incomplete => .noValue true
  | .unreal => .noValue false
  | .nonRelevant => .nonRelevant
  | .unavailable cause => .unavailable cause

end TimeConstructionResult

namespace ValueAsDateTimeResult

/-- Consume one constructed result in an exact-instant fixed-right validation. No-value does not fire; non-relevance and formal unavailability both project to UNKNOWN without being identified with each other. -/
def evalFixedRight (result : ValueAsDateTimeResult)
    (op : TemporalComparisonOp) (expected : Instant) : Verdict :=
  match result with
  | .noValue _ => .notFired
  | .value _ instant notGiven =>
      op.evalInstant (.value instant (!notGiven)) (.value expected true)
  | .nonRelevant | .unavailable _ => .unknown

end ValueAsDateTimeResult

/-- DateTime construction uses the shared checked zoned partial-Date source without adding operation-specific static state. -/
abbrev CheckedValueAsDateTime := CheckedZonedValueAsDateSource

/-- Compatibility name for the shared zoned-source refusal. -/
abbrev ValueAsDateTimeElabError := ValueAsDateZonedElabError

namespace CheckedValueAsDateTime

private def combine (checked : CheckedValueAsDateTime model)
    (dateObservation : ValueAsDateObservation)
    (time : ValueAsDateTimeTimeOperand) : ValueAsDateTimeResult :=
  match dateObservation with
  | .unavailable cause => .unavailable cause
  | _ =>
      match time with
      | .unavailable cause => .unavailable cause
      | _ =>
          match dateObservation, time with
          | .nonRelevant, _ => .nonRelevant
          | _, .nonRelevant => .nonRelevant
          | .empty, _ => .noValue true
          | .date _, .noValue notGiven => .noValue notGiven
          | .date date, .value clock notGiven =>
              let localDateTime : LocalDateTime := { date, time := clock }
              match checked.profile.resolveLocal? localDateTime with
              | some instant => .value localDateTime instant notGiven
              | none => .noValue false
          | .unavailable cause, _ => .unavailable cause
          | _, .unavailable cause => .unavailable cause

/-- Read Date before one reason-bearing Time operand, then apply the runtime constructor's non-relevance, missingness, and zone-resolution distinctions. -/
@[no_expose] def evaluateOperand (checked : CheckedValueAsDateTime model)
    (phase : Phase)
    (cell : CheckedCell
      (AdmittedPartiallyKnownDate checked.source.policy.partialMode))
    (time : ValueAsDateTimeTimeOperand) : ValueAsDateTimeResult :=
  checked.combine
    (checked.toCheckedValueAsDateSource.observe phase cell) time

/-- Compatibility entry for one direct typed Time observation. -/
def evaluate (checked : CheckedValueAsDateTime model)
    (phase : Phase)
    (cell : CheckedCell
      (AdmittedPartiallyKnownDate checked.source.policy.partialMode))
    (time : CellObservation TimeOfDay) : ValueAsDateTimeResult :=
  checked.evaluateOperand phase cell
    (ValueAsDateTimeTimeOperand.ofObservation time)

/-- Check one exact stored-text special Date while preserving the caller's already checked direct Time observation. -/
def evaluateRaw (checked : CheckedValueAsDateTime model)
    (phase : Phase) (raw : RawCell String)
    (time : CellObservation TimeOfDay) : ValueAsDateTimeResult :=
  checked.evaluate phase
    (checked.toCheckedValueAsDateSource.checkSourceRaw raw) time

/-- Check the bounded partial-Date source before invoking one caller-supplied Time operand
    thunk. This is the shared generated-order seam for complete-Time fields,
    `TimeFromDateTime`, and checked component prefixes. -/
def evaluateTimeOperandRaw (checked : CheckedValueAsDateTime model)
    (phase : Phase) (raw : RawCell String)
    (time : Unit → Except error ValueAsDateTimeTimeOperand) :
    Except error ValueAsDateTimeResult := do
  let dateCell := checked.toCheckedValueAsDateSource.checkSourceRaw raw
  match checked.toCheckedValueAsDateSource.observe phase dateCell with
  | .unavailable cause => pure (.unavailable cause)
  | _ =>
      let timeOperand ← time ()
      pure (checked.evaluateOperand phase dateCell timeOperand)

/-- Compose one already resolved `Time(...)` result through the shared reason-bearing operand seam. -/
def evaluateConstructionRaw (checked : CheckedValueAsDateTime model)
    (phase : Phase) (raw : RawCell String)
    (time : TimeConstructionResult) : ValueAsDateTimeResult :=
  checked.evaluateOperand phase
    (checked.toCheckedValueAsDateSource.checkSourceRaw raw)
    time.asDateTimeOperand

end CheckedValueAsDateTime

/-- Resolve one partial-Date endpoint and the model-owned concrete profile for bounded DateTime construction. -/
def elaborateValueAsDateTime
    (model : FlatModel) (sourceField : FieldId)
    (endpoint : ValueAsDateEndpoint) :
    Except ValueAsDateTimeElabError (CheckedValueAsDateTime model) := do
  elaborateZonedValueAsDateSource model sourceField endpoint

end A12Kernel
