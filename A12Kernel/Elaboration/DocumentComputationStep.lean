module

public import A12Kernel.Semantics.StringCascade
public import A12Kernel.Elaboration.ComputationNumericGuard
public import A12Kernel.Elaboration.BooleanConstantComputation
public import A12Kernel.Elaboration.BooleanFirstFilledComputation
public import A12Kernel.Elaboration.CustomFirstFilledComputation
public import A12Kernel.Elaboration.DateRangeConstructionComputation
public import A12Kernel.Elaboration.DateRangeFirstFilledComputation
public import A12Kernel.Elaboration.DateTimeFirstFilledComputation
public import A12Kernel.Elaboration.DateTimeDayShiftComputation
public import A12Kernel.Elaboration.DateTimeInput
public import A12Kernel.Elaboration.DateTimeSubdayShiftComputation
public import A12Kernel.Elaboration.DateFromDateTime
public import A12Kernel.Elaboration.DateTimeMixedShiftComputation
public import A12Kernel.Elaboration.StringFirstFilledComputation
public import A12Kernel.Elaboration.TimeFromDateTimeComputation
public import A12Kernel.Elaboration.EnumerationComputation
public import A12Kernel.Elaboration.SuppressedEnumerationCalculation
public import A12Kernel.Elaboration.EnumerationFirstFilledComputation
public import A12Kernel.Elaboration.ExactTokenComputationResult
public import A12Kernel.Elaboration.FullDateComputation
public import A12Kernel.Elaboration.DateLiteralComputation
public import A12Kernel.Elaboration.FullDateFirstFilledComputation
public import A12Kernel.Elaboration.OmittingDateInput
public import A12Kernel.Elaboration.TimeComputation
public import A12Kernel.Elaboration.TimeFirstFilledComputation
public import A12Kernel.Elaboration.TemporalExpression
import all A12Kernel.Elaboration.BooleanFirstFilledComputation
import all A12Kernel.Elaboration.StringFirstFilledComputation
import all A12Kernel.Elaboration.CustomFirstFilledComputation
import all A12Kernel.Elaboration.TokenEntityList
import all A12Kernel.Elaboration.FirstFilledPlacement
import all A12Kernel.Elaboration.TemporalExpression

public section

/-! # Whole-document computation steps

A computation whose evaluator reads the whole document joins a scalar plan as one step. The step carries
its target, operation references excluding its own target, an optional checked guard, and an evaluator returning
the target's outcome together with the cell a later computation reads for it. Day, sub-day and mixed
DateTime shifts, a full-Date computation, `TimeFromDateTime` and `DateFromDateTime`, a Time construction,
a Boolean/Confirm constant, an Enumeration copy, a DateRange construction and the fixed-target `FirstFilledValue` over a Boolean,
String, Custom, DateFragment, Time, DateTime, full Date, DateRange or Enumeration are its instances; each is one
constructor here or, for the DateTime shifts and conversions, in [`DateTimeDocumentSteps`](DateTimeDocumentSteps.lean), and the plan's laws are stated once over the step rather than once per family. A
String target is checked against its prepared pattern, which the plan hands every step as the lookup
`StringTargetMatchers`.

The read-back cell is the rule every instance shares. A later computation reads a completed target as the
document would read its stored rendering, a cleared one as empty, and an errored or poisoned one as
computed-dependency poison, which is the projection String and Number targets already make. The rendering
read is what the Kernel shows on Berlin's repeated hour, where a dependent reads a computed DateTime at the
offset its text denotes rather than at the instant computed
([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-datetime-join)); a Date
the target retains as errored reaches its readers as poison under both presence tests
([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-document-step-join)), and so does an
inverted DateRange the target retains as errored
([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-date-range-join)). A
`FirstFilledValue` reading a cleared upstream target falls through to its next source, and one reading a
poisoned upstream ends its scan, on every kind measured at a join
([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-first-filled-join)).

A completed Time is read back through `CheckedTimeInputField.classifyStoredForModel`, which anchors the
clock on one fixed day because a `Value` must carry an instant; that classifier names the readers
audited for never observing it. -/

namespace A12Kernel

/-- The target family of a whole-document step: the family of the outcome it computes, and the outcome it
reports when a guard keeps it from running. It is not the target's declared kind, which a temporal
target admitted by its format rather than its kind may not share: a DATE-declared clock-format target
is a Time-family step. -/
inductive DocumentTargetFamily where
  | dateTime
  | fullDate
  | time
  | enumeration
  | dateRange
  | boolean
  | dateFragment
  | string
  deriving Repr, DecidableEq

/-- A completed whole-document target with its family retained. -/
inductive DocumentTargetOutcome where
  | dateTime (outcome : DateTimeTargetOutcome)
  | fullDate (outcome : FullDateTargetOutcome)
  | time (outcome : TimeTargetOutcome)
  | enumeration (outcome : StringTargetOutcome)
  | dateRange (outcome : DateRangeTargetOutcome)
  | boolean (outcome : BooleanComputationOutcome)
  | dateFragment (outcome : StringTargetOutcome)
  | string (outcome : StringTargetOutcome)
  | valueError (family : DocumentTargetFamily)
  deriving Repr, DecidableEq

/-- The rendering a completed target stores, which a reader pairs with its read-back cell; a cleared,
errored or poisoned target stores none. -/
def DocumentTargetOutcome.storedText? : DocumentTargetOutcome → Option String
  | .dateTime (.accepted stored) => some stored.text
  | .fullDate (.accepted stored) => some stored.text
  | .time (.accepted stored) => some stored.text
  | .enumeration (.accepted stored) => some stored.text
  | .dateRange (.accepted stored) => some stored.text
  | .boolean (.value value) => some (toString value)
  | .dateFragment (.accepted stored) => some stored.text
  | .string (.accepted stored) => some stored.text
  | .dateTime _ | .fullDate _ | .time _ | .enumeration _ | .dateRange _ | .boolean _
  | .dateFragment _ | .string _ | .valueError _ => none

/-- A runtime value failure poisons dependent reads while its own message stays at the target.
The temporal review grid (2026-10-03) separates poisoned reads from empty substitution. -/
def DocumentTargetOutcome.formalValueMessage? (pointer : MessagePointer) :
    DocumentTargetOutcome → Option (ComputationFormalMessage Unit)
  | .valueError _ | .string .invalidNoValue => some {
      pointer
      errorCode := berechnungsWertFehler
      messageType := .value
      payload := () }
  | _ => none

namespace DocumentTargetFamily

def kind : DocumentTargetFamily → SurfaceScalarKind
  | .dateTime => .temporal .dateTime
  | .fullDate => .temporal .date
  | .time => .temporal .time
  | .enumeration => .enumeration
  | .dateRange => .dateRange
  | .boolean => .boolean
  | .dateFragment => .temporal .date
  | .string => .string

/-- The family's cleared outcome, for a step whose guard does not hold. -/
def noValue : DocumentTargetFamily → DocumentTargetOutcome
  | .dateTime => .dateTime .noValue
  | .fullDate => .fullDate .noValue
  | .time => .time .noValue
  | .enumeration => .enumeration .noValue
  | .dateRange => .dateRange .noValue
  | .boolean => .boolean .noValue
  | .dateFragment => .dateFragment .noValue
  | .string => .string .noValue

/-- The family's poisoned outcome, for a step whose guard reads poison. -/
def poison (cause : FormalCause) : DocumentTargetFamily → DocumentTargetOutcome
  | .dateTime => .dateTime (.poison cause)
  | .fullDate => .fullDate (.poison cause)
  | .time => .time (.poison cause)
  | .enumeration => .enumeration (.poison cause)
  | .dateRange => .dateRange (.poison cause)
  | .boolean => .boolean (.poison cause)
  | .dateFragment => .dateFragment (.poison cause)
  | .string => .string (.poison cause)

end DocumentTargetFamily

/-- A whole-document step's structural failure, or the model context its completed target cannot be read
back in. `targetNotReadable` fails closed where the checked target does not certify as an input field of
its family, and the two read faults carry the classifier's own context error. -/
inductive DocumentComputationStepFault where
  | temporalExpressionUnavailable
  | temporalExpressionAddressing (cause : CheckedAddressingError)
  | temporalExpressionTarget (cause : DateTimeTargetEvaluationFault)
  | guardBinding (error : CheckedComputationConditionError)
  | dateTimeDayShift (cause : DateTimeDayShiftComputationFault)
  | dateTimeSubdayShift (cause : DateTimeSubdayShiftComputationFault)
  | fullDate (cause : FullDateComputationFault)
  | timeConstruction (cause : TimeComponentsFault)
  | dateRangeConstruction (cause : DateRangeConstructionComputationFault)
  | firstFilledSource (cause : CheckedStarDocumentError)
  | dateTimeFirstFilled (cause : DateTimeFirstFilledComputationFault)
  | fullDateFirstFilled (cause : FullDateFirstFilledComputationFault)
  | dateRangeFirstFilled (cause : DateRangeFirstFilledComputationFault)
  | enumerationFirstFilled (cause : CheckedAddressingError)
  | stringFirstFilled (cause : StringFirstFilledComputationFault)
  | firstFilledSite (cause : FirstFilledSiteFault)
  | timeFromDateTime (cause : ValueAsDateTimeExtractionFault)
  | dateFromDateTime (cause : DateFromDateTimeComputationFault)
  | dateTimeDayThenSubdayShift (cause : DateTimeMixedShiftComputationFault)
  | dateTimeSubdayThenDayShift (cause : DateTimeReverseMixedShiftComputationFault)
  | dateTimeRead (cause : DateTimeInputError)
  | fullDateRead (cause : FullDateInputError)
  | timeRead (cause : TimeInputError)
  | stringRead (cause : StringDependencyFault)
  | dateRangeRead (cause : DateRangeInputError)
  | targetNotReadable
  deriving Repr, DecidableEq

private def DocumentComputationStepFault.isFilterValueFailure : DocumentComputationStepFault → Bool
  | .firstFilledSource error
  | .enumerationFirstFilled error => error.isFilterValueFailure
  | .stringFirstFilled (.source error)
  | .firstFilledSite (.source error)
  | .dateTimeFirstFilled (.site (.source error))
  | .fullDateFirstFilled (.site (.source error))
  | .dateRangeFirstFilled (.site (.source error)) => error.isFilterValueFailure
  | .guardBinding error => error.isValueFailure
  | _ => false

namespace DocumentComputationReadBack

/-- A cleared target, read as the absent cell a pending one also reads as. -/
def empty : CheckedCell := { rawPresent := false, parsed := none, findings := [] }

/-- An errored or poisoned target, read as the computed-dependency poison every family projects to. -/
def poison : CheckedCell := { rawPresent := true, parsed := none, findings := [.computedDependency] }

/-- Read one stored rendering back as the target's own input classifier reads a document cell. -/
private def storedText {Field Error : Type} (model : FlatModel) (target : FieldId)
    (certify : FlatFieldDecl → Option Field)
    (classify : Field → String → String → Except Error RawCell)
    (readFault : Error → DocumentComputationStepFault) (text : String) :
    Except DocumentComputationStepFault CheckedCell := do
  let declaration ← (model.lookupUniqueId target).toOption.getDM (throw .targetNotReadable)
  let field ← (certify declaration).getDM (throw .targetNotReadable)
  let raw ← (classify field model.timeZoneId text).mapError readFault
  pure (checkAdmittedRawCell raw)

/-- A completed DateTime target, read back from its rendering in the model zone. -/
def dateTime (model : FlatModel) (target : FieldId) :
    DateTimeTargetOutcome → Except DocumentComputationStepFault CheckedCell
  | .noValue => pure empty
  | .poison _ | .errored _ _ => pure poison
  | .accepted stored =>
      storedText model target (certifyDateTimeInputField · |>.toOption)
        CheckedDateTimeInputField.classifyStoredForModel .dateTimeRead stored.text

/-- A completed full-Date target, read back from its rendering in the model zone. -/
def fullDate (model : FlatModel) (target : FieldId) :
    FullDateTargetOutcome → Except DocumentComputationStepFault CheckedCell
  | .noValue => pure empty
  | .poison _ | .errored _ _ => pure poison
  | .accepted stored =>
      storedText model target (certifyFullDateInputField · |>.toOption)
        CheckedFullDateInputField.classifyStoredForModel .fullDateRead stored.text

/-- A completed Time target, read back from its rendering with the clock anchored in the model zone. -/
def time (model : FlatModel) (target : FieldId) :
    TimeTargetOutcome → Except DocumentComputationStepFault CheckedCell
  | .noValue => pure empty
  | .poison _ => pure poison
  | .accepted stored =>
      storedText model target (certifyTimeInputField · |>.toOption)
        CheckedTimeInputField.classifyStoredForModel .timeRead stored.text

/-- A completed Enumeration target, read as its declaration's stored projection reads the token. -/
def enumeration (projection : CheckedEnumerationProjection) :
    StringTargetOutcome → CheckedCell
  | .noValue => empty
  | .invalidNoValue | .poison _ | .errored _ _ => poison
  | .accepted stored => projection.declaration.checkRaw (.parsed (.enum stored.text))

/-- A completed DateRange target, read back from its rendering as the document classifies a stored range. -/
def dateRange (model : FlatModel) (policy : DateRangeDeclarationPolicy) :
    DateRangeTargetOutcome → Except DocumentComputationStepFault CheckedCell
  | .noValue => pure empty
  | .poison _ | .errored _ _ => pure poison
  | .accepted stored => do
      let raw ← (model.classifyRuntimeDateRange policy stored.text).mapError
        .dateRangeRead
      pure (checkAdmittedRawCell raw)

/-- A completed Boolean target, read back from its rendering as the document classifies a stored
Boolean. -/
def boolean : BooleanComputationOutcome → CheckedCell
  | .noValue => empty
  | .poison _ => poison
  | .value value => checkAdmittedRawCell (classifyStoredBooleanText (toString value))

/-- Constant certificates retain Confirm's stored-value constructor. Reading both target kinds
as Boolean would make a subsequent Confirm comparison unavailable (spec/02 §A.3). -/
def booleanConstant (operation : BooleanConstantOperation) (outcome : BooleanComputationOutcome) : CheckedCell :=
  match operation, outcome with
  | .confirmTrue, .value value => checkAdmittedRawCell (classifyStoredConfirmText (toString value))
  | _, other => boolean other

/-- A stored component-omitting Date rendering, read as the earliest date it denotes, the rule
`dateFragment` states. -/
def omittingDateText (model : FlatModel) (target : FieldId) (text : String) :
    Except DocumentComputationStepFault CheckedCell := do
  let declaration ← (model.lookupUniqueId target).toOption.getDM (throw .targetNotReadable)
  let field ← (certifyOmittingDateInputField declaration).toOption.getDM
    (throw .targetNotReadable)
  let profile ← (ModelZone.ConcreteProfile.ofId? model.timeZoneId).getDM
    (throw .targetNotReadable)
  -- As in `CheckedDocument.canonicalTemporalCell?`, a classified text failure is a cell,
  -- not a plan fault: a leap literal may lose its year under a common Base Year.
  match field.classifyStoredForModel profile model.baseYear text with
  | .presentEmpty => pure (checkAdmittedRawCell .presentEmpty)
  | .rejected cause => pure (checkAdmittedRawCell (.rejected cause))
  | .admitted stored =>
      let date ← (stored.earliestCivil? model.baseYearOrDefault).getDM (throw .targetNotReadable)
      let value ← (profile.resolveCompletedDateParts? date.parts).getDM (throw .targetNotReadable)
      pure (checkAdmittedRawCell (.parsed (.temporal (.date value))))

/-- A completed DateFragment target, read as the earliest date it denotes, which is how the Kernel
completes a fragment at runtime: missing month and day become `01` and a missing year the Base Year,
measured by comparison against a full Date (the DateFragment runtime-completion supplement in
[`kf93`](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf93)), and a computed `yyyy-MM` target compares
equal to its month's first day
([checkpoint](../../docs/sources/temporal-and-message-probes.md#src-partial-date-readers)). A yearless
fragment in a model declaring no Base Year is computed by the Kernel and completes to
`FlatModel.baseYearOrDefault`. The year 2000 is measured only for a stored `MM-dd` field's day
shift ([yearless shift anchor](../../docs/sources/temporal-constant-and-base-year-probes.md#src-yearless-shift-anchor)),
not on this read-back. -/
def dateFragment (model : FlatModel) (target : FieldId) :
    StringTargetOutcome → Except DocumentComputationStepFault CheckedCell
  | .noValue => pure empty
  | .invalidNoValue | .poison _ | .errored _ _ => pure poison
  | .accepted stored => omittingDateText model target stored.text

/-- A completed String target, read back as the cell a String table's completion places, so a reader
cannot tell a String `FirstFilledValue` from any other computed String. -/
def string (outcome : StringTargetOutcome) : Except DocumentComputationStepFault CheckedCell :=
  (StringDependencyCell.ofOutcome outcome).map (·.checked) |>.mapError .stringRead

/-- A component-omitting assignment is read from its stored precision, as for the existing row
constant carrier; a complete Date uses its stored Date classifier. -/
def dateConstant (target : CheckedDateConstantTarget model sourceCarriesYear)
    (outcome : FullDateTargetOutcome) : Except DocumentComputationStepFault CheckedCell :=
  match target, outcome with
  | .omittedComponent _, .accepted stored => omittingDateText model target.field stored.text
  | _, outcome => fullDate model target.field outcome

end DocumentComputationReadBack

/-- The prepared pattern each String target is checked against, as
`PreparedFlatStringPatterns.targetMatcher?` recovers it: `none` for a target the preparation does not
own, `some none` for one declaring no pattern. -/
abbrev StringTargetMatchers := FieldId → Option (Option (String → Bool))

/-- A temporal operation retains its checked tree and declaration-owned target projection, shared by
fixed and addressed execution. Row selection and guarded alternative choice remain table-owned. -/
structure CheckedTemporalExpressionComputation (model : FlatModel) where
  private mk ::
  target : FieldId
  scope : List RepeatableLevel
  family : DocumentTargetFamily
  expression : CheckedScalarTemporalExpression model
  excludesTarget : expression.referencesWith target (·.forbidsTarget target) = false
  run : ScalarComputationContext → Except DocumentComputationStepFault (DocumentTargetOutcome × CheckedCell)

/-- Bind every dependency to the target scope before projecting through its existing store policy. -/
def checkTemporalExpressionComputation? [FlatModel.Validity model] (expression : CheckedScalarTemporalExpression model)
    (targetField : FieldId) : Option (CheckedTemporalExpressionComputation model) := do
  let declaration ← (model.lookupUniqueId targetField).toOption
  let scope := declaration.repeatableScope
  if !expression.bindingScopes.all (·.isPrefixOf scope) then none else
  if excludes : expression.referencesWith targetField (·.forbidsTarget targetField) = false then
    if expression.components == TemporalComponents.time then
      let target ← (elaborateClockFormatTargetIn model scope targetField).toOption
      pure {
        target := targetField
        scope := scope
        expression := expression
        family := .time
        excludesTarget := excludes
        run context := do
          let result ← match expression.evalResult .computation
              { read := context.read, storedText := context.storedText, world := context.world } context.addressed context.row
              (filtered := context.filteredAmountReader model) with
            | .ok result => pure result
            | .error (.addressing error) =>
                if error.isFilterValueFailure then return (.valueError .time, DocumentComputationReadBack.poison)
                else throw (.temporalExpressionAddressing error)
            | .error .calendarUnavailable | .error .indexedOperandNotSupported => throw .temporalExpressionUnavailable
            | .error .temporalValueFailure | .error .componentNumberInvalid | .error .powerScaleRange => return (.valueError .time, DocumentComputationReadBack.poison)
          let outcome := target.evaluate (match result with
            | .value (.time value) _ => .value value
            | .value .noValue _ | .value .nonRelevant _ | .notEvaluated => .noValue
            | .unknown cause => .poison cause
            | _ => .poison .malformed)
          let cell ← DocumentComputationReadBack.time model targetField outcome
          pure (.time outcome, cell)
      }
    else if expression.components == TemporalComponents.now then
      let target ← (elaborateDateTimeTargetIn model scope targetField).toOption
      pure {
        target := targetField
        scope := scope
        expression := expression
        family := .dateTime
        excludesTarget := excludes
        run context := do
          let result ← match expression.evalResult .computation
              { read := context.read, storedText := context.storedText, world := context.world } context.addressed context.row
              (filtered := context.filteredAmountReader model) with
            | .ok result => pure result
            | .error (.addressing error) =>
                if error.isFilterValueFailure then return (.valueError .dateTime, DocumentComputationReadBack.poison)
                else throw (.temporalExpressionAddressing error)
            | .error .calendarUnavailable | .error .indexedOperandNotSupported => throw .temporalExpressionUnavailable
            | .error .temporalValueFailure | .error .componentNumberInvalid | .error .powerScaleRange => return (.valueError .dateTime, DocumentComputationReadBack.poison)
          let outcome ← (target.evaluate (match result with
            | .value (.instant value) _ => .value value
            | .value .noValue _ | .value .nonRelevant _ | .notEvaluated => .noValue
            | .unknown cause => .poison cause
            | _ => .poison .malformed)).mapError .temporalExpressionTarget
          let cell ← DocumentComputationReadBack.dateTime model targetField outcome
          pure (.dateTime outcome, cell)
      }
    else if expression.components.hasDate && !expression.components.hasTime then
      let target ← (elaborateDateConstantTargetIn model scope targetField expression.components.year).toOption
      pure {
        target := targetField
        scope := scope
        expression := expression
        family := .fullDate
        excludesTarget := excludes
        run context := do
          let result ← match expression.evalResult .computation
              { read := context.read, storedText := context.storedText, world := context.world } context.addressed context.row
              (filtered := context.filteredAmountReader model) with
            | .ok result => pure result
            | .error (.addressing error) =>
                if error.isFilterValueFailure then return (.valueError .fullDate, DocumentComputationReadBack.poison)
                else throw (.temporalExpressionAddressing error)
            | .error .calendarUnavailable | .error .indexedOperandNotSupported => throw .temporalExpressionUnavailable
            | .error .temporalValueFailure | .error .componentNumberInvalid | .error .powerScaleRange => return (.valueError .fullDate, DocumentComputationReadBack.poison)
          let outcome := match result with
            | .value (.date value) _ | .value (.yearless value _ _) _ => target.evaluateParts value.parts
            | .value .noValue _ | .value .nonRelevant _ | .notEvaluated => .noValue
            | .unknown cause => .poison cause
            | _ => .poison .malformed
          let cell ← DocumentComputationReadBack.dateConstant target outcome
          pure (.fullDate outcome, cell)
      }
    else none
  else none

/-- One checked whole-document computation as a plan step. Only this module's instances construct one,
so every step's cell is the read-back of its own outcome. -/
structure CheckedDocumentComputationStep (model : FlatModel) where
  private mk ::
  target : FieldId
  family : DocumentTargetFamily
  operationReferencesWith : FieldId → (CorrelatedHaving → Bool) → Bool
  excludesTarget : operationReferencesWith target (·.forbidsTarget target) = false
  precondition : Option { guard : CheckedComputationCondition model //
    guard.wellFormedBool = true ∧ guard.forbidsTarget target = false } := none
  /-- The fields `operationReferencesWith` reads, where the operation lists them whatever its filters read,
  so one list answers both the plan's read test and its producer test: the plan otherwise tested every
  model field and every producer against the step, so planning grew with the steps times the fields
  (scaling guard, 2026-11-28). -/
  operationFieldIds? : Option (List FieldId) := none
  operationFieldIds?_agree : ∀ ids, operationFieldIds? = some ids → ∀ field filterReads,
      operationReferencesWith field filterReads = ids.contains field := by
    intro _ listed; cases listed
  /-- `operationFieldIds?` widened to an operation whose filters list their producers, consulted first: such a filter reads
  no group, so the list answers every filter-reads test answering as those lists, the plan's read and producer
  tests among them (`CorrelatedHaving.referencesField_eq_producerIds`). -/
  operationFilteredIds? : Option (List FieldId) := none
  operationFilteredIds?_agree : ∀ ids, operationFilteredIds? = some ids → ∀ field filterReads,
      (∀ having havingIds, having.producerIds? = some havingIds → filterReads having = havingIds.contains field) →
      operationReferencesWith field filterReads = ids.contains field := by
    intro _ listed; cases listed
  /-- The step's evaluation, its keyed reads taking `selected`: derived per read, a root computation's keyed
  read cost the whole document, so a model's computations times a keyed group's rows (2026-11-27). -/
  runSelected : World → StringTargetMatchers → (document : CheckedDocument model) →
    SelectedIndexPreliminaries document → Except DocumentComputationStepFault (DocumentTargetOutcome × CheckedCell)
  runSelected_selected : ∀ world matchers document selected,
      runSelected world matchers document selected = runSelected world matchers document (.direct document) := by
    intros; first | rfl | simp only [CheckedDocument.heldColumnReader_eq,
      CheckedDocument.resolveSemanticIndexColumnWith_selected, CheckedDocument.indexedScalarComputationContext_selected]

namespace CheckedDocumentComputationStep

/-- Selection is separate from the checked operation so same-target declarations can share the
first-selected scan without interpreting a clear as fallthrough (spec/09 §2). -/
def run (step : CheckedDocumentComputationStep model) (world : World)
    (matchers : StringTargetMatchers) (document : CheckedDocument model)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except DocumentComputationStepFault (DocumentTargetOutcome × CheckedCell) := do
  match step.precondition with
  | none => step.runSelected world matchers document selected
  | some guard =>
      match guard.val.evalChecked (document.indexedScalarComputationContext world selected)
          (some (document.heldColumnReader selected)) with
      | .error error =>
          if error.isValueFailure then pure (.valueError step.family, DocumentComputationReadBack.poison)
          else throw (.guardBinding error)
      | .ok .holds => step.runSelected world matchers document selected
      | .ok .notTrue => pure (step.family.noValue, DocumentComputationReadBack.empty)
      | .ok (.poison cause) => pure (step.family.poison cause, DocumentComputationReadBack.poison)

theorem run_selected (step : CheckedDocumentComputationStep model) (world : World) (matchers : StringTargetMatchers)
    (document : CheckedDocument model) (selected : SelectedIndexPreliminaries document) :
    step.run world matchers document selected = step.run world matchers document := by
  simp only [run, step.runSelected_selected, CheckedDocument.indexedScalarComputationContext_selected,
    CheckedDocument.heldColumnReader_eq, CheckedDocument.resolveSemanticIndexColumnWith_selected]


def operationReferencesField (step : CheckedDocumentComputationStep model) (field : FieldId) : Bool :=
  step.operationReferencesWith field (·.referencesField field)

/-- Handle source failure at the computation target, retaining its family for the residual value
message and poisoning dependency read-back (spec/07 §3, spec/09). -/
private def filterValueResult (family : DocumentTargetFamily)
    (result : Except DocumentComputationStepFault (DocumentTargetOutcome × CheckedCell)) :
    Except DocumentComputationStepFault (DocumentTargetOutcome × CheckedCell) :=
  match result with
  | .error error => if error.isFilterValueFailure then
      .ok (.valueError family, DocumentComputationReadBack.poison) else .error error
  | .ok value => .ok value

/-- The fixed adapter uses the same operation as the addressed table, at the empty environment. -/
def ofScalarTemporalExpression? [FlatModel.Validity model] (expression : CheckedScalarTemporalExpression model)
    (targetField : FieldId) : Option (CheckedDocumentComputationStep model) := do
  let operation ← checkTemporalExpressionComputation? expression targetField
  if !operation.scope.isEmpty then none else
    pure {
      target := operation.target, family := operation.family
      operationReferencesWith := operation.expression.referencesWith
      excludesTarget := operation.excludesTarget
      operationFieldIds? := operation.expression.fieldIds?
      operationFieldIds?_agree := fun _ listed => operation.expression.referencesWith_eq_fieldIds listed
      operationFilteredIds? := operation.expression.core.filteredIds?
      operationFilteredIds?_agree := fun _ listed => by
        unfold CheckedScalarTemporalExpression.referencesWith
        exact operation.expression.core.referencesWith_eq_filteredIds listed
      runSelected world _ document selected := operation.run (document.indexedScalarComputationContext world selected) }

def referencesField (step : CheckedDocumentComputationStep model) (field : FieldId) : Bool :=
  step.precondition.any (·.val.referencesField field) || step.operationReferencesField field

def protectionConditions (step : CheckedDocumentComputationStep model) : List (Option (CheckedComputationCondition model)) :=
  [step.precondition.map (·.val)]

def requiresProducer (step : CheckedDocumentComputationStep model)
    (producerProtected : FieldId → ResolvedGroupReference → Bool) (field : FieldId) : Bool :=
  step.precondition.any (·.val.requiresProducer step.target field (producerProtected field)) ||
    step.operationReferencesWith field (fun having => having.requiresProducer step.target field (producerProtected field))

def targetKind (step : CheckedDocumentComputationStep model) : SurfaceScalarKind :=
  step.family.kind

/-- A fixed Boolean/Confirm constant has no reads; its checked carrier owns the Confirm/False refusal. -/
def ofBooleanConstant (operation : CheckedBooleanConstantComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.id
  family := .boolean
  operationReferencesWith _ _ := false
  excludesTarget := rfl
  operationFieldIds? := some []
  operationFieldIds?_agree := fun _ listed _ _ => by cases listed; rfl
  runSelected _ _ _ _ :=
    let outcome := operation.execute
    pure (.boolean outcome, DocumentComputationReadBack.booleanConstant operation.operation.operation outcome)

/-- A literal has no field reads. Fixed placement is required because a whole-document step writes
one address; repeatable literals use the row step and its shared capacity traversal. -/
def ofDateLiteral? (operation : CheckedDateLiteralComputation model) :
    Option (CheckedDocumentComputationStep model) :=
  if operation.target.repeatableScope.isEmpty then
    some {
      target := operation.target.id
      family := .fullDate
      operationReferencesWith _ _ := false
      excludesTarget := rfl
      operationFieldIds? := some []
      operationFieldIds?_agree := fun _ listed _ _ => by cases listed; rfl
      runSelected _ _ _ _ := do
        match operation.outcome? with
        | none => pure (.valueError .fullDate, DocumentComputationReadBack.poison)
        | some outcome =>
            let cell ← DocumentComputationReadBack.dateConstant operation.dateTarget outcome
            pure (.fullDate outcome, cell) }
  else none

/-- A full-Date computation over a field, `Today`, or the Base Year. -/
def ofFullDate (operation : CheckedFullDateComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.checked.target.id
  family := .fullDate
  operationReferencesWith field _ :=
    match operation.operand with
    | .fieldValue source => source.id == field
    | _ => false
  excludesTarget := by
    have admitted := operation.operandAdmitted
    revert admitted
    cases operation.operand <;>
      simp [FlatModel.admitsFullDateComputationOperand]
  operationFieldIds? := some (match operation.operand with
    | .fieldValue source => [source.id]
    | _ => [])
  operationFieldIds?_agree := fun _ listed field _ => by
    cases listed; cases operation.operand <;> simp [FieldId.beq_eq_decide_symm]
  runSelected world _ document _ := do
    let outcome ← (operation.evaluateOutcome world document).mapError .fullDate
    let cell ← DocumentComputationReadBack.fullDate model operation.target.checked.target.id outcome
    pure (.fullDate outcome, cell)

/-- A Time construction from document-only components. -/
def ofTimeConstruction (operation : CheckedTimeConstructionComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.checked.target.id
  family := .time
  operationReferencesWith field _ := operation.components.referencesField field
  excludesTarget := operation.targetNotReferenced
  operationFieldIds? := operation.components.fieldIds?
  operationFieldIds?_agree := fun _ listed field _ => operation.components.referencesField_eq_fieldIds listed field
  runSelected _ _ document _ := do
    let outcome ← (operation.evaluateOutcome document).mapError .timeConstruction
    let cell ← DocumentComputationReadBack.time model operation.target.checked.target.id outcome
    pure (.time outcome, cell)

/-- An Enumeration copy of a field or a literal, read from the document's checked cells. -/
def ofEnumeration (operation : CheckedEnumerationComputationOperation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.field
  family := .enumeration
  operationReferencesWith field _ := operation.source.referencesField field
  excludesTarget := operation.targetNotReferenced
  operationFieldIds? := some operation.source.fieldIds
  operationFieldIds?_agree := fun _ listed field _ => by
    cases listed; exact operation.source.referencesField_eq_fieldIds field
  runSelected _ _ document _ :=
    let outcome := (operation.source.evaluate document.flatContext).asExactStringTargetOutcome
    pure (.enumeration outcome, DocumentComputationReadBack.enumeration operation.target.projection outcome)

/-- An Enumeration copy whose preamble lifts the domain check, the target judging the attempted text. -/
def ofSuppressedEnumeration (operation : CheckedSuppressedEnumerationCalculation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.field
  family := .enumeration
  operationReferencesWith field _ := operation.source.field.id == field
  excludesTarget := operation.targetNotReferenced
  operationFieldIds? := some [operation.source.field.id]
  operationFieldIds?_agree := fun _ listed field _ => by cases listed; simp [FieldId.beq_eq_decide_symm]
  runSelected _ _ document _ :=
    let outcome := operation.evaluate document.flatContext
    pure (.enumeration outcome, DocumentComputationReadBack.enumeration operation.target.projection outcome)

/-- A DateRange construction over two Date fields. -/
def ofDateRangeConstruction (operation : CheckedDateRangeConstructionComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.source.id
  family := .dateRange
  operationReferencesWith field _ :=
    operation.construction.start.checked.target.id == field ||
      operation.construction.finish.checked.target.id == field
  excludesTarget := by
    simp [operation.startNotTarget, operation.finishNotTarget]
  operationFieldIds? := some [operation.construction.start.checked.target.id,
    operation.construction.finish.checked.target.id]
  operationFieldIds?_agree := fun _ listed field _ => by cases listed; simp [FieldId.beq_eq_decide_symm]
  runSelected _ _ document _ := do
    let result ← (operation.execute document).mapError .dateRangeConstruction
    let cell ← DocumentComputationReadBack.dateRange model operation.target.policy result.outcome
    pure (.dateRange result.outcome, cell)

/-- A fixed-target Boolean `FirstFilledValue` at its single instance. -/
private def ofBooleanFirstFilledAtRoot (operation : CheckedBooleanFirstFilledComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.targetField
  family := .boolean
  operationReferencesWith := operation.referencesWith
  excludesTarget := operation.excludesTarget
  operationFieldIds? := operation.fieldIds?
  operationFieldIds?_agree := fun _ listed => operation.referencesWith_eq_fieldIds listed
  runSelected world _ document selected := do
    let entry ← (operation.evaluateAt (world := some world) document document.read
      { field := operation.targetField, path := [] } [] (document.heldColumnReader selected)).mapError .firstFilledSite
    pure (.boolean entry.result, DocumentComputationReadBack.boolean entry.result)

/-- A fixed-target Time `FirstFilledValue` at its single instance. -/
private def ofTimeFirstFilledAtRoot (operation : CheckedTimeFirstFilledComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.targetField
  family := .time
  operationReferencesWith := operation.referencesWith
  excludesTarget := operation.excludesTarget
  operationFieldIds? := operation.fieldIds?
  operationFieldIds?_agree := fun _ listed => operation.referencesWith_eq_fieldIds listed
  runSelected world _ document selected := do
    let entry ← (operation.evaluateAt (world := some world) document document.read
      { field := operation.targetField, path := [] } [] (document.heldColumnReader selected)).mapError .firstFilledSite
    let cell ← DocumentComputationReadBack.time model operation.targetField entry.outcome
    pure (.time entry.outcome, cell)

/-- A fixed-target DateTime `FirstFilledValue` at its single instance. -/
private def ofDateTimeFirstFilledAtRoot (operation : CheckedDateTimeFirstFilledComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.targetField
  family := .dateTime
  operationReferencesWith := operation.referencesWith
  excludesTarget := operation.excludesTarget
  operationFieldIds? := operation.fieldIds?
  operationFieldIds?_agree := fun _ listed => operation.referencesWith_eq_fieldIds listed
  runSelected world _ document selected := do
    let entry ← (operation.evaluateAt (world := some world) document document.read
      { field := operation.targetField, path := [] } [] (document.heldColumnReader selected)).mapError .dateTimeFirstFilled
    let cell ← DocumentComputationReadBack.dateTime model operation.targetField entry.outcome
    pure (.dateTime entry.outcome, cell)

/-- A fixed-target full-Date `FirstFilledValue` at its single instance. -/
private def ofFullDateFirstFilledAtRoot (operation : CheckedFullDateFirstFilledComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.targetField
  family := .fullDate
  operationReferencesWith := operation.referencesWith
  excludesTarget := operation.excludesTarget
  operationFieldIds? := operation.fieldIds?
  operationFieldIds?_agree := fun _ listed => operation.referencesWith_eq_fieldIds listed
  runSelected world _ document selected := do
    let entry ← (operation.evaluateAt (world := some world) document document.read
      { field := operation.targetField, path := [] } [] (document.heldColumnReader selected)).mapError .fullDateFirstFilled
    let cell ← DocumentComputationReadBack.dateConstant operation.targetPolicy entry.outcome
    pure (.fullDate entry.outcome, cell)

/-- A fixed-target DateRange `FirstFilledValue` over a star, at its single instance, read back through
the target's own declared range policy. -/
private def ofDateRangeFirstFilledAtRoot (operation : CheckedDateRangeFirstFilledComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.targetField
  family := .dateRange
  operationReferencesWith := operation.referencesWith
  excludesTarget := operation.excludesTarget
  operationFieldIds? := operation.fieldIds?
  operationFieldIds?_agree := fun _ listed => operation.referencesWith_eq_fieldIds listed
  runSelected world _ document selected := do
    let entry ← (operation.evaluateAt (world := some world) document document.read
      { field := operation.targetField, path := [] } [] (document.heldColumnReader selected)).mapError .dateRangeFirstFilled
    let policy ← operation.target.toDateRangeDeclarationPolicy?.getDM (throw .targetNotReadable)
    let cell ← DocumentComputationReadBack.dateRange model policy entry.outcome
    pure (.dateRange entry.outcome, cell)

/-- A fixed-target DateRange `FirstFilledValue` over a direct field list. -/
def ofDateRangeFirstFilledDirect (operation : CheckedDateRangeFirstFilledDirectComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.source.id
  family := .dateRange
  operationReferencesWith field _ := operation.sources.any (·.direct.source.id == field)
  excludesTarget := by
    simp only [List.any_eq_false, beq_iff_eq]
    exact fun source _ => source.excludesTarget
  operationFieldIds? := some (operation.sources.map (·.direct.source.id))
  operationFieldIds?_agree := fun _ listed field _ => by
    cases listed; exact any_beq_eq_contains_map operation.sources (·.direct.source.id) field
  runSelected _ _ document _ := do
    let outcome ← (operation.execute document).mapError .dateRangeFirstFilled
    let cell ← DocumentComputationReadBack.dateRange model operation.target.policy outcome
    pure (.dateRange outcome, cell)

/-- A fixed-target Enumeration `FirstFilledValue`, read from the document's checked cells. -/
def ofEnumerationFirstFilled (operation : CheckedEnumerationFirstFilledComputationOperation model) :
    CheckedDocumentComputationStep model where
  target := operation.target.field
  family := .enumeration
  operationReferencesWith := operation.source.referencesWith
  excludesTarget := operation.targetNotReferenced
  runSelected world _ document held := filterValueResult .enumeration do
    let selected ← (operation.source.evaluateCheckedDocumentWithRead (world := some world) document document.read []
      (document.heldColumnReader held)).mapError .enumerationFirstFilled
    let outcome := selected.asComputationResult.asExactStringTargetOutcome
    pure (.enumeration outcome, DocumentComputationReadBack.enumeration operation.target.projection outcome)

/-- A fixed-target String `FirstFilledValue` at its single instance, checked against its target's
prepared pattern. -/
private def ofStringFirstFilledAtRoot (operation : CheckedStringFirstFilledComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.targetField
  family := .string
  operationReferencesWith := operation.referencesWith
  excludesTarget := operation.excludesTarget
  runSelected world matchers document selected := do
    let matcher ← (matchers operation.targetField).getDM
      (throw (.stringFirstFilled (.targetPatternUnavailable operation.targetField)))
    let entry ← (operation.evaluateAt (world := some world) matcher document document.read [] (document.heldColumnReader selected)).mapError .stringFirstFilled
    let cell ← DocumentComputationReadBack.string entry.outcome
    pure (.string entry.outcome, cell)

/-- A fixed-target Custom `FirstFilledValue` retains target callback admission in its String completion. -/
private def ofCustomFirstFilledAtRoot (operation : CheckedCustomFirstFilledComputation model) :
    CheckedDocumentComputationStep model where
  target := operation.targetField
  family := .string
  operationReferencesWith := operation.referencesWith
  excludesTarget := operation.excludesTarget
  operationFieldIds? := operation.fieldIds?
  operationFieldIds?_agree := fun _ listed => operation.referencesWith_eq_fieldIds listed
  runSelected world _ document selected := do
    let entry ← (operation.evaluateAt (world := some world) document document.read
      { field := operation.targetField, path := [] } [] (document.heldColumnReader selected)).mapError .firstFilledSite
    let cell ← DocumentComputationReadBack.string entry.outcome
    pure (.string entry.outcome, cell)

/-- A whole-document step reads and writes the target's one root address, so a `FirstFilledValue`
carrier becomes one only at a fixed target. Each carrier also serves a repeatable target, which runs
through its own `execute` at every row instead; at a fixed target that `execute` is this step's one
evaluation, by `firstFilledSite_instances_fixed` on the shared site and by the fixed scope of
`CheckedDocument.computationTargetOutcomes` for String. -/
private def fixedTargetOnly (target : FlatFieldDecl) (step : CheckedDocumentComputationStep model) :
    Option (CheckedDocumentComputationStep model) :=
  if target.repeatableScope.isEmpty then some { step with
    runSelected := fun world matchers document selected =>
      filterValueResult step.family (step.runSelected world matchers document selected)
    runSelected_selected := fun world matchers document selected => by rw [step.runSelected_selected] } else none

def ofBooleanFirstFilled? (operation : CheckedBooleanFirstFilledComputation model) :
    Option (CheckedDocumentComputationStep model) :=
  fixedTargetOnly operation.target (ofBooleanFirstFilledAtRoot operation)

def ofTimeFirstFilled? (operation : CheckedTimeFirstFilledComputation model) :
    Option (CheckedDocumentComputationStep model) :=
  fixedTargetOnly operation.target (ofTimeFirstFilledAtRoot operation)

def ofDateTimeFirstFilled? (operation : CheckedDateTimeFirstFilledComputation model) :
    Option (CheckedDocumentComputationStep model) :=
  fixedTargetOnly operation.target (ofDateTimeFirstFilledAtRoot operation)

def ofFullDateFirstFilled? (operation : CheckedFullDateFirstFilledComputation model) :
    Option (CheckedDocumentComputationStep model) :=
  fixedTargetOnly operation.target (ofFullDateFirstFilledAtRoot operation)

def ofDateRangeFirstFilled? (operation : CheckedDateRangeFirstFilledComputation model) :
    Option (CheckedDocumentComputationStep model) :=
  fixedTargetOnly operation.target (ofDateRangeFirstFilledAtRoot operation)

def ofStringFirstFilled? (operation : CheckedStringFirstFilledComputation model) :
    Option (CheckedDocumentComputationStep model) :=
  fixedTargetOnly operation.target (ofStringFirstFilledAtRoot operation)

def ofCustomFirstFilled? (operation : CheckedCustomFirstFilledComputation model) :
    Option (CheckedDocumentComputationStep model) :=
  fixedTargetOnly operation.target (ofCustomFirstFilledAtRoot operation)

/-- A step under a presence guard read through the same overlaid document the step reads: a guard that
holds runs the step, one that does not clears the target, read as empty, and one that reads poison
poisons it, read as poison, both without running the step. The Kernel guards a DateTime shift, a
full-Date copy, a DateRange construction and an Enumeration copy that way, a guard on a computed Number
reading its completion
([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-guarded-document-steps)). -/
def guarded (guard : CheckedComputationCondition model) (step : CheckedDocumentComputationStep model)
    (guardExcludesTarget : guard.forbidsTarget step.target = false)
    (guardWellFormed : guard.wellFormedBool = true) :
    CheckedDocumentComputationStep model where
  target := step.target
  family := step.family
  operationReferencesWith := step.operationReferencesWith
  excludesTarget := step.excludesTarget
  operationFieldIds? := step.operationFieldIds?
  operationFieldIds?_agree := step.operationFieldIds?_agree
  operationFilteredIds? := step.operationFilteredIds?
  operationFilteredIds?_agree := step.operationFilteredIds?_agree
  precondition := some ⟨match step.precondition with
    | none => guard
    | some previous => .and guard previous.val, by
      cases previous : step.precondition with
      | none => simpa [previous] using And.intro guardWellFormed guardExcludesTarget
      | some previousGuard =>
          change (guard.wellFormedBool && previousGuard.val.wellFormedBool) = true ∧
            (guard.forbidsTarget step.target || previousGuard.val.forbidsTarget step.target) = false
          rw [guardWellFormed, guardExcludesTarget, previousGuard.property.1, previousGuard.property.2]
          decide⟩
  runSelected := step.runSelected
  runSelected_selected := step.runSelected_selected

/-- Guard a step, refusing a guard that names a field the model does not own, as a Number table's
certifier does, or that violates the target-read ban. Positive containing-group guards retain the
[`spec/09`](../../spec/09-computations.md) §5 exemption while their full operand inventory still contains the target. -/
def guard? (guard : CheckedComputationCondition model) (step : CheckedDocumentComputationStep model) :
    Option (CheckedDocumentComputationStep model) :=
  if admitted : guard.wellFormedBool = true then
    if excludes : guard.forbidsTarget step.target = false then some (step.guarded guard excludes admitted) else none
  else none

end CheckedDocumentComputationStep

end A12Kernel
