module

public import A12Kernel.Semantics.ScalarTemporalValue
public import A12Kernel.Elaboration.ConstructedDateEvaluation
public import A12Kernel.Semantics.TemporalExpression
public import A12Kernel.Elaboration.TemporalExtremumStream
public import A12Kernel.Elaboration.Flat.FieldValueRead
public import A12Kernel.Elaboration.ValueAsDateTimeWorldComponents
public import A12Kernel.Elaboration.SemanticIndexDateRange
public import A12Kernel.Elaboration.TemporalExpression.FilteredAmount

@[expose] public section

/-! # Scalar temporal expression types

Fields, clocks, typed literals and constructors share the expression tree with extrema, projections
and elapsed or calendar shifts. Date values retain exact instants and calendar provenance through
composition; yearless comparisons additionally retain their declared component key. Storage limits
are applied by the target, after arithmetic (spec/05 and calendar-expression grid, 2026-10-04).
-/

namespace A12Kernel

inductive SurfaceScalarTemporalExpression where
  | field (reference : SurfaceFieldPath)
  | indexed (source : SurfaceSemanticIndex)
  | group (source : SurfaceScalarTemporalExpression)
  | extremum (operator : TemporalExtremumOp) (source : SurfaceFieldEntitySource)
  | combine (operator : TemporalExtremumOp)
      (first : SurfaceScalarTemporalExpression) (rest : List SurfaceScalarTemporalExpression)
  | now
  | today
  | dateLiteral (value : DateParts) (yearPresent : Bool := true)
  | timeLiteral (value : TimeOfDay)
  | dateTimeLiteral (value : CalendarLabel)
  | rangeBound (reference : SurfaceFieldPath) (bound : DateRangeBound)
  | indexedRangeBound (source : SurfaceSemanticIndex) (bound : DateRangeBound)
  | baseYearBound (bound : BaseYearRangeEndpoint)
  /-- The date-typed `BaseYear`, which is not `StartOfDateRange(BaseYear)`: its January 1 below year 1 too
  and no date beyond the runtime calendar. -/
  | baseYearDate
  | dateTimeConstruction (date time : SurfaceScalarTemporalExpression)
  | valueAsDate (reference : SurfaceFieldPath) (endpoint : ValueAsDateEndpoint)
  | indexedValueAsDate (selection : SurfaceSemanticIndex) (endpoint : ValueAsDateEndpoint)
  | dateConstruction (components : SurfaceConstructedDateComponents
      (Sum (Sum SurfaceConstructedDateSource SurfaceSemanticIndex) (DateNumericPart × SurfaceScalarTemporalExpression)))
  | calendarShift (unit : DateShiftUnit) (source : SurfaceScalarTemporalExpression)
      (amount : AuthoredNumericExpr (Sum (SurfaceHavingNumericAtomOf SurfaceScalarTemporalExpression) SurfaceFilteredShiftAmount))
  | timeConstruction (components : TimeComponentPrefix (Sum (Sum SurfaceTimeComponent SurfaceSemanticIndex) (TimeNumericPart × SurfaceScalarTemporalExpression)))
  | dateFromDateTime (source : SurfaceScalarTemporalExpression)
  | timeFromDateTime (source : SurfaceScalarTemporalExpression)
  | subdayShift (unit : DateTimeSubdayUnit) (source : SurfaceScalarTemporalExpression)
      (amount : AuthoredNumericExpr (Sum (SurfaceHavingNumericAtomOf SurfaceScalarTemporalExpression) SurfaceFilteredShiftAmount))

abbrev SurfaceScalarDateComponent :=
  Sum (Sum SurfaceConstructedDateSource SurfaceSemanticIndex) (DateNumericPart × SurfaceScalarTemporalExpression)

abbrev SurfaceScalarTimeComponent :=
  Sum (Sum SurfaceTimeComponent SurfaceSemanticIndex) (TimeNumericPart × SurfaceScalarTemporalExpression)

/-- `datumAngabe2` adds partial-Date interpretation to the ordinary `datumAngabe` source slot
(GrammarOnly_ConditionParser.g4, rules at lines 479–492; spec/05 §§3,6). -/
inductive TemporalSourceSlot where
  | ordinary
  | withPartialDate
  deriving Repr, DecidableEq

/-- Each nested operation owns its grammar slot; admitting a wrapper does not widen its operand's
slot (GrammarOnly_ConditionParser.g4, extractor and constructor rules at lines 416 and 444). -/
def SurfaceScalarTemporalExpression.admittedSourceSlot (source : SurfaceScalarTemporalExpression)
    (slot : TemporalSourceSlot := .withPartialDate) : Bool :=
  match source with
  | .group _ | .extremum _ _ | .combine _ _ _ => false
  | .valueAsDate _ _ | .indexedValueAsDate _ _ =>
      match slot with
      | .ordinary => false
      | .withPartialDate => true
  | .field _ | .indexed _ | .now | .today | .dateLiteral _ _ | .timeLiteral _ | .dateTimeLiteral _
  | .dateTimeConstruction _ _ | .rangeBound _ _ | .indexedRangeBound _ _ | .baseYearBound _ | .baseYearDate
  | .dateConstruction _ | .calendarShift _ _ _
  | .timeConstruction _ | .dateFromDateTime _ | .timeFromDateTime _ | .subdayShift _ _ _ => true

inductive ScalarTemporalExpressionError where
  | model (error : ResolveError)
  | read (error : ResolveError)
  | indexed (error : SemanticIndexElabError)
  | extremum (error : TemporalExtremumOperandElabError)
  | amount (error : TemporalShiftAmountElabError)
  | numeric (error : CorrelationElabError)
  | dateComponents (error : ConstructedDateComponentsElabError)
  | timeComponents (error : TimeComponentsElabError)
  | rangeBound (error : YearlessDateRangeBoundElabError)
  | indexedRangeBound (error : SemanticIndexDateRangeElabError)
  | partialDate (error : ValueAsDateZonedElabError)
  | temporalPartPrecision (path : List String) (part : TemporalNumericPart)
  | nonTemporal (path : List String)
  | unsupportedSource
  | incompatibleFormats
  | filteredAmount (error : FilteredShiftAmountElabError)
  deriving Repr, DecidableEq

def ScalarTemporalExpressionError.dateValidityDiagnostic? : ScalarTemporalExpressionError → Option KernelStaticDiagnostic
  | .dateComponents .onlyConstantsUsed => some .onlyConstantsUsed
  | _ => none

/-- Reached runtime faults a validation rule's handler sorts: value failures it catches, and context faults that stay structural. Besides the temporal faults it carries a numeric comparison's power raise (`powerScaleRange`, spec/04 §3) and addressing faults. -/
inductive ScalarTemporalEvaluationFault where
  | indexedOperandNotSupported
  /-- A reached temporal value the runtime cannot produce, `ScalarTemporalPrimitiveFault.temporalValueFailure`'s. -/
  | temporalValueFailure
  | componentNumberInvalid
  | calendarUnavailable
  | powerScaleRange
  /-- A reached `FieldValueAsNumber` raising on a token that is no number (`NumericValidationUnavailable.conversionRaise`). -/
  | numberConversion
  | addressing (error : CheckedAddressingError)
  deriving Repr, DecidableEq

def ScalarTemporalEvaluationFault.separateAddressing : ScalarTemporalEvaluationFault →
    Sum CheckedAddressingError ScalarTemporalEvaluationFault
  | .addressing error => .inl error
  | fault => .inr fault

def ScalarTemporalEvaluationFault.toAddressing : ScalarTemporalEvaluationFault → CheckedAddressingError
  | .addressing error => error
  | _ => .temporalUnavailable

/-- Index selection retains the same declaration-certified partial-Date endpoint and model profile
as a direct read; the selected row cannot substitute another field's policy (spec/08 §4). -/
structure CheckedIndexedValueAsDateSource (model : FlatModel) where
  selection : CheckedSemanticIndexSource model
  source : CheckedZonedValueAsDateSource model
  sameTarget : source.source.target.id = selection.targetDeclaration.id

/-- Selection and the position-specific component certificate must identify the same declaration
(spec/05 §3 and spec/08 §4). -/
structure CheckedIndexedDateComponent (model : FlatModel) where
  selection : CheckedSemanticIndexSource model
  source : CheckedConstructedDateSource model
  sameTarget : source.fieldId? = some selection.targetDeclaration.id

/-- Indexed Time components keep the same position-specific field certificate as direct reads
and identify the selected declaration (spec/05 §3 and spec/08 §4). -/
structure CheckedIndexedTimeComponent (model : FlatModel) where
  selection : CheckedSemanticIndexSource model
  source : CheckedTimeComponent model
  sameTarget : source.fieldDependencies = [selection.targetDeclaration.id]

mutual
inductive ScalarTemporalAtom (model : FlatModel) where
  | field (source : FlatTemporalField)
  | indexed (source : CheckedSemanticIndexSource model)
  | entityExtremum (operator : TemporalExtremumOp) (source : CheckedTemporalExtremumOperands model)
  | fixed (value : ScalarTemporalValue)
  | now
  | today (profile : ModelZone.ConcreteProfile)
  /-- Authored year presence survives effective Base-Year supplementation (spec/05 §1). -/
  | dateLiteral (profile : ModelZone.ConcreteProfile) (value : DateParts) (yearPresent : Bool := true)
  | dateTimeLiteral (profile : ModelZone.ConcreteProfile) (value : CalendarLabel)
  | dateConstruction (components : CheckedConstructedDateComponents model
      (Sum (Sum (CheckedConstructedDateSource model) (CheckedIndexedDateComponent model)) (ScalarTemporalNumericAtom model)))
  | timeConstruction (components : TimeComponentPrefix (Sum (Sum (CheckedTimeComponent model) (CheckedIndexedTimeComponent model)) (ScalarTemporalNumericAtom model)))
  | valueAsDate (source : CheckedZonedValueAsDateSource model)
  | indexedValueAsDate (source : CheckedIndexedValueAsDateSource model)
  | rangeBound (profile : ModelZone.ConcreteProfile) (source : CheckedDateRangeBoundOperand model)
  | indexedRangeBound (profile : ModelZone.ConcreteProfile)
      (source : CheckedDateRangeSemanticIndexSource model) (bound : DateRangeBound)
  | baseYearBound (profile : ModelZone.ConcreteProfile) (year : Int) (bound : BaseYearRangeEndpoint)
  | baseYearDate (profile : ModelZone.ConcreteProfile) (year : Int)

inductive ScalarTemporalTransform (model : FlatModel) where
  | extremum (operator : TemporalExtremumOp)
  | dateTime (profile : ModelZone.ConcreteProfile)
  | calendarShift (profile : ModelZone.ConcreteProfile)
      (unit : DateShiftUnit) (amount : AuthoredNumericExpr (ScalarTemporalNumericAtom model))
  | dateFromDateTime (profile : ModelZone.ConcreteProfile)
  | timeFromDateTime (profile : ModelZone.ConcreteProfile)
  | subdayShift (profile : ModelZone.ConcreteProfile)
      (unit : DateTimeSubdayUnit) (amount : AuthoredNumericExpr (ScalarTemporalNumericAtom model))

inductive ScalarTemporalNumericAtom (model : FlatModel) where
  | numeric (source : HavingNumericAtomOf (TemporalExpressionOf (ScalarTemporalAtom model) (ScalarTemporalTransform model)))
  | indexedPart (selection : CheckedSemanticIndexSource model) (part : TemporalNumericPart)
      (partialFormat : Option FullDateTargetFormat)
  | ordinary (source : CheckedTemporalShiftAmount model)
  /-- An amount over a filtered entity list, evaluated by the route that holds the checked document. -/
  | filtered (source : CheckedFilteredShiftAmount model)
  | projection (part : TemporalNumericPart) (profile : ModelZone.ConcreteProfile)
      (source : TemporalExpressionOf (ScalarTemporalAtom model) (ScalarTemporalTransform model))
end

/-- A resolved amount atom, read through the temporal route when it is the component of a `BaseYear` range
bound that faults at the model's Base Year, which only that route carries
([completion](../../../docs/sources/kernel-31-calibration-probes.md#src-fc2c-base-year-completion)). -/
def ScalarTemporalNumericAtom.ofResolved (model : FlatModel)
    (atom : HavingNumericAtomOf (TemporalExpressionOf (ScalarTemporalAtom model) (ScalarTemporalTransform model))) :
    ScalarTemporalNumericAtom model :=
  match atom, ModelZone.ConcreteProfile.ofId? model.timeZoneId with
  | .baseYearDatePart year (.range endpoint) part, some profile =>
      if (BaseYearDateSource.range endpoint).faultsAt model.timeZoneId year then
        .projection (.date part) profile (.atom (.baseYearBound profile year endpoint))
      else .numeric atom
  | _, _ => .numeric atom

abbrev ScalarTimeComponent (model : FlatModel) :=
  Sum (Sum (CheckedTimeComponent model) (CheckedIndexedTimeComponent model)) (ScalarTemporalNumericAtom model)

abbrev ScalarTemporalExpression (model : FlatModel) :=
  TemporalExpressionOf (ScalarTemporalAtom model) (ScalarTemporalTransform model)

/-- Extractor admission follows the source's component set, including its Base Year completion
(spec/05 and the numeric-extractor branch of CheckDatumExtractOpImpl). -/
def ScalarTemporalPrimitiveFault.toEvaluation : ScalarTemporalPrimitiveFault → ScalarTemporalEvaluationFault
  | .calendarUnavailable => .calendarUnavailable
  | .temporalValueFailure => .temporalValueFailure

def TemporalNumericPart.projectScalar (part : TemporalNumericPart) (profile : ModelZone.ConcreteProfile)
    (value : ScalarTemporalValue) : Except ScalarTemporalEvaluationFault Rat :=
  (part.projectScalarCore profile value).mapError ScalarTemporalPrimitiveFault.toEvaluation

def TemporalNumericPart.observeScalar (part : TemporalNumericPart) (profile : ModelZone.ConcreteProfile)
    (source : SimpleComparisonOperand ScalarTemporalValue) : Except ScalarTemporalEvaluationFault
      (Except NumericValidationUnavailable NumericArithmeticOutcome) :=
  (part.observeScalarCore profile source NumericValidationUnavailable.formal .nonRelevant).mapError ScalarTemporalPrimitiveFault.toEvaluation

end A12Kernel
