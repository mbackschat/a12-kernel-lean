module

public import A12Kernel.Elaboration.FullDateComputationApplication
public import A12Kernel.Elaboration.TemporalTargetPolicy
public import A12Kernel.Elaboration.Flat.FieldValueRead
public import A12Kernel.Elaboration.LiteralComparisonDiagnostic

@[expose] public section

/-! # Checked nonrepeatable full-Date computations

This capsule admits the field, `Today`, date-typed `BaseYear`, and selected Base-Year range forms of the existing `FlatTemporalOperand` against one full-Date target. Field evaluation reads once through `CheckedDocument`; `Today` resolves once from the execution's explicit `World` in the checked model zone; Base Year and its selected January 1/December 31 endpoints resolve model configuration through the same zone capability without reading the clock. Every path retains an exact instant and delegates rendering and basic checking to `CheckedFullDateTarget`. Alternatives, scheduling, DateTime, partial dates, wider expressions, message construction, and destination compatibility remain separate.
-/

namespace A12Kernel

/-- Static refusal before a bounded full-Date computation can execute. -/
inductive FullDateComputationElabError where
  | target (error : FullDateTargetElabError)
  | source (error : ResolveError)
  /-- A source of another kind than a temporal one, refused by the generated comparison's kind arm:
      a Confirm or a Boolean by its own arm, every other kind by the date arm. -/
  | sourceKind (source : FieldId) (arm : CopyComparisonKindArm)
  /-- The declared format is not a complete date. This is the **whole** source refusal, with no
      companion wrong-kind cause: the Kernel reads the declared format here and never the declared
      kind, so all three temporal kinds carrying a complete-date format are admitted while a
      DATE-declared bare clock is refused
      ([checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-temporal-difference-gates-read-the-format)).
      This carrier's Kernel code is `MVK_INVALID_COMPARE_TO_DATE`, unlike its siblings' — the shared
      rule is the gate, not the diagnostic. -/
  | sourceComponents (source : FieldId) (actual : TemporalComponents)
  | targetSelfReference (field : FieldId)
  | baseYearNotDeclared
  | incoherentCore
  deriving Repr, DecidableEq

namespace FullDateComputationElabError

/-- The generated comparison's classes on this carrier, each measured by copying every kind into a
full-Date target ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-field-copy-comparison-grid)):
a temporal source's format question and every other kind's arm. A copy of the target itself draws
the target-read class of every computation carrier
([checkpoint](../../docs/sources/diagnostic-class-vocabulary-and-sweeps.md#src-computation-self-read-sweep)). -/
def diagnostic? : FullDateComputationElabError → Option KernelStaticDiagnostic
  | .sourceKind _ arm => some arm.diagnostic
  | .sourceComponents _ _ => some .invalidCompareToDate
  | .targetSelfReference _ => some .errorReferenceToCalculatedField
  | _ => none

end FullDateComputationElabError

/-- Whether one resolved field is exactly an ordinary nonrepeatable full-Date source in this model. -/
def FlatModel.admitsFullDateComputationSource
    (model : FlatModel) (source : FlatTemporalField) : Bool :=
  match model.lookupUniqueId source.id with
  | .error _ => false
  | .ok declaration =>
      declaration.repeatableScope.isEmpty &&
        declaration.toTemporalField? == some source &&
        source.components == TemporalComponents.fullDate

/-- Admit exactly an ordinary distinct full-Date field or `Today` in this model's zone. This is a refinement of the shared temporal operand, not another expression tree. -/
def FlatModel.admitsFullDateComputationOperand
    (model : FlatModel) (targetField : FieldId) :
    FlatTemporalOperand → Bool
  | .fieldValue source =>
      model.admitsFullDateComputationSource source &&
        source.id != targetField
  | .todayValue zoneId => zoneId == model.timeZoneId
  | .baseYearValue zoneId year =>
      zoneId == model.timeZoneId && model.baseYear == some year
  | .baseYearRangeValue zoneId year _ =>
      zoneId == model.timeZoneId && model.baseYear == some year
  | _ => false

/-- One model-certified field/`Today`/Base-Year computation. Direct and range-selected Base Year share the existing endpoint representation. -/
structure CheckedFullDateComputation (model : FlatModel) where
  operand : FlatTemporalOperand
  target : CheckedFullDateTarget model
  operandAdmitted :
    model.admitsFullDateComputationOperand
      target.checked.target.id operand = true

/-- Resolve one ordinary nonrepeatable full-Date field operand and one distinct target against the same validated model. -/
def elaborateFullDateFieldComputation
    (model : FlatModel) (sourceField targetField : FieldId) :
    Except FullDateComputationElabError
      (CheckedFullDateComputation model) := do
  let target ← elaborateFullDateTarget model targetField |>.mapError .target
  let declaration ←
    model.resolveNonrepeatableDeclarationById sourceField |>.mapError .source
  -- The copied field is a field-value read, so its value gates refuse a partially known Date
  -- ([checkpoint](../../docs/sources/field-value-read-probes.md#src-field-value-read-grid), row `c1`).
  -- A partial mode is legal only on a complete-date format (`TemporalTargetPolicy.errorFor?`), so a
  -- partially known source always passes the component gate and the two never compete.
  if let some refusal := declaration.fieldValueReadRefusal? then
    throw (.source refusal)
  let source ← match declaration.toTemporalField? with
    | some source => pure source
    | none =>
        -- A temporal target meets every other kind at a kind arm, so `none` cannot arise here.
        match copyComparisonKindArm? (.temporal target.checked.target.kind)
            declaration.policy.kind.surfaceKind with
        | some arm => throw (.sourceKind sourceField arm)
        | none => throw .incoherentCore
  -- No declared-kind guard: the Kernel reads the declared format here, so a TIME- or
  -- DATE_TIME-declared field carrying a complete-date format is an admitted bare-copy source while
  -- a DATE-declared bare clock is refused (checkpoint cited on `sourceComponents` below). A former
  -- guard here refused the first two even after the operand gate stopped testing the kind, which is
  -- why the widened gate alone was not enough for this carrier.
  if _hComponents : source.components = TemporalComponents.fullDate then
    if _hDistinct : source.id = target.checked.target.id then
      throw (.targetSelfReference targetField)
    else
      let operand := FlatTemporalOperand.fieldValue source
      if hOperand :
          model.admitsFullDateComputationOperand
            target.checked.target.id operand = true then
        pure {
          operand
          target
          operandAdmitted := hOperand }
      else
        throw .incoherentCore
  else
    throw (.sourceComponents source.id source.components)

/-- Build the dynamic `Today` operand from the checked model's exact zone id. No clock sample is retained in the operation. -/
def elaborateFullDateTodayComputation
    (model : FlatModel) (targetField : FieldId) :
    Except FullDateComputationElabError
      (CheckedFullDateComputation model) := do
  let target ← elaborateFullDateTarget model targetField |>.mapError .target
  let operand := FlatTemporalOperand.todayValue model.timeZoneId
  if hOperand :
      model.admitsFullDateComputationOperand
        target.checked.target.id operand = true then
    pure { operand, target, operandAdmitted := hOperand }
  else
    throw .incoherentCore

/-- Build date-typed `BaseYear` from the checked model's configured year and exact zone id. It is model configuration, not a clock sample or numeric coercion. -/
def elaborateFullDateBaseYearComputation
    (model : FlatModel) (targetField : FieldId) :
    Except FullDateComputationElabError
      (CheckedFullDateComputation model) := do
  let target ← elaborateFullDateTarget model targetField |>.mapError .target
  let year ← match model.baseYear with
    | some year => pure year
    | none => throw .baseYearNotDeclared
  let operand :=
    FlatTemporalOperand.baseYearValue model.timeZoneId year
  if hOperand :
      model.admitsFullDateComputationOperand
        target.checked.target.id operand = true then
    pure { operand, target, operandAdmitted := hOperand }
  else
    throw .incoherentCore

/-- Build one selected Base-Year range endpoint from the checked model's configured year and exact zone id. -/
def elaborateFullDateBaseYearRangeComputation
    (model : FlatModel) (targetField : FieldId)
    (endpoint : BaseYearRangeEndpoint) :
    Except FullDateComputationElabError
      (CheckedFullDateComputation model) := do
  let target ← elaborateFullDateTarget model targetField |>.mapError .target
  let year ← match model.baseYear with
    | some year => pure year
    | none => throw .baseYearNotDeclared
  let operand :=
    FlatTemporalOperand.baseYearRangeValue
      model.timeZoneId year endpoint
  if hOperand :
      model.admitsFullDateComputationOperand
        target.checked.target.id operand = true then
    pure { operand, target, operandAdmitted := hOperand }
  else
    throw .incoherentCore

/-- Structural failure outside the rich full-Date result domain. -/
inductive FullDateComputationFault where
  | document (error : CheckedDocumentError)
  | sourceValueKind (source : FieldId)
  | todayUnavailable (zoneId : String)
  | baseYearUnavailable (zoneId : String) (year : Int)
  | baseYearRangeUnavailable (zoneId : String) (year : Int)
      (endpoint : BaseYearRangeEndpoint)
  | unsupportedOperand
  | target (error : FullDateTargetEvaluationFault)
  deriving Repr, DecidableEq

namespace CheckedFullDateComputation

/-- Evaluate the admitted operand without ambient time. A field preserves computation-phase empty and poison; `Today` resolves from the supplied world at this call. -/
def evaluateOperand (operation : CheckedFullDateComputation model)
    (world : World)
    (input : CheckedDocument model) :
    Except FullDateComputationFault TemporalComputationResult :=
  match operation.operand with
  | .fieldValue source =>
      match input.read { field := source.id, path := [] } with
      | .error error => .error (.document error)
      | .ok cell =>
          match observeCell .computation cell with
          | .empty => pure .noValue
          | .poison cause | .unknown cause => pure (.poison cause)
          | .value (.temporal (.date date)) => pure (.value date.instant)
          | .value _ => throw (.sourceValueKind source.id)
  | .todayValue zoneId =>
      match world.today? zoneId with
      | some instant => pure (.value instant)
      | none => throw (.todayUnavailable zoneId)
  | .baseYearValue zoneId year =>
      match world.resolveLocal? zoneId year 1 1 0 0 0 with
      | some instant => pure (.value instant)
      | none => throw (.baseYearUnavailable zoneId year)
  | .baseYearRangeValue zoneId year endpoint =>
      let parts := baseYearRangeParts year endpoint
      match world.resolveLocal? zoneId
          parts.year parts.month parts.day 0 0 0 with
      | some instant => pure (.value instant)
      | none =>
          throw (.baseYearRangeUnavailable zoneId year endpoint)
  | _ => throw .unsupportedOperand

/-- Execute the checked operand through the existing declaration-owned target policy. -/
def evaluateOutcome (operation : CheckedFullDateComputation model)
    (world : World)
    (input : CheckedDocument model) :
    Except FullDateComputationFault FullDateTargetOutcome :=
  match operation.evaluateOperand world input with
  | .error error => .error error
  | .ok result => operation.target.evaluate result |>.mapError .target

/-- Execute and classify the one rich target outcome against the same immutable source document. Residual messages remain already-classified opaque input. -/
def executeResult (operation : CheckedFullDateComputation model)
    (world : World)
    (input : CheckedDocument model)
    (residualMessages : List ResidualMessage) :
    Except FullDateComputationFault
      (FullDateComputationRunView ResidualMessage) := do
  let outcome ← operation.evaluateOutcome world input
  pure (FullDateComputationRunView.fromOutcomes input residualMessages
    [(operation.target.checked.target.id, outcome)])

end CheckedFullDateComputation

end A12Kernel
