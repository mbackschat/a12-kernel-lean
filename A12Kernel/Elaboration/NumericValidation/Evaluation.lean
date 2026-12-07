module

public import A12Kernel.Elaboration.PartialValueCount
public import A12Kernel.Elaboration.NumericValidation.Resolution
public import A12Kernel.Elaboration.NumericValidation.Expression
public import A12Kernel.Elaboration.PartialGroupCount
public import A12Kernel.Elaboration.PartialSemanticIndex
public import A12Kernel.Elaboration.SumOfTerms.Evaluation

@[expose] public section

/-! # Checked numeric-validation evaluation -/

namespace A12Kernel

/-- Lift the existing validation-phase Number read into the arithmetic outcome domain. -/
def FlatContext.resolveNumericArithmetic (context : FlatContext)
    (field : FlatNumberField) :
    Except NumericValidationUnavailable NumericArithmeticOutcome :=
  (context.resolveNumberComparisonOperand field).toValidationArithmetic

/-- Resolve the checked sub-day field/`Now` operand domain. An absent evaluation world or a forged broader temporal operand stays formally unavailable instead of acquiring a numeric default. -/
def FlatContext.resolveDateTimeDifferenceOperand
    (context : FlatContext) (operand : FlatTemporalOperand) : DateTimeDifferenceOperand :=
  (operand.readDateTimeDifferenceOperand
    (fun source => pure (context.observeValidationAt source.id)) context.world () ()).toOption.getD
      (.unavailable .malformed)

/-- Whether a date difference reaches a date constant the model zone gives no instant, a Julian leap day under Europe/Berlin, which fails the rule's evaluation (spec/05 §1). Only the addressed route can raise that failure; the flat entry point below has no failure channel and reads such an atom as malformed. -/
def ValidationEvaluationContext.differenceConstantFails
    (context : ValidationEvaluationContext) : NumericValidationAtom → Bool
  | .dateDifference _ profile left right =>
      left.validationOperand profile context.fields == .noInstantConstant ||
        right.validationOperand profile context.fields == .noInstantConstant
  | .dayDifference profile left right =>
      left.calendarDayValidationOperand profile context.fields == .noInstantConstant ||
        right.calendarDayValidationOperand profile context.fields == .noInstantConstant
  | _ => false

def ValidationEvaluationContext.resolveNumericValidationAtom
    (context : ValidationEvaluationContext) :
    NumericValidationAtom →
      Except NumericValidationUnavailable NumericArithmeticOutcome
  | .field field => context.fields.resolveNumericArithmetic field
  | .baseYear year => .ok (.value year .fixed)
  | .fixedCurrentRepetition _ => .ok (.value 1 .fixed)
  | .boundCurrentRepetition _ => .error .groupState
  | .baseYearDatePart year source part =>
      .ok (.value (baseYearDateSourceNumericPart year source part) .fixed)
  | .temporalFieldPart field part format =>
      ((observeCell .validation (context.fields.read field.id)).asStoredTemporalNumericOperand field part format).toValidationArithmetic
  | .dateRangeBoundPart source bound part =>
      (context.fields.resolveDateRangeBoundNumericOperand source bound part).toValidationArithmetic
  | .stringLength field =>
      (context.fields.resolveStringLengthOperand field).toValidationArithmetic
  | .stringRange field start finish =>
      ((context.fields.observeValidationAt field.id).asStringRangeOperand start finish).toValidationArithmetic
  | .fieldValueAsNumber source =>
      let cell := context.fields.observeValidationAt source.fieldId
      if source.conversionRaises cell then .error .conversionRaise
      else (source.observeOperand cell).toValidationArithmetic
  | .dateDifference unit profile left right =>
      match DateDifferenceOperand.evaluate profile unit
          (left.validationOperand profile context.fields)
          (right.validationOperand profile context.fields) with
      | .ok operand => operand.toValidationArithmetic
      | .error _ => .error (.formal .malformed)
  | .dateTimeDifference unit left right =>
      (DateTimeDifferenceOperand.evaluate unit
        (context.fields.resolveDateTimeDifferenceOperand left)
        (context.fields.resolveDateTimeDifferenceOperand right))
        |>.toValidationArithmetic
  | .dayDifference profile left right =>
      match CalendarDayDifferenceOperand.evaluate profile
          (left.calendarDayValidationOperand profile context.fields)
          (right.calendarDayValidationOperand profile context.fields) with
      | .ok operand => operand.toValidationArithmetic
      | .error _ => .error (.formal .malformed)
  | .aggregate op source =>
      (source.evaluate op context.fields.observeValidationAt).toValidationArithmetic
  | .filledGroupCount groups =>
      -- The extent is the operand list, deliberately **not** the subtree slot capacity the field
      -- count uses. A listed group contributes at most one however many descendant rows it holds,
      -- and it counts as filled through a descendant row; both are measured
      -- ([checkpoint](../../../docs/sources/group-list-and-capacity-probes.md#src-group-count-list-extent)). Only a *starred*
      -- member can contribute per row, and this arm refuses one at elaboration.
      match context.groups.resolveAll groups with
      | none => .error .groupState
      | some states =>
          match (context.pass.countFilledGroups states).availableWithFillability?
              groups.length with
          | none => .error .groupState
          | some available => .ok (.value available.1 available.2)

/-- Preserve the established flat-only numeric entry point. A group-count atom evaluated without resolved group state becomes explicitly unavailable. -/
def FlatContext.resolveNumericValidationAtom (context : FlatContext)
    (atom : NumericValidationAtom) :
    Except NumericValidationUnavailable NumericArithmeticOutcome :=
  ({ fields := context, groups := GroupPresenceContext.unavailable } :
    ValidationEvaluationContext).resolveNumericValidationAtom atom

@[simp]
theorem ValidationEvaluationContext.resolveNumericValidationAtom_withoutGroups
    (fields : FlatContext) (atom : NumericValidationAtom) :
    ({ fields, groups := GroupPresenceContext.unavailable } :
      ValidationEvaluationContext).resolveNumericValidationAtom atom =
        fields.resolveNumericValidationAtom atom := by
  rfl

/-- A legal extensible String can fail numeric conversion at runtime; the generated rule
handler catches that failure outside the Boolean tree (spec/05 §3), unlike a missing host input. -/
def ValidationCondition.addressedValueFailure? : CheckedAddressingError → Option ScalarTemporalEvaluationFault
  | .constructedDate (.stringNotConvertible _ _) => some .componentNumberInvalid
  | .constructedDate (.dateOutOfRange _) => some .temporalValueFailure
  | .temporalValueFailure => some .temporalValueFailure
  | .typeValidityValueFailure => some (.addressing .typeValidityValueFailure)
  | .stringExpression .emptyPattern => some (.addressing (.stringExpression .emptyPattern))
  | _ => none

namespace OrderedNumericValidationAtom

/-- Resolve one nonempty direct Number field list in order, gating each reached source before its checked validation read. This proof-visible worker is used only by the relevance-aware numeric atom. -/
def resolveFirstFilledFields
    (context : ValidationEvaluationContext) (isRelevant : FlatRelevance) :
    List FlatNumberField → FirstFilledScanState →
      Except NumericValidationUnavailable NumericArithmeticOutcome
  | [], state => state.finish.asValidationOperand.toValidationArithmetic
  | field :: remaining, state =>
      if isRelevant field.id then
        match state.step (field.valueListCell context.fields) with
        | .continue next =>
            resolveFirstFilledFields context isRelevant remaining next
        | .done result =>
            result.asNumber.asValidationOperand.toValidationArithmetic
      else
        .error .nonRelevant

/-- Resolve one reached atom with its own relevance rule. Ordinary atoms preserve the previous all-fields gate; direct `FirstFilledValue` checks each source immediately before its declaration-owned read and hides the suffix after a terminal value or formal failure. -/
def resolve (atom : OrderedNumericValidationAtom model)
    (context : ValidationEvaluationContext) (isRelevant : FlatRelevance) :
    Except NumericValidationUnavailable NumericArithmeticOutcome :=
  match atom with
  | .indexed _ | .indexedString _ => .error .groupState
  | .ordinary source =>
      if source.allRelevant isRelevant then
        context.resolveNumericValidationAtom source
      else
        .error .nonRelevant
  | .temporalExpression source =>
      if source.fieldIds.all isRelevant then
        (source.evalResult .validation context.fields).toOption.getD (.error .groupState)
      else .error .nonRelevant
  | .firstFilled source =>
      match source.directResolvedFields? with
      | some direct =>
          resolveFirstFilledFields context isRelevant direct.fields {}
      | none => .error .groupState
  | .valueCount expected source =>
      match source.directResolvedFields? with
      | some direct =>
          if direct.fields.all fun field => isRelevant field.id then
            match source.evaluateDirectValueCountAt? expected .validation
                context.fields with
            | some result => result.toValidationArithmetic
            | none => .error .groupState
          else
            .error .nonRelevant
      | none => .error .groupState
  | .tokenValueCount source =>
      match source.source.directFields? with
      | some direct =>
        if direct.all fun field => isRelevant field.operand.field.id then
          match source.evaluateDirectAt? .validation context.fields.read with
          | some result => result.toValidationArithmetic
          | none => .error .groupState
        else
          .error .nonRelevant
      | none => .error .groupState
  | .booleanValueCount source =>
      match source.directFields? with
      | some fields =>
          if fields.all fun field => isRelevant field.id then
            match source.evaluateDirectAt? .validation context.fields.read with
            | some result => result.toValidationArithmetic
            | none => .error .groupState
          else
            .error .nonRelevant
      | none => .error .groupState
  | .aggregate _ _ | .sumOfProducts _ | .sumOfTerms _ => .error .groupState
  -- A starred member's contribution is an instantiated row count, which this scalar context
  -- carries no document to read. The addressed resolver owns the arm.
  | .filledGroupCountMixed _ | .filledFieldCount _ | .tokenDistinctCount _
  | .temporalDistinctCount _ => .error .groupState

/-- Keep temporal runtime effects outside numeric unavailability on the rule execution path. -/
def resolveResult (atom : OrderedNumericValidationAtom model)
    (context : ValidationEvaluationContext) (isRelevant : FlatRelevance) :
    Except ScalarTemporalEvaluationFault (Except NumericValidationUnavailable NumericArithmeticOutcome) :=
  match atom with
  | .temporalExpression source =>
      if source.fieldIds.all isRelevant then source.evalResult .validation context.fields
      else pure (.error .nonRelevant)
  | _ => pure (atom.resolve context isRelevant)

private def temporalNumericFields (source : CheckedTemporalNumericExpression model)
    (context : AddressedValidationEvaluationContext model) : Except CheckedAddressingError FlatContext := do
  for scope in source.bindingScopes do
    discard <| (context.outer.pathForScope scope).mapError CheckedAddressingError.environment
  let fields := source.fieldIds.filter fun field =>
    (context.outer.pathForScope (model.fieldRepeatableScope field)).isOk
  let cells ← fields.mapM fun field => do
    pure (field, ← context.readCell context.outer field)
  let storedText ← match context.input with
    | .checked document _ | .partialView document _ => pure (document.storedTextIn context.outer)
    | .legacy _ _ => do
        if source.storedTextFields.any (fun field => (model.lookupUniqueId field).toOption.any
            (fun declaration => !declaration.repeatableScope.isEmpty)) then
          throw (.checkedDocumentRequired [])
        pure context.scalar.fields.storedText
  pure { context.scalar.fields with
    storedText
    read := fun field => ((cells.find? (·.1 == field)).map (·.2)).getD malformedCheckedCell }

private def temporalNumericAddressed (source : CheckedTemporalNumericExpression model)
    (context : AddressedValidationEvaluationContext model) :
    Except CheckedAddressingError (Option ComputationFillContext) := do
  if !source.requiresAddressed then return none
  match context.input with
  | .checked document selected => pure (some (document.indexedComputationFillContext selected))
  | .legacy _ _ | .partialView _ _ => throw (.checkedDocumentRequired [])

/-- Full addressed validation makes every already-certified direct field relevant. Partial scopes use their separate evaluator and cannot inhabit this context. -/
def addressedDirectRelevant
    (_context : AddressedValidationEvaluationContext model) :
    FlatRelevance := fun _ => true

/-- Structural coordinate faults stay outside numeric unavailability. Field-backed atoms reuse
    their scalar evaluator over checked substitutions: full validation substitutes repeatable fields,
    while a partial view substitutes every referenced field to preserve call-local findings. -/
private def resolveAddressedOrdinary
    (source : NumericValidationAtom)
    (context : AddressedValidationEvaluationContext model) :
    Except CheckedAddressingError
      (Except NumericValidationUnavailable NumericArithmeticOutcome) := do
  if let .boundCurrentRepetition repetition := source then
    let coordinate ← repetition.coordinateAt context.outer |>.mapError .environment
    return .ok (.value coordinate .fixed)
  let rec readAddressed :
      List FieldId →
        Except CheckedAddressingError
          (Except NumericValidationUnavailable
            (List (FieldId × CheckedCell)))
    | [] => pure (.ok [])
    | field :: remaining =>
        match model.lookupUniqueId field with
        | .error _ => pure (.error (.formal .malformed))
        | .ok declaration =>
            let needsAddressedRead :=
              match context.input with
              | .partialView _ _ => true
              | .legacy _ _ | .checked _ _ =>
                  !declaration.repeatableScope.isEmpty
            if !needsAddressedRead then
              readAddressed remaining
            else do
              match ← context.readPartialCell context.outer field with
              | none => pure (.error .silentlyUnavailable)
              | some addressed =>
                  match ← readAddressed remaining with
                  | .error unavailable => pure (.error unavailable)
                  | .ok cells => pure (.ok ((field, addressed) :: cells))
  match ← readAddressed (addressedNumericValidationFieldIds source) with
  | .error unavailable => pure (.error unavailable)
  | .ok addressed =>
      let fields : FlatContext := {
        read := fun requested =>
          match addressed.find? fun entry => entry.1 == requested with
          | some entry => entry.2
          | none => context.scalar.fields.read requested
        world := context.scalar.fields.world }
      let scalar : ValidationEvaluationContext := {
        context.scalar with fields }
      if scalar.differenceConstantFails source then throw .temporalValueFailure
      pure (scalar.resolveNumericValidationAtom source)

/-- Read every operand of a mixed filled-group count in authored order. Checked fixed members derive
    presence at the bound row, as fixed-only counts do; legacy inputs use supplied group state.
    A starred member reads its in-capacity instantiated row count, whose
    failure is structural and stays in the addressing domain rather than collapsing to UNKNOWN.

    A fixed terminal below a starred ancestor reads one fixed-member state per in-capacity
    environment, derived from the checked document as the group-list tally derives it. A legacy
    input and a partial view supply no such derivation, so both are refused as structural rather
    than guessed. -/
private def readValidationGroupCountOperands
    (context : AddressedValidationEvaluationContext model) (document : Document) :
    List (CheckedGroupCountOperand model) →
      Except CheckedAddressingError (Option (List ValidationGroupCountOperand))
  | [] => pure (some [])
  | operand :: rest => do
      let head : Option (List ValidationGroupCountOperand) ←
        match operand with
        | .fixed reference =>
            match context.input with
            | .checked checked _ => do
                let state ← (checked.groupPresenceState reference.path context.outer
                  .fullyRelevant false).mapError .group
                pure (some [.fixed state])
            | .legacy _ _ | .partialView _ _ =>
                pure ((context.scalar.groups reference.path).map ([.fixed ·]))
        | .starred source =>
            let rows ← (source.inCapacityRowCount document context.outer).mapError
              CheckedAddressingError.addressing
            pure (some [.starredRows rows])
        | .starredPresence source =>
            match context.input with
            | .checked checked _ => do
                let environments ←
                  (source.inCapacityEnvironments document context.outer).mapError
                    CheckedAddressingError.addressing
                let states ← environments.mapM fun environment => do
                  let state ←
                    (checked.groupPresenceState source.groupPath environment
                      .fullyRelevant false).mapError .group
                  pure (ValidationGroupCountOperand.fixed state)
                pure (some states)
            | .legacy _ _ | .partialView _ _ =>
                .error (.checkedDocumentRequired source.groupPath)
      match head with
      | none => pure none
      | some readings =>
          match ← readValidationGroupCountOperands context document rest with
          | none => pure none
          | some tail => pure (some (readings ++ tail))

/-- `filtered` evaluates a temporal operand's filtered shift amounts; `resolveAddressed` supplies it. -/
private def resolveAddressedWith (filtered : FilteredShiftAmountReader model)
    (atom : OrderedNumericValidationAtom model)
    (context : AddressedValidationEvaluationContext model) :
    Except CheckedAddressingError
      (Except NumericValidationUnavailable NumericArithmeticOutcome) := do
  match atom with
  | .indexedString source => do
      let checked : (document : CheckedDocument model) × SelectedIndexPreliminaries document ←
        match context.input with
        | .checked document selected => pure ⟨document, selected⟩
        | .legacy _ _ | .partialView _ _ => throw (.checkedDocumentRequired source.selection.group.path)
      let observation ← source.selection.observeDocument checked.1 context.outer .validation
        checked.2
      pure ((source.projection.observe observation).toValidationArithmetic)
  | .indexed source => do
      let checked : (document : CheckedDocument model) × SelectedIndexPreliminaries document ←
        match context.input with
        | .checked document selected => pure ⟨document, selected⟩
        | .legacy _ _ | .partialView _ _ => throw (.checkedDocumentRequired source.group.path)
      let observation ← source.toCheckedSemanticIndexSource.observeDocument checked.1 context.outer .validation
        checked.2
      pure ((observation.asDirectNumericComparisonOperand source.field.info).toValidationArithmetic)
  | .temporalExpression source => do
      let fields ← temporalNumericFields source context
      let addressed ← temporalNumericAddressed source context
      (source.evalResult .validation fields addressed context.outer (filtered := filtered)).mapError
        (fun _ => .temporalUnavailable)
  | .ordinary source =>
      if source.allRelevant (addressedDirectRelevant context) then
        match source, context.input with
        | .filledGroupCount groups, .checked document _ => do
            let states ← groups.mapM fun reference =>
              (document.groupPresenceState reference.path context.outer
                .fullyRelevant false).mapError .group
            let resolvedGroups : GroupPresenceContext := fun path =>
              (groups.zip states).find? (fun entry => entry.1.path == path)
                |>.map (fun entry => entry.2)
            pure ({ context.scalar with groups := resolvedGroups }
              |>.resolveNumericValidationAtom source)
        | _, _ => resolveAddressedOrdinary source context
      else
        pure (.error .nonRelevant)
  | .firstFilled source =>
      let result ← match context.input with
        | .legacy document read =>
            (source.evaluateValidationIn document context.outer
              .full context.scalar.fields read).mapError .addressing
        | .checked document selected =>
            source.evaluateCheckedDocumentValidation (world := context.scalar.fields.world)
              document context.outer .full true (selected := selected)
        | .partialView document _ =>
            source.evaluateCheckedDocumentValidation (world := context.scalar.fields.world)
              document context.outer .full
      match result with
      | .nonRelevant => pure (.error .nonRelevant)
      | .evaluated result =>
          pure result.asValidationOperand.toValidationArithmetic
  | .valueCount expected source =>
      let result ← match context.input with
        | .legacy document read =>
            (source.evaluateValueCountValidationIn expected document
              context.outer context.scalar.fields read).mapError .addressing
        | .checked document selected =>
            source.evaluateCheckedDocumentValueCountValidation (world := context.scalar.fields.world)
              expected document context.outer (selected := selected)
        | .partialView document _ =>
            source.evaluateCheckedDocumentValueCountValidation (world := context.scalar.fields.world)
              expected document context.outer
      pure result.toValidationArithmetic
  | .tokenValueCount source =>
      match context.input with
      | .legacy document read => do
          let result ←
            (source.evaluateValidation (world := context.scalar.fields.world) document context.outer
              context.scalar.fields.read read).mapError .addressing
          pure result.toValidationArithmetic
      | .checked document selected =>
          (source.evaluateCheckedDocumentValidation (world := context.scalar.fields.world)
            document context.outer (selected := selected)).map NumericOperand.toValidationArithmetic
      | .partialView document _ =>
          (source.evaluateCheckedDocumentValidation (world := context.scalar.fields.world)
            document context.outer).map NumericOperand.toValidationArithmetic
  | .booleanValueCount source =>
      match context.input with
      | .legacy document read => do
          let result ←
            (source.evaluateValidation (world := context.scalar.fields.world) document context.outer
              context.scalar.fields.read read).mapError .addressing
          pure result.toValidationArithmetic
      | .checked document selected =>
          (source.evaluateCheckedDocumentValidation (world := context.scalar.fields.world)
            document context.outer (selected := selected)).map NumericOperand.toValidationArithmetic
      | .partialView document _ =>
          (source.evaluateCheckedDocumentValidation (world := context.scalar.fields.world)
            document context.outer).map NumericOperand.toValidationArithmetic
  | .aggregate op source =>
      let result ← match context.input with
        | .legacy document read =>
            (source.evaluateValidationAggregateIn op document context.outer
              context.scalar.fields read).mapError .addressing
        | .checked document selected =>
            source.evaluateCheckedDocumentValidationAggregate
              op document context.outer context.scalar.fields.world (selected := selected)
        | .partialView document _ =>
            source.evaluateCheckedDocumentValidationAggregate
              op document context.outer context.scalar.fields.world
      pure result.toValidationArithmetic
  | .sumOfProducts source =>
      match context.input with
      | .legacy document read => do
          let result ←
            (source.evaluateAt .validation document context.outer read)
              |>.mapError .addressing
          pure result.toValidationArithmetic
      | .checked document selected =>
          (source.evaluateCheckedDocumentAt
            .validation document context.outer selected).map
              NumericOperand.toValidationArithmetic
      | .partialView document _ =>
          (source.evaluateCheckedDocumentAt
            .validation document context.outer).map
              NumericOperand.toValidationArithmetic
  | .sumOfTerms source =>
      match context.input with
      | .checked document _ => source.evaluateValidation document context.outer context.scalar.fields.world
      | .legacy _ _ | .partialView _ _ => throw (.checkedDocumentRequired source.source.group.path)
  | .filledGroupCountMixed operands =>
      -- Reopened capacities multiply for each starred operand; fixed groups contribute one slot.
      -- This preserves nested-count growth (spec/10 §4.1); an unknown capacity stays unavailable.
      match (operands.mapM CheckedGroupCountOperand.declaredExtent?).map List.sum with
      | none => pure (.error .groupState)
      | some extent =>
          let document := match context.input with
            | .legacy document _ => document
            | .checked document _ | .partialView document _ =>
                DocumentData.toDocument document.source
          match ← readValidationGroupCountOperands context document operands with
          | none => pure (.error .groupState)
          | some readings =>
              match (numberOfFilledGroupsForValidationOperands
                  readings).availableWithFillability? extent with
              | none => pure (.error .groupState)
              | some available =>
                  pure (.ok (.value available.1 available.2))
  -- A formally invalid operand leaves the count unavailable, and the group source reads the checked
  -- document's in-capacity extent, which neither the legacy nor the partial input carries.
  | .filledFieldCount source =>
      match context.input with
      | .checked document selected => do
          match ← source.evaluateCountOperand? (world := context.scalar.fields.world) document context.outer
              (selected := selected) with
          | some operand => pure operand.toValidationArithmetic
          | none => pure (.error .groupState)
      | .legacy _ _ | .partialView _ _ => pure (.error .groupState)
  | .tokenDistinctCount source =>
      match context.input with
      | .legacy document read => do
          let result ←
            (source.evaluateDistinctValidation (world := context.scalar.fields.world) document context.outer
              context.scalar.fields.read read).mapError .addressing
          pure result.toValidationArithmetic
      | .checked document selected =>
          (source.evaluateCheckedDocumentDistinctValidation (world := context.scalar.fields.world)
            document context.outer (selected := selected)).map NumericOperand.toValidationArithmetic
      | .partialView document _ =>
          (source.evaluateCheckedDocumentDistinctValidation (world := context.scalar.fields.world)
            document context.outer).map NumericOperand.toValidationArithmetic
  -- The temporal fold reads the checked document's decoded cells, which the legacy input lacks.
  | .temporalDistinctCount run =>
      match context.input with
      | .checked document selected =>
          (run.evaluate (world := context.scalar.fields.world) document context.outer
            (selected := selected)).map NumericOperand.toValidationArithmetic
      | .legacy _ _ | .partialView _ _ => pure (.error .groupState)

/-- A filtered shift amount is one ordered atom at the same row, which is never itself temporal. -/
@[no_expose] def filteredAmountReader (context : AddressedValidationEvaluationContext model) :
    FilteredShiftAmountReader model :=
  fun source => (resolveAddressedWith .unavailable (ofFiltered source) context).mapError fun error =>
    (ValidationCondition.addressedValueFailure? error).getD (.addressing error)

/-- Resolve one model-certified numeric source while preserving structural addressing failure outside semantic unavailability. -/
@[no_expose] def resolveAddressed (atom : OrderedNumericValidationAtom model)
    (context : AddressedValidationEvaluationContext model) :
    Except CheckedAddressingError
      (Except NumericValidationUnavailable NumericArithmeticOutcome) :=
  resolveAddressedWith (filteredAmountReader context) atom context

/-- Addressed temporal extraction keeps cell addressing and temporal execution as separate effects. -/
@[no_expose] def resolveAddressedResult (atom : OrderedNumericValidationAtom model)
    (context : AddressedValidationEvaluationContext model) :
    Except (Sum CheckedAddressingError ScalarTemporalEvaluationFault)
      (Except NumericValidationUnavailable NumericArithmeticOutcome) := do
  match atom with
  | .temporalExpression source =>
      let fields ← (temporalNumericFields source context).mapError Sum.inl
      let addressed ← (temporalNumericAddressed source context).mapError Sum.inl
      (source.evalResult .validation fields addressed context.outer (filtered := filteredAmountReader context)).mapError Sum.inr
  | _ => (atom.resolveAddressed context).mapError Sum.inl

end OrderedNumericValidationAtom

/-- The direct-field relevance view induced by one addressed validation scope. -/
def AddressedValidationEvaluationContext.directRelevant
    (context : AddressedValidationEvaluationContext model) : FlatRelevance :=
  OrderedNumericValidationAtom.addressedDirectRelevant context

/-- Compatibility wrapper for the established ordinary numeric comparison. -/
def NumericComparison.evalWith
    (comparison : NumericComparison)
    (resolve :
      NumericValidationAtom →
        Except NumericValidationUnavailable NumericArithmeticOutcome) : Verdict :=
  NumericComparisonOf.evalWith comparison resolve

/-- Dot-notation compatibility for ordinary comparisons after extracting the atom-parameterized carrier. -/
def NumericComparisonOf.evalSelectedWithGroups
    (comparison : NumericComparisonOf NumericValidationAtom)
    (context : ValidationEvaluationContext) : Verdict :=
  comparison.evalWith context.resolveNumericValidationAtom

/-- Dot-notation compatibility for the established field-only entry point. -/
def NumericComparisonOf.evalSelected
    (comparison : NumericComparisonOf NumericValidationAtom)
    (context : FlatContext) : Verdict :=
  comparison.evalWith context.resolveNumericValidationAtom

/-- Evaluate against resolved field and group state. -/
def NumericComparison.evalSelectedWithGroups
    (comparison : NumericComparison)
    (context : ValidationEvaluationContext) : Verdict :=
  comparison.evalWith context.resolveNumericValidationAtom

/-- Preserve the established field-only entry point. Group-count sources require the explicit resolved-group variant and therefore evaluate as unavailable here. -/
def NumericComparison.evalSelected
    (comparison : NumericComparison) (context : FlatContext) : Verdict :=
  comparison.evalWith context.resolveNumericValidationAtom

/-- Evaluate one already row-selected checked comparison. -/
def CheckedNumericComparison.evalSelected
    (checked : CheckedNumericComparison model)
    (context : FlatContext) : Verdict :=
  checked.core.evalSelected context

/-- An admitted comparison never fires on an entirely blank full-validation row. -/
def CheckedNumericComparison.evalFull
    (checked : CheckedNumericComparison model)
    (context : FlatContext) (hasContent : Bool) : Verdict :=
  if hasContent then checked.evalSelected context else .notFired

/-- Evaluate a reached relevance-aware numeric comparison through the one generic arithmetic evaluator. -/
def OrderedNumericComparison.evalSelected
    (comparison : OrderedNumericComparison model)
    (context : ValidationEvaluationContext)
    (isRelevant : FlatRelevance) : Verdict :=
  comparison.evalWith fun atom => atom.resolve context isRelevant

/-- Resolve every atom in one reached numeric leaf against the addressed checked inputs, then delegate the complete arithmetic and comparison result to the sole generic evaluator. Structural addressing failure remains an outer error and cannot be confused with validation UNKNOWN. -/
def OrderedNumericComparison.evalAddressed
    (comparison : OrderedNumericComparison model)
    (context : AddressedValidationEvaluationContext model) :
    Except CheckedAddressingError Verdict := do
  let left ← comparison.left.mapM (·.resolveAddressed context)
  let right ← comparison.right.mapM (·.resolveAddressed context)
  let resolved : NumericComparisonOf
      (Except NumericValidationUnavailable NumericArithmeticOutcome) := {
    op := comparison.op
    left
    right
    suppressExactScaleWarning := comparison.suppressExactScaleWarning }
  pure (resolved.evalWith id)

/-- Numeric arithmetic consumes reached results only after temporal runtime effects have been
separated; the enclosing rule retains its existing abort and classification policy. -/
def OrderedNumericComparison.evalSelectedResult (comparison : OrderedNumericComparison model)
    (context : ValidationEvaluationContext) (isRelevant : FlatRelevance) :
    Except ScalarTemporalEvaluationFault Verdict := do
  let left ← comparison.left.mapM (·.resolveResult context isRelevant)
  let right ← comparison.right.mapM (·.resolveResult context isRelevant)
  let resolved : NumericComparisonOf (Except NumericValidationUnavailable NumericArithmeticOutcome) :=
    { comparison with left, right }
  if resolved.reachesConversionRaise then throw .numberConversion
  if resolved.reachesPowerScaleRange id then throw .powerScaleRange
  pure (resolved.evalWith id)

/-- The addressed counterpart of `evalSelectedResult`; a power's scale-range raise is a fault the rule handler catches. -/
def OrderedNumericComparison.evalAddressedResult (comparison : OrderedNumericComparison model)
    (context : AddressedValidationEvaluationContext model) :
    Except (Sum CheckedAddressingError ScalarTemporalEvaluationFault) Verdict := do
  let left ← comparison.left.mapM (·.resolveAddressedResult context)
  let right ← comparison.right.mapM (·.resolveAddressedResult context)
  let resolved : NumericComparisonOf (Except NumericValidationUnavailable NumericArithmeticOutcome) :=
    { comparison with left, right }
  if resolved.reachesConversionRaise then throw (.inr .numberConversion)
  if resolved.reachesPowerScaleRange id then throw (.inr .powerScaleRange)
  pure (resolved.evalWith id)

private def resolvePartialValueCount (context : AddressedValidationEvaluationContext model)
    (evaluate : CheckedDocument model → Except CheckedAddressingError PartialValidationNumberAggregateResult) :
    Except CheckedAddressingError (Except NumericValidationUnavailable NumericArithmeticOutcome) := do
  let document ← match context.input with
    | .checked document _ | .partialView document _ => pure document
    | .legacy _ _ => throw (.checkedDocumentRequired [])
  match evaluate document with
  | .error (.partialUnavailable _ _) => pure (.error .silentlyUnavailable)
  | .error error => throw error
  | .ok .skippedHaving => pure (.error .groupState)
  | .ok .nonRelevant => pure (.error .nonRelevant)
  | .ok (.evaluated operand) => pure operand.toValidationArithmetic

/-- Fixed and mixed group counts use the same partial walk and declared-extent polarity; a bound fixed member keeps its row coordinate (spec/10 §5). -/
private def resolvePartialGroupCount (context : AddressedValidationEvaluationContext model)
    (scope : ValidationRelevanceScope) (resolveGroup : PartialGroupResolver)
    (operands : List (CheckedGroupCountOperand model)) :
    Except CheckedAddressingError (Except NumericValidationUnavailable NumericArithmeticOutcome) := do
  match (operands.mapM CheckedGroupCountOperand.declaredExtent?).map List.sum with
  | none => pure (.error .groupState)
  | some extent =>
      let document := match context.input with
        | .legacy document _ => document
        | .checked document _ | .partialView document _ =>
            DocumentData.toDocument document.source
      match ← CheckedGroupCountOperand.evaluatePartialWith operands scope resolveGroup
          document context.outer with
      | .nonRelevant => pure (.error .nonRelevant)
      | .evaluated count =>
          match count.availableWithFillability? extent with
          | none => pure (.error .groupState)
          | some available => pure (.ok (.value available.1 available.2))

/-- Resolve one atom after the public support check. Unsupported branches make recursion total but are unreachable through `evalAddressedPartial?`; they cannot become public semantic UNKNOWN. -/
private def OrderedNumericValidationAtom.resolveAddressedPartialUnchecked
    (atom : OrderedNumericValidationAtom model)
    (context : AddressedValidationEvaluationContext model)
    (scope : ValidationRelevanceScope)
    (isRelevant : FlatRelevance)
    (resolveGroup : PartialGroupResolver) :
    Except CheckedAddressingError
      (Except NumericValidationUnavailable NumericArithmeticOutcome) := do
  match atom with
  | .indexedString source => do
      let document ← match context.input with
        | .checked document _ | .partialView document _ => pure document
        | .legacy _ _ => throw (.checkedDocumentRequired source.selection.group.path)
      match ← source.selection.observePartialDocument document scope context.outer context.readPartialCell with
      | none => pure (.error .nonRelevant)
      | some observation => pure ((source.projection.observe observation).toValidationArithmetic)
  | .indexed source => do
      let document ← match context.input with
        | .checked document _ | .partialView document _ => pure document
        | .legacy _ _ => throw (.checkedDocumentRequired source.group.path)
      match ← source.toCheckedSemanticIndexSource.observePartialDocument document scope context.outer context.readPartialCell with
      | none => pure (.error .nonRelevant)
      | some observation => pure ((observation.asDirectNumericComparisonOperand source.field.info).toValidationArithmetic)
  | .ordinary (.filledGroupCount groups) =>
      resolvePartialGroupCount context scope resolveGroup (groups.map CheckedGroupCountOperand.fixed)
  | .ordinary source =>
      if source.allRelevant isRelevant then
        resolveAddressedOrdinary source context
      else
        pure (.error .nonRelevant)
  | .aggregate op source =>
      match context.input with
      | .legacy _ _ =>
          throw (.checkedDocumentRequired [])
      | .checked document _ =>
          match ← source.evaluateCheckedDocumentPartialAggregate
              op document context.outer scope with
          | .skippedHaving => pure (.error .groupState)
          | .nonRelevant => pure (.error .nonRelevant)
          | .evaluated operand =>
              pure operand.toValidationArithmetic
      | .partialView document read =>
          match ← source.evaluatePartialViewAggregate
              op document context.outer scope read with
          | .silentlyUnavailable => pure (.error .silentlyUnavailable)
          | .result .skippedHaving => pure (.error .groupState)
          | .result .nonRelevant => pure (.error .nonRelevant)
          | .result (.evaluated operand) =>
              pure operand.toValidationArithmetic
  | .filledGroupCountMixed operands => resolvePartialGroupCount context scope resolveGroup operands
  | .filledFieldCount source =>
      match context.input with
      | .legacy _ _ => throw (.checkedDocumentRequired [])
      | .checked document _ | .partialView document _ =>
          match ← source.evaluatePartialCount document context.outer scope context.readPartialCell with
          | some .nonRelevant => pure (.error .nonRelevant)
          | some .silentlyUnavailable => pure (.error .silentlyUnavailable)
          | some (.evaluated count) =>
              match source.countCapacity?.bind count.availableWithFillability? with
              | none => pure (.error .groupState)
              | some available => pure (.ok (.value available.1 available.2))
          | none | some .skippedHaving => pure (.error .groupState)
  | .valueCount expected source =>
      resolvePartialValueCount context fun document =>
        source.evaluatePartialValueCountDocument expected document context.outer scope context.readPartialCell
  | .tokenValueCount source =>
      resolvePartialValueCount context fun document =>
        source.evaluatePartialValueCountDocument document context.outer scope context.readPartialCell
  | .firstFilled source =>
      match context.input with
      | .legacy _ _ => throw (.checkedDocumentRequired [])
      | .checked document _ | .partialView document _ =>
          match source.evaluateCheckedDocumentValidation document context.outer scope
              (read? := some context.readCell) with
          | .error (.partialUnavailable _ _) => pure (.error .silentlyUnavailable)
          | .error error => throw error
          | .ok .nonRelevant => pure (.error .nonRelevant)
          | .ok (.evaluated result) => pure result.asValidationOperand.toValidationArithmetic
  | .temporalDistinctCount operation =>
      resolvePartialValueCount context fun document =>
        operation.evaluatePartial document context.outer scope context.readPartialCell
  | .tokenDistinctCount source =>
      resolvePartialValueCount context fun document =>
        source.evaluatePartialDistinctCountDocument document context.outer scope context.readPartialCell
  | .booleanValueCount source =>
      resolvePartialValueCount context fun document =>
        source.evaluatePartialValueCountDocument document context.outer scope context.readPartialCell
  | .sumOfProducts source =>
      resolvePartialValueCount context fun document =>
        source.evaluatePartialDocument document context.outer scope context.readPartialCell
  | .sumOfTerms source =>
      match context.input with
      | .legacy _ _ => throw (.checkedDocumentRequired source.source.group.path)
      | .checked document _ | .partialView document _ =>
          match source.evaluatePartial document context.outer scope isRelevant context.readCell resolveGroup
              context.scalar.fields.world with
          | .error (.partialUnavailable _ _) => pure (.error .silentlyUnavailable)
          | .error error => throw error
          | .ok none => pure (.error .nonRelevant)
          | .ok (some outcome) => pure outcome
  | .temporalExpression _ =>
      pure (.error .groupState)

/-- Evaluate a partial addressed numeric comparison. `none` means the atom family or filter shape is structurally unsupported; a reached relevance failure is numeric UNKNOWN. The caller must apply the rule-wide `Having` skip first. -/
@[no_expose] def OrderedNumericComparison.evalAddressedPartialResult?
    (comparison : OrderedNumericComparison model)
    (context : AddressedValidationEvaluationContext model)
    (scope : ValidationRelevanceScope)
    (isRelevant : FlatRelevance)
    (resolveGroup : PartialGroupResolver) :
    Option (Except (Sum CheckedAddressingError ScalarTemporalEvaluationFault) Verdict) :=
  if comparison.supportsAddressedPartial then
    some do
      let resolve := fun atom => do
        match atom with
        | .temporalExpression source =>
            let document ← match context.input with
              | .checked document _ | .partialView document _ => pure document
              | .legacy _ _ => throw (Sum.inl (.checkedDocumentRequired []))
            let partialRead : TemporalPartialReadContext model :=
              { document, scope, read := context.readPartialCell, resolveGroup? := some resolveGroup }
            (source.evalResult .validation context.scalar.fields none context.outer (some partialRead))
              |>.mapError ScalarTemporalEvaluationFault.separateAddressing
        | atom => (atom.resolveAddressedPartialUnchecked context scope isRelevant resolveGroup).mapError Sum.inl
      let left ← comparison.left.mapM resolve
      let right ← comparison.right.mapM resolve
      let resolved : NumericComparisonOf
          (Except NumericValidationUnavailable NumericArithmeticOutcome) := {
        op := comparison.op
        left
        right
        suppressExactScaleWarning := comparison.suppressExactScaleWarning
      }
      if resolved.reachesConversionRaise then throw (.inr .numberConversion)
      if resolved.reachesPowerScaleRange id then throw (.inr .powerScaleRange)
      pure (resolved.evalWith id)
  else
    none

def OrderedNumericComparison.evalAddressedPartial?
    (comparison : OrderedNumericComparison model) (context : AddressedValidationEvaluationContext model)
    (scope : ValidationRelevanceScope) (isRelevant : FlatRelevance) (resolveGroup : PartialGroupResolver) :
    Option (Except CheckedAddressingError Verdict) :=
  (comparison.evalAddressedPartialResult? context scope isRelevant resolveGroup).map
    (Except.mapError fun | .inl error => error | .inr fault => fault.toAddressing)

def CheckedOrderedNumericComparison.evalSelected
    (checked : CheckedOrderedNumericComparison model)
    (context : ValidationEvaluationContext)
    (isRelevant : FlatRelevance) : Verdict :=
  checked.core.evalSelected context isRelevant

def CheckedOrderedNumericComparison.evalAddressed
    (checked : CheckedOrderedNumericComparison model)
    (context : AddressedValidationEvaluationContext model) :
    Except CheckedAddressingError Verdict :=
  checked.core.evalAddressed context

/-- Full validation supplies universal relevance and the established unavailable group projection. -/
def CheckedOrderedNumericComparison.evalFull
    (checked : CheckedOrderedNumericComparison model)
    (context : FlatContext) (hasContent : Bool) : Verdict :=
  if hasContent then
    checked.evalSelected
      { fields := context, groups := GroupPresenceContext.unavailable }
      (fun _ => true)
  else
    .notFired

/-- Check a surface comparison and evaluate it against one model-indexed prepared String context under full validation. -/
def elaborateAndEvalNumericComparison
    (prepared : PreparedFlatStringContext model compilePattern)
    (locale : String) (rowGroup : GroupPath) (raw : RawFlatContext)
    (hasContent : Bool)
    (surface : SurfaceNumericComparison) :
    Except NumericValidationElabError Verdict := do
  let checked ← elaborateNumericComparison model rowGroup surface
  pure (checked.evalFull ((prepared.checkContext locale raw).withWorld prepared.world) hasContent)

end A12Kernel
