module

public import A12Kernel.Elaboration.GeneratedComputationAppliedValidation
public import A12Kernel.Elaboration.GeneratedComputationFormalInput
public import A12Kernel.Proofs.ComputationCondition
import all A12Kernel.Elaboration.GeneratedComputationAppliedValidation
import all A12Kernel.Elaboration.GeneratedComputationFormalInput
import all A12Kernel.Proofs.ComputationCondition
import all A12Kernel.Elaboration.ComputationFormalInput
import all A12Kernel.Elaboration.GeneratedComputationValidation.Assembly
import all A12Kernel.Elaboration.GeneratedComputationValidation.Execution

@[expose] public section

/-! # Generated-computation validation laws

These laws cover the singleton/guarded table split, declaration-order recovery, structural mismatch desugaring, common-precondition placement, first-match reuse, the target-filled gate of the admitted literal-Number capsule, and the model-wide checked scope of an expression-valued mismatch. They do not equate computation-phase guard evaluation with validation-phase evaluation.
-/

namespace A12Kernel

/-- Runtime activation no-match stays distinct from every evaluated numeric result. -/
theorem generatedNumericComputationEvaluation_noMatch
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (context : ScalarComputationContext)
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (admitted : admitGeneratedNumericOperationTable model computation context.world =
      .ok admission)
    (selection : CheckedComputationAlternative.selectFirstChecked computation.outputNumericAlternatives context = .ok .noMatch) :
    computation.evaluateNumeric context = .ok .noMatch := by
  simp [GeneratedComputationTable.evaluateNumeric, admitted,
    AdmittedGeneratedNumericOperationTable.evaluate,
    AdmittedGeneratedNumericOperationTable.evaluateWith,
      AdmittedGeneratedNumericOperationTable.evaluateSelection, selection]
  rfl

/-- A poisoned generated-table guard stops before operation evaluation and retains its exact cause at the activation boundary. -/
theorem generatedNumericComputationEvaluation_guardPoison
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (context : ScalarComputationContext)
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (cause : FormalCause)
    (admitted : admitGeneratedNumericOperationTable model computation context.world =
      .ok admission)
    (selection : CheckedComputationAlternative.selectFirstChecked computation.outputNumericAlternatives context = .ok (.poison cause)) :
    computation.evaluateNumeric context = .ok (.guardPoison cause) := by
  simp [GeneratedComputationTable.evaluateNumeric, admitted,
    AdmittedGeneratedNumericOperationTable.evaluate,
    AdmittedGeneratedNumericOperationTable.evaluateWith,
      AdmittedGeneratedNumericOperationTable.evaluateSelection, selection]
  rfl

/-- Once an operation is selected, runtime evaluation delegates exactly to that operation and never re-enters the alternative scan. -/
theorem generatedNumericComputationEvaluation_selected
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (context : ScalarComputationContext)
    (operation : CheckedNumericComputationOperation model)
    (rounding : Option ComputationRoundingMode)
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (admitted : admitGeneratedNumericOperationTable model computation context.world =
      .ok admission)
    (selection : CheckedComputationAlternative.selectFirstChecked computation.outputNumericAlternatives context = .ok (.selected (operation, rounding))) :
    computation.evaluateNumeric context =
      ((operation.evaluate context).map
        (fun result => .evaluated operation.core.suppressExactScaleWarning result rounding)).mapError
          .operation := by
  cases result : operation.evaluate context <;>
    simp [GeneratedComputationTable.evaluateNumeric, admitted,
      AdmittedGeneratedNumericOperationTable.evaluate,
      AdmittedGeneratedNumericOperationTable.evaluateWith,
      AdmittedGeneratedNumericOperationTable.evaluateSelection, selection, result, bind, Except.bind, Except.mapError]

/-- Addressed execution reuses the same first-selection decision and delegates only the selected operation to the complete direct/repeatable evaluator. -/
theorem admittedGeneratedNumericOperationTable_evaluateIn_selected
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (context : NumericComputationEvaluationContext)
    (operation : CheckedNumericComputationOperation model)
    (rounding : Option ComputationRoundingMode)
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (selection : CheckedComputationAlternative.selectFirstCheckedIn computation.outputNumericAlternatives context = .ok (.selected (operation, rounding))) :
    admission.evaluateIn context =
      ((operation.evaluateIn context).map
        (fun result => .evaluated operation.core.suppressExactScaleWarning result rounding)).mapError
          .operation := by
  cases result : operation.evaluateIn context <;>
    simp [AdmittedGeneratedNumericOperationTable.evaluateIn,
      AdmittedGeneratedNumericOperationTable.evaluateSelection, selection, result, bind, Except.bind, Except.mapError]

/-- Cleanly unselected generated computation completes as target no-value. -/
theorem generatedNumericComputationTarget_noMatch
    (policy : NumericTargetPolicy) :
    GeneratedNumericComputationEvaluation.noMatch.completeNumericTarget policy =
      .supported .noValue := by
  rfl

/-- Activation poison remains inherited poison at the numeric target boundary. -/
theorem generatedNumericComputationTarget_guardPoison
    (policy : NumericTargetPolicy) (cause : FormalCause) :
    ((GeneratedNumericComputationEvaluation.guardPoison cause)
        |>.completeNumericTarget policy) =
      .supported (.inheritedPoison cause) := by
  rfl

/-- An ordinary selected operation uses the fail-closed target checker. -/
theorem generatedNumericComputationTarget_unsuppressed
    (policy : NumericTargetPolicy) (result : NumericComputationResult) :
    ((GeneratedNumericComputationEvaluation.evaluated false result)
        |>.completeNumericTarget policy) =
      policy.check result := by
  rfl

/-- A selected operation carrying the explicit warning-suppression bit uses only the established suppressed target checker. -/
theorem generatedNumericComputationTarget_suppressed
    (policy : NumericTargetPolicy) (result : NumericComputationResult) :
    ((GeneratedNumericComputationEvaluation.evaluated true result)
        |>.completeNumericTarget policy) =
      policy.checkWithScaleWarningSuppressed result := by
  rfl

/-- Every admitted generated numeric table retains a resolved declaration and its exact target policy. -/
theorem admittedGeneratedNumericOperationTable_targetPolicyOwned
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (admission : AdmittedGeneratedNumericOperationTable model computation) :
    model.resolveNonrepeatableDeclarationById computation.targetField =
        .ok admission.targetDeclaration ∧
      admission.targetDeclaration.toNumericTargetPolicy? =
        some admission.targetPolicy :=
  ⟨admission.targetResolved, admission.targetPolicyOwned⟩

/-- Whole generated numeric target evaluation uses only the policy retained by successful table admission. -/
theorem generatedNumericComputationTarget_usesDeclarationPolicy
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (context : ScalarComputationContext)
    (evaluation : GeneratedNumericComputationEvaluation)
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (admitted : admitGeneratedNumericOperationTable model computation context.world =
      .ok admission)
    (executed : admission.evaluate context = .ok evaluation) :
    computation.evaluateNumericTarget context =
      .ok (evaluation.completeNumericTarget admission.targetPolicy) := by
  simp [GeneratedComputationTable.evaluateNumericTarget, admitted, executed]
  rfl

/-- Checked generated execution binds target completion and source-relative classification to the same immutable input and the admission-owned scalar target address. -/
theorem admittedGeneratedNumericOperationTable_executeTargetResult_exact
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (world : World) (input : CheckedDocument model)
    (evaluation : GeneratedNumericComputationEvaluation)
    (executed : admission.evaluate (input.indexedScalarComputationContext world) =
      .ok evaluation) :
    admission.executeTargetResult world input = .ok {
      targetAddress := { field := computation.targetField, path := [] }
      targetCheck := evaluation.completeNumericTarget admission.targetPolicy
      sourceState := input.numericTargetPlacementStateAt {
        field := computation.targetField, path := [] }
    } := by
  unfold AdmittedGeneratedNumericOperationTable.executeTargetResult
  rw [executed]
  rfl

/-- Caller-read addressed execution always keeps the generated target identity and immutable source placement, independently of which prepared source cells drive selection or operation evaluation. -/
theorem admittedGeneratedNumericOperationTable_executeAddressedTargetResultWithRead_source_exact
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (world : World) (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (result : GeneratedNumericComputationTargetResult)
    (executed : admission.executeAddressedTargetResultWithRead world input read =
      .ok result) :
    result.targetAddress = { field := computation.targetField, path := [] } ∧
      result.sourceState = input.numericTargetPlacementStateAt
        { field := computation.targetField, path := [] } := by
  unfold AdmittedGeneratedNumericOperationTable.executeAddressedTargetResultWithRead at executed
  simp only [Bind.bind, Except.bind] at executed
  split at executed
  · contradiction
  · cases executed
    exact ⟨rfl, rfl⟩

/-- Supported generated target completion narrows without changing target identity, outcome, or immutable source placement. -/
@[simp] theorem generatedNumericComputationTargetResult_toSourceOutcome_supported
    (target : CellAddr) (outcome : NumericTargetOutcome)
    (source : NumericTargetState) :
    (GeneratedNumericComputationTargetResult.mk target (.supported outcome)
      source).toSourceOutcome = .ok {
        targetField := target
        outcome
        source
      } := by
  rfl

/-- Unsupported generated target completion cannot enter a public Number result. -/
@[simp] theorem generatedNumericComputationTargetResult_toSourceOutcome_unsupported
    (target : CellAddr) (cause : NumericTargetCheckFault)
    (source : NumericTargetState) :
    (GeneratedNumericComputationTargetResult.mk target (.unsupported cause)
      source).toSourceOutcome = .error cause := by
  rfl

/-- Generated public-result construction delegates exactly to the established Number result projection after the target result has narrowed successfully. -/
theorem admittedGeneratedNumericOperationTable_executeResult_exact
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (world : World) (input : CheckedDocument model)
    (payloadAt : CellAddr → Payload)
    (supplied : List (ComputationFormalMessage Payload))
    (completed : GeneratedNumericComputationTargetResult)
    (sourced : SourcedNumericTargetOutcome CellAddr)
    (executed : admission.executeTargetResult world input = .ok completed)
    (supported : completed.toSourceOutcome = .ok sourced) :
    admission.executeResult world input payloadAt supplied = .ok
      (NumericComputationRunView.fromSourceOutcomesWithMessages
        MessagePointer.ofCellAddr payloadAt supplied [sourced]) := by
  unfold AdmittedGeneratedNumericOperationTable.executeResult
  rw [executed]
  simp only [Except.mapError, Bind.bind, Except.bind]
  rw [supported]
  rfl

/-- Static generated-table rejection stops the bounded applied-validation route before execution, destination application, or later validation can contribute an outcome. -/
theorem generatedNumericAppliedValidation_admissionError
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (executionWorld validationWorld : World)
    (source destination : CheckedDocument model)
    (payloadAt : CellAddr → Payload)
    (supplied : List (ComputationFormalMessage Payload))
    (cause : GeneratedComputationValidationError)
    (rejected : admitGeneratedNumericOperationTable model computation (some validationWorld) =
      .error cause) :
    computation.executeNumericAppliedValidation executionWorld validationWorld
      source destination payloadAt supplied =
        .error (.admission cause) := by
  unfold GeneratedComputationTable.executeNumericAppliedValidation
  rw [rejected]
  rfl

/-- Generated whole-call composition preserves the exact-address public result and the admitted plan's eager raw findings on success. -/
theorem generatedNumericOperationTable_executeResultWithFormalInputs_exact
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (world : World) (input : CheckedDocument model)
    (inputPlan : CheckedComputationFormalInputPlan model)
    (prepared : ComputationFormalInputPreparation model)
    (numeric : NumericComputationRunView
      (ComputationFormalMessage Unit) CellAddr)
    (admitted : admitGeneratedNumericOperationTable model computation (some world) =
      .ok admission)
    (planned : admission.formalInputPlan = .ok inputPlan)
    (preparation : inputPlan.prepare input = .ok prepared)
    (executed : admission.executeAddressedResultWithRead world input
      prepared.preliminary.readComputation (fun _ => ()) [] = .ok numeric)
    (assembled : ComputationFormalInputFinding.checkAssembly prepared.formalErrorsInOperands = .ok ()) :
    computation.executeNumericResultWithFormalInputs world input =
      .ok (NumericComputationFormalInputRunView.of numeric
        prepared.formalErrorsInOperands) := by
  rw [GeneratedComputationTable.executeNumericResultWithFormalInputs, admitted]
  simp only [Except.mapError, Bind.bind, Except.bind]
  rw [planned]
  simp only [preparation]
  rw [executed]
  simp [ComputationFormalInputFinding.assembleResult, assembled, bind, Except.bind, pure, Except.pure]

/-- After generated preparation succeeds, any subsequent execution failure retains the exact eager raw findings beside the unchanged failure. -/
theorem generatedNumericOperationTable_executeResultWithFormalInputs_failure_exact
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (world : World) (input : CheckedDocument model)
    (inputPlan : CheckedComputationFormalInputPlan model)
    (prepared : ComputationFormalInputPreparation model)
    (fault : GeneratedNumericComputationRunResultError)
    (admitted : admitGeneratedNumericOperationTable model computation (some world) =
      .ok admission)
    (planned : admission.formalInputPlan = .ok inputPlan)
    (preparation : inputPlan.prepare input = .ok prepared)
    (executed : admission.executeAddressedResultWithRead world input
      prepared.preliminary.readComputation (fun _ => ()) [] = .error fault) :
    computation.executeNumericResultWithFormalInputs world input =
      .error (.execution prepared.formalErrorsInOperands fault) := by
  rw [GeneratedComputationTable.executeNumericResultWithFormalInputs, admitted]
  simp only [Except.mapError, Bind.bind, Except.bind]
  rw [planned]
  simp only [preparation]
  rw [executed]

/-- Successful application and later validation cannot alter the prepared execution result or its eager finding inventory. -/
theorem generatedNumericFormalInputAppliedValidation_success_result_exact
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (admission : AdmittedGeneratedNumericOperationTable model computation)
    (executionWorld validationWorld : World)
    (source destination : CheckedDocument model)
    (inputPlan : CheckedComputationFormalInputPlan model)
    (prepared : ComputationFormalInputPreparation model)
    (numeric : NumericComputationRunView
      (ComputationFormalMessage Unit) CellAddr)
    (view : GeneratedComputationTable.FormalInputAppliedValidationView model)
    (admitted : admitGeneratedNumericOperationTable model computation (some validationWorld) =
      .ok admission)
    (planned : admission.formalInputPlan = .ok inputPlan)
    (preparation : inputPlan.prepare source = .ok prepared)
    (executed : admission.executeAddressedResultWithRead executionWorld source
      prepared.preliminary.readComputation (fun _ => ()) [] = .ok numeric)
    (completed : computation.executeNumericFormalInputAppliedValidation
      executionWorld validationWorld source destination = .ok view) :
    view.result = NumericComputationFormalInputRunView.of numeric
      prepared.formalErrorsInOperands := by
  unfold GeneratedComputationTable.executeNumericFormalInputAppliedValidation at completed
  rw [admitted] at completed
  simp only [Except.mapError, Bind.bind, Except.bind] at completed
  rw [planned] at completed
  simp only [preparation] at completed
  rw [executed] at completed
  simp only [] at completed
  split at completed
  · simp_all
  · cases completed
    rfl

/-- The generated numeric table inventory is exactly the validated declarations in its common-expanded operand scope. -/
theorem generatedNumericOperationTable_fieldDependencies_exact
    (computation : GeneratedComputationTable
      (CheckedNumericComputationOperation model) (CheckedComputationCondition model))
    (field : FieldId) :
    field ∈ computation.fieldDependencies ↔
      ∃ declaration ∈ model.fields,
        declaration.id = field ∧
          computation.operandField declaration.id = true := by
  rw [GeneratedComputationTable.fieldDependencies, List.mem_map]
  constructor
  · rintro ⟨declaration, member, equality⟩
    rw [List.mem_filter] at member
    exact ⟨declaration, member.1, equality, member.2⟩
  · rintro ⟨declaration, member, equality, referenced⟩
    exact ⟨declaration, by simpa using And.intro member referenced, equality⟩

/-- The generated-validation twin preserves the checked String-length source exactly instead of reconstructing scale-erasing flat syntax. -/
theorem numericComputationAtom_stringLength_toValidationAtom
    (model : FlatModel) (source : FlatStringField) :
    CheckedNumericComputationAtom.toValidationAtom (model := model)
        (.numeric (.stringLength source)) =
      .ok (.ordinary (.stringLength source)) := by
  rfl

/-- The generated-validation twin preserves the checked String range atom exactly instead of reconstructing surface syntax. -/
theorem numericComputationAtom_stringRange_toValidationAtom
    (model : FlatModel) (source : FlatStringField) (start finish : Nat) :
    CheckedNumericComputationAtom.toValidationAtom (model := model)
        (.numeric (.stringRange source start finish)) =
      .ok (.ordinary (.stringRange source start finish)) := by
  rfl

/-- The generated-validation twin preserves the checked Enumeration/category conversion source and derived scale exactly. -/
theorem numericComputationAtom_fieldValueAsNumber_toValidationAtom
    (model : FlatModel) (source : ResolvedFieldValueAsNumberSource) :
    CheckedNumericComputationAtom.toValidationAtom (model := model)
        (.numeric (.fieldValueAsNumber source)) =
      .ok (.ordinary (.fieldValueAsNumber source)) := by
  rfl

/-- Generated validation preserves the selected concrete profile and both checked temporal operands of a calendar-day difference exactly. -/
theorem numericComputationAtom_dayDifference_toValidationAtom
    (model : FlatModel) (profile : ModelZone.ConcreteProfile)
    (left right : ResolvedDateDifferenceOperand FlatTemporalField true) :
    CheckedNumericComputationAtom.toValidationAtom (model := model)
        (.numeric (.dayDifference profile left right)) =
      .ok (.ordinary (.dayDifference profile left right)) := by
  rfl

/-- Generated validation preserves the exact sub-day unit and both checked field/`Now` operands. -/
theorem numericComputationAtom_dateTimeDifference_toValidationAtom
    (model : FlatModel) (unit : DateTimeSubdayUnit)
    (left right : FlatTemporalOperand) :
    CheckedNumericComputationAtom.toValidationAtom (model := model)
        (.numeric (.dateTimeDifference unit left right)) =
      .ok (.ordinary (.dateTimeDifference unit left right)) := by
  rfl

/-- A checked entity-list aggregate narrows to the existing validation atom exactly when every source is direct. -/
theorem checkedNumericComputationAtom_directAggregate_toValidationAtom
    (source : CheckedNumberEntitySource model) (op : NumericAggregateOp)
    (direct : ResolvedNumericAggregateFields)
    (narrowed : source.directAggregateFields? = some direct) :
    CheckedNumericComputationAtom.toValidationAtom
        (.numeric (.aggregate op source)) =
      .ok (.ordinary (.aggregate op direct)) := by
  simp [CheckedNumericComputationAtom.toValidationAtom, narrowed]
  rfl

/-- A repeatable entity-list aggregate retains its complete checked source for addressed generated validation. -/
theorem checkedNumericComputationAtom_repeatableAggregate_preservedForGeneratedValidation
    (source : CheckedNumberEntitySource model) (op : NumericAggregateOp)
    (repeatable : source.directAggregateFields? = none) :
    CheckedNumericComputationAtom.toValidationAtom
        (.numeric (.aggregate op source)) =
      .ok (.aggregate op source) := by
  simp [CheckedNumericComputationAtom.toValidationAtom, repeatable]
  rfl

/-- Generated validation retains a value count's authored constant and complete checked entity-list source without flattening filter provenance. -/
theorem checkedNumericComputationAtom_valueCount_preservedForGeneratedValidation
    (source : CheckedNumberEntitySource model) (expected : Rat) :
    CheckedNumericComputationAtom.toValidationAtom
        (.valueCount expected source) =
      .ok (.valueCount expected source) := by
  rfl

/-- Generated validation retains a token count's literal, every Enumeration-domain certificate, selected fields, and filter dependencies as one checked source. -/
theorem checkedNumericComputationAtom_tokenValueCount_preservedForGeneratedValidation
    (source : CheckedTokenValueCountSource model) :
    CheckedNumericComputationAtom.toValidationAtom
        (.tokenValueCount source) =
      .ok (.tokenValueCount source) := by
  rfl

/-- Generated validation retains the Boolean constant, mixed Boolean/Confirm kind certificate, and complete direct source exactly. -/
theorem checkedNumericComputationAtom_booleanValueCount_preservedForGeneratedValidation
    (source : CheckedBooleanValueCountSource model) :
    CheckedNumericComputationAtom.toValidationAtom
        (.booleanValueCount source) =
      .ok (.booleanValueCount source) := by
  rfl

/-- A checked `SumOfProducts` atom retains its row-paired source for addressed generated validation. -/
theorem checkedNumericComputationAtom_product_preservedForGeneratedValidation
    (source : CheckedNumericProductAggregate model) :
    CheckedNumericComputationAtom.toValidationAtom
        (.sumOfProducts source) =
      .ok (.sumOfProducts source) := by
  rfl

/-- Every direct or nested reference to the computed target is rejected before guard lowering can produce a phase-specific condition. -/
theorem generatedComputationGuard_targetSelfReference_rejected
    (condition : ComputationCondition) (model : FlatModel)
    (target : FieldId) (position : GeneratedComputationGuardPosition)
    (references : condition.referencesField target = true) :
    condition.lowerForGeneratedValidation model target position =
      .error (.targetSelfReference position) := by
  simp [ComputationCondition.lowerForGeneratedValidation, references]
  rfl

/-- Without a common precondition, a holding first guard delegates to the existing first-match selector and leaves every later row irrelevant. -/
theorem guardedGeneratedComputation_firstHolds_selects
    (alternatives : GuardedGeneratedComputationAlternatives Operation)
    (context : ScalarComputationContext)
    (holds : alternatives.first.precondition.eval context = .holds) :
    GuardedGeneratedComputationAlternatives.selectFirst alternatives none context =
      .selected alternatives.first.operation := by
  simp [GuardedGeneratedComputationAlternatives.selectFirst,
    GuardedGeneratedComputationAlternatives.declaredAlternatives,
    GeneratedComputationAlternative.toComputationAlternative,
    ComputationAlternative.expandCommonPrecondition,
    ComputationAlternative.selectFirst_cons, holds]

/-- A holding common precondition preserves the ordinary first-holding-row selection for the checked guarded fragment. -/
theorem guardedGeneratedComputation_holdingCommon_firstHolds_selects
    (alternatives : GuardedGeneratedComputationAlternatives Operation)
    (context : ScalarComputationContext) (common : ComputationCondition)
    (commonHolds : common.eval context = .holds)
    (firstHolds : alternatives.first.precondition.eval context = .holds) :
    GuardedGeneratedComputationAlternatives.selectFirst alternatives
      (some common) context =
      .selected alternatives.first.operation := by
  simp [GuardedGeneratedComputationAlternatives.selectFirst,
    GuardedGeneratedComputationAlternatives.declaredAlternatives,
    GeneratedComputationAlternative.toComputationAlternative,
    ComputationAlternative.expandCommonPrecondition, ComputationCondition.withCommon, ComputationConditionOf.withCommon,
    ComputationAlternative.selectFirst_cons, ComputationCondition.eval_and,
    commonHolds, firstHolds]

/-- A singleton with no authored guard and no common precondition selects directly without inventing an always-true condition. -/
theorem singleGeneratedComputation_unconditional_selects
    (alternative : SingleGeneratedComputationAlternative Operation)
    (context : ScalarComputationContext)
    (unconditional : alternative.precondition = none) :
    SingleGeneratedComputationAlternative.selectFirst alternative none context =
      .selected alternative.operation := by
  simp [SingleGeneratedComputationAlternative.selectFirst, unconditional,
    ComputationAlternative.expandCommonPrecondition,
    ComputationAlternative.selectFirst_cons]

/-- A holding common precondition is the sole runtime guard for an otherwise-unconditional singleton. -/
theorem singleGeneratedComputation_holdingCommon_selects
    (alternative : SingleGeneratedComputationAlternative Operation)
    (context : ScalarComputationContext) (common : ComputationCondition)
    (unconditional : alternative.precondition = none)
    (commonHolds : common.eval context = .holds) :
  SingleGeneratedComputationAlternative.selectFirst alternative
      (some common) context =
      .selected alternative.operation := by
  simp [SingleGeneratedComputationAlternative.selectFirst, unconditional,
    ComputationAlternative.expandCommonPrecondition, ComputationCondition.withCommon, ComputationConditionOf.withCommon,
    ComputationAlternative.selectFirst_cons, commonHolds]

/-- The minimum two-branch table is a left-to-right disjunction below the target-filled gate; no first-match decision occurs in this desugaring. -/
theorem minimumGuardedGeneratedNumberCondition_exact
    (target : FlatNumberField)
    (firstMismatch secondMismatch : FlatCondition) :
    generatedNumberCondition target none firstMismatch [secondMismatch] =
      .and (FlatCondition.fieldFilled (.number target))
        (.or firstMismatch secondMismatch) := by
  rfl

/-- A present common validation guard sits once outside any already-built alternative body and inside the target-filled gate. -/
theorem generatedConditionWithGate_withCommon_exact
    (gate common alternatives : ConditionTree Leaf) :
    generatedConditionWithGate gate (some common) alternatives =
      .and gate (.and common alternatives) := by
  rfl

/-- Appending a mismatch branch extends the source-shaped left fold at the right without reordering or dropping an earlier branch. -/
theorem disjoinGeneratedNumberMismatches_append
    (first : FlatCondition) (remaining : List FlatCondition)
    (last : FlatCondition) :
    disjoinGeneratedNumberMismatches first (remaining ++ [last]) =
      .or (disjoinGeneratedNumberMismatches first remaining) last := by
  simp [disjoinGeneratedNumberMismatches, List.foldl_append]

/-- The guarded source representation exposes every alternative in declaration order. -/
theorem guardedGeneratedComputation_declaredOperations_exact
    (alternatives : GuardedGeneratedComputationAlternatives Operation) :
    alternatives.declaredAlternatives.map (fun alternative => alternative.operation) =
      alternatives.first.operation :: alternatives.second.operation ::
        alternatives.remaining.map (fun alternative => alternative.operation) := by
  simp [GuardedGeneratedComputationAlternatives.declaredAlternatives]

/-- Omitted tolerance metadata produces the source-level strict mismatch branch. -/
theorem generatedLiteralNumberMismatch_withoutTolerance
    (target : FlatNumberField) (guard : FlatCondition) (operation : Rat) :
    generatedLiteralNumberMismatch target guard operation none =
      .and guard
        (FlatCondition.compare (.number (.ordinary .notEqual) target operation)) := by
  rfl

/-- Present tolerance metadata produces that alternative's source-level tolerance branch. -/
theorem generatedLiteralNumberMismatch_withTolerance
    (target : FlatNumberField) (guard : FlatCondition) (operation : Rat)
    (range : NumericToleranceRange) :
    generatedLiteralNumberMismatch target guard operation (some range) =
      .and guard
        (FlatCondition.compare (.number (.tolerance range) target operation)) := by
  rfl

/-- Tolerance metadata is validation-only and erases from every alternative before first-match computation selection. -/
theorem generatedComputationAlternative_tolerance_selectionIrrelevant
    (alternative : GeneratedComputationAlternative Operation)
    (tolerance : Option NumericToleranceRange) :
    ({ alternative with tolerance := tolerance }).toComputationAlternative =
      alternative.toComputationAlternative := by
  rfl

/-- Singleton tolerance metadata is likewise invisible to its computation selector. -/
theorem singleGeneratedComputation_tolerance_selectionIrrelevant
    (alternative : SingleGeneratedComputationAlternative Operation)
    (tolerance : Option NumericToleranceRange)
    (common : Option ComputationCondition)
    (context : ScalarComputationContext) :
    SingleGeneratedComputationAlternative.selectFirst
        { alternative with tolerance := tolerance } common context =
      SingleGeneratedComputationAlternative.selectFirst alternative common context := by
  rfl

/-- An empty target suppresses the complete generated mismatch table, independently of the target-instance content bit. -/
theorem generatedNumberCondition_emptyTarget_notFired
    (target : FlatNumberField)
    (commonGuard : Option FlatCondition)
    (firstMismatch : FlatCondition) (remainingMismatches : List FlatCondition)
    (context : FlatContext) (targetHasContent : Bool)
    (empty : (FlatField.number target).observeValidation context = .empty) :
    (generatedNumberCondition target commonGuard
      firstMismatch remainingMismatches).evalFull
        context targetHasContent = .notFired := by
  cases targetHasContent <;>
    simp [generatedNumberCondition,
      generatedConditionWithGate,
      FlatCondition.evalFull, FlatCondition.canFireOnEmpty,
      FlatCondition.evalSelected, FlatField.evalFilled, empty]

/-- Generated mismatch construction preserves the already-checked expression exactly, fixes the stored target on the left, and carries warning suppression only as static comparison metadata. -/
theorem generatedNumericOperationMismatch_preservesBoundary
    (operation : NumericComputationOperation model)
    (expression : AuthoredNumericExpr (OrderedNumericValidationAtom model))
    (tolerance : Option NumericToleranceRange) :
    let comparison :=
      generatedNumericOperationMismatch operation expression tolerance
    comparison.left = .atom (.ordinary (.field operation.target)) ∧
      comparison.right = expression ∧
      comparison.suppressExactScaleWarning = operation.suppressExactScaleWarning := by
  cases tolerance <;> simp [generatedNumericOperationMismatch]

end A12Kernel
