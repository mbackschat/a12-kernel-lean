module

public import A12Kernel.Elaboration.AddressedDateFromDateTimeFormalInput
public import A12Kernel.Proofs.ComputationFormalInput
import all A12Kernel.Elaboration.AddressedDateFromDateTimeFormalInput
import all A12Kernel.Proofs.ComputationFormalInput
import all A12Kernel.Elaboration.AddressedDateFromDateTime
import all A12Kernel.Elaboration.TemporalComputationResult
import all A12Kernel.Elaboration.ComputationFormalInput

@[expose] public section

/-! # Addressed `DateFromDateTime` formal-input laws -/

namespace A12Kernel

/-- Successful whole-call composition executes through the exact prepared read and projects its eager inventory unchanged into the FullDate result. -/
theorem addressedDateFromDateTime_executeResultWithFormalInputs_exact
    (operation : CheckedAddressedDateFromDateTime model)
    (input : CheckedDocument model)
    (plan : CheckedComputationFormalInputPlan model)
    (prepared : ComputationFormalInputPreparation model)
    (outcomes : List AddressedDateFromDateTimeOutcome)
    (planned : operation.formalInputPlan = .ok plan)
    (preparation : plan.prepare input = .ok prepared)
    (executed : operation.executeWithRead input
      prepared.preliminary.readComputation = .ok outcomes)
    (assembled : ComputationFormalInputFinding.checkAssembly prepared.formalErrorsInOperands = .ok ()) :
    (operation.executeResultWithFormalInputs input).map
      (fun view => view.fullDate.formalErrorsInOperands) =
        .ok prepared.formalErrorsInOperands := by
  rw [CheckedAddressedDateFromDateTime.executeResultWithFormalInputs,
    planned]
  simp only [Except.mapError, bind, Except.bind, preparation]
  rw [CheckedAddressedDateFromDateTime.executeResultWithRead, executed]
  simp [ComputationFormalInputFinding.assembleResult, assembled, bind, Except.bind, pure, Except.pure, Except.map] <;> rfl

/-- A post-preparation addressed execution failure retains the exact eager inventory beside the unchanged existing fault. -/
theorem addressedDateFromDateTime_executeResultWithFormalInputs_failure_exact
    (operation : CheckedAddressedDateFromDateTime model)
    (input : CheckedDocument model)
    (plan : CheckedComputationFormalInputPlan model)
    (prepared : ComputationFormalInputPreparation model)
    (fault : AddressedDateFromDateTimeFault)
    (planned : operation.formalInputPlan = .ok plan)
    (preparation : plan.prepare input = .ok prepared)
    (executed : operation.executeResultWithRead input
      prepared.preliminary.readComputation
      prepared.formalErrorsInOperands = .error fault) :
    operation.executeResultWithFormalInputs input =
      .error (.execution prepared.formalErrorsInOperands fault) := by
  rw [CheckedAddressedDateFromDateTime.executeResultWithFormalInputs,
    planned]
  simp only [Except.mapError, bind, Except.bind, preparation, executed]
  rfl

end A12Kernel
