module

public import A12Kernel.Elaboration.NumericSource
import all A12Kernel.Elaboration.NumericSource

@[expose] public section

namespace A12Kernel

/-- A diagnostic at this boundary identifies the conversion refusal or the token-less entry's internal error
exactly, so unsupported projections and category failures cannot inherit either. -/
theorem fieldValueAsNumberSource_diagnostic_iff
    (error : FieldValueAsNumberSourceError) (diagnostic : KernelStaticDiagnostic) :
    error.diagnostic? = some diagnostic ↔
      (error = .notConvertible ∧ diagnostic = .noConvertInNumber) ∨
        (error = .tokenlessEntry ∧ diagnostic = .internalError) := by
  cases error <;> simp [FieldValueAsNumberSourceError.diagnostic?, eq_comm]

end A12Kernel
