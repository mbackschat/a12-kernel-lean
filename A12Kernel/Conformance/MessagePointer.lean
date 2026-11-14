module

public import A12Kernel.Semantics.MessagePointer
public meta import A12Kernel.Semantics.MessagePointer
public import A12Kernel.Semantics.ValidationRule
public meta import A12Kernel.Semantics.ValidationRule
public import A12Kernel.Semantics.CustomFieldFormalMessage
public meta import A12Kernel.Semantics.CustomFieldFormalMessage
public import A12Kernel.Semantics.CustomCondition
public meta import A12Kernel.Semantics.CustomCondition

@[expose] public section

/-! # Shared formal-message pointer locks -/

namespace A12Kernel.Conformance.MessagePointer

open A12Kernel

private def address : CellAddr :=
  { field := 7, path := [2, 4] }

private def partialPointer : A12Kernel.MessagePointer :=
  { field := 7, coordinates := [.unknown, .concrete 4] }

/- Exact field-instance addresses embed losslessly into the shared message-pointer domain. -/
example :
    (A12Kernel.MessagePointer.ofCellAddr address).toCellAddr? = some address := by
  native_decide

/- Validation and registered-field formal messages retain the same shared pointer, including partial coordinates. -/
example :
    let validation : FlatRuleMessage := {
      errorAddress := partialPointer
      errorCode := "VALIDATION"
      severity := .error
      messageType := .value
      text := { text := "validation" }
    }
    let customField : CustomFieldFormalMessage := {
      errorAddress := partialPointer
      errorCode := "CUSTOM"
      severity := .error
      messageType := .value
      text := { text := "custom" }
    }
    validation.errorAddress = customField.errorAddress := by
  native_decide

/- Custom-condition invocation fixes its error channel to the shared pointer instead of allowing an unrelated shape. -/
example :
    let invocation : CustomConditionInvocation Bool Unit Unit := {
      data := true
      relevance := .all
      formallyIncorrect := ()
      errorPointer := partialPointer
    }
    invocation.errorPointer = partialPointer := by
  native_decide

/- Wildcard and unknown coordinates remain distinct values and neither masquerades as an exact field instance. -/
example :
    let wildcard : A12Kernel.MessagePointer :=
      { field := 7, coordinates := [.wildcard, .concrete 4] }
    let unknown : A12Kernel.MessagePointer :=
      { field := 7, coordinates := [.unknown, .concrete 4] }
    wildcard != unknown ∧
      wildcard.toCellAddr? = none ∧
      unknown.toCellAddr? = none := by
  native_decide

private def rule : ResolvedRule Unit := {
  condition := (), errorEntity := .field 7, errorCode := "JOIN", severity := .warning,
  messagePlan := { parts := [.text "unmatched"] }
}

example : (rule.emitAtCoordinates [.concrete 2, .unknown] (.fired .omission)).message? =
    some {
      errorAddress := { entity := .field 7, coordinates := [.concrete 2, .unknown] }
      errorCode := "JOIN", severity := .warning, messageType := .omission,
      text := { text := "unmatched" } } := by native_decide

example : rule.emitAtCoordinates [.unknown] .unknown = .unknown ∧
    rule.emitAtCoordinates [.unknown] .notFired = .notFired ∧
    rule.emitAtCoordinates [.concrete 2, .concrete 4] (.fired .value) =
      rule.emitAt [2, 4] (.fired .value) := by native_decide

end A12Kernel.Conformance.MessagePointer
