module

public import A12Kernel.Semantics.CustomFieldType
public meta import A12Kernel.Semantics.CustomFieldType

@[expose] public section

/-! # A12Kernel.Conformance.CustomFieldType — registered validator observation locks -/

namespace A12Kernel.Conformance.CustomFieldType

open A12Kernel

private def rejection (code : String := "PROJECT_CODE_INVALID") :
    RegisteredCustomRejection where
  projectCode := code
  messageTemplate := some "Invalid $<fieldName>$"

private def declaration (minimum maximum : Option Nat) :
    CustomFieldTypeDeclaration where
  name := "ProjectCode"
  minLength := minimum
  maxLength := maximum

private def expectedContext (locale : String) (minimum maximum : Nat) :
    CustomFieldValidationContext where
  locale := locale
  minLength := some minimum
  maxLength := some maximum
  isDisplayValue := false

private def validatorExpecting (expected : CustomFieldValidationContext) :
    RegisteredCustomFieldValidator := fun value actual =>
  if actual == expected then
    if value == "ok" then none else some rejection
  else
    some (rejection "WRONG_CONTEXT")

private def validatorAccepting (expected : String) :
    RegisteredCustomFieldValidator := fun value _ =>
  if value == expected then none else some rejection

private def worldWith (validator : RegisteredCustomFieldValidator) : World where
  now := { epochMillis := 0 }
  customFieldValidator? := fun name =>
    if name == "ProjectCode" then some validator else none

private def causeOf (world : World) (decl : CustomFieldTypeDeclaration)
    (locale : String) (relevant : Bool) (raw : RawCell String) :
    Option FormalCause :=
  match elaborateCustomFieldType world decl with
  | .error _ => none
  | .ok checked =>
      (checked.checkRelevantRaw locale relevant raw).bind
        (fun cell => cell.findings.head?)

private def phasePair (world : World) (decl : CustomFieldTypeDeclaration)
    (locale value : String) : Option (CellObservation String × CellObservation String) :=
  match elaborateCustomFieldType world decl with
  | .error _ => none
  | .ok checked =>
      (checked.checkRelevantRaw locale true (.parsed value)).map
        (fun cell => (observeCell .validation cell, observeCell .computation cell))

private def unavailablePair (code : String) :
    Option (CellObservation String × CellObservation String) :=
  some (.unknown (.registeredCustomValidation (rejection code)),
    .poison (.registeredCustomValidation (rejection code)))

/- Unmeasured on 31.1.1. The code `testIDNummer` is an ordinary rejection: for a plain value and a CRLF-collapsing one it is unavailable in both phases, and its result equals the ordinary-code twin's with only the code differing. -/
example : ["testIDNummer", "PROJECT_CODE_INVALID"].all (fun code =>
    ["ABCD", "A\r\r\nB"].all (fun value =>
      phasePair (worldWith (fun _ _ => some (rejection code)))
        (declaration none none) "en_US" value == unavailablePair code)) = true := by
  native_decide

private def reservedChecked : CheckedCustomFieldType := {
  declaration := declaration none none
  validator := fun _ _ => some (rejection "testIDNummer") }

/- Unmeasured on 31.1.1. The checked cell of a `testIDNummer` rejection keeps no parsed value and carries the one registered finding, as an ordinary code does. -/
example : reservedChecked.checkRelevantRaw "en_US" true (.parsed "A\r\nB") = some {
    rawPresent := true, parsed := none,
    findings := [.registeredCustomValidation (rejection "testIDNummer")] } := by
  native_decide

example : [RawCell.empty, .presentEmpty, .parsed ""].map
    (reservedChecked.checkRelevantRaw "en_US" true) = [
      some { rawPresent := false, parsed := none, findings := [] },
      some { rawPresent := true, parsed := none, findings := [] },
      some { rawPresent := true, parsed := none, findings := [] }] ∧
    reservedChecked.checkRelevantRaw "en_US" true (.rejected .malformed) =
      some { rawPresent := true, parsed := none, findings := [.malformed] } ∧
    reservedChecked.checkRelevantRaw "en_US" false (.parsed "ABCD") = none := by
  native_decide

/- Authored and defaulted bounds, locale, and stored-value mode reach the registered validator exactly. -/
example :
    causeOf (worldWith (validatorExpecting (expectedContext "de_DE" 3 5)))
      (declaration (some 3) (some 5)) "de_DE" true (.parsed "bad") =
      some (.registeredCustomValidation rejection) := by
  native_decide

example :
    causeOf (worldWith (validatorExpecting (expectedContext "en_US" 1 999)))
      (declaration none none) "en_US" true (.parsed "bad") =
      some (.registeredCustomValidation rejection) := by
  native_decide

/- Empty and nonrelevant cells are excluded before validator sampling. -/
example :
    causeOf (worldWith (validatorExpecting (expectedContext "de_DE" 3 5)))
      (declaration (some 3) (some 5)) "de_DE" true .empty = none := by
  native_decide

example :
    (match elaborateCustomFieldType
      (worldWith (validatorExpecting (expectedContext "de_DE" 3 5)))
      (declaration (some 3) (some 5)) with
    | .ok checked =>
        (checked.checkRelevantRaw "de_DE" false (.parsed "bad")).isNone
    | .error _ => false) = true := by
  native_decide

/- Accepted input stays clean; a preceding parser rejection wins without reinterpretation. -/
example :
    causeOf (worldWith (validatorExpecting (expectedContext "de_DE" 3 5)))
      (declaration (some 3) (some 5)) "de_DE" true (.parsed "ok") = none := by
  native_decide

example :
    causeOf (worldWith (validatorExpecting (expectedContext "de_DE" 3 5)))
      (declaration (some 3) (some 5)) "de_DE" true (.rejected .malformed) =
      some .malformed := by
  native_decide

/- One returned checked cell supplies the exact project rejection to both phases. -/
example :
    phasePair (worldWith (validatorExpecting (expectedContext "de_DE" 3 5)))
      (declaration (some 3) (some 5)) "de_DE" "bad" =
      some (.unknown (.registeredCustomValidation rejection),
        .poison (.registeredCustomValidation rejection)) := by
  native_decide

example :
    phasePair (worldWith (validatorAccepting "A\r\nB"))
      (declaration none none) "en_US" "A\r\nB" =
      some (.value "A\nB", .value "A\nB") ∧
    phasePair (worldWith (validatorAccepting "A\r\nB"))
      (declaration none none) "en_US" "A\nB" =
      some (.unknown (.registeredCustomValidation rejection),
        .poison (.registeredCustomValidation rejection)) ∧
    phasePair (worldWith (validatorAccepting "A\nB"))
      (declaration none none) "en_US" "A\r\nB" =
      some (.unknown (.registeredCustomValidation rejection),
        .poison (.registeredCustomValidation rejection)) ∧
    phasePair (worldWith (validatorAccepting "A\nB"))
      (declaration none none) "en_US" "A\nB" =
      some (.value "A\nB", .value "A\nB") := by
  native_decide

example :
    phasePair (worldWith (fun _ _ => none))
      (declaration none none) "en_US" "A\r\nB" =
      some (.value "A\nB", .value "A\nB") ∧
    phasePair (worldWith (fun _ _ => none))
      (declaration none none) "en_US" "A\nB" =
      some (.value "A\nB", .value "A\nB") ∧
    phasePair (worldWith (fun _ _ => none))
      (declaration none none) "en_US" "A\rB" =
      some (.value "A\rB", .value "A\rB") ∧
    phasePair (worldWith (fun _ _ => none))
      (declaration none none) "en_US" "A\r\r\nB" =
      some (.value "A\r\nB", .value "A\r\nB") ∧
    phasePair (worldWith (fun _ _ => some rejection))
      (declaration none none) "en_US" "" =
      some (.empty, .empty) := by
  native_decide

/- A missing registered name is a checked-construction failure, not acceptance or generic rejection. -/
example :
    (match elaborateCustomFieldType { now := { epochMillis := 0 } }
      (declaration none none) with
    | .error (.missingValidator "ProjectCode") => true
    | _ => false) = true := by
  native_decide

end A12Kernel.Conformance.CustomFieldType
