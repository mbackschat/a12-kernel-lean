module

public import A12Kernel.Reference.Dm.ModelComputation
public meta import A12Kernel.Reference.Dm.ModelComputation
public import A12Kernel.Reference.Dm.EntryFrameFixture
public meta import A12Kernel.Reference.Dm.EntryFrameFixture

@[expose] public section

namespace A12Kernel.Dm.DeclarationAdmissionLocks

open Lean

private def input (name : String) (code : Option Json) : Json :=
  checkedEntryFrame <| Json.mkObj [("content", Json.mkObj [
    ("modelRoot", Json.mkObj [("rootGroups", toJson #[Json.mkObj [
      ("type", toJson "Group"), ("name", toJson "Form"),
      ("Group", Json.mkObj [("elements", toJson #[
        Json.mkObj [("type", toJson "Field"), ("name", toJson "Value"),
          ("Field", Json.mkObj [("fieldType", Json.mkObj [("type", toJson "StringType")])])],
        Json.mkObj [
        ("type", toJson "Rule"), ("name", toJson name),
        ("Rule", Json.mkObj ([("errorCondition", toJson "FieldFilled(Value)"),
          ("errorEntityRelPath", toJson "../Value")] ++
          code.toList.map (fun value => ("errorCode", value))))]])])]] )])])]

example : (readModel (input "Ordinary" (some (.str "CODE")))).isOk = true := by native_decide
example : (readModel (input "Ordinary" none)).isOk = false := by native_decide
example : (readModel (input "Ordinary" (some (.str "   ")))).isOk = false := by native_decide
example : (readModel (input "Ordinary" (some .null))).isOk = false := by native_decide
example : (readModel (input "1Rule" (some (.str "CODE")))).isOk = false := by native_decide
example : (readModel (input "Rule.Dot" (some (.str "CODE")))).isOk = false := by native_decide
example : (readModel (input "Vk_VkRule" (some (.str "CODE")))).isOk = false := by native_decide
example : ((readModel (input "Ordinary" (some (toJson (7 : Nat))))).toOption.bind
    (·.rules.head?)).map (·.errorCode) = some "7" := by native_decide

private def failure (name : String) (code : Option Json) : Option ModelReadFailure :=
  match readModelWithAdmission (input name code) with
  | .ok _ => none
  | .error error => some error

private def findings (name : String) (kinds : List DeclarationNotificationKind) : ModelReadFailure :=
  .declaration (.notifications (kinds.map fun kind => { declaration := ["Form", name], kind }))

/- An absent or `null` code is a member the Kernel reads without a default, so it leaves no model, a read
   failure before any class is drawn; kernel 30.8.1 drew `MVK_ERROR_CODE_MISSING` and the empty-code
   sentence for the absent member and the unreadable class for `null`. Locked: a12-dmkits
   RuleCodeAndSeverityLawsTest at 1124b523f, kernel 31.1.1. -/
example : (match failure "Ordinary" none with | some (.input _) => true | _ => false) = true := by native_decide
example : (match failure "Ordinary" (some .null) with | some (.input _) => true | _ => false) = true := by
  native_decide
example : failure "Ordinary" (some (.str "")) =
    some (findings "Ordinary" [.missingCode, .emptyCode]) := by native_decide
example : failure "Ordinary" (some (.str "   ")) =
    some (findings "Ordinary" [.missingCode]) := by native_decide
example : failure "Ordinary" (some (.str "\u000b")) =
    some (findings "Ordinary" [.missingCode]) := by native_decide
example : failure "Ordinary" (some (.str "\u00a0")) =
    some (findings "Ordinary" [.codeContent]) := by native_decide
example : failure "Ordinary" (some (.str "A-B")) =
    some (findings "Ordinary" [.codeContent]) := by native_decide
example : failure "Ordinary" (some (.str " Ä_1 B ")) = none := by native_decide
example : failure "xmlRule" (some (.str "CODE")) = none := by native_decide
example : failure "1Rule" (some (.str "CODE")) = some (findings "1Rule" [.nameContent]) := by native_decide
example : failure "Rule.Dot" (some (.str "CODE")) = some (findings "Rule.Dot" [.nameContent]) := by native_decide
example : failure "_Rule" (some (.str "CODE")) = some (findings "_Rule" [.nameContent]) := by native_decide
example : failure "Vk_VkRule" (some (.str "")) =
    some (findings "Vk_VkRule" [.reservedName, .missingCode, .emptyCode]) := by native_decide
example : failure "Bad.Name" (some (.str "")) =
    some (findings "Bad.Name" [.nameContent, .missingCode, .emptyCode]) := by native_decide
example : failure "vk_vk.Bad" (some (.str "CODE")) =
    some (findings "vk_vk.Bad" [.nameContent]) := by native_decide
example : (match failure "Vk_VkRule" (some .null) with | some (.input _) => true | _ => false) = true := by
  native_decide
example : failure "Ordinary" (some (Json.mkObj [])) =
    some (.declaration (.unreadable ["Form", "Ordinary"] "errorCode")) := by native_decide

/- Both alphabets judge the value after Java's `trim`, which keeps an em space; a number written as
   the code is its text; a supplementary scalar draws the repertoire notification in place of every
   alphabet class (October 21 letter §2.5). -/
example :
    failure "Probe\t" (some (.str "\tC")) = none ∧
    failure "Probe\u2003" (some (.str "C")) = some (findings "Probe\u2003" [.nameContent]) ∧
    failure "Ordinary" (some (.str "C\u2003")) = some (findings "Ordinary" [.codeContent]) ∧
    failure "Probe😀" (some (.str "C😀")) = some (findings "Probe😀" [.supplementaryCharacter]) ∧
    failure "Ordinary" (some (toJson (-7 : Int))) = some (findings "Ordinary" [.codeContent]) := by
  native_decide

/- A blank rule name, the empty name included, is no declaration failure on kernel 31.1.1: the converter drops
   the rule and states one sentence at its group, which the model reader keeps as a refusal, so the rule
   draws no admission class and is not in the model. Kernel 30.8.1 built no model on it. Locked: a12-dmkits
   CheckerConverterSentenceAgreementTest at 1124b523f, kernel 31.1.1, rows `a rule named with a space`
   and `a rule with no name`; [the converter locks](ConverterSentenceLocks.lean) state the whole set. -/
example :
    (["", "\t", " ", "\u2003"].all fun name =>
      failure name (some (.str "")) = none ∧
      ((readModel (input name (some (.str "CODE")))).toOption.map fun model =>
        (model.rules.length, model.refusals)) = some (0, [(["Form"], "codeless:element-name-missing")])) = true := by
  native_decide

private def checkedRule (name code : String) : Option (Bool × Option DeclarationAdmissionFailure) := do
  let model ← (readModel (input "Ordinary" (some (.str "CODE")))).toOption
  let rule ← model.rules.head?
  match checkRule model .english { rule with name, errorCode := code } with
  | .ok _ => some (true, none)
  | .error error => some (false, error.declarationFailure?)

example : checkedRule "Ordinary" "CODE" = some (true, none) := by native_decide
example : checkedRule "vk_vkRule" "   " = some (false, some (.notifications [
    { declaration := ["Form", "vk_vkRule"], kind := .reservedName },
    { declaration := ["Form", "vk_vkRule"], kind := .missingCode }])) := by native_decide

private def computation (name : String) : Option (Bool × Option DeclarationAdmissionFailure) := do
  let model ← (readModel (input "Ordinary" (some (.str "CODE")))).toOption
  match lowerComputation model.flat .english {
      group := ["Form"], name, targetRelPath := "../Value", commonPrecondition := none,
      alternatives := [{ precondition := none, operation := "\"result\"" }], errorCodesToSuppress := [] } with
  | .ok _ => some (true, none)
  | .error error => some (false, error.declarationFailure?)

example : computation "Ordinary" = some (true, none) := by native_decide
example : computation "Vk_VkCalculation" = some (false, some (.notifications [
    { declaration := ["Form", "Vk_VkCalculation"], kind := .reservedName }])) := by native_decide

-- A computation's name meets the error-code content law as well as the name law (`cpn-dash`,
-- `cpn-umlaut`, `cpn-digit`); the code alphabet admits an umlaut and a digit but not a hyphen.
example : computation "Calc-x" = some (false, some (.notifications [
    { declaration := ["Form", "Calc-x"], kind := .nameContent },
    { declaration := ["Form", "Calc-x"], kind := .codeContent }])) := by native_decide

example : computation "Prem😀" = some (false, some (.notifications [
    { declaration := ["Form", "Prem😀"], kind := .supplementaryCharacter }])) ∧
    computation "Premium " = some (true, none) := by native_decide
example : computation "Calcä" = some (false, some (.notifications [
    { declaration := ["Form", "Calcä"], kind := .nameContent }])) := by native_decide
example : computation "1Calc" = some (false, some (.notifications [
    { declaration := ["Form", "1Calc"], kind := .nameContent }])) := by native_decide

example : (match ExecutableDeclaration.admitAll [
    { group := ["Form"], name := "vk_vkRule", kind := .rule (.text "") },
    { group := ["Form"], name := "Other", kind := .rule .unreadable }] with
      | .ok _ => none | .error error => some error) =
    some (.unreadable ["Form", "Other"] "errorCode") := by native_decide

example : DeclarationNotificationKind.nameContent.diagnostic? = none ∧
    DeclarationNotificationKind.missingCode.diagnostic? = some .errorCodeMissing := by native_decide

end A12Kernel.Dm.DeclarationAdmissionLocks
