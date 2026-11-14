module

public import A12Kernel.Elaboration.StringPatternMessage
public meta import A12Kernel.Elaboration.StringPatternMessage
public import A12Kernel.Elaboration.ValidationMessageDiagnostic
public meta import A12Kernel.Elaboration.ValidationMessageDiagnostic

@[expose] public section

/-! # String-pattern producer conformance locks

The two admitted tokens in each condition language against stylized and actual names, the empty pairs
the producer skips, and the gates it shares with the rule producer. -/

namespace A12Kernel.Conformance.StringPatternMessage

open A12Kernel

private def stringPatternInputs : StringPatternMessageInputs where
  fieldName := "Code"
  fieldValue := "$field$"

private def english : StringPatternMessageTokens := { field := "field", fieldValue := "field.value" }

private def german : StringPatternMessageTokens := { field := "Feld", fieldValue := "Feld.Wert" }

private def stringPatternRender? (template : String) : Option ResolvedMessageText := do
  let checked ←
    (elaborateStringPatternMessageTemplate english template).toOption
  pure (checked.renderError stringPatternInputs).text

private def stringPatternTemplateErrorIn? (tokens : StringPatternMessageTokens) (template : String) :
    Option ValidationMessageTemplateError :=
  match elaborateStringPatternMessageTemplate tokens template with
  | .ok _ => none
  | .error error => some error

private def stringPatternTemplateError? (template : String) : Option ValidationMessageTemplateError :=
  stringPatternTemplateErrorIn? english template

example :
    stringPatternRender? "$field$" =
        some { text := "Code" } ∧
      stringPatternRender? "Value [$field.value$]" =
        some { text := "Value [$field$]" } := by
  native_decide

example :
    stringPatternTemplateError? "$Field$" =
        some (.invalidParameter "Field") ∧
      stringPatternTemplateError? "$Code$" =
        some (.invalidParameter "Code") ∧
      stringPatternTemplateError? "Cost $$ $field$" = none ∧
      stringPatternTemplateError? "$field" =
        some .oddDollarCount := by
  native_decide

private def cp (value : Nat) : String := String.singleton (Char.ofNat value)

private def stringPatternNamedDiagnostic? (template : String) : Option (Option String) :=
  (stringPatternTemplateError? template).map fun error =>
    error.namedStringPatternDiagnostic?.map KernelStaticDiagnostic.kernelCode

/- **The field's own message meets the rule message's two character gates, line before control**
   ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-26m-message-characters)). Each row sits in the one
   declared locale's message of a `[A-Z]+` pattern. Beside the line feed the Kernel also reports a
   codeless line-break finding, as it does beside a rule message's line feed; that finding is not this
   projection's. The supplementary scalar is the codeless repertoire refusal alone, so it projects no
   class. -/
example :
    ["a\nb", "a" ++ cp 0x2028 ++ "b", "a" ++ cp 0x2029 ++ "b", "a\tb" ++ cp 0x2028 ++ "c",
        "a\tb", "a" ++ cp 0x0085 ++ "b", "a" ++ cp 0x200B ++ "b", "a" ++ cp 0x00AD ++ "b",
        "a" ++ cp 0x1F600 ++ "b"].map stringPatternNamedDiagnostic? =
      [some (some "INVALID_LINEBREAK"), some (some "INVALID_LINEBREAK"),
       some (some "INVALID_LINEBREAK"), some (some "INVALID_LINEBREAK"),
       some (some "INVALID_CHARACTERS"), some (some "INVALID_CHARACTERS"),
       some (some "INVALID_CHARACTERS"), some (some "INVALID_CHARACTERS"), some none] ∧
    stringPatternTemplateError? ("a" ++ cp 0x00A0 ++ "b") = none := by
  native_decide

/- The field's message meets the same `\p{C}` set, and its refusal of a supplementary character stands
   beside the named class the text draws, as on a rule's message
   ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-26m-message-characters)). -/
example :
    ["a" ++ cp 0xFEFF ++ "b", "a" ++ cp 0x200E ++ "b", "a" ++ cp 0xE000 ++ "b",
        "a" ++ cp 0x0378 ++ "b", "a" ++ cp 0xF0000 ++ "b", "a" ++ cp 0xE0001 ++ "b"].map
        stringPatternNamedDiagnostic? =
      List.replicate 6 (some (some "INVALID_CHARACTERS")) ∧
    stringPatternTemplateError? ("a" ++ cp 0xF0000 ++ "b") =
      some (.unsupportedCharacterWithError (Char.ofNat 0xF0000) (.controlCharacter (Char.ofNat 0xF0000))) ∧
    stringPatternTemplateError? ("a" ++ cp 0x1F600 ++ "b") =
      some (.unsupportedCharacter (Char.ofNat 0x1F600)) := by
  native_decide

/- The gates beyond the characters, in the Kernel's order: dollar parity ahead of the parameters, the
   character gates ahead of both, and every parameter other than the two tokens, the empty one included,
   `INVALID_PARAMETER` (ledger (`EXP-2026-07-30-01`),
   [inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-26n-field-message-gates)). The German spelling is a
   wrong name in an English model, and so is a token with one non-ASCII letter
   ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-count-placement-overlap-list-grid)).
   An empty text is the pairing class, not a character one. -/
example :
    ["capitals only", "$field$ takes capitals", "$field.value$ is not capitals",
        "$field$$field.value$"].all (fun text => stringPatternTemplateError? text == none) ∧
    ["$field takes capitals", "$Field$ takes capitals", "$Code$ takes capitals",
        "$Feld$ takes capitals", "$f" ++ cp 0x00EF ++ "eld$ is not capitals", "$field\ttakes capitals",
        "$Code$ and $field", ""].map
        stringPatternNamedDiagnostic? =
      [some (some "WRONG_NUMBER_OF_DOLLARS"), some (some "INVALID_PARAMETER"),
       some (some "INVALID_PARAMETER"), some (some "INVALID_PARAMETER"),
       some (some "INVALID_PARAMETER"), some (some "INVALID_CHARACTERS"),
       some (some "WRONG_NUMBER_OF_DOLLARS"), some (some "MVK_ERROR_MESSAGE_AND_PATTERN_INVALID")] := by
  native_decide

/- The tokens follow the model's condition language and not the message's locale: under a German one
   `$Feld$` and `$Feld.Wert$` are admitted and `$field$` is the wrong name. -/
example :
    stringPatternTemplateErrorIn? german "$Feld$ takes capitals" = none ∧
    stringPatternTemplateErrorIn? german "$Feld.Wert$ is not capitals" = none ∧
    stringPatternTemplateErrorIn? german "$field$ takes capitals" =
      some (.invalidParameter "field") := by
  native_decide

/- **Every empty pair is skipped, wherever it stands**: at the start, inside the text, at the end or alone,
   it names no parameter and is admitted (kernel 30.8.1 refused all but the last two as `INVALID_PARAMETER`).
   An admitted pair keeps its dollars as literal text, which the trailing pair measures on both runtime
   strategies (`Cost $$` renders `Cost $$`, [inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-27a-field-message-render)),
   and a pair inside the text keeps them too (`cost $$ in capitals`, derived-row capture of 2026-11-04,
   kernel 31.1.1, both strategies). A wrong name beside a
   skipped pair is still refused. Locked: a12-dmkits FieldTypeMessageTextLawsTest
   (`whatThePatternsMessageMayCarryBeyondItsCharacters`, `howTheTextIsCutAndWhichEntryIsExamined`) at
   1124b523f, kernel 31.1.1. `$$$$` and `$$ $field$ $$` are derived from it, unmeasured. -/
example :
    ["capitals only $$", "$$", "$$ capitals only", "cost $$ in capitals", "$field$$field.value$",
        "$$$$", "$$ $field$ $$"].all (fun text => stringPatternTemplateError? text == none) ∧
    stringPatternTemplateError? "$$ $Code$" = some (.invalidParameter "Code") ∧
    stringPatternTemplateError? "$$ capitals $" = some .oddDollarCount ∧
    stringPatternRender? "Cost $$" = some { text := "Cost $$" } ∧
    stringPatternRender? "$$" = some { text := "$$" } ∧
    stringPatternRender? "capitals only $$" = some { text := "capitals only $$" } ∧
    stringPatternRender? "cost $$ in capitals" = some { text := "cost $$ in capitals" } ∧
    stringPatternRender? "$field$$$" = some { text := "Code$$" } ∧
    stringPatternRender? "a $$ b $field$" = some { text := "a $$ b Code" } := by
  native_decide

end A12Kernel.Conformance.StringPatternMessage
