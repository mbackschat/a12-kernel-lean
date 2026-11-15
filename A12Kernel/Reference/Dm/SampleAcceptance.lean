module

public import Lean.Data.Json
public import A12Kernel.Reference.Dm.Document
public import A12Kernel.Reference.Dm.Validate
public import A12Kernel.Reference.Dm.Replay
public import A12Kernel.Reference.Dm.LocalizedTextBinding
public import A12Kernel.Reference.Dm.GeneratedComputationRule
public import A12Kernel.Elaboration.CustomValidationInvocation

@[expose] public section

/-! # Message-free and error-free acceptance of a document

[spec/10 §2](../../../spec/10-validation-and-polarity.md#2-severity-is-metadata) defines both relations
over full validation's message set: every rule of the model, run on the checked document that carries its
generated mandatory findings, plus the built-in findings. A computation runs there as the ERROR rule it
generates ([spec/09 §6](../../../spec/09-computations.md#6-the-implicit-validation-rule-precisely)), so its
computed field is an ordinary cell of the document, checked only once filled. Every built-in finding reports ERROR there, so a
cell with any finding rejects the document under both relations, while a rule's message counts against
error-free acceptance only when its own severity is ERROR.

The cell findings and the index preliminary's findings stand for the built-in messages: an index field's
generated `mandatoryField` and `uniqueIndex` are derived from the same validated document authored rules
read, and they mark no cell of it. spec/10 §2 grounds the substitution in the fact that every producer of
a not-check-relevant cell reports a built-in finding. The relations are `none` when the
document does not read, a declaration or rule is refused, or the condition language is unknown, so a
caller cannot mistake an unrepresented model for an accepting one.

The host's custom conditions arrive as `registry` and its custom field validators through `world`. A custom
field type `world` does not register fails the whole call once a filled cell of it reaches its validator,
after the charset and blank gates ([spec/06 A.3](../../../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation)),
so no message set exists and neither relation holds. The check stands such a type in with a validator that
rejects under `unregisteredMarker`, a code no host can return, and reads a failed call from that rejection. -/

namespace A12Kernel.Dm

/-- A document's standing under spec/10 §2's two acceptance relations. -/
structure SampleAcceptance where
  messageFree : Bool
  errorFree : Bool
  deriving Repr, BEq, DecidableEq

/-- The project code of the stand-in for an unregistered custom field type; it holds a NUL, which no
project code a host registers can. -/
def unregisteredMarker : String := "\x00unregistered"

/-- Both acceptance relations of `doc` under `dm` in full validation, rendering messages for `locale`, with
the host's custom conditions `registry` and its custom field validators in `world`. -/
def sampleAcceptance (world : World) (dm : DmModel) (doc : Lean.Json) (locale : String := "en_US")
    (registry : CustomValidationRegistry dm.flat := {}) : Option SampleAcceptance := do
  if !dm.refusals.isEmpty then none
  let language ← Language.ofCode? dm.conditionLanguage
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let locale ← (localeKey locale).toOption
  let unregistered : RegisteredCustomFieldValidator := fun _ _ => some { projectCode := unregisteredMarker }
  let lookup := fun name => (world.customFieldValidator? name).getD unregistered
  let standIn : World := { world with customFieldValidator? := fun name => some (lookup name) }
  let prepared ← (prepareFlatStringContext standIn builtinStringPatternCompiler dm.flat).toOption
  let checked ← (checkDocument prepared locale input.data).toOption
  let validated ← checked.fullValidationDocument.toOption
  let failedCall := validated.checkedCells.any fun placement => placement.cell.findings.any fun
    | .registeredCustomValidation rejection => rejection.projectCode == unregisteredMarker
    | _ => false
  if failedCall then return { messageFree := false, errorFree := false }
  let preliminary ← validated.applyFullIndexPreliminary.toOption
  let builtin := validated.checkedCells.any (!·.cell.findings.isEmpty) || !preliminary.findings.isEmpty
  let generated ← dm.computations.mapM (·.generatedRule? language)
  let messages ← (dm.rules ++ generated).flatMapM fun rule => do
    let checkedRule ← (checkValidationRule dm language rule world).toOption
    (runValidationRule world validated checkedRule (registry := registry)).toOption
  pure { messageFree := !builtin && messages.isEmpty
         errorFree := !builtin && messages.all (·.severity != .error) }

end A12Kernel.Dm
