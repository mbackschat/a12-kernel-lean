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
which under a partial call only a covered cell does, after the charset and blank gates ([spec/06 A.3](../../../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation)),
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

/-- The document-independent part of both acceptance checks, made once per model: the string context under the stand-in world and
every rule checked. Checking every rule per document made a many-document run cost rules ×
the model's size per document ([performance programme](../../../docs/PLAN.md#performance-and-scalability)).
`rules` is `none` when a rule or a computation's generated rule is refused, which a document then answers
only where `sampleAcceptance` reached its rules. -/
structure PreparedAcceptance (dm : DmModel) where
  world : World
  locale : String
  prepared : PreparedFlatStringContext dm.flat builtinStringPatternCompiler
  rules : Option (List (CheckedDmValidationRule dm.flat))
  registry : CustomValidationRegistry dm.flat

/-- Prepare both acceptance checks of `dm` in `world`, rendering messages for `locale`, with the host's
custom conditions `registry` and its custom field validators in `world`; `none` when a declaration or rule
is refused before any document is read, or the condition language or locale is unknown. -/
def prepareAcceptance (world : World) (dm : DmModel) (locale : String := "en_US")
    (registry : CustomValidationRegistry dm.flat := {}) : Option (PreparedAcceptance dm) := do
  if !dm.refusals.isEmpty then none
  let language ← Language.ofCode? dm.conditionLanguage
  let locale ← (localeKey locale).toOption
  let unregistered : RegisteredCustomFieldValidator := fun _ _ => some { projectCode := unregisteredMarker }
  let lookup := fun name => (world.customFieldValidator? name).getD unregistered
  let standIn : World := { world with customFieldValidator? := fun name => some (lookup name) }
  -- Check the model once for everything elaborated below (`FlatModel.Validity`). The outcome is bound
  -- before the instance so that the compiler cannot copy the check into a loop (LF229).
  let validity := dm.flat.checkValidity
  have : FlatModel.Validity dm.flat := ⟨.pure validity, rfl⟩
  let prepared ← (prepareFlatStringContext standIn builtinStringPatternCompiler dm.flat).toOption
  let rules := do
    let generated ← dm.computations.mapM (·.generatedRule? language)
    (dm.rules ++ generated).mapM fun rule => (checkValidationRule dm language rule world).toOption
  pure { world, locale, prepared, rules, registry }

/-- Both acceptance relations of `doc` in full validation under a preparation made once. -/
def PreparedAcceptance.full (acceptance : PreparedAcceptance dm) (doc : Lean.Json) : Option SampleAcceptance := do
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let checked ← (checkDocument acceptance.prepared acceptance.locale input.data).toOption
  let validated ← checked.fullValidationDocument.toOption
  let failedCall := validated.checkedCells.any fun placement => placement.cell.findings.any fun
    | .registeredCustomValidation rejection => rejection.projectCode == unregisteredMarker
    | _ => false
  if failedCall then return { messageFree := false, errorFree := false }
  let preliminary ← validated.applyFullIndexPreliminary.toOption
  let builtin := validated.checkedCells.any (!·.cell.findings.isEmpty) || !preliminary.findings.isEmpty
  let rules ← acceptance.rules
  -- Every rule reads the same staged document, so it is built once here rather than once per rule.
  let input := FullValidationInput.ofPreliminary preliminary
  let messages ← rules.flatMapM fun rule =>
    (runValidationRuleWith acceptance.world input rule (registry := acceptance.registry)).toOption
  pure { messageFree := !builtin && messages.isEmpty
         errorFree := !builtin && messages.all (·.severity != .error) }

/-- Both acceptance relations of `doc` under one partial call over `relevant` under a preparation made
once. -/
def PreparedAcceptance.partialCall (acceptance : PreparedAcceptance dm) (doc : Lean.Json)
    (relevant : List RelevantEntityPattern) : Option SampleAcceptance := do
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let checked ← (checkDocument acceptance.prepared acceptance.locale input.data).toOption
  let preliminary ← (checked.applyPartialGeneratedPreliminary relevant).toOption
  -- Only a covered cell reaches its validator, so only a covered unregistered one fails the call.
  let failedCall := checked.checkedCells.any fun placement =>
    preliminary.isAddressRelevant placement.address && placement.cell.findings.any fun
      | .registeredCustomValidation rejection => rejection.projectCode == unregisteredMarker
      | _ => false
  if failedCall then return { messageFree := false, errorFree := false }
  let formal := checked.checkedCells.any fun placement =>
    preliminary.isAddressRelevant placement.address && !placement.cell.findings.isEmpty
  let builtin := formal || !(RequiredEvaluation.mandatoryAddresses preliminary.required).isEmpty ||
    !preliminary.index.findings.isEmpty
  let rules ← acceptance.rules
  -- The call's preliminary and reference inputs serve every rule (`runRulePartial_eq_prepared`); derived per
  -- rule, or per fired row, each cost the whole document.
  let references := preliminary.referenceInputs
  let messages ← rules.flatMapM fun rule =>
    (runRulePartialPrepared acceptance.world preliminary rule acceptance.registry references).toOption
  pure { messageFree := !builtin && messages.isEmpty
         errorFree := !builtin && messages.all (·.severity != .error) }

/-- Both acceptance relations of `doc` under `dm` in full validation, rendering messages for `locale`, with
the host's custom conditions `registry` and its custom field validators in `world`. A caller checking many
documents prepares once with `prepareAcceptance`. -/
def sampleAcceptance (world : World) (dm : DmModel) (doc : Lean.Json) (locale : String := "en_US")
    (registry : CustomValidationRegistry dm.flat := {}) : Option SampleAcceptance := do
  (← prepareAcceptance world dm locale registry).full doc

/-- Both acceptance relations of `doc` under one partial call over `relevant`, the Kernel adding every
Global field first ([spec/10 §5.1](../../../spec/10-validation-and-polarity.md#51-the-relevant-set)). The
built-in messages are the formal findings of covered cells, the generated requirements and the index
findings the call's own preliminary reports; every rule runs through its partial plan, which skips a
filtered rule, admits a rule by its error field and reads an uncovered cell as UNKNOWN (§5.2, §5.3). A filled
cell of an unregistered type fails the call where the call covers it, as in full validation, and is not
looked up where it does not ([spec/06 A.3](../../../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation)).
The relations are `none` where `sampleAcceptance`'s are. -/
def sampleAcceptancePartial (world : World) (dm : DmModel) (doc : Lean.Json)
    (relevant : List RelevantEntityPattern) (locale : String := "en_US")
    (registry : CustomValidationRegistry dm.flat := {}) : Option SampleAcceptance := do
  (← prepareAcceptance world dm locale registry).partialCall doc relevant

end A12Kernel.Dm
