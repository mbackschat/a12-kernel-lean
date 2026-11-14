module

public import A12Kernel.Elaboration.CustomFieldValidity
public meta import A12Kernel.Elaboration.CustomFieldValidity
public import A12Kernel.Elaboration.ValidationCondition.Iteration
public meta import A12Kernel.Elaboration.ValidationCondition.Iteration
public import A12Kernel.Elaboration.ValidationCondition.Assembly
public meta import A12Kernel.Elaboration.ValidationCondition.Assembly

@[expose] public section

/-! # A12Kernel.Conformance.CustomFieldValidityOperand — the value-validation operand slot

`Valid(field, "Name")` and `Invalid(field, "Name")` take a single unstarred field whose declared
type is String, Enumeration, or extensible Enumeration, and each refusal at that slot carries its
own Kernel class. The rows below are that admitted set with one refused member per measured kind,
so the claim reads as a boundary rather than as a list of things that happened to work.

**The Custom row is the one that cannot be inferred.** A field declared with a `CustomFieldType` is
the operand a reader expects the predicate to accept, and it is refused; in this project's flat
model it is a String declaration carrying `customType`, so an implementation gating on
`policy.kind` admits it silently. The plain-String control beside it is what makes that row about
the custom declaration rather than about String.

The later sections carry the family through to a condition tree: the leaf's read of its operand's
checked cell, and UNKNOWN travelling out of it through a connective. The group and starred operands
the Kernel also refuses stay unexpressible in the single-field signature.
-/

namespace A12Kernel.Conformance.CustomFieldValidityOperand

open A12Kernel

private def unsigned : NumField := { scale := 0, signed := false }

/-- One declaration per candidate kind, plus the two String declarations the Custom row needs to be
    separated from: a plain evaluated String and one carrying a registered custom type. -/
private def probeModel : FlatModel :=
  { fields := [
      { id := 1, groupPath := ["Probe"], name := "Text",
        policy := { kind := .string } },
      { id := 2, groupPath := ["Probe"], name := "Choice",
        policy := { kind := .enumeration },
        enumeration := some { storedTokens := ["A", "B"] } },
      { id := 3, groupPath := ["Probe"], name := "Amount",
        policy := { kind := .number unsigned } },
      { id := 4, groupPath := ["Probe"], name := "Flag",
        policy := { kind := .boolean } },
      { id := 5, groupPath := ["Probe"], name := "Agreed",
        policy := { kind := .confirm } },
      { id := 6, groupPath := ["Probe"], name := "Iban",
        policy := { kind := .string },
        customType := some { name := "IBAN" } },
      { id := 7, groupPath := ["Probe"], name := "DueOn",
        policy := { kind := .temporal .date TemporalComponents.fullDate },
        temporalTargetPolicy := some { format := "dd.MM.yyyy" } },
      -- A raw String must permit line breaks, or the model itself is illegal.
      { id := 8, groupPath := ["Probe"], name := "Blob",
        policy := { kind := .string }, stringValueMode := .raw,
        stringPolicy := { lineBreaksPermitted := true } },
      { id := 9, groupPath := ["Probe", "Rows"], name := "RowText",
        policy := { kind := .string }, repeatableScope := [20] }]
    repeatableGroups := [{ level := 20, path := ["Probe", "Rows"] }] }

/- The fixture is a legal model, locked rather than assumed. The operand slot does not validate, so
   an illegal fixture stays invisible until a validating consumer arrives and then makes *its* every
   row pass for the wrong reason — which is exactly how the missing line-break permission on the raw
   String below was found. -/
example : probeModel.validate.isOk = true := by native_decide

private def admission? (source : FieldId) : Option KernelStaticDiagnostic :=
  match elaborateCustomFieldValidityOperand probeModel source with
  | .ok _ => none
  | .error error => error.diagnostic?

private def admitted (source : FieldId) : Bool :=
  (elaborateCustomFieldValidityOperand probeModel source).toOption.isSome

/-! ## The admitted set -/

example : admitted 1 = true := by native_decide

example : admitted 2 = true := by native_decide

/-! ## The measured refusals, each naming the admitted set -/

example : admission? 3 = some .noStringOrEnumOrExtEnum := by native_decide

example : admission? 4 = some .noStringOrEnumOrExtEnum := by native_decide

example : admission? 5 = some .noStringOrEnumOrExtEnum := by native_decide

/- The Custom-typed declaration. Its kind is `.string`, so this row and the `Text` row above differ
   in nothing a kind-keyed gate can see. -/
example : admitted 6 = false := by native_decide

example : admission? 6 = some .noStringOrEnumOrExtEnum := by native_decide

/-! ## Every refused kind draws the one class

A temporal operand lies outside the admitted set the Kernel's own text names, and it draws exactly
the class the Number and Boolean rows above do. All four kinds this module had left unmeasured —
DATE, TIME, DATE_TIME and DATE_RANGE — landed on it together
([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-custom-validity-operand-refuses-every-kind-with-one-class)),
so the gate names the admitted set rather than partitioning the refused ones. That is the opposite
of the Boolean constant's target gate, which partitions four ways, and the reason neither was read
off the other. -/

example : admitted 7 = false := by native_decide

example : admission? 7 = some .noStringOrEnumOrExtEnum := by native_decide

/- The Enumeration control is what stops "everything is refused" from explaining the table: an
   Enumeration operand passes this gate and is stopped by a *later* one, so the kind gate really does
   admit the set its message names. -/
example : admitted 2 = true := by native_decide

/- The ordinary String at id 1 is the admitted twin for the raw flag. Both named-type polarities
   draw the raw-type class in the retained K13 authoring matrix
   ([checkpoint](../../docs/sources/domain-ingestion-probes.md#src-checked-string-ingestion-k13)). -/
example : admitted 8 = false := by native_decide

example : admission? 8 = some .rawTypeOperandInvalid := by native_decide

/-! ## The leaf reads its operand's **checked** cell, not the stored text

Admission alone leaves the predicate unusable: `CustomFieldValidity.eval` consumes a
`CellObservation String` that a caller had to build by hand. Pairing the admitted operand with the
resolved name closes that, and the arm worth locking is the unavailable cell — a validator invoked
on the raw text of a formally invalid cell would answer about a value the rest of the theory says
is not readable at all. -/

private def rejection : RegisteredCustomRejection where
  projectCode := "PROJECT_CODE_INVALID"

private def validator : RegisteredCustomFieldValidator := fun value context =>
  if context == explicitCustomFieldValidationContext && value == "ok" then none
  else some rejection

/-- `IBAN` is registered only because the fixture *declares* it at field 6: preparing the model's
    String context resolves every declared custom type, so an unregistered one would fail
    preparation and take the checked document with it. No row below reads it, and the operand slot
    refuses that field statically either way. -/
private def world : World where
  now := { epochMillis := 0 }
  customFieldValidator? := fun name =>
    if name == "ProjectCode" || name == "IBAN" then some validator else none

/-- Field 1 is the plain evaluated String; every other id reads empty. -/
private def raw (value : RawCell) : RawFlatContext where
  read id := if id == 1 then value else .empty

private def leafVerdict? (operation : CustomFieldValidityOp) (cell : RawCell) :
    Option Verdict :=
  match elaborateCustomFieldValidityLeaf probeModel world 1 "ProjectCode" operation with
  | .error _ => none
  | .ok leaf => some (leaf.evalAt (probeModel.checkContext (raw cell)) .validation)

/- The registered validator's own answer, both polarities, on a readable value. -/
example : leafVerdict? .valid (.parsed (.str "ok")) = some (.fired .value) := by
  native_decide

example : leafVerdict? .invalid (.parsed (.str "ok")) = some .notFired := by
  native_decide

example : leafVerdict? .valid (.parsed (.str "bad")) = some .notFired := by
  native_decide

/- An absent cell is UNKNOWN before any registry contact, which the value-specified gate owns. -/
example : leafVerdict? .valid .empty = some .unknown := by
  native_decide

/- A **formally invalid** cell — a String declaration holding a parsed number — is UNKNOWN under
   both polarities. What this separates is *reading the checked observation* from *reading the
   stored text*: the wrong implementation hands the validator a value and comes back with a verdict,
   which the `bad` row above shows is a reachable answer here. It does **not** separate malformed
   from absent, and cannot: the value-specified gate maps empty and unavailable alike to UNKNOWN, so
   the two rows agree by design and neither polarity distinguishes them. -/
example : leafVerdict? .valid (.parsed (.num 7)) = some .unknown := by
  native_decide

example : leafVerdict? .invalid (.parsed (.num 7)) = some .unknown := by
  native_decide

/-! ## Inside a condition tree

The point of the leaf arm is that UNKNOWN keeps travelling. A conjunction of the two polarities is
`notFired` on a readable value — they are complements — and stays UNKNOWN when the operand cannot be
read, which is what an arm returning `notFired` for an unreadable cell would destroy. -/

private def evalContext (cell : RawCell) : ValidationEvaluationContext where
  fields := probeModel.checkContext (raw cell)
  groups := GroupPresenceContext.unavailable

private def bothPolarities? (cell : RawCell) : Option Verdict := do
  let valid ←
    (elaborateCustomFieldValidityLeaf probeModel world 1 "ProjectCode" .valid).toOption
  let invalid ←
    (elaborateCustomFieldValidityLeaf probeModel world 1 "ProjectCode" .invalid).toOption
  let tree : ValidationCondition probeModel :=
    .and (ValidationCondition.customFieldValidity valid)
      (ValidationCondition.customFieldValidity invalid)
  pure (ValidationCondition.evalSelected tree (evalContext cell) (fun _ => true))

example : bothPolarities? (.parsed (.str "ok")) = some .notFired := by
  native_decide

example : bothPolarities? (.parsed (.num 7)) = some .unknown := by
  native_decide

/-! ## The addressed partial route

Partial validation reads through a call-local view that may report a cell as **not covered**, which
is a third answer beside filled and unreadable. The family claims support for that route, so the
rows here have to show the uncovered cell reaching UNKNOWN rather than the validator — an arm that
forwarded an uncovered cell as absent would produce the same UNKNOWN here and the wrong answer for
`Invalid`, so the covered rows beside it are what make this section about coverage. -/

private def placedCell (cell : RawCell) : ClassifiedCellInput where
  address := { field := 1, path := [] }
  stored := "ok"
  raw := cell

private def probeData (cell : RawCell) : DocumentData where
  instantiatedRows := []
  cells := [placedCell cell]

private def checkedProbeDocument? (cell : RawCell) :
    Option (CheckedDocument probeModel) := do
  let prepared ←
    (prepareFlatStringContext world builtinStringPatternCompiler
      probeModel).toOption
  (checkDocument prepared "en_US" (probeData cell)).toOption

/-- Evaluate the leaf on the partial route. `covered` selects the call-local view: covering reads
    the checked document's own cell, and not covering reports the cell as silently unavailable
    without an addressing failure. -/
private def partialVerdict? (operation : CustomFieldValidityOp) (cell : RawCell)
    (covered : Bool) : Option Verdict := do
  let document ← checkedProbeDocument? cell
  let leaf ←
    (elaborateCustomFieldValidityLeaf probeModel world 1 "ProjectCode"
      operation).toOption
  let context : AddressedValidationEvaluationContext probeModel := {
    scalar := {
      fields := document.flatContext
      groups := GroupPresenceContext.unavailable }
    outer := []
    input := .partialView document fun environment field =>
      if covered then
        (document.validationAddressedCell environment field).map fun addressed =>
          some addressed.cell
      else
        pure none }
  let result ←
    ValidationConditionLeaf.evalAddressedPartial? context .full (fun _ => true)
      (fun _ _ => .error (.checkedDocumentRequired []))
      none (.customFieldValidity leaf)
  result.toOption

/- A covered cell answers exactly as the scalar route does, both polarities. -/
example : partialVerdict? .valid (.parsed (.str "ok")) true = some (.fired .value) := by
  native_decide

example : partialVerdict? .invalid (.parsed (.str "ok")) true = some .notFired := by
  native_decide

/- The same document, uncovered: UNKNOWN under **both** polarities. A single polarity could not say
   this — `notFired` is the right answer for `Invalid` on a readable value, so only the pair
   separates "not covered" from "covered and valid". -/
example : partialVerdict? .valid (.parsed (.str "ok")) false = some .unknown := by
  native_decide

example : partialVerdict? .invalid (.parsed (.str "ok")) false = some .unknown := by
  native_decide

/- Coverage does not rescue a formally invalid cell: the checked observation still gates the
   validator, so this row agrees with its scalar twin. -/
example : partialVerdict? .valid (.parsed (.num 7)) true = some .unknown := by
  native_decide

/-! ## Assembly separates admission from well-formedness

The operand slot asks what the declaration *is*; the rule asks where it *sits*. A repeatable String
is admitted by the first but needs a bound row in the second; this fixture deliberately supplies
no such row, separating the operand certificate from rule placement. -/

private def assemble? (source : FieldId) :
    Option (CheckedValidationCondition probeModel) :=
  (CheckedValidationCondition.fromCustomFieldValidity probeModel ["Probe"]
    world source "ProjectCode" .valid).toOption

example : (assemble? 1).isSome = true := by native_decide

/- Admitted as an operand, refused as a rule condition: this fragment reads one nonrepeatable cell
   and has no row to read a repeatable one at. -/
example : admitted 9 = true := by native_decide

example : (assemble? 9).isSome = false := by native_decide

/- The rule-level partial gate reads the leaf's own support flag, so an assembled condition
   carrying this family is admitted to the addressed partial route rather than rejected as
   structurally unsupported before any cell is read. -/
example : ((assemble? 1).map fun checked =>
    checked.core.allLeaves ValidationConditionLeaf.supportsAddressedPartial) =
    some true := by
  native_decide

end A12Kernel.Conformance.CustomFieldValidityOperand
