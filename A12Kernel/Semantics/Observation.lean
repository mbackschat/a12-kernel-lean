module

public import A12Kernel.Cell
public import A12Kernel.Semantics.String
public import A12Kernel.Semantics.ValueFormalCheck

@[expose] public section

/-! # A12Kernel.Semantics.Observation — formal checking and phase reads

The first executable semantics capsule begins at the scalar-parser boundary: input is
already classified as absent, successfully parsed, or rejected with a formal cause.
Text-to-scalar parsing is a separate layer. `ScalarText` now owns canonical lowercase
Boolean/Confirm classification without consulting `@NotInD` display-token declarations;
`NumericInput` and `CheckedDocument` own Number storage-regime selection and formal-read
checking. Both decisions precede `.parsed`; this module cannot recover either from `Value`.
This keeps the validation semantics independent from concrete syntax while preserving
every distinction needed by `spec/02` §3 and `spec/03` §2/§4.
-/

namespace A12Kernel

/-- Field kinds admitted by the currently implemented scalar and operator capsules. -/
inductive FieldKind where
  | number (config : NumField)
  | boolean
  | confirm
  | string
  | enumeration
  | temporal (kind : TemporalKind) (components : TemporalComponents)
  | dateRange
  deriving Repr, DecidableEq

/-- Static scalar policy consumed once by formal checking. Requiredness is deliberately
    absent: it is conditional model sugar whose generated rule must run before its
    validation-scoped finding is attached. Empty substitution likewise belongs to the
    operator reading the checked cell. -/
structure FieldPolicy where
  kind : FieldKind
  deriving Repr, DecidableEq

/-- Causes admitted at the local scalar/formal-check boundary. Contextual findings such
    as requiredness, duplicate indices, and over-repetition are intentionally impossible
    here and enter only through their later model/document passes. -/
inductive BaseFormalCause where
  | malformed
  | dateFormat
  | wideBaseYearDateFormat
  | dateInvalid
  | dateRangeSeparator
  | dateRangeFormat
  | dateRangeInvalid
  | dateRangeTooEarly
  | booleanToken
  | confirmToken
  | declaredConstraint
  | unsupportedCharacter
  | leadingOrTrailingSpace
  | customValidation
  | registeredCustomValidation (rejection : RegisteredCustomRejection)
  deriving Repr, DecidableEq

def BaseFormalCause.toFormalCause : BaseFormalCause → FormalCause
  | .malformed => .malformed
  | .dateFormat => .dateFormat
  | .wideBaseYearDateFormat => .wideBaseYearDateFormat
  | .dateInvalid => .dateInvalid
  | .dateRangeSeparator => .dateRangeSeparator
  | .dateRangeFormat => .dateRangeFormat
  | .dateRangeInvalid => .dateRangeInvalid
  | .dateRangeTooEarly => .dateRangeTooEarly
  | .booleanToken => .booleanToken
  | .confirmToken => .confirmToken
  | .declaredConstraint => .declaredConstraint
  | .unsupportedCharacter => .unsupportedCharacter
  | .leadingOrTrailingSpace => .leadingOrTrailingSpace
  | .customValidation => .customValidation
  | .registeredCustomValidation rejection =>
      .registeredCustomValidation rejection

namespace FormalCause

/-- Fixed runtime formal-error code for causes whose message identity does not depend on a declaration or registered validator. -/
def fixedFormalErrorCode? : FormalCause → Option String
  | .dateFormat | .wideBaseYearDateFormat => some "datumFormatFalsch"
  | .dateInvalid => some "datumFalsch"
  | .dateRangeSeparator => some "datumBereichTrennerFehlt"
  | .dateRangeFormat => some "datumBereichFormatFalsch"
  | .dateRangeInvalid => some "datumBereichNichtGueltig"
  | .dateRangeTooEarly => some "datumBereichDatumFalsch"
  | .booleanToken => some "feldJaNeinFalsch"
  | .confirmToken => some "feldJaFalsch"
  | .valueTooLong => some UniversalFormalRefusal.valueTooLong.errorCode
  | .unsupportedCharacter => some UniversalFormalRefusal.characterNotInCharset.errorCode
  | _ => none

end FormalCause

/-- Scalar-parser output at the formal-check boundary. `empty` means that no field
    placement exists; `presentEmpty` represents a physical placement with no raw value.
    `parsed` means the reduced capsule's preceding raw constraints have admitted the
    value; a parsed empty String also becomes present-empty below. A forbidden line
    break, pattern failure, or other rejected raw String must enter as `rejected`.
    `rejected` is present raw input that could not become a legal scalar value. -/
inductive RawCell (α : Type := Value) where
  | empty
  | presentEmpty
  | parsed (value : α)
  | rejected (cause : BaseFormalCause)
  deriving Repr, DecidableEq

/-- The representational invariant expected of checked cells: a parsed value requires a
    physical placement. A present placement may carry neither a parsed value nor a
    finding; that is the distinct present-empty state. A required finding may validly be
    attached to an absent cell in the later validation pass. -/
def CheckedCell.WellFormed {α : Type} (cell : CheckedCell α) : Prop :=
  cell.rawPresent = false → cell.parsed = none

/-- Whether a parsed value is legal for a field kind. A stored `false` Confirm is not
    legal; `false` is only the comparison substitution for an empty Confirm. Canonical
    token spelling was decided by the preceding classifier, so accepting `.bool` here
    neither makes the storage check case-insensitive nor honors declared display tokens.

    **A temporal field's admitted family is its declared component set's, not its declared kind's.**
    The two coincide for every ordinary declaration and part on a cross-kind one, where the Kernel
    reads the format throughout — admission, the store, and value comparison alike — so an
    `HH:mm:ss` DATE holds a clock and a `yyyy-MM-dd` TIME holds a date
    ([checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-temporal-value-family-is-the-formats-not-the-kinds)).
    Comparing against the declared kind instead made such a cell malformed, which is a wrong *value*
    rather than a wrong diagnostic: every consumer then read UNKNOWN for a cell the Kernel stores and
    compares. A component set naming neither family admits no temporal value. -/
def FieldKind.accepts : FieldKind → Value → Bool
  | .number _, .num _ => true
  | .boolean, .bool _ => true
  | .confirm, .conf true => true
  | .string, .str _ => true
  | .enumeration, .enum _ => true
  | .temporal _ components, .temporal actual =>
      components.family? == some actual.kind
  -- Kind-level only: which date declarations may hold the arm, and for which text, is the
  -- precision-partial classifier's question, which `checkDocument` asks at placement.
  | .temporal _ components, .partialDate _ => components.family? == some .date
  | .dateRange, .dateRange _ => true
  | _, _ => false

/-- Project a parser result through one caller-supplied value admission step. The parser owns text decoding and raw constraints; this function owns placement and formal-cause construction once. -/
@[simp] def checkRawCellWith (classify : α → Except BaseFormalCause (Option β)) :
    RawCell α → CheckedCell β
  | .empty =>
      { rawPresent := false, parsed := none, findings := [] }
  | .presentEmpty =>
      { rawPresent := true, parsed := none, findings := [] }
  | .parsed value =>
      match classify value with
      | .ok checked =>
          { rawPresent := true, parsed := checked, findings := [] }
      | .error cause =>
          { rawPresent := true
            parsed := none
            findings := [cause.toFormalCause] }
  | .rejected cause =>
      { rawPresent := true, parsed := none, findings := [cause.toFormalCause] }

@[simp] private def admitScalarValue (policy : FieldPolicy)
    (value : Value) : Except BaseFormalCause (Option Value) :=
  match policy.kind, value with
  | .string, .str text =>
      let normalized := normalizeEvaluatedString text
      if normalized.isEmpty then .ok none else .ok (some (.str normalized))
  | _, _ =>
      if policy.kind.accepts value then .ok (some value) else .error .malformed

/-- Apply static scalar policy and collect formal findings before any phase reads the cell. A parsed value of the wrong kind is malformed at this boundary. An admitted parsed String receives its one-pass evaluated-cache normalization here; this function does not decide raw line-break permission. -/
@[no_expose] def formalCheck (policy : FieldPolicy) (raw : RawCell) : CheckedCell :=
  checkRawCellWith (admitScalarValue policy) raw

/-- Project an already-decoded and declaration-admitted typed parser result. This identity admission is not a parser or constraint check: callers must construct `.parsed` only after those preceding obligations succeed. -/
def checkAdmittedRawCell (raw : RawCell α) : CheckedCell α :=
  checkRawCellWith (fun value => .ok (some value)) raw

/-- Add a finding discovered after scalar formal checking. Requiredness uses this staged
    boundary only after its generated mandatory condition has been evaluated. -/
def CheckedCell.withFinding {α : Type} (cell : CheckedCell α)
    (cause : FormalCause) : CheckedCell α :=
  { cell with findings := cell.findings ++ [cause] }

/-- The first finding a phase reads. A wide Base Year's date-format finding is read in neither phase,
the cell reading as empty: a computation stores what it stores for an empty cell and a generated
check over it fires as over an empty one, while the finding itself is still reported
([Base Year carriers](../../docs/sources/kernel-31-calibration-probes.md#src-fc2b-base-year-carriers)). -/
@[simp] def firstReadFinding : Phase → List FormalCause → Option FormalCause
  | _, [] => none
  | phase, .wideBaseYearDateFormat :: rest => firstReadFinding phase rest
  | .computation, .required :: rest => firstReadFinding .computation rest
  | _, cause :: _ => some cause

/-- Read a checked cell in the requested phase. Validation exposes the first finding it reads as
    unknown. Computation ignores the validation-scoped required finding but turns any
    ordinary formal invalidity it actually reads into poison. -/
@[no_expose] def observeCell {α : Type} (phase : Phase)
    (cell : CheckedCell α) : CellObservation α :=
  let finding := firstReadFinding phase cell.findings
  match finding, cell.parsed with
  | some cause, _ => match phase with
    | .validation => .unknown cause
    | .computation => .poison cause
  | none, some value => .value value
  | none, none => .empty

/-- Read one already-decoded and declaration-admitted typed parser result through the shared checked boundary. -/
def observeAdmittedRawCell (phase : Phase) (raw : RawCell α) : CellObservation α :=
  observeCell phase (checkAdmittedRawCell raw)

end A12Kernel
