module

public import A12Kernel.Semantics.SemanticIndexColumn
public import A12Kernel.FieldBuckets
public import A12Kernel.Semantics.ComputationCondition
public import A12Kernel.Semantics.ComputationFillQuantifier
public import A12Kernel.Semantics.FlatValidation
public import A12Kernel.Semantics.NumericComparison
public import A12Kernel.Semantics.Observation
public import A12Kernel.Semantics.ValidationFillQuantifier

@[expose] public section

/-! # Resolved semantic-index lookup

This capsule starts after path resolution, key admission and normalization, and generated index-field checks. Each entry therefore carries one uniquely resolvable canonical token and its target cell. Empty, duplicate, or malformed key rows are excluded from `entries`; `unavailableKey` retains one formal cause establishing that the column is not fully resolvable. Selecting that retained cause is an internal refinement, not an externally observed priority claim.

Validation and computation deliberately consume that same resolved column differently. Validation accepts a clean unique match despite an unrelated unavailable key and consults column invalidity only after no match. Computation checks column invalidity before lookup, so any unavailable key poisons every indexed read. No match over a clean column and a matched empty target both return `CellObservation.empty`.

A field-valued Number or exact-text key reaches this boundary as its phase-indexed observation. A present key delegates to the same normalized lookup as a literal; an empty key performs a no-match while retaining the column policy; formal unavailability remains validation-unknown or computation-poison.
-/

namespace A12Kernel

/-- Phase policy is independent of the selected payload: field reads and row selection share
validation's per-lookup failure and computation's per-column failure (`spec/08` §4.2). -/
@[simp] def semanticIndexSelected {α β : Type} (phase : Phase)
    (unavailableKey : Option FormalCause) (selected : Option α)
    (observe : α → CellObservation β) : CellObservation β :=
  match phase with
  | .validation => match selected with
    | some value => observe value
    | none => match unavailableKey with
      | some cause => .unknown cause
      | none => .empty
  | .computation => match unavailableKey with
    | some cause => .poison cause
    | none => match selected with
      | some value => observe value
      | none => .empty

/-- Decode an observed key without collapsing formal unavailability into a failed match. The
index declaration chooses numeric identity or normalized cache text (`spec/08` §4.1). A text key reaches a
Number index only as a comma-spelled literal, whose text no Number entry carries, so it misses like any
other key ([comma keys](../../docs/sources/fc3c-index-key-probes.md#src-fc3c-number-comma-keys)). -/
def semanticIndexObserved {α : Type} (phase : Phase) (numericIndex : Bool)
    (key : CellObservation) (lookup : SemanticIndexKey → CellObservation α)
    (noMatch : CellObservation α) : CellObservation α :=
  let unavailable (cause : FormalCause) := match phase with
    | .validation => CellObservation.unknown cause
    | .computation => CellObservation.poison cause
  match key with
  | .empty => noMatch
  | .unknown cause | .poison cause => unavailable cause
  | .value value => match numericIndex, value with
    | true, .num number => lookup (.number number)
    | _, .str text => if text.isEmpty then noMatch else lookup (.text text)
    | _, _ => unavailable .malformed

namespace ResolvedSemanticIndexColumn

/-- Deterministic reference lookup over the preceding unique-entry contract. The first-match totality behavior is outside the claimed fragment when callers violate uniqueness. -/
def targetFor? (token : SemanticIndexKey) :
    List ResolvedSemanticIndexEntry → Option CheckedCell
  | [] => none
  | entry :: remaining =>
      if entry.token == token then some entry.target
      else targetFor? token remaining

@[simp] private def noMatch (column : ResolvedSemanticIndexColumn)
    (phase : Phase) : CellObservation :=
  match phase, column.unavailableKey with
  | .validation, some cause => .unknown cause
  | .computation, some cause => .poison cause
  | _, none => .empty

/-- Read one already-normalized semantic-index key under the phase-specific lookup policy. Inputs that violate the preceding unique-key contract are outside the claimed fragment; this total function chooses the first supplied clean match. Presence and field-fill consumers remain separate projections of the resulting observation. -/
def lookupKey (column : ResolvedSemanticIndexColumn)
    (phase : Phase) (token : SemanticIndexKey) : CellObservation :=
  semanticIndexSelected phase column.unavailableKey (targetFor? token column.entries)
    (observeCell phase)

/-- Preserve the original exact-text literal-key surface as a thin projection into the common canonical-key lookup. -/
def lookupValue (column : ResolvedSemanticIndexColumn)
    (phase : Phase) (token : String) : CellObservation :=
  column.lookupKey phase (.text token)

private def unavailableObservedKey (phase : Phase)
    (cause : FormalCause) : CellObservation :=
  match phase with
  | .validation => .unknown cause
  | .computation => .poison cause

/-- Resolve one phase-indexed exact-text key observation through the same canonical column. Empty text has the same clean no-match behavior as an absent key; column unavailability retains the phase-specific policy. -/
@[no_expose] def lookupTextObservation (column : ResolvedSemanticIndexColumn)
    (phase : Phase) (key : CellObservation String) : CellObservation :=
  match key with
  | .empty => column.noMatch phase
  | .value value =>
      if value.isEmpty then column.noMatch phase
      else column.lookupValue phase value
  | .unknown cause | .poison cause => unavailableObservedKey phase cause

/-- Read one admitted Number key by numeric value, independent of its authored or stored decimal spelling. -/
def lookupNumberValue (column : ResolvedSemanticIndexColumn)
    (phase : Phase) (value : Rat) : CellObservation :=
  column.lookupKey phase (.number value)

/-- Resolve one phase-indexed Number key observation through the same canonical column. Empty means a genuine no-match, not an unavailable key; the column's match/no-match phase policy still applies. A text key, a comma-spelled literal, misses as `semanticIndexObserved` reads it. -/
@[no_expose] def lookupNumberObservation (column : ResolvedSemanticIndexColumn)
    (phase : Phase) (key : CellObservation) : CellObservation :=
  match key with
  | .empty => column.noMatch phase
  | .value (.num value) => column.lookupNumberValue phase value
  | .value (.str text) => if text.isEmpty then column.noMatch phase else column.lookupValue phase text
  | .unknown cause | .poison cause => unavailableObservedKey phase cause
  | .value _ => unavailableObservedKey phase .malformed

/-- Read one phase-indexed key observation under the identity its **declared index field** uses:
numeric value for a Number index, normalized cache text for every other kind. This is the sole dispatch
between the two key domains, so no consumer chooses one by hand. -/
@[no_expose] def lookupObservationForIndex (column : ResolvedSemanticIndexColumn)
    (phase : Phase) (numericIndex : Bool) (key : CellObservation) :
    CellObservation :=
  semanticIndexObserved phase numericIndex key (column.lookupKey phase) (column.noMatch phase)

/-- `targetFor?` is the target of the first entry carrying the key. -/
theorem targetFor?_eq_find (token : SemanticIndexKey) (entries : List ResolvedSemanticIndexEntry) :
    targetFor? token entries = (entries.find? (·.token == token)).map (·.target) := by
  induction entries with
  | nil => rfl
  | cons entry remaining ih =>
      unfold targetFor?
      by_cases same : (entry.token == token) = true <;> simp [same, ih]

end ResolvedSemanticIndexColumn

/-- What a key observation reads from a resolved column: its unavailable-key cause and the target each key
selects, without the selected rows' environments. -/
structure SemanticIndexLookup where
  unavailableKey : Option FormalCause
  targetFor : SemanticIndexKey → Option CheckedCell

/-- Observe a key through a lookup, as `ResolvedSemanticIndexColumn.lookupObservationForIndex` does through
its column. -/
def SemanticIndexLookup.observe (lookup : SemanticIndexLookup) (phase : Phase) (numericIndex : Bool)
    (key : CellObservation) : CellObservation :=
  semanticIndexObserved phase numericIndex key
    (fun token => semanticIndexSelected phase lookup.unavailableKey (lookup.targetFor token) (observeCell phase))
    (match phase, lookup.unavailableKey with
      | .validation, some cause => .unknown cause
      | .computation, some cause => .poison cause
      | _, none => .empty)

namespace ResolvedSemanticIndexColumn

/-- The column's lookup, its targets found by scanning its entries. -/
def lookupView (column : ResolvedSemanticIndexColumn) : SemanticIndexLookup :=
  ⟨column.unavailableKey, fun token => targetFor? token column.entries⟩

theorem lookupObservationForIndex_eq_observe (column : ResolvedSemanticIndexColumn) (phase : Phase)
    (numericIndex : Bool) (key : CellObservation) :
    column.lookupObservationForIndex phase numericIndex key = column.lookupView.observe phase numericIndex key := by
  unfold lookupObservationForIndex lookupKey SemanticIndexLookup.observe lookupView noMatch
  rfl

/-- The column's lookup, its entries filed by key once: a key read every entry before it. -/
def lookupTabled (column : ResolvedSemanticIndexColumn) : {lookup : SemanticIndexLookup // lookup = column.lookupView} :=
  let slots := column.entries.length + 1
  let table := slotted slots (·.token.slotKey) column.entries
  ⟨⟨column.unavailableKey, fun token =>
      ((table.getD (token.slotKey % slots) []).find? (·.token == token)).map (·.target)⟩, by
    unfold lookupView
    congr
    funext token
    rw [targetFor?_eq_find, ← List.head?_filter, slotted_filter _ _ _ (Nat.succ_pos _)
      (fun _ same => by rw [beq_iff_eq.mp same]), List.head?_filter]⟩

/-- Select a certified row while retaining the same missing and failure outcomes as a cell lookup.
Scalar-only columns carry no environments and are not an addressed selection source. A selected
row lacking the target's lower row selects nothing to read, so it is empty as a no-match is. -/
def lookupEnvironment (column : ResolvedSemanticIndexColumn) (phase : Phase)
    (numericIndex : Bool) (key : CellObservation) : CellObservation (Option Env) :=
  let lookup token := semanticIndexSelected phase column.unavailableKey
    (column.entries.find? (fun entry => entry.token == token))
    (fun entry => if entry.targetRowAbsent then .empty else .value entry.environment)
  semanticIndexObserved phase numericIndex key lookup
    (semanticIndexSelected phase column.unavailableKey (none : Option ResolvedSemanticIndexEntry) (fun entry => .value entry.environment))

/-- Feed one resolved numeric-key validation lookup into the same direct-comparison empty and polarity rule as the exact-text entry point. -/
def validationNumberKeyOperand (column : ResolvedSemanticIndexColumn)
    (field : NumField) (value : Rat) : NumericOperand :=
  (column.lookupNumberObservation .validation
    (.value (.num value))).asValidationNumericOperand field

/-- Feed one resolved field-valued Number key observation into the same direct-comparison empty and polarity rule as the literal-key entry point. -/
def validationNumberObservedKeyOperand (column : ResolvedSemanticIndexColumn)
    (field : NumField) (key : CellObservation) : NumericOperand :=
  (column.lookupNumberObservation .validation key).asValidationNumericOperand field

/-- Feed one resolved validation-side Number lookup into the shared direct-comparison empty and polarity rule. -/
def validationNumberOperand (column : ResolvedSemanticIndexColumn)
    (field : NumField) (token : String) : NumericOperand :=
  (column.lookupValue .validation token).asValidationNumericOperand field

/-- Consume one resolved indexed read as validation `FieldFilled`. A clean no-match is therefore not fired rather than skipped or unknown. -/
def validationFilled (column : ResolvedSemanticIndexColumn)
    (token : String) : Verdict :=
  (column.lookupValue .validation token).evalValidationFilled

/-- Consume one resolved indexed read as validation `FieldNotFilled`. A clean no-match fires with omission polarity exactly like an empty target cell. -/
def validationNotFilled (column : ResolvedSemanticIndexColumn)
    (token : String) : Verdict :=
  (column.lookupValue .validation token).evalValidationNotFilled

/-- Consume one resolved indexed read as computation `FieldFilled`, preserving the lookup's column-first poison policy. -/
def computationFilled (column : ResolvedSemanticIndexColumn)
    (token : String) : ComputationConditionResult :=
  (column.lookupValue .computation token).evalComputationFilled

/-- Consume one resolved indexed read as computation `FieldNotFilled`, reversing only clean presence and preserving poison. -/
def computationNotFilled (column : ResolvedSemanticIndexColumn)
    (token : String) : ComputationConditionResult :=
  (column.lookupValue .computation token).evalComputationNotFilled

/-- Classify one resolved indexed validation operand for composition with the existing extensional field-fill tally. -/
def validationFillTally (column : ResolvedSemanticIndexColumn)
    (token : String) : ValidationFillTally :=
  (column.lookupValue .validation token).asValidationFillTally

/-- Classify one resolved indexed computation operand for insertion at its authored position in the existing ordered scan. -/
def computationFillSlot (column : ResolvedSemanticIndexColumn)
    (token : String) : ComputationFillSlot :=
  (column.lookupValue .computation token).asComputationFillSlot

end ResolvedSemanticIndexColumn

/-- A column's entries by key: all a target read or a row selection asks of a column, so a holder can answer
it without rebuilding the column per read. -/
structure SemanticIndexEntryLookup where
  unavailableKey : Option FormalCause
  entryFor : SemanticIndexKey → Option ResolvedSemanticIndexEntry

namespace SemanticIndexEntryLookup

/-- `ResolvedSemanticIndexColumn.lookupObservationForIndex` through the lookup. -/
def observe (lookup : SemanticIndexEntryLookup) (phase : Phase) (numericIndex : Bool) (key : CellObservation) :
    CellObservation :=
  SemanticIndexLookup.observe ⟨lookup.unavailableKey, fun token => (lookup.entryFor token).map (·.target)⟩
    phase numericIndex key

/-- `ResolvedSemanticIndexColumn.lookupEnvironment` through the lookup. -/
def lookupEnvironment (lookup : SemanticIndexEntryLookup) (phase : Phase) (numericIndex : Bool)
    (key : CellObservation) : CellObservation (Option Env) :=
  let select token := semanticIndexSelected phase lookup.unavailableKey (lookup.entryFor token)
    (fun entry => if entry.targetRowAbsent then .empty else .value entry.environment)
  semanticIndexObserved phase numericIndex key select
    (semanticIndexSelected phase lookup.unavailableKey (none : Option ResolvedSemanticIndexEntry) (fun entry => .value entry.environment))

end SemanticIndexEntryLookup

namespace ResolvedSemanticIndexColumn

/-- The column's entries by key, each key's first entry. -/
def entryLookup (column : ResolvedSemanticIndexColumn) : SemanticIndexEntryLookup :=
  ⟨column.unavailableKey, fun token => column.entries.find? (·.token == token)⟩

/-- `entryLookup` with the entries filed by key once, for a holder answering many keys. -/
def entryLookupTabled (column : ResolvedSemanticIndexColumn) :
    {lookup : SemanticIndexEntryLookup // lookup = column.entryLookup} :=
  let slots := column.entries.length + 1
  let table := slotted slots (·.token.slotKey) column.entries
  ⟨⟨column.unavailableKey, fun token => (table.getD (token.slotKey % slots) []).find? (·.token == token)⟩, by
    unfold entryLookup
    congr
    funext token
    rw [← List.head?_filter, slotted_filter _ _ _ (Nat.succ_pos _)
      (fun _ same => by rw [beq_iff_eq.mp same]), List.head?_filter]⟩

theorem entryLookup_observe (column : ResolvedSemanticIndexColumn) (phase : Phase) (numericIndex : Bool)
    (key : CellObservation) :
    column.entryLookup.observe phase numericIndex key = column.lookupObservationForIndex phase numericIndex key := by
  rw [lookupObservationForIndex_eq_observe]
  unfold SemanticIndexEntryLookup.observe entryLookup lookupView
  simp only [targetFor?_eq_find]

theorem entryLookup_lookupEnvironment (column : ResolvedSemanticIndexColumn) (phase : Phase)
    (numericIndex : Bool) (key : CellObservation) :
    column.entryLookup.lookupEnvironment phase numericIndex key = column.lookupEnvironment phase numericIndex key :=
  rfl

end ResolvedSemanticIndexColumn

end A12Kernel
