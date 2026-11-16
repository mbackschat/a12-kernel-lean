module

public import A12Kernel.Elaboration.CheckedRequired
public meta import A12Kernel.Elaboration.CheckedRequired
public import A12Kernel.Elaboration.CheckedStarDocument
public meta import A12Kernel.Elaboration.CheckedStarDocument

@[expose] public section

/-! # A12Kernel.Conformance.CheckedDocument — immutable checked-document boundary -/

namespace A12Kernel.Conformance.CheckedDocument

open A12Kernel

private def rejection : RegisteredCustomRejection where
  projectCode := "PROJECT_CODE_INVALID"

private def validator : RegisteredCustomFieldValidator := fun value _ =>
  if value == "accepted" then none else some rejection

private def world : World where
  now := { epochMillis := 0 }
  customFieldValidator? := fun name =>
    if name == "ProjectCode" then some validator else none

private def customCode : FlatFieldDecl :=
  { id := 1
    groupPath := ["Order", "Details"]
    name := "Code"
    policy := { kind := .string }
    customType := some { name := "ProjectCode" }
    requiredness := some .absoluteOrNearestRepeatableAncestor }

private def note : FlatFieldDecl :=
  { id := 2
    groupPath := ["Order", "Details"]
    name := "Note"
    policy := { kind := .string }
    requiredness := some .relativeToParent }

private def itemText : FlatFieldDecl :=
  { id := 3
    groupPath := ["Order", "Items"]
    name := "Text"
    policy := { kind := .string }
    requiredness := some .absoluteOrNearestRepeatableAncestor
    repeatableScope := [10] }

private def count : FlatFieldDecl :=
  { id := 4
    groupPath := ["Order", "Details"]
    name := "Count"
    policy := { kind := .number { scale := 0, signed := true } }
    requiredness := some .absoluteOrNearestRepeatableAncestor }

private def lineText : FlatFieldDecl :=
  { id := 5
    groupPath := ["Order", "Items", "Lines"]
    name := "Text"
    policy := { kind := .string }
    repeatableScope := [10, 11] }

private def nestedDetailText : FlatFieldDecl :=
  { id := 6
    groupPath := ["Order", "Items", "Lines", "Details"]
    name := "Text"
    policy := { kind := .string }
    repeatableScope := [10, 11, 12] }

private def travel : FlatFieldDecl :=
  { id := 7
    groupPath := ["Order", "Details"]
    name := "Travel"
    policy := { kind := .dateRange }
    dateRangePolicy := some { format := "yyyy-MM-dd", separator := "/" } }

private def model : FlatModel :=
  { fields := [customCode, note, itemText, count, lineText, nestedDetailText]
    repeatableGroups := [
      { level := 10, path := ["Order", "Items"], repeatability := some 2 },
      { level := 11, path := ["Order", "Items", "Lines"], repeatability := some 5 },
      { level := 12, path := ["Order", "Items", "Lines", "Details"],
        repeatability := some 5 }
    ] }

private def row1 : RowAddr := { group := 10, path := [1] }
private def row2 : RowAddr := { group := 10, path := [2] }
private def row3 : RowAddr := { group := 10, path := [3] }
private def line31 : RowAddr := { group := 11, path := [3, 1] }
private def line21 : RowAddr := { group := 11, path := [2, 1] }

private def classified : DocumentData :=
  { instantiatedRows := [row1]
    cells := [
      { address := { field := 1, path := [] }
        stored := "rejected"
        raw := .parsed (.str "rejected") },
      { address := { field := 2, path := [] }
        stored := ""
        raw := .presentEmpty }
    ] }

private def checked? (data : DocumentData) : Option (CheckedDocument model) :=
  match prepareFlatStringContext world builtinStringPatternCompiler model with
  | .error _ => none
  | .ok prepared => (checkDocument prepared "en_US" data).toOption

private def rangeModel : FlatModel :=
  { fields := [travel] }

private def rangeChecked?
    (data : DocumentData) : Option (CheckedDocument rangeModel) :=
  match prepareFlatStringContext world builtinStringPatternCompiler rangeModel with
  | .error _ => none
  | .ok prepared => (checkDocument prepared "en_US" data).toOption

private def rangeValue : DateRangeValue :=
  { start := {
      instant := { epochMillis := 1704067200000 }
      parts := { year := 2024, month := 1, day := 1 } }
    finish := {
      instant := { epochMillis := 1706659200000 }
      parts := { year := 2024, month := 1, day := 31 } } }

private def overLimitRows : DocumentData :=
  { instantiatedRows := [row1, row2, row3]
    cells := [
      { address := { field := 3, path := [2] }
        stored := "within"
        raw := .parsed (.str "within") },
      { address := { field := 3, path := [3] }
        stored := "beyond"
        raw := .rejected .malformed }
    ] }

/- The finite input compiles to the established functional document view without inferring rows from cells. -/
example : classified.toDocument.instantiatedRows = [row1] ∧
    classified.toDocument.rawCells { field := 2, path := [] } = some "" ∧
    classified.toDocument.rawCells { field := 4, path := [] } = none := by
  native_decide

/- One construction supplies the existing flat evaluator with cached prepared-custom and placement distinctions. -/
example : ((checked? classified).map fun checked =>
    (checked.flatContext.observeValidationAt 1,
      (checked.read { field := 2, path := [] }).toOption.map (·.rawPresent),
      (checked.read { field := 4, path := [] }).toOption.map (·.rawPresent))) =
    some (.unknown (.registeredCustomValidation rejection), some true, some false) := by
  native_decide

/- DateRange uses the ordinary immutable checked-document route and retains its decoded value separately from stored text. -/
example : ((rangeChecked? {
    instantiatedRows := []
    cells := [{
      address := { field := travel.id, path := [] }
      stored := "2024-01-01/2024-01-31"
      raw := .parsed (.dateRange rangeValue)
    }]
  }).map fun checked =>
    (checked.source.toDocument.rawCells { field := travel.id, path := [] },
      checked.flatContext.observeValidationAt travel.id)) =
    some (some "2024-01-01/2024-01-31", .value (.dateRange rangeValue)) := by
  native_decide

/- A decimal-valued Number placement cannot carry an unrelated caller-supplied parsed value; the checked-document boundary must derive the formal read from the retained input representation. -/
example : checked? {
    instantiatedRows := []
    cells := [{
      address := { field := 4, path := [] }
      stored := "250"
      raw := .parsed (.num 999)
      numericDecimal := some { unscaled := 250, scale := 0 }
    }]
  } = none := by
  native_decide

/- An instantiated empty repeat row remains group content even with no cell placement. -/
example : ((checked? classified).bind fun checked =>
    (checked.groupPresenceInput ["Order", "Items"] [(10, 1)]
      .fullyRelevant false).toOption.map (·.derive)) =
    some { content := true, erroneous := false, relevance := .fullyRelevant } := by
  native_decide

/- The otherwise identical absent-row input remains cleanly empty. -/
example : ((checked? { classified with instantiatedRows := [] }).bind fun checked =>
    (checked.groupPresenceInput ["Order", "Items"] [(10, 1)]
      .fullyRelevant false).toOption.map (·.derive)) =
    some { content := false, erroneous := false, relevance := .fullyRelevant } := by
  native_decide

/- Actual-row projection refuses a caller-invented deepest level instead of certifying an empty environment list for an unknown scope. -/
example : ((checked? classified).map fun checked =>
    match checked.actualRowEnvironments [99] with
    | .error (.unknownLevel 99) => true
    | _ => false) = some true := by
  native_decide

/- The validation-only projection composes implicit child row 1 through a three-level scope. It leaves physical topology unchanged, and only the validation addressed view can read an exact projected absent leaf as clean empty. -/
example : (((checked? {
    instantiatedRows := [row2, row1, line21]
    cells := []
  }).bind fun checked => do
    let validationRows ←
      (checked.validationRowEnvironments [10, 11, 12]).toOption
    let actualRows ←
      (checked.actualRowEnvironments [10, 11, 12]).toOption
    let implicit ←
      (checked.validationAddressedCell
        [(10, 2), (11, 1), (12, 1)] nestedDetailText.id).toOption
    pure (validationRows, actualRows, checked.source.instantiatedRows,
      observeCell .validation implicit.cell,
      match checked.addressedCell
          [(10, 2), (11, 1), (12, 1)] nestedDetailText.id with
      | .error (.document (.missingRow row)) =>
          row == { group := 12, path := [2, 1, 1] }
      | _ => false,
      match checked.validationAddressedCell
          [(10, 1), (11, 2), (12, 1)] nestedDetailText.id with
      | .error (.document (.missingRow row)) =>
          row == { group := 11, path := [1, 2] }
      | _ => false)) ==
    some ([
      [(10, 2), (11, 1), (12, 1)],
      [(10, 1), (11, 1), (12, 1)]
    ], [], [row2, row1, line21], .empty, true, true)) = true := by
  native_decide

/- Prepared formal rejection is error without admitted group content. -/
example : ((checked? classified).bind fun checked =>
    (checked.groupPresenceInput ["Order", "Details"] []
      .fullyRelevant false).toOption.map (·.derive)) =
    some { content := false, erroneous := true, relevance := .fullyRelevant } := by
  native_decide

/- Missing scope and unknown group identity are explicit construction failures, not group UNKNOWN. -/
example : ((checked? classified).map fun checked =>
    (match checked.groupPresenceInput ["Order", "Items"] []
        .fullyRelevant false with
      | .error (.missingBinding 10) => true
      | _ => false,
    match checked.groupPresenceInput ["Order", "Missing"] []
        .fullyRelevant false with
      | .error (.unknownGroup ["Order", "Missing"]) => true
      | _ => false)) = some (true, true) := by
  native_decide

/- Structural addressing failure remains separate from semantic UNKNOWN. -/
example : ((checked? classified).map fun checked =>
    match checked.read { field := 3, path := [2] } with
    | .error (.missingRow row) => row == { group := 10, path := [2] }
    | _ => false) = some true := by
  native_decide

/- The declared-capacity boundary is shared by checked star paths and the immutable checked document: an in-cap sibling remains a value while the over-limit descendant is unavailable in both phases. -/
example : ((checked? overLimitRows).bind fun checked => do
    let within ← (checked.read { field := 3, path := [2] }).toOption
    let beyond ← (checked.read { field := 3, path := [3] }).toOption
    pure (observeCell .validation within,
      observeCell .validation beyond,
      observeCell .computation beyond)) =
    some (.value (.str "within"),
      .unknown .overRepetition,
      .poison .overRepetition) := by
  native_decide

/- An over-limit row retains physical content and its direct read diagnostic, without entering ancestor cache-error state (spec/10 §5). -/
example : ((checked? { overLimitRows with cells := [] }).bind fun checked =>
    (checked.groupPresenceInput ["Order", "Items"] [(10, 3)]
      .fullyRelevant false).toOption.bind fun presence =>
        (checked.read { field := 3, path := [3] }).toOption.map fun cell =>
          (presence.derive, observeCell .validation cell)) =
    some ({ content := true, erroneous := false, relevance := .fullyRelevant },
      .unknown .overRepetition) := by
  native_decide

/- Capacity is checked hierarchically: an otherwise in-cap inner coordinate is unavailable beneath an over-limit outer ancestor. -/
example : ((checked? {
    instantiatedRows := [row1, row2, row3, line31]
    cells := [{
      address := { field := 5, path := [3, 1] }
      stored := "nested"
      raw := .parsed (.str "nested")
    }]
  }).bind fun checked =>
    (checked.read { field := 5, path := [3, 1] }).toOption.map fun cell =>
      (observeCell .validation cell, observeCell .computation cell)) =
    some (.unknown .overRepetition, .poison .overRepetition) := by
  native_decide

/- Every axis is checked, not just the outermost or the nearest: a middle `Lines` coordinate beyond
its own capacity makes a `Details` cell unavailable although the `Items` ancestor above it and the
`Details` coordinate below it are both in capacity, while the identical cell one `Lines` row earlier
stays a value. The row list is dense because the checked document rejects a sparse one. Measured on
kernel 30.8.1, where the same shape stamps `Details` and its cell but leaves the in-cap sibling
clean (`tri-inner-over`, [checkpoint](../../docs/sources/over-repetition-probes.md#src-over-limit-finding-multiplicity)). -/
example : ((checked? {
    instantiatedRows :=
      [row1, row2] ++
        ((List.range 6).map fun index => { group := 11, path := [2, index + 1] }) ++
        [{ group := 12, path := [2, 5, 1] }, { group := 12, path := [2, 6, 1] }]
    cells := [
      { address := { field := 6, path := [2, 6, 1] }
        stored := "beyond"
        raw := .parsed (.str "beyond") },
      { address := { field := 6, path := [2, 5, 1] }
        stored := "within"
        raw := .parsed (.str "within") }]
  }).bind fun checked => do
    let beyond ← (checked.read { field := 6, path := [2, 6, 1] }).toOption
    let within ← (checked.read { field := 6, path := [2, 5, 1] }).toOption
    pure (observeCell .validation beyond, observeCell .computation beyond,
      observeCell .validation within)) =
    some (.unknown .overRepetition, .poison .overRepetition, .value (.str "within")) := by
  native_decide

/- Two violated axes on one cell collapse to one finding, not two: the overlay records that the cell
is unreachable, never how many ancestors made it so. This is the Lean counterpart of the Kernel's
own absorption, where a nested over-limit row draws no code of its own and every finding beneath it
names the outermost violation ([checkpoint](../../docs/sources/over-repetition-probes.md#src-nested-over-limit-attribution)). -/
example : ((checked? {
    instantiatedRows :=
      ((List.range 3).map fun index => { group := 10, path := [index + 1] }) ++
        ((List.range 6).map fun index => { group := 11, path := [3, index + 1] }) ++
        [{ group := 12, path := [3, 6, 1] }]
    cells := [{
      address := { field := 6, path := [3, 6, 1] }
      stored := "doubly"
      raw := .parsed (.str "doubly")
    }]
  }).bind fun checked =>
    (checked.read { field := 6, path := [3, 6, 1] }).toOption.map fun cell =>
      (cell.findings, observeCell .validation cell)) =
    some ([.overRepetition], .unknown .overRepetition) := by
  native_decide

/- The over-repetition overlay replaces a formal cause at any distance below the violated row, not
only in its own cells: the same malformed value reads as over-repetition two levels beneath an
over-limit `Items[3]` and stays malformed beneath the in-capacity `Items[2]`. The sibling is what
makes the first reading a suppression rather than an input that was never checked. Measured on
kernel 30.8.1, where the deep cell reports no format finding at all while its in-capacity twin
reports `zahlHatUngueltigeZeichen` ([checkpoint](../../docs/sources/over-repetition-probes.md#src-over-limit-absorption-depth)). -/
example : ((checked? {
    instantiatedRows :=
      ((List.range 3).map fun index => { group := 10, path := [index + 1] }) ++
        [{ group := 11, path := [3, 1] }, { group := 12, path := [3, 1, 1] },
          line21, { group := 12, path := [2, 1, 1] }]
    cells := [
      { address := { field := 6, path := [3, 1, 1] }
        stored := "bad"
        raw := .rejected .malformed },
      { address := { field := 6, path := [2, 1, 1] }
        stored := "bad"
        raw := .rejected .malformed }]
  }).bind fun checked => do
    let beyond ← (checked.read { field := 6, path := [3, 1, 1] }).toOption
    let within ← (checked.read { field := 6, path := [2, 1, 1] }).toOption
    pure (beyond.findings, within.findings)) =
    some ([.overRepetition], [.malformed]) := by
  native_decide

/- Requiredness annotates a later validation view while computation retains the base empty observation. -/
example : ((checked? classified).bind fun checked =>
    (checked.applyAbsoluteRequiredAt 4).toOption.map fun result =>
      (result.mandatoryVerdict,
        observeCell .validation (result.authoredContext.read 4),
        observeCell .computation (result.authoredContext.read 4),
        observeCell .computation (checked.flatContext.read 4))) =
    some (.fired .omission, .unknown .required, .empty, .empty) := by
  native_decide

/- Existing formal rejection is retained and is not relabelled as required. -/
example : ((checked? classified).bind fun checked =>
    (checked.applyAbsoluteRequiredAt 1).toOption.map fun result =>
      (result.mandatoryVerdict,
        observeCell .validation (result.authoredContext.read 1),
        observeCell .computation (result.authoredContext.read 1))) =
    some (.unknown,
      .unknown (.registeredCustomValidation rejection),
      .poison (.registeredCustomValidation rejection)) := by
  native_decide

/- The default requiredness mode gates a repeatable target on its nearest repeatable ancestor rather than erasing its scope. -/
example : ((checked? classified).map fun checked =>
    match checked.applyAbsoluteRequiredAt 3 with
    | .error (.requiresGroupGate path gate) =>
        path == ["Order", "Items", "Text"] &&
          gate == ["Order", "Items"]
    | _ => false) = some true := by
  native_decide

/- Parent-relative requiredness is not misclassified as absolute merely because the field itself is nonrepeatable. -/
example : ((checked? classified).map fun checked =>
    match checked.applyAbsoluteRequiredAt 2 with
    | .error (.requiresGroupGate path gate) =>
        path == ["Order", "Details", "Note"] &&
          gate == ["Order", "Details"]
    | _ => false) = some true := by
  native_decide

/- A field without model-owned requiredness cannot be made mandatory by a caller-supplied ID. -/
example : ((checked? classified).map fun checked =>
    match checked.applyAbsoluteRequiredAt 5 with
    | .error (.notRequired path) =>
        path == ["Order", "Items", "Lines", "Text"]
    | _ => false) = some true := by
  native_decide

/- Duplicate physical rows/cells and incoherent empty classification fail at construction. -/
example : (prepareFlatStringContext world builtinStringPatternCompiler model).toOption.map
    (fun prepared => (
      (match checkDocument prepared "en_US"
        { classified with instantiatedRows := [row1, row1] } with
      | .error (.duplicateRow row) => row == row1
      | _ => false),
      (match checkDocument prepared "en_US"
        { classified with cells := classified.cells ++ [{
            address := { field := 1, path := [] }
            stored := "rejected"
            raw := .parsed (.str "rejected")
          }] } with
      | .error (.duplicateCell address) => address == { field := 1, path := [] }
      | _ => false),
      (match checkDocument prepared "en_US" {
          classified with cells := [
          { address := { field := 2, path := [] }
            stored := ""
            raw := .parsed (.str "not empty") }
        ] } with
      | .error (.incoherentCell address) => address == { field := 2, path := [] }
      | _ => false))) = some (true, true, true) := by
  native_decide

/- **The row list is dense and parent-closed, and these two guards are what make it so.** The
   over-limit case above states that property in a comment and depends on it, and so do several
   accounts outside this module: that a repeatable level holding any row holds row 1, and that a
   child row implies its parent. A gap in the sequence names the missing predecessor; a child
   without its parent names the parent, and the parent check runs first, so a row missing both
   reports the parent rather than the predecessor. The third component is the control that keeps
   the two refusals from being a document format this checker simply never admits.

   This is this project's own representation invariant and claims nothing about the Kernel: the
   wire form is a JSON row **array**, which cannot carry a hole, so no document can present the
   refused shape and no observation could witness a Kernel verdict on it. -/
example : (prepareFlatStringContext world builtinStringPatternCompiler model).toOption.map
    (fun prepared => (
      (match checkDocument prepared "en_US"
        { classified with instantiatedRows := [row1, row3] } with
      | .error (.nonprefixRow row predecessor) => row == row3 && predecessor == row2
      | _ => false),
      (match checkDocument prepared "en_US"
        { classified with instantiatedRows := [line21] } with
      | .error (.missingParentRow row parent) => row == line21 && parent == row2
      | _ => false),
      (checkDocument prepared "en_US"
        { classified with instantiatedRows := [row1, row2, line21] }).toOption.isSome)) =
    some (true, true, true) := by
  native_decide

/- A written nonrepeatable group instance is refused when it names no declared group holding a field, names a
   repeatable group, repeats an earlier instance, is addressed at another depth than its enclosing repeatable
   levels, carries a zero coordinate, or lies under a row the document does not hold; the first refused
   instance in the document's order is the one named. `Box` is a fixed group inside the repeatable `Items`.
   The repeat is placed after a coherent instance of another group, so a test against the first instance
   alone, or against every instance rather than the earlier ones, would name a different instance. -/
private def boxText : FlatFieldDecl :=
  { id := 20, groupPath := ["Order", "Items", "Box"], name := "Text", policy := { kind := .string }
    repeatableScope := [10] }

private def boxModel : FlatModel :=
  { model with fields := model.fields ++ [boxText] }

/-- The instance a document check names as incoherent, `none` when the check admits the document, and a
sentinel for any other result. -/
private def incoherentOccurrence? (rows : List RowAddr) (occurrences : List GroupOccurrence) :
    Option GroupOccurrence :=
  match prepareFlatStringContext world builtinStringPatternCompiler boxModel with
  | .error _ => some { path := ["error"], coordinates := [] }
  | .ok prepared =>
      match checkDocument prepared "en_US" { instantiatedRows := rows, cells := [], groupOccurrences := occurrences } with
      | .ok _ => none
      | .error (.incoherentGroupOccurrence occurrence) => some occurrence
      | .error _ => some { path := ["other"], coordinates := [] }

private def details : GroupOccurrence := { path := ["Order", "Details"], coordinates := [] }
private def order : GroupOccurrence := { path := ["Order"], coordinates := [] }
private def box (row : Nat) : GroupOccurrence := { path := ["Order", "Items", "Box"], coordinates := [row] }

example :
    incoherentOccurrence? [row1] [details, order, box 1] = none ∧
    incoherentOccurrence? [] [details, { path := ["Order", "Missing"], coordinates := [] }] =
      some { path := ["Order", "Missing"], coordinates := [] } ∧
    incoherentOccurrence? [row1] [{ path := ["Order", "Items"], coordinates := [1] }] =
      some { path := ["Order", "Items"], coordinates := [1] } ∧
    incoherentOccurrence? [] [details, order, details] = some details ∧
    incoherentOccurrence? [] [{ details with coordinates := [1] }] = some { details with coordinates := [1] } ∧
    incoherentOccurrence? [row1] [box 0] = some (box 0) ∧
    incoherentOccurrence? [row1] [box 1, box 2] = some (box 2) ∧
    incoherentOccurrence? [row1] [box 2, { path := ["Order", "Missing"], coordinates := [] }] = some (box 2) := by
  native_decide

end A12Kernel.Conformance.CheckedDocument
