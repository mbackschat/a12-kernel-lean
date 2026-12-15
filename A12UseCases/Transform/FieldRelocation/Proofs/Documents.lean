module

public import A12UseCases.Transform.FieldRelocation.Proofs.Relation
import all A12UseCases.Transform.FieldRelocation.Check
import all A12UseCases.Transform.FieldRelocation.Proofs.Relation
import all A12Kernel.Elaboration.StringPattern
import all A12Kernel.Elaboration.CustomField
import all A12Kernel.Elaboration.StringContext
import all A12Kernel.Elaboration.DateRangeRuntimeInput
import all A12Kernel.Elaboration.PartialDateInput
import all A12Kernel.Elaboration.CheckedDocumentAdmission
import all A12Kernel.Elaboration.CheckedDocument
import all A12Kernel.Elaboration.CheckedRequired
import all A12Kernel.Elaboration.CheckedCellOverlay
import all A12Kernel.Elaboration.CheckedGroupPresence
import all A12Kernel.Elaboration.ValidationRelevance
import all A12Kernel.Elaboration.RowEnvironments

@[expose] public section

/-! # One document's data checked against both models of a field relocation

A cell's formal check reads its field's declaration, never where the declaration lies, so the same placed
data gives the same checked cells, and the generated requirements fire at the same addresses.
-/

namespace A12UseCases.Transform

open A12Kernel

namespace FieldRelocation

private theorem preparedDeclaration {declaration : FlatFieldDecl} {prepared : PreparedDeclaredStringField compile}
    (held : prepareDeclaredStringDeclaration compile declaration = .ok prepared) :
    prepared.declaration = declaration := by
  unfold prepareDeclaredStringDeclaration at held
  repeat' split at held
  all_goals first | cases held; done | (cases held; rfl)

/-- Exactly the declarations with an effective pattern are prepared. -/
private theorem preparedPatterns_iff : ∀ {fields : List FlatFieldDecl} {prepared},
    prepareDeclaredStringPatterns compile fields = .ok prepared → ∀ declaration,
      (∃ entry ∈ prepared, entry.declaration = declaration) ↔
        declaration ∈ fields ∧ declaration.effectiveStringPatternSource.isSome = true
  | [], _, held, declaration => by cases held; simp
  | first :: rest, _, held, declaration => by
      unfold prepareDeclaredStringPatterns at held
      split at held
      · next absent =>
          rw [preparedPatterns_iff held declaration]
          constructor
          · rintro ⟨member, some⟩; exact ⟨.tail _ member, some⟩
          · rintro ⟨member, some⟩
            cases member with
            | head => simp [absent] at some
            | tail _ member => exact ⟨member, some⟩
      · next source present =>
          simp only [bind, Except.bind, pure, Except.pure] at held
          split at held
          · cases held
          · next entry entryHeld =>
              split at held
              · cases held
              · next entries entriesHeld =>
                  cases held
                  have same := preparedDeclaration entryHeld
                  have more := preparedPatterns_iff entriesHeld declaration
                  constructor
                  · rintro ⟨other, member, rfl⟩
                    cases member with
                    | head => exact ⟨same ▸ .head _, by rw [same, present]; rfl⟩
                    | tail _ member =>
                        have := more.mp ⟨other, member, rfl⟩
                        exact ⟨.tail _ this.1, this.2⟩
                  · rintro ⟨member, some⟩
                    cases member with
                    | head => exact ⟨entry, .head _, same⟩
                    | tail _ member =>
                        have ⟨other, held, named⟩ := more.mpr ⟨member, some⟩
                        exact ⟨other, .tail _ held, named⟩

/-- Exactly the custom declarations are prepared, each with the validator its type name resolves to. -/
private theorem preparedCustom_iff : ∀ {fields : List FlatFieldDecl} {prepared},
    prepareCustomDeclarations world fields = .ok prepared →
      (∀ declaration, (∃ entry ∈ prepared, entry.declaration = declaration) ↔
        declaration ∈ fields ∧ declaration.customType.isSome = true) ∧
      ∀ entry ∈ prepared, ∃ named, entry.declaration.customType = some named ∧
        elaborateCustomFieldType world named = .ok entry.customType
  | [], _, held => by cases held; simp
  | first :: rest, _, held => by
      unfold prepareCustomDeclarations at held
      split at held
      · next absent =>
          have ⟨more, resolved⟩ := preparedCustom_iff held
          refine ⟨fun declaration => (more declaration).trans ⟨?_, ?_⟩, resolved⟩
          · rintro ⟨member, some⟩; exact ⟨.tail _ member, some⟩
          · rintro ⟨member, some⟩
            cases member with
            | head => simp [absent] at some
            | tail _ member => exact ⟨member, some⟩
      · next named present =>
          simp only [bind, Except.bind, pure, Except.pure] at held
          split at held
          · cases held
          · next customType typeHeld =>
              split at held
              · cases held
              · next entries entriesHeld =>
                  cases held
                  have ⟨more, resolved⟩ := preparedCustom_iff entriesHeld
                  refine ⟨fun declaration => ⟨?_, ?_⟩, ?_⟩
                  · rintro ⟨other, member, rfl⟩
                    cases member with
                    | head => exact ⟨.head _, by simp [present]⟩
                    | tail _ member =>
                        have := (more _).mp ⟨other, member, rfl⟩
                        exact ⟨.tail _ this.1, this.2⟩
                  · rintro ⟨member, some⟩
                    cases member with
                    | head => exact ⟨_, .head _, rfl⟩
                    | tail _ member =>
                        have ⟨other, held, same⟩ := (more _).mpr ⟨member, some⟩
                        exact ⟨other, .tail _ held, same⟩
                  · intro entry member
                    cases member with
                    | head => exact ⟨named, present, typeHeld⟩
                    | tail _ member => exact resolved entry member

/-- A declaration's pattern check, named without its location. -/
private def patternCheck (compile : StringPatternCompiler) (declaration : FlatFieldDecl) (raw : RawCell) :
    CheckedCell :=
  match declaration.effectiveStringPatternSource with
  | none => declaration.checkRaw raw
  | some source => match compile source with
    | .compiled accepts => declaration.stringPolicy.checkRawWithPattern (some accepts) raw
    | _ => malformedCheckedCell

private theorem declaration_unique {model : FlatModel} {id : FieldId} {declaration other : FlatFieldDecl}
    (found : model.lookupUniqueId id = .ok declaration) (member : other ∈ model.fields) (same : other.id = id) :
    other = declaration := by
  subst same
  have := lookupUniqueId_of_mem member (by rw [found]; rfl)
  rw [found] at this
  exact (Except.ok.inj this).symm

private theorem patternRead {model : FlatModel} (prepared : PreparedFlatStringPatterns model compile)
    (held : prepareDeclaredStringPatterns compile model.fields = .ok prepared.fields) {id : FieldId}
    {declaration : FlatFieldDecl} (found : model.lookupUniqueId id = .ok declaration) (raw : RawFlatContext) :
    (prepared.checkContext raw).read id = patternCheck compile declaration (raw.read id) := by
  have ⟨member, named⟩ := lookupUniqueId_ok_mem found
  have entries := preparedPatterns_iff held
  simp only [PreparedFlatStringPatterns.checkContext, found, patternCheck]
  cases looked : prepared.lookup? id with
  | none =>
      cases source : declaration.effectiveStringPatternSource with
      | none => simp [FlatModel.checkContext, found]
      | some _ =>
          have ⟨entry, listed, same⟩ := (entries declaration).mpr ⟨member, by rw [source]; rfl⟩
          have := List.find?_eq_none.mp looked entry listed
          simp [same, named] at this
  | some entry =>
      have listed := List.mem_of_find?_eq_some looked
      have matched : entry.declaration.id = id := by simpa using List.find?_some looked
      have declared := (entries entry.declaration).mp ⟨entry, listed, rfl⟩
      have same := declaration_unique found declared.1 matched
      have coherent := entry.patternCoherent
      rw [same] at declared coherent
      simp only [same, BEq.rfl, ↓reduceIte, PreparedDeclaredStringField.checkRaw]
      unfold DeclaredStringPatternCoherent at coherent
      cases source : declaration.effectiveStringPatternSource with
      | none => rw [source] at declared; cases declared.2
      | some _ =>
          cases pattern : entry.pattern with
          | none => simp [source, pattern] at coherent
          | some admitted =>
              simp only [source, pattern] at coherent
              have compiled := admitted.compiledSource
              rw [coherent] at compiled
              simp [compiled]

/-- A declaration's whole prepared check: its registered validator, or its pattern check. -/
private def preparedCheck (world : World) (compile : StringPatternCompiler) (locale : String)
    (declaration : FlatFieldDecl) (raw : RawCell) : CheckedCell :=
  match declaration.customType with
  | none => patternCheck compile declaration raw
  | some named => match elaborateCustomFieldType world named with
    | .ok customType => customType.checkValueRaw locale raw
    | .error _ => malformedCheckedCell

private theorem preparedRead {model : FlatModel} [FlatModel.Validity model]
    {prepared : PreparedFlatStringContext model compile}
    (held : prepareFlatStringContext world compile model = .ok prepared) {id : FieldId}
    {declaration : FlatFieldDecl} (found : model.lookupUniqueId id = .ok declaration)
    (locale : String) (raw : RawFlatContext) :
    (prepared.checkContext locale raw).read id = preparedCheck world compile locale declaration (raw.read id) := by
  have ⟨member, named⟩ := lookupUniqueId_ok_mem found
  unfold prepareFlatStringContext at held
  split at held
  · cases held
  split at held
  · cases held
  next patterns patternsHeld =>
  split at held
  · cases held
  next customs customsHeld =>
  cases held
  have ⟨entries, resolved⟩ := preparedCustom_iff customsHeld
  simp only [PreparedFlatStringContext.checkContext, PreparedFlatCustomFields.checkContextOver, found,
    preparedCheck]
  cases looked : PreparedFlatCustomFields.lookup? (model := model) ⟨customs⟩ id with
  | none =>
      cases custom : declaration.customType with
      | none => exact patternRead ⟨patterns, _⟩ patternsHeld found raw
      | some _ =>
          have ⟨entry, listed, same⟩ := (entries declaration).mpr ⟨member, by rw [custom]; rfl⟩
          have := List.find?_eq_none.mp looked entry listed
          simp [same, named] at this
  | some entry =>
      have listed := List.mem_of_find?_eq_some looked
      have matched : entry.declaration.id = id := by simpa using List.find?_some looked
      have declared := (entries entry.declaration).mp ⟨entry, listed, rfl⟩
      have same := declaration_unique found declared.1 matched
      have ⟨type, carried, elaborated⟩ := resolved entry listed
      rw [same] at carried
      have owned : entry.customType.declaration = type := by
        unfold elaborateCustomFieldType at elaborated
        cases validator : requireCustomFieldValidator world type.name with
        | error _ => rw [validator] at elaborated; cases elaborated
        | ok _ =>
            rw [validator] at elaborated
            exact (congrArg CheckedCustomFieldType.declaration (Except.ok.inj elaborated)).symm
      simp [same, carried, owned, elaborated]

section Documents

variable {move : FieldRelocation} {origin : GroupPath} {source target : FlatModel}

private theorem validatedCell_lookup {model : FlatModel} {hasRow : RowAddr → Bool} {address : CellAddr}
    {declaration : FlatFieldDecl} (placed : validateCellAddress model hasRow address = .ok declaration) :
    model.lookupUniqueId address.field = .ok declaration := by
  unfold validateCellAddress validateCellAddressShape at placed
  cases found : model.lookupUniqueId address.field with
  | error _ => simp [found, Except.mapError, bind, Except.bind] at placed
  | ok other =>
    simp only [found, Except.mapError, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at placed
    by_cases depth : address.path.length = other.repeatableScope.length
    · cases zero : address.path.any (· == 0)
      · simp only [depth, zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at placed
        split at placed
        · cases placed
        · cases placed; rfl
      · simp [depth, zero] at placed
    · simp [depth] at placed

/-- What a partial-Date certificate keeps to read text. -/
private def partialDateFacts (declaration : FlatFieldDecl) : Option (FullDateTargetFormat × TemporalPartialMode) := do
  let field ← declaration.toTemporalField?
  guard (field.kind = .date ∧ field.components = TemporalComponents.fullDate)
  let policy ← declaration.toTemporalTargetPolicy?
  guard (policy.partialMode ≠ .full)
  let format ← FullDateTargetFormat.ofSource? policy.format
  some (format, policy.partialMode)

private theorem partialDateFacts_eq (declaration : FlatFieldDecl) :
    match certifyPartialDateInputField declaration with
    | .ok checked => partialDateFacts declaration = some (checked.format, checked.mode)
    | .error _ => partialDateFacts declaration = none := by
  have read : ∀ result, certifyPartialDateInputField declaration = result → match result with
      | .ok checked => partialDateFacts declaration = some (checked.format, checked.mode)
      | .error _ => partialDateFacts declaration = none := by
    intro result held
    unfold certifyPartialDateInputField at held
    repeat' split at held
    all_goals subst held
    all_goals simp [partialDateFacts, guard, failure, *]
  exact read _ rfl

/-- A partial-Date certificate admits text by the declared field and policy alone. -/
private theorem partialDate_alike {first second : FlatFieldDecl}
    (facts : partialDateFacts second = partialDateFacts first) :
    match certifyPartialDateInputField second, certifyPartialDateInputField first with
    | .ok after, .ok before =>
        ∀ profile text, after.admitsPartiallyKnownText profile text = before.admitsPartiallyKnownText profile text
    | .error _, .error _ => True
    | _, _ => False := by
  have after := partialDateFacts_eq second
  have before := partialDateFacts_eq first
  cases left : certifyPartialDateInputField second <;> cases right : certifyPartialDateInputField first <;>
    simp only [left, right] at after before ⊢
  · rw [facts, before] at after; cases after
  · rw [facts, before] at after; cases after
  · next ok other =>
      rw [facts, before] at after
      simp only [Option.some.injEq, Prod.mk.injEq] at after
      obtain ⟨format, mode⟩ := after
      cases ok; cases other
      simp only at format mode
      subst format mode
      intro profile text
      simp only [CheckedPartialDateInputField.admitsPartiallyKnownText,
        CheckedPartialDateInputField.classifyStored]
      generalize classifyPartialDateStored _ profile _ text = cell
      cases cell with
      | admitted value => cases value with | _ value _ => cases value <;> rfl
      | _ => rfl

private theorem relocatedCoherence (zone : source.timeZoneId = target.timeZoneId)
    (baseYear : source.baseYear = target.baseYear)
    (ranges : dateRangePolicies target = dateRangePolicies source) (input : ClassifiedCellInput) (declaration : FlatFieldDecl) :
    input.canonicalScalarCoherent target (move.place declaration) =
      input.canonicalScalarCoherent source declaration := by
  have range (policy : DateRangeDeclarationPolicy) (text : String) :
      target.classifyRuntimeDateRange policy text = source.classifyRuntimeDateRange policy text := by
    unfold dateRangePolicies at ranges
    simp only [FlatModel.classifyRuntimeDateRange, FlatModel.dateRangeRuntimePolicy, ranges, zone, baseYear]
  unfold place
  split
  · unfold ClassifiedCellInput.canonicalScalarCoherent
    simp only [range, zone]
    split
    · rfl
    · rfl
    · have alike := partialDate_alike (first := declaration)
        (second := { declaration with groupPath := move.groupPath, name := move.name }) rfl
      split at alike
      · next after before => simp only [after, before, alike]
      · next after before => simp only [after, before]
      · exact alike.elim
    · rfl
    · rfl
  · unfold ClassifiedCellInput.canonicalScalarCoherent
    simp only [range, zone]

/-- **One placed cell is checked alike against both models**, its refusals included. -/
private theorem relocatedCell (related : move.Relates origin source target)
    [FlatModel.Validity source] [FlatModel.Validity target]
    {preparedBefore : PreparedFlatStringContext source compile}
    {preparedAfter : PreparedFlatStringContext target compile}
    (heldBefore : prepareFlatStringContext world compile source = .ok preparedBefore)
    (heldAfter : prepareFlatStringContext world compile target = .ok preparedAfter)
    (locale : String) (hasRow : RowAddr → Bool) (input : ClassifiedCellInput) :
    checkPlacedCell preparedAfter locale hasRow input = checkPlacedCell preparedBefore locale hasRow input := by
  have attributes := related.attributes
  simp only [sameModelAttributes, Bool.and_eq_true, beq_iff_eq] at attributes
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, charset⟩, _⟩, baseYear⟩, zone⟩ := attributes
  unfold checkPlacedCell
  rw [Agrees.cellAddress related]
  cases placed : validateCellAddress source hasRow input.address with
  | error _ => rfl
  | ok declaration =>
    have found := validatedCell_lookup placed
    have foundAfter : target.lookupUniqueId input.address.field = .ok (move.place declaration) := by
      rw [related.lookup, found]; rfl
    have coherent : input.canonicalScalarCoherent target (move.place declaration) =
        input.canonicalScalarCoherent source declaration := by
      exact relocatedCoherence zone baseYear related.dateRanges input declaration
    have check (raw : RawFlatContext) :
        (preparedAfter.checkContext locale raw).read input.address.field =
          (preparedBefore.checkContext locale raw).read input.address.field := by
      rw [preparedRead heldAfter foundAfter, preparedRead heldBefore found]
      unfold place; split <;> rfl
    simp only [Except.map, bind, Except.bind, coherent, check, place_scope, place_policy,
      place_stringValueMode, place_numericTarget, related.overLimit, charset]

/-- **The same stored data checks to agreeing documents.** Either check may still refuse on its own: a
listed occurrence of a group needs a field beneath it, which the move can take away or supply. -/
theorem relocatedDocuments_agree (related : move.Relates origin source target)
    [FlatModel.Validity source] [FlatModel.Validity target]
    {preparedBefore : PreparedFlatStringContext source compile}
    {preparedAfter : PreparedFlatStringContext target compile}
    (heldBefore : prepareFlatStringContext world compile source = .ok preparedBefore)
    (heldAfter : prepareFlatStringContext world compile target = .ok preparedAfter)
    {locale : String} {data : DocumentData} {before : CheckedDocument source} {after : CheckedDocument target}
    (checkedBefore : checkDocument preparedBefore locale data = .ok before)
    (checkedAfter : checkDocument preparedAfter locale data = .ok after) :
    Agrees before after := by
  have cells : checkPlacedCell preparedAfter locale data.instantiatedRows.contains =
      checkPlacedCell preparedBefore locale data.instantiatedRows.contains := by
    funext input; exact relocatedCell related heldBefore heldAfter locale _ input
  have placed {model : FlatModel} {prepared : PreparedFlatStringContext model compile}
      {checked : CheckedDocument model} (held : checkDocument prepared locale data = .ok checked) :
      checked.source = data ∧
        data.cells.mapM (checkPlacedCell prepared locale data.instantiatedRows.contains) =
          .ok checked.checkedCells := by
    unfold checkDocument checkDocumentWith at held
    simp only [bind, Except.bind, pure, Except.pure] at held
    repeat' split at held
    all_goals first | cases held; done | skip
    all_goals (cases held; exact ⟨rfl, by assumption⟩)
  have ⟨sourceBefore, cellsBefore⟩ := placed checkedBefore
  have ⟨sourceAfter, cellsAfter⟩ := placed checkedAfter
  rw [cells, cellsBefore] at cellsAfter
  have same := Except.ok.inj cellsAfter
  exact {
    rows := by rw [sourceBefore, sourceAfter]
    placement := fun address => by simp only [CheckedDocument.placementAt?, same]
    cells := fun placement => by rw [same] }

private theorem mem_flatMapM {step : α → Except ε (List β)} : ∀ {items : List α} {results : List β},
    items.flatMapM step = .ok results →
      (∀ item ∈ items, ∃ found, step item = .ok found) ∧
        ∀ value, value ∈ results ↔ ∃ item ∈ items, ∃ found, step item = .ok found ∧ value ∈ found
  | [], results, held => by
      simp only [List.flatMapM_nil, pure, Except.pure, Except.ok.injEq] at held; subst held; simp
  | first :: rest, results, held => by
      rw [List.flatMapM_cons] at held
      cases left : step first with
      | error _ => simp [left, bind, Except.bind] at held
      | ok found =>
        cases right : rest.flatMapM step with
        | error _ => simp [left, right, bind, Except.bind] at held
        | ok more =>
          simp only [left, right, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at held
          subst held
          have ⟨every, members⟩ := mem_flatMapM right
          exact ⟨by simpa [left] using every, fun value => by simp [left, members]⟩

/-- One declaration's generated evaluations, addresses and verdicts included. -/
private theorem relocatedRequirement (related : move.Relates origin source target)
    {before : CheckedDocument source} {after : CheckedDocument target} (agrees : Agrees before after)
    {declaration : FlatFieldDecl} {requirement : RequirednessScope}
    (gate : ∀ group, requirement = .relativeTo group → move.keepsGroup origin group = true) :
    after.requiredEvaluationsFor .full after.source.instantiatedRows after.checkedCells
        (move.place declaration) requirement =
      before.requiredEvaluationsFor .full before.source.instantiatedRows before.checkedCells
        declaration requirement := by
  have gates (group : GroupPath) (keeps : move.keepsGroup origin group = true) (environment : Env) :
      CheckedDocument.requiredGate target .full after.source.instantiatedRows after.checkedCells group environment =
        CheckedDocument.requiredGate source .full before.source.instantiatedRows before.checkedCells group
          environment :=
    agrees.groupPresence related keeps environment .fullyRelevant false []
  unfold CheckedDocument.requiredEvaluationsFor CheckedDocument.requiredEvaluationsWith
    CheckedDocument.actualRowEnvironments FlatModel.actualRowEnvironments FlatModel.actualRowEnvironmentsIn
  have covers (model : FlatModel) (path : List String) (environment : Env) :
      ValidationRelevanceScope.full.coversCell model path environment = true := rfl
  simp only [place_id, place_scope, related.overLimit, related.atLevel, related.scopeFor, agrees.rows,
    agrees.read related, covers]
  cases requirement with
  | absolute => rfl
  | relativeTo group =>
      have same := fun environment => gates group (gate group rfl) environment
      simp only [agrees.rows] at same
      simp only [same]

private theorem relocatedScope (related : move.Relates origin source target) {declaration : FlatFieldDecl}
    (member : declaration ∈ source.fields) :
    target.requirednessScopeFor (move.place declaration) = source.requirednessScopeFor declaration := by
  by_cases same : declaration.id = move.field
  · obtain ⟨moved, found, origin, scope⟩ := related.moved
    have := declaration_unique found member same
    subst this
    have gate := related.requirement declaration member
    unfold FlatModel.requirednessScopeFor at gate ⊢
    simp only [place, same, ↓reduceIte, scope] at gate ⊢
    cases required : declaration.requiredness with
    | none => rfl
    | some option =>
        cases option with
        | relativeToParent =>
            have := gate declaration.groupPath (by simp [required])
            simp only [this, origin]
        | absoluteOrNearestRepeatableAncestor => rfl
  · simp only [place, same, ↓reduceIte, FlatModel.requirednessScopeFor, related.atLevel, related.scopeFor]

/-- The evaluations full validation generates for one declaration. -/
private def generatedFor (checked : CheckedDocument model) (declaration : FlatFieldDecl) :
    Except CheckedRequiredError (List RequiredEvaluation) := do
  let scope ← (model.requirednessScopeFor declaration).mapError .model
  match scope with
  | none => pure []
  | some requirement =>
      checked.requiredEvaluationsFor .full checked.source.instantiatedRows checked.checkedCells declaration
        requirement

/-- **The generated requirements fire at the same addresses with the same verdicts.** Their order follows
the fields' declaration order, which a move changes. -/
theorem relocatedRequirements (related : move.Relates origin source target)
    {before : CheckedDocument source} {after : CheckedDocument target} (agrees : Agrees before after)
    {evaluationsBefore evaluationsAfter : List RequiredEvaluation}
    (heldBefore : before.fullRequiredEvaluations = .ok evaluationsBefore)
    (heldAfter : after.fullRequiredEvaluations = .ok evaluationsAfter) (evaluation : RequiredEvaluation) :
    evaluation ∈ evaluationsAfter ↔ evaluation ∈ evaluationsBefore := by
  change source.fields.flatMapM (generatedFor before) = _ at heldBefore
  change target.fields.flatMapM (generatedFor after) = _ at heldAfter
  rw [(mem_flatMapM heldBefore).2, (mem_flatMapM heldAfter).2]
  have step (declaration : FlatFieldDecl) (member : declaration ∈ source.fields) :
      generatedFor after (move.place declaration) = generatedFor before declaration := by
    unfold generatedFor
    rw [relocatedScope related member]
    cases needed : source.requirednessScopeFor declaration with
    | error _ => rfl
    | ok scope =>
      cases scope with
      | none => rfl
      | some requirement =>
        refine relocatedRequirement related agrees fun group relative => ?_
        subst relative
        have gate := related.requirement declaration member group needed
        split at gate
        · rw [keepsGroup_iff, gate]
        · exact gate
  constructor
  · rintro ⟨_, listed, found, held, present⟩
    obtain ⟨prior, member, rfl⟩ := (related.fields_iff _).mp listed
    exact ⟨prior, member, found, (step prior member).symm.trans held, present⟩
  · rintro ⟨prior, member, found, held, present⟩
    exact ⟨_, (related.fields_iff _).mpr ⟨prior, member, rfl⟩, found, (step prior member).trans held, present⟩

/-- The placement a mandatory finding leaves at one address. -/
private def withFindingAt (checked : CheckedDocument model) (address : CellAddr) : CheckedCellPlacement :=
  match checked.placementAt? address with
  | some placement => { placement with cell := placement.cell.withFinding .required }
  | none => { address, cell := (checkAdmittedRawCell .empty).withFinding .required }

private theorem withFindingAt_address (checked : CheckedDocument model) (address : CellAddr) :
    (withFindingAt checked address).address = address := by
  unfold withFindingAt CheckedDocument.placementAt?
  split
  · next found => simpa using List.find?_some found
  · rfl

private theorem findingCells (checked : CheckedDocument model) (evaluations : List RequiredEvaluation) :
    (checked.withRequiredFindings evaluations).checkedCells =
      (checked.checkedCells.filter fun placement =>
        !(RequiredEvaluation.mandatoryAddresses evaluations).contains placement.address) ++
        (RequiredEvaluation.mandatoryAddresses evaluations).map (withFindingAt checked) := by
  change overlayKept [] ((RequiredEvaluation.mandatoryAddresses evaluations).map (withFindingAt checked))
      checked.checkedCells ++ _ = _
  congr 1
  unfold overlayKept
  refine List.filter_congr fun placement _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [List.any_map, Function.comp_def, withFindingAt_address, List.contains_eq_mem, List.not_mem_nil,
    decide_false, Bool.not_false, Bool.true_and, Bool.not_eq_true', List.any_eq_false, beq_iff_eq,
    decide_eq_false_iff_not]
  exact ⟨fun absent member => absent _ member rfl, fun absent _ member same => absent (same ▸ member)⟩

private theorem findingPlacement (checked : CheckedDocument model) (evaluations : List RequiredEvaluation)
    (address : CellAddr) :
    (checked.withRequiredFindings evaluations).placementAt? address =
      if address ∈ RequiredEvaluation.mandatoryAddresses evaluations then some (withFindingAt checked address)
      else checked.placementAt? address := by
  unfold CheckedDocument.placementAt?
  rw [findingCells, List.find?_append, List.find?_filter, List.find?_map]
  split
  · next member =>
      have first : checked.checkedCells.find? (fun placement =>
          decide ((!(RequiredEvaluation.mandatoryAddresses evaluations).contains placement.address) = true ∧
            (placement.address == address) = true)) = none := by
        rw [List.find?_eq_none]
        intro placement _ held
        simp only [List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at held
        rw [held.2] at held
        simp [member] at held
      rw [first]
      cases found : (RequiredEvaluation.mandatoryAddresses evaluations).find?
          ((fun placement : CheckedCellPlacement => placement.address == address) ∘ withFindingAt checked) with
      | none =>
          have := List.find?_eq_none.mp found address member
          simp [withFindingAt_address] at this
      | some other =>
          have := List.find?_some found
          simp only [Function.comp, withFindingAt_address, beq_iff_eq] at this
          simp [this]
  · next absent =>
      have last : (RequiredEvaluation.mandatoryAddresses evaluations).find?
          ((fun placement : CheckedCellPlacement => placement.address == address) ∘ withFindingAt checked) =
            none := by
        rw [List.find?_eq_none]
        intro other listed held
        simp only [Function.comp, withFindingAt_address, beq_iff_eq] at held
        exact absent (held ▸ listed)
      rw [last, Option.map_none, Option.or_none]
      congr 1
      funext placement
      by_cases same : placement.address = address <;> simp [same, absent]

/-- **The documents full validation's authored rules run on agree**, the generated findings attached. -/
theorem relocatedFindings (related : move.Relates origin source target)
    {before fullBefore : CheckedDocument source} {after fullAfter : CheckedDocument target}
    (agrees : Agrees before after) (heldBefore : before.fullValidationDocument = .ok fullBefore)
    (heldAfter : after.fullValidationDocument = .ok fullAfter) : Agrees fullBefore fullAfter := by
  unfold CheckedDocument.fullValidationDocument at heldBefore heldAfter
  cases left : before.fullRequiredEvaluations with
  | error _ => simp [left, Except.map] at heldBefore
  | ok evaluationsBefore =>
    cases right : after.fullRequiredEvaluations with
    | error _ => simp [right, Except.map] at heldAfter
    | ok evaluationsAfter =>
      simp only [left, right, Except.map, Except.ok.injEq] at heldBefore heldAfter
      subst heldBefore heldAfter
      have fired : ∀ address, address ∈ RequiredEvaluation.mandatoryAddresses evaluationsAfter ↔
          address ∈ RequiredEvaluation.mandatoryAddresses evaluationsBefore := fun address => by
        simp only [RequiredEvaluation.mandatoryAddresses, List.mem_filterMap,
          relocatedRequirements related agrees left right]
      have finding : withFindingAt after = withFindingAt before := by
        funext address; simp only [withFindingAt, agrees.placement]
      exact {
        rows := agrees.rows
        placement := fun address => by simp only [findingPlacement, fired, finding, agrees.placement]
        cells := fun placement => by
          simp only [findingCells, List.mem_append, List.mem_filter, List.mem_map, List.contains_eq_mem, fired,
            finding, agrees.cells] }

end Documents

end FieldRelocation

end A12UseCases.Transform
