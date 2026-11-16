module

public import A12Kernel.Elaboration.CheckedIndexPreliminary
public import A12Kernel.Semantics.MessageCacheOrder

@[expose] public section

namespace A12Kernel

inductive CheckedMessageCacheError where
  | model (error : ResolveError)
  | document (error : CheckedDocumentError)
  | binding (error : EnvBindingError)
  | missingCapacity (group : GroupPath)
  | unknownGroup (group : RepeatableLevel)
  | coordinateRange
  | missingInternalName (field : FieldId)
  | hostOrder (error : MessageCacheOrderError)
  deriving Repr, DecidableEq

/-- The first index from `index` on whose `{base}_{index}` name `reserved` does not hold, trying at most
`fuel` indices. -/
def messageFirstFreeSuffix (reserved : Array (List String)) (base : String) : Nat → Nat → Nat
  | 0, index => index
  | fuel + 1, index =>
      let candidate := s!"{base}_{index}"
      if (reserved.getD ((hash candidate).toNat % reserved.size) []).contains candidate then
        messageFirstFreeSuffix reserved base fuel (index + 1)
      else index

/-- Model-wide internal names, including reservations for authored suffix-shaped names. Lexical full-path
order is measured in UTF-16 units, independently of declaration order. A field whose name another field
shares takes the first `{name}_{index}` that neither an authored name nor an earlier assigned name holds.

The names depend on the model alone. Each field's sort key is computed once, the authored and assigned names
are filed by hash, and each shared name resumes its suffix search where its last one stopped: reservations
only grow, so its first free index never decreases. Sorting by keys computed in the comparison, counting
every name against every other, and searching each suffix from zero through a list of the names reserved
so far made the message cache of every document grow with the model's fields squared (2026-11-16). -/
def FlatModel.messageFieldNames (model : FlatModel) : List (FieldId × String) := Id.run do
  let names := model.fields.map (·.name)
  -- Authored and assigned names together number at most twice the fields.
  let slots := 2 * names.length + 1
  let slotOf (name : String) := (hash name).toNat % slots
  let authored := slotted slots (fun name => (hash name).toNat) names
  let ordered := (model.fields.map fun declaration =>
      (messageNameUnits (String.intercalate "/" declaration.path), declaration)).mergeSort
    fun left right => compare left.1 right.1 != .gt
  let mut reserved := authored
  let mut reservedCount := names.length
  let mut resume : Array (List (String × Nat)) := Array.replicate slots []
  let mut assigned : Array (FieldId × String) := #[]
  for (_, declaration) in ordered do
    let base := declaration.name
    let name ← if ((authored.getD (slotOf base) []).filter (· == base)).length == 1 then pure base
      else do
        let start := (((resume.getD (slotOf base) []).find? (·.1 == base)).map (·.2)).getD 0
        let suffix := messageFirstFreeSuffix reserved base (reservedCount + 1) start
        resume := resume.modify (slotOf base) fun entries => (base, suffix) :: entries.filter (·.1 != base)
        pure s!"{base}_{suffix}"
    reserved := reserved.modify (slotOf name) (name :: ·)
    reservedCount := reservedCount + 1
    assigned := assigned.push (declaration.id, name)
  return assigned.toList

private def fullCoordinates (model : FlatModel) (path : GroupPath) (environment : Env) :
    Except CheckedMessageCacheError (List Nat) :=
  path.zipIdx.mapM fun (_, depth) => do
    let coordinate ← match model.repeatableGroupAtPath? (path.take (depth + 1)) with
      | none => pure 1
      | some group => environment.bindingAt group.level |>.mapError .binding
    if coordinate > 2147483647 then throw .coordinateRange
    pure coordinate

private def messageKey (declaration : FlatFieldDecl) (cell : CheckedCell)
    (stored : Option String) : Option SemanticIndexKey :=
  match declaration.policy.kind, observeCell .validation cell with
  | .number _, .value (.num value) => some (.number value)
  | .number _, _ => none
  | _, .value _ => stored.map (fun text => .text (normalizeEvaluatedString text))
  | _, _ => none

/-- Base formal admission supplies keys before generated uniqueness findings hide duplicate values. -/
@[no_expose] def CheckedDocument.messageKeyAt? (checked : CheckedDocument model)
    (address : CellAddr) : Option SemanticIndexKey := do
  let declaration ← (model.lookupUniqueId address.field).toOption
  let cell ← (checked.read address).toOption
  messageKey declaration cell (checked.storedTextAt address)

/-- Dynamic reference queries use the authored-rule view, including defaults and generated invalidity; cache population uses the earlier base view. -/
@[no_expose] def CheckedIndexPreliminary.messageQueryKeyAt? (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) : Option SemanticIndexKey := do
  let declaration ← (model.lookupUniqueId address.field).toOption
  let cell ← (preliminary.readAuthoredValidation address).toOption
  messageKey declaration cell (preliminary.defaultStoredAt? address |>.orElse fun _ =>
    preliminary.base.storedTextAt address)

private def associationAt (model : FlatModel) (address : CellAddr)
    (key : SemanticIndexKey) : Option MessageIndexInsertion := do
  let group ← (model.groupsWithIndexField address.field).head?
  let row ← address.path.getLast?
  pure { group := group.level, parentPath := address.path.dropLast, row, key }

private def populationForScope (checked : CheckedDocument model)
    (relevance : ValidationRelevanceScope) :
    Except CheckedMessageCacheError (List MessageCachePopulationEntry) := do
  -- Filed by field id: finding each placed cell's name in the list cost the document's cells times the
  -- model's fields.
  let names := model.messageFieldNames
  let nameSlots := names.length + 1
  let nameAt := slotted nameSlots (·.1) names
  let mut population : Array MessageCachePopulationEntry := #[]
  for row in checked.source.instantiatedRows do
    let some group := model.repeatableGroupAtLevel? row.group
      | throw (.unknownGroup row.group)
    let some maximum := group.repeatability | throw (.missingCapacity group.path)
    let scope := model.repeatableScopeForGroupPath group.path
    let some overLimit := model.addressOverLimit? scope row.path
      | throw (.missingCapacity group.path)
    let environment := scope.zip row.path
    let relevant := match relevance with
      | .full => true
      | .partialSet entities => entities.any (·.touchesGroup model group.path environment)
    if maximum > 1 && !overLimit && relevant then
      let coordinates ← fullCoordinates model group.path (scope.zip row.path)
      population := population.push { hash := messageIdentifierHash ("/" ++ String.intercalate "/" group.path) coordinates }
  for placement in checked.checkedCells do
    let declaration ← model.lookupUniqueId placement.address.field |>.mapError .model
    let environment := declaration.repeatableScope.zip placement.address.path
    if !relevance.coversCell model declaration.path environment then continue
    if !placement.cell.rawPresent || (placement.storedText.getD "").isEmpty then continue
    if !placement.cell.findings.isEmpty then continue
    let some (_, name) := (nameAt.getD (declaration.id % nameSlots) []).find? (·.1 == declaration.id)
      | throw (.missingInternalName declaration.id)
    let coordinates ← fullCoordinates model declaration.path
      (declaration.repeatableScope.zip placement.address.path)
    population := population.push {
      hash := messageIdentifierHash name coordinates
      association := (checked.messageKeyAt? placement.address).bind
        (associationAt model placement.address) }
  return population.toList

/-- Full-validation population before index defaults and generated findings. Unrelated admitted fields and in-capacity group placeholders retain their hash contribution. -/
@[no_expose] def CheckedDocument.messageCachePopulation (checked : CheckedDocument model) :
    Except CheckedMessageCacheError (List MessageCachePopulationEntry) :=
  populationForScope checked .full

/-- Partial population admits relevant cells and touched ancestor groups before host ordering.
The checked view owns normalized relevance and globals (spec/10 §5). -/
@[no_expose] def CheckedPartialPreliminary.messageCachePopulation (view : CheckedPartialPreliminary model) :
    Except CheckedMessageCacheError (List MessageCachePopulationEntry) :=
  populationForScope view.index.base view.relevance

/-- Derive a lookup-equivalent cache where the capacity envelope and bucket history settle every association. Kernel document traversal visits each group’s physical rows in ascending order; unrelated field order remains unspecified. Full-validation index defaults are appended after the original population, independently of its hash capacity. -/
@[no_expose] def CheckedIndexPreliminary.deriveMessageCache (preliminary : CheckedIndexPreliminary model) :
    Except CheckedMessageCacheError MessageIndexCache := do
  let population ← preliminary.base.messageCachePopulation
  let cache ← deriveMessageIndexCache population .ascendingPhysical |>.mapError .hostOrder
  let defaults := preliminary.base.indexCacheDefaults.filterMap fun entry =>
    associationAt model entry.address (.text entry.stored)
  return { insertions := cache.insertions ++ defaults }

/-- Partial calls never append full-validation index defaults; duplicate associations still
come from base formal admission before generated findings (spec/04 and spec/10). -/
def CheckedPartialPreliminary.deriveMessageCache (view : CheckedPartialPreliminary model) :
    Except CheckedMessageCacheError MessageIndexCache := do
  let population ← view.messageCachePopulation
  deriveMessageIndexCache population .ascendingPhysical |>.mapError .hostOrder

/-- Prepare full-call lookup without requiring unrelated host-sensitive associations to settle. Strict whole-cache materialization remains available through `deriveMessageCache`. -/
@[no_expose] def CheckedIndexPreliminary.messageCacheContext (preliminary : CheckedIndexPreliminary model) :
    Except CheckedMessageCacheError MessageIndexContext := do
  let population ← preliminary.base.messageCachePopulation
  let defaults := preliminary.base.indexCacheDefaults.filterMap fun entry =>
    associationAt model entry.address (.text entry.stored)
  return .derived population .ascendingPhysical defaults

/-- Partial lookup retains the complete call-local hash population and never applies full-call defaults. -/
def CheckedPartialPreliminary.messageCacheContext (view : CheckedPartialPreliminary model) :
    Except CheckedMessageCacheError MessageIndexContext := do
  return .derived (← view.messageCachePopulation) .ascendingPhysical []

/-- Structural queries retain partial unavailability independently of the admitted cache. -/
@[no_expose] def CheckedPartialPreliminary.messageQueryKeyAt? (view : CheckedPartialPreliminary model)
    (address : CellAddr) : Option SemanticIndexKey := do
  let declaration ← (model.lookupUniqueId address.field).toOption
  let read ← (view.readAuthoredValidation address).toOption
  match read with
  | .silentlyUnavailable => none
  | .checked cell => messageKey declaration cell (view.index.base.storedTextAt address)

end A12Kernel
