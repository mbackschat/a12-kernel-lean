module

public import A12Kernel.Elaboration.CheckedStarDocument
public import A12Kernel.Elaboration.Correlation
public import A12Kernel.Semantics.ValidationFillQuantifier

public section

/-! # Checked filled-field star sources and counts

This boundary admits one starred field, plain or carrying a row-local `Having`, as the complete `NumberOfFilledFields` operand. Its evaluation domain excludes checked cells beneath declared-capacity violations, matching the exact single-level Kernel row, while in-cap emptiness and formal invalidity retain the existing validation count semantics. A filter selects candidates before any counted cell is read, so a non-true row drops and the count answers over the survivors instead of becoming unavailable.

Field-fill quantifier lists reuse the same source certificate and selected-missing-slot query; the
list owner supplies their distinct declared-range fold and admission contract.

The partial-validation route applies the local reduced-universal account that matches the measured outcome pattern. A **filtered** count is skipped there unconditionally, which is measured rather than carried from the token family's rule: three relevance sets over one document — the counted field alone, the filter's own operand fields as well, and the whole root group — all skip it, so the gate is a property of carrying a filter and not of its operands being covered. Nested capacity, filtered capacity interaction, and nested partial relevance are internally executable or open accounts with external correspondence pending. Direct lists, group operands, computation, comparison movement, and raw-document execution remain outside.
-/

namespace A12Kernel

/-- Partial filled-field count evaluation distinguishes an unavailable operand extent, a filtered
    rule skip, call-local silent unavailability, and an evaluated count whose cells may still be
    formally unknown. -/
inductive PartialValidationFilledFieldCountResult where
  | nonRelevant
  | skippedHaving
  | silentlyUnavailable
  | evaluated (count : FilledFieldCount)
  deriving Repr, DecidableEq

/-- Reuse the established star-path gates without introducing another checked representation. -/
def elaborateFilledFieldStarValidationSource (model : FlatModel)
    (declaringGroup : GroupPath) (authored : SurfaceStarFieldPath) (writtenGroup : GroupPath) :
    Except StarPathElabError (CheckedStarFieldPath model) :=
  (elaborateStarFieldPath model declaringGroup authored).mapError
    (·.placeBelowStar model declaringGroup writtenGroup)

namespace CheckedStarFieldPath

/-- Resolve one capacity-bounded starred extent and fold it into a count, under an optional
    row-local filter. Both public entry points below route through this one body, so the plain and
    filtered counts cannot drift apart into two accounts of the same fold. -/
private def countInCapacity (checked : CheckedStarFieldPath model)
    (document : CheckedDocument model) (outer : Env)
    (having : Option CorrelatedHaving)
    (world : Option World := none) :
    Except CheckedAddressingError FilledFieldCount := do
  let resolved ←
    checked.resolveCheckedValidationEntityOperandCore (world := world) (traversalMode := .sparse) document outer having
  pure (numberOfFilledFields
    (resolved.inCapacityAddressedCells.map fun addressed =>
      observeCell .validation addressed.cell))

/-- Count one capacity-bounded plain-star field extent in full validation. Over-limit rows remain in the immutable checked document but do not enter this operator's evaluation domain. -/
def evaluateFilledFieldCountValidation
    (checked : CheckedStarFieldPath model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) :
    Except CheckedAddressingError FilledFieldCount :=
  checked.countInCapacity (world := world) document outer none

/-- Count a plain starred field in partial validation only when its normalized field-specific identifiers establish the complete reduced-universal extent. The gate precedes topology and cell reads. -/
def evaluatePartialFilledFieldCountValidation
    (checked : CheckedStarFieldPath model)
    (document : CheckedDocument model) (outer : Env)
    (scope : ValidationRelevanceScope) :
    Except CheckedAddressingError PartialValidationFilledFieldCountResult :=
  if checked.allRowsRelevant scope outer then do
    pure (.evaluated (← checked.evaluateFilledFieldCountValidation document outer))
  else
    pure .nonRelevant

end CheckedStarFieldPath

/-- Why a filled-field count source failed to elaborate. The two arms stay separate because a
    rejected star path and a rejected filter send an author to different halves of the operand. -/
inductive FilledFieldStarCountElabError where
  | path (error : StarPathElabError)
  | having (error : CorrelationElabError)
  deriving Repr, DecidableEq

/-- One checked filled-field star operand: the plain star plus an optional row-local
    filter. The filter type is indexed by this exact source and captured binding group, so a checked filter
    cannot be paired with another star or lifted to a different rule scope. -/
structure CheckedFilledFieldStarSource (model : FlatModel) where
  private mk ::
  declaringGroup : GroupPath
  source : CheckedStarFieldPath model
  bindingGroup : GroupPath := declaringGroup
  filter : Option (CheckedStarHaving model source bindingGroup)

namespace CheckedFilledFieldStarSource

/-- Whether this operand carries a filter. Consumers that must refuse a filtered operand read this
    rather than inspecting the dependent filter field. -/
def hasHaving (checked : CheckedFilledFieldStarSource model) : Bool :=
  checked.filter.isSome

/-- A plain source has no captured filter environment. -/
def plain (declaringGroup : GroupPath) (source : CheckedStarFieldPath model) :
    CheckedFilledFieldStarSource model := { declaringGroup, source, filter := none }

/-- Certify a filter against a resolved star without resolving its path a second time. The lexical
origin and the available captured binding remain distinct, as on the Number entity-list route. -/
def withHaving (model : FlatModel) [FlatModel.Validity model] (declaringGroup bindingGroup : GroupPath)
    (source : CheckedStarFieldPath model) (having : SurfaceCorrelatedHaving)
    (writtenGroup : GroupPath := bindingGroup) :
    Except CorrelationElabError (CheckedFilledFieldStarSource model) := do
  having.requireOuterReferencesBound model declaringGroup writtenGroup
    (model.repeatableScopeForGroupPath bindingGroup)
  let filter ← elaborateStarHavingCore model declaringGroup source having bindingGroup
  pure { declaringGroup, bindingGroup, source, filter := some filter }

/-- Elaborate one starred filled-field operand with the shared path and filter gates. -/
def elaborate (model : FlatModel) (declaringGroup : GroupPath)
    (authored : SurfaceStarFieldPath) (having : Option SurfaceCorrelatedHaving)
    (writtenGroup : GroupPath := declaringGroup) :
    Except FilledFieldStarCountElabError (CheckedFilledFieldStarSource model) := do
  let source ←
    (elaborateFilledFieldStarValidationSource model declaringGroup authored writtenGroup).mapError .path
  match having with
  | none => pure (plain declaringGroup source)
  | some having =>
      (withHaving model declaringGroup declaringGroup source having writtenGroup).mapError .having

/-- Count one capacity-bounded starred field extent in full validation. A filter selects candidate
    rows before any counted cell is read, so a row whose condition is not true drops with its cells
    and cannot contribute its own formal invalidity to the count. -/
def evaluateFilledFieldCountValidation
    (checked : CheckedFilledFieldStarSource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) :
    Except CheckedAddressingError FilledFieldCount :=
  checked.source.countInCapacity (world := world) document outer (checked.filter.map (·.condition))

/-- Count a starred field under partial coverage. A filtered operand is skipped before topology and
    cell reads, and the skip is **unconditional**: relevance over the filter's own operand fields
    does not lift it, nor does relevance over the whole tree. An unfiltered operand falls through to
    the reduced-universal extent gate. -/
def evaluatePartialFilledFieldCountValidation
    (checked : CheckedFilledFieldStarSource model)
    (document : CheckedDocument model) (outer : Env)
    (scope : ValidationRelevanceScope) :
    Except CheckedAddressingError PartialValidationFilledFieldCountResult :=
  if checked.hasHaving then
    pure .skippedHaving
  else
    checked.source.evaluatePartialFilledFieldCountValidation document outer scope

/-- Selected missing slots beyond the visited filter domain. A visited virtual cell is already
counted as empty, so the declared tail must not count it again (KF528 and the filtered-fill grid).
The bound prefix and captured references retain legal declared coordinates without creating rows. -/
def selectedMissingCount? (checked : CheckedFilledFieldStarSource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) :
    Except CheckedAddressingError (Option Nat) := do
  let some candidates ← checked.source.declaredEnvironments? document outer | return none
  let visited ← if checked.filter.isSome then checked.source.filterEnvironments document outer else pure []
  let scope := checked.source.declaration.repeatableScope
  let missing ← candidates.filterM fun environment => do
    let path ← (environment.pathForScope scope).mapError .environment
    pure (!visited.contains environment &&
      !(repeatableAncestorRowsFor scope path).all document.hasRow)
  match checked.filter with
  | none => pure (some missing.length)
  | some filter =>
      let selected ← filter.condition.selectEnvironmentsResolving
        (document.resolvingCorrelationContextWithRead (world := world) document.readDeclared) outer missing
      pure (some selected.length)

end CheckedFilledFieldStarSource

/-- Elaborate a starred filled-field count operand. The plain and filtered surfaces share one entry
    point so a consumer never has to choose between two elaborators. -/
def elaborateFilledFieldStarSource (model : FlatModel) (declaringGroup : GroupPath)
    (authored : SurfaceStarFieldPath)
    (having : Option SurfaceCorrelatedHaving) (writtenGroup : GroupPath := declaringGroup) :
    Except FilledFieldStarCountElabError (CheckedFilledFieldStarSource model) :=
  CheckedFilledFieldStarSource.elaborate model declaringGroup authored having writtenGroup

end A12Kernel
