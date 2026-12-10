module

public import A12Kernel.Elaboration.PartialSemanticIndex
public import A12Kernel.Elaboration.CheckedGroupPresence

@[expose] public section

namespace A12Kernel
namespace CheckedKeyedEntityExtent

def isGroup (source : CheckedKeyedEntityExtent model) : Bool :=
  match source.target with | .group _ | .starredGroup _ => true | .star _ => false

def isStarredGroup (source : CheckedKeyedEntityExtent model) : Bool :=
  match source.target with | .starredGroup _ => true | .group _ | .star _ => false

/-- Group guards count instantiated group instances, not the missing declared field slots used by
field-fill quantifiers (spec/03 group lists; spec/08 keyed-parent stars). -/
def groupEnvironments (source : CheckedKeyedEntityExtent model) (document : Document) (selected : Env) :
    Except CheckedAddressingError (List Env) := do
  match source.target with
  | .group _ => pure [selected]
  | .star _ => throw (.addressing (.unsupportedGroupOperand source.groupPath))
  | .starredGroup path =>
      let some axes := model.repeatableAxesForScope? (model.repeatableScopeForGroupPath path)
        | throw (.addressing (.unsupportedGroupOperand path))
      let (rows, _) ← StarAxes.resolveOperandExtent axes document selected source.boundLevelCount
        |>.mapError .addressing
      pure rows

def targetsRoot (source : CheckedKeyedEntityExtent model) : Bool :=
  match source.target with | .group path => path.length == 1 | .starredGroup _ | .star _ => false

/-- A root group's keyed presence ignores its column's compromise: a duplicated key still names an
instance, which a repeatable root's instantiation fills, and a key no row carries names none, while an
unavailable key stays UNKNOWN. Below the root the compromise holds, so the same no-match is UNKNOWN there
([keyed-beside checkpoint](../../docs/sources/fc3c-index-key-probes.md#src-fc3c-keyed-beside),
`KRr2` against `KRb2`). Called only once the ordinary selection reads UNKNOWN, so a clean column pays
no second resolution. -/
def rootStateOverCompromise (source : CheckedKeyedEntityExtent model) (document : CheckedDocument model)
    (outer : Env) (selectedPreliminaries : SelectedIndexPreliminaries document) :
    Except CheckedAddressingError (Option GroupPresenceState) := do
  let index := source.selection.indexSource
  let preliminary ← selectedPreliminaries.get index.indexDeclaration.id |>.mapError .indexPreliminary
  let column ← preliminary.resolveIndexColumn index.group outer
    |>.mapError (CheckedAddressingError.semanticIndex ∘ SemanticIndexContextError.checkedColumn)
  let context := document.computationContextAt outer
  let key ← index.observeCurrentKey .validation context.read context.storedText |>.mapError .semanticIndex
  let state (content : Bool) : GroupPresenceState :=
    { content, erroneous := false, relevance := .fullyRelevant }
  pure (match semanticIndexObserved .validation index.numericIndex key
      (fun token => if column.duplicateKeys.contains token then .value () else .empty) .empty with
    | .value () => some (state true)
    | .empty => some (state false)
    | .unknown _ | .poison _ => none)

/-- Selection failure is unavailable before group content is classified, except at a root
(`rootStateOverCompromise`). A missing scalar group is cleanly empty, while a missing starred selection
contributes no group instances. -/
def validationGroupStates (source : CheckedKeyedEntityExtent model) (document : CheckedDocument model)
    (outer : Env) (selectedPreliminaries : SelectedIndexPreliminaries document := .direct document) :
    Except CheckedAddressingError (Option (List GroupPresenceState)) := do
  let selected ← source.selectWith document.source.toDocument .validation
    (document.heldColumnReader selectedPreliminaries)
    outer (document.computationContextAt outer).read (document.computationContextAt outer).storedText
  match selected with
  | .unknown _ =>
      if source.targetsRoot then
        pure ((← source.rootStateOverCompromise document outer selectedPreliminaries).map ([·]))
      else pure none
  | .poison _ => pure none
  | .empty => pure (some (if source.isStarredGroup then [] else
      [{ content := false, erroneous := false, relevance := .fullyRelevant }]))
  | .value environment =>
      let rows ← source.groupEnvironments document.source.toDocument environment
      some <$> rows.mapM fun row => do
        document.groupPresenceState source.groupPath row .fullyRelevant false |>.mapError .group

def validationGroupPresence (source : CheckedKeyedEntityExtent model) (operator : GroupPresenceOperator)
    (document : CheckedDocument model) (outer : Env)
    (selectedPreliminaries : SelectedIndexPreliminaries document := .direct document) :
    Except CheckedAddressingError Verdict := do
  match ← source.validationGroupStates document outer selectedPreliminaries with
  | none => pure .unknown
  | some [state] => pure (operator.eval state)
  | _ => throw (.addressing (.unsupportedGroupOperand source.groupPath))

/-- Partial selected-group state preserves unavailable selection and incomplete missing-key
coverage before a consuming predicate chooses filledness or emptiness (spec/10 §5). -/
def partialGroupState (source : CheckedKeyedEntityExtent model)
    (document : CheckedDocument model) (scope : ValidationRelevanceScope) (outer : Env)
    (read : Env → FieldId → Except CheckedAddressingError (Option CheckedCell)) :
    Except CheckedAddressingError (Option GroupPresenceState) := do
  let view ← document.applyPartialGeneratedPreliminaryForScope scope |>.mapError .indexPreliminary
  match ← source.selectPartial view outer read with
  | none | some (.unknown _) | some (.poison _) => pure none
  | some .empty =>
      -- The rows above the keyed group stay bound: a fixed group's own scope ends at its enclosing row, so
      -- dropping the last level would reopen that row rather than the group.
      let bound := source.selection.indexSource.parentScope
      -- A non-repeatable root's own keyed group stays UNKNOWN on a miss under every measured set, its own wildcard
      -- and every field of it included, though its field reads decide there; the mechanism is unverified
      -- ([keyed-nomination checkpoint](../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing)).
      let rootInstance := match source.selection.indexSource.group with
        | .single path _ => path.length == 1
        | .repeatable _ => false
      let complete := !rootInstance && source.declarations.all fun declaration =>
        view.relevance.coversMissingSelection model declaration.path bound
          (declaration.repeatableScope.drop bound.length) (source.selection.indexSource.group.path.length - 1) outer
      pure (some {
        content := false, erroneous := false
        relevance := if complete then .fullyRelevant else .partlyRelevant })
  | some (.value environment) =>
      some <$> (view.groupPresenceState source.groupPath environment false |>.mapError .group)

/-- Key-only coverage can establish filledness but cannot establish empty descendants. -/
def partialGroupPresence (source : CheckedKeyedEntityExtent model) (operator : GroupPresenceOperator)
    (document : CheckedDocument model) (scope : ValidationRelevanceScope) (outer : Env)
    (read : Env → FieldId → Except CheckedAddressingError (Option CheckedCell)) :
    Except CheckedAddressingError Verdict := do
  pure ((← source.partialGroupState document scope outer read).map operator.eval |>.getD .unknown)

/-- Index poison precedes the ordinary group-content policy. That policy treats malformed input
and failed computed cells differently, rather than propagating every descendant as field poison. -/
def computationGroupPresence (source : CheckedKeyedEntityExtent model) (operator : GroupPresenceOperator)
    (context : ScalarComputationContext) (column : SemanticIndexColumnReader) :
    Except CheckedAddressingError ComputationConditionResult := do
  let some addressed := context.addressed | throw (.checkedDocumentRequired source.groupPath)
  let selected ← source.selectWith addressed.document .computation column context.row context.read context.storedText
  match selected with
  | .unknown cause | .poison cause => pure (.poison cause)
  | .empty => pure (operator.evalComputation [] false)
  | .value environment =>
      let rows ← source.groupEnvironments addressed.document environment
      for row in rows do
        let result ← (model.computationGroupSource source.groupPath).eval .filled
          addressed.document addressed.read row |>.mapError .environment
        if result == .holds then
          return if operator == .filled then .holds else .notTrue
      pure (if operator == .filled then .notTrue else .holds)

end CheckedKeyedEntityExtent
end A12Kernel
