module

public import A12Kernel.Elaboration.ValidationCondition

@[expose] public section

/-! # Moving or renaming one field: what a validation-preserving change has to show

A model refactoring that renames one nonrepeatable field, or moves it with its data to another
nonrepeatable group, changes no scalar read: a rule's resolved core and a document's cells name the field
by its `FieldId`, which the change keeps. Only a reader of the field's **location** can tell the models
apart, and this module checks each of those readers and names the one that does
([checkpoint](../../../docs/sources/cross-layer-routes.md#src-field-move-conditions)):

- a rule whose condition asks a group's presence, when the group gains or loses the field;
- a requirement gated on its parent group, the moved field's own or a **neighbour's**, and the generated
  check of a nonrepeatable group's index field, which is gated the same way;
- a root group's admitted content, which opens a rule's evaluation, and a rule's count of referenced
  roots, which lifts that gate: both change only when the field changes root;
- the runtime reading of DateRange cells, whose details come from the first field of their format class in
  declaration order ([spec/05 §8.2](../../../spec/05-dates-and-time.md#82-the-two-stage-runtime-reading)), so a move that reorders two
  DateRange fields with different policies can change how **either** is read.

A rename changes none of them. Both models are given with one numbering: pairing the fields of two
authored models is the caller's decision, as it is in a12-dmkits' model diff. A condition outside the
covered leaves is refused as undecided, not as changed: a list built from a group's expansion, for
example, also depends on the fields' declaration order.

Rules are compared resolved. The caller resolves each rule's text against **both** models and compares the
results: where short names are allowed, a rename can make an unedited text name another field, which no
comparison of the models shows.
-/

namespace A12UseCases.Transform

open A12Kernel

/-- One field's new location. -/
structure FieldRelocation where
  field : FieldId
  groupPath : GroupPath
  name : String
  deriving Repr, DecidableEq

/-- Why a pair of models is not shown to validate alike under one relocation. -/
inductive FieldRelocationRefusal where
  /-- The field is missing from the source model, or its id is not unique there. -/
  | unknownField (field : FieldId)
  /-- The field lies, or would lie, below a repeatable group. -/
  | repeatableLocation (group : GroupPath)
  /-- Something beside the field list differs. -/
  | otherModelChange
  /-- A declaration differs by more than the relocation, or exists in one model only. -/
  | otherFieldChange (field : FieldId)
  /-- The DateRange policies no longer stand in the same declaration order. -/
  | dateRangeOrder
  | rootChange (source target : GroupPath)
  /-- The moved field is required while its parent group is present. -/
  | ownRequirement (group : GroupPath)
  /-- Another field's requirement is gated on a group that gains or loses the field. -/
  | gatedRequirement (field : FieldId) (group : GroupPath)
  /-- A nonrepeatable group with an index field gains or loses the field. -/
  | indexGroup (group : GroupPath)
  /-- The rule asks the presence of a group that gains or loses the field. -/
  | groupOperand (group : GroupPath)
  /-- The rule holds a leaf this check does not decide. -/
  | undecidedCondition
  deriving Repr, DecidableEq

namespace FieldRelocation

/-- A source declaration as the relocation leaves it. -/
def place (move : FieldRelocation) (declaration : FlatFieldDecl) : FlatFieldDecl :=
  if declaration.id = move.field then
    { declaration with groupPath := move.groupPath, name := move.name }
  else declaration

/-- Whether a group holds the field in both models or in neither. -/
def keepsGroup (move : FieldRelocation) (origin path : GroupPath) : Bool :=
  path.isPrefixOf origin == path.isPrefixOf move.groupPath

/-- Everything but the fields and the listed empty groups agrees. -/
def sameModelAttributes (source target : FlatModel) : Bool :=
  source.repeatableGroups == target.repeatableGroups &&
    source.nonrepeatableIndexFields == target.nonrepeatableIndexFields &&
    source.unresolvedIndexGroups == target.unresolvedIndexGroups &&
    source.legalCharset == target.legalCharset &&
    source.fieldRefByShortNameAllowed == target.fieldRefByShortNameAllowed &&
    source.baseYear == target.baseYear && source.timeZoneId == target.timeZoneId

/-- The listed empty groups agree, apart from those the move itself fills or empties. -/
def sameEmptyGroups (move : FieldRelocation) (origin : GroupPath) (source target : FlatModel) : Bool :=
  source.emptyNonrepeatableGroups.filter (move.keepsGroup origin) ==
    target.emptyNonrepeatableGroups.filter (move.keepsGroup origin)

/-- The first field that is not exactly its counterpart relocated. Both directions are one lookup per
field, so the check stays linear in the model. -/
def otherFieldChange? (move : FieldRelocation) (source target : FlatModel) : Option FieldId :=
  ((source.fields.find? fun declaration =>
      !((source.lookupUniqueId declaration.id).isOk &&
        (target.lookupUniqueId declaration.id).toOption == some (move.place declaration))).orElse fun _ =>
    target.fields.find? fun declaration => !(source.lookupUniqueId declaration.id).isOk).map (·.id)

/-- The first requirement whose gate reads a group that gains or loses the field. -/
def gatedRequirement? (move : FieldRelocation) (origin : GroupPath) (source : FlatModel) :
    Option FieldRelocationRefusal :=
  source.fields.findSome? fun declaration =>
    match source.requirednessScopeFor declaration with
    | .ok (some (.relativeTo group)) =>
        if declaration.id = move.field then
          if move.groupPath = origin then none else some (.ownRequirement group)
        else if move.keepsGroup origin group then none
        else some (.gatedRequirement declaration.id group)
    | .ok (some .absolute) | .ok none => none
    | .error _ => some (.otherFieldChange declaration.id)

/-- The DateRange policies in declaration order, all that a model's order contributes to a runtime read. -/
def dateRangePolicies (model : FlatModel) : List DateRangeDeclarationPolicy :=
  model.fields.filterMap (·.toDateRangeDeclarationPolicy?)

/-- Decide whether `target` is `source` with this one field relocated and every model-owned reader of a
location unaffected. The result is the field's source group, against which each rule is then checked. -/
def check (move : FieldRelocation) (source target : FlatModel) :
    Except FieldRelocationRefusal GroupPath := do
  let declaration ← (source.lookupUniqueId move.field).mapError fun _ => .unknownField move.field
  let origin := declaration.groupPath
  if !declaration.repeatableScope.isEmpty then throw (.repeatableLocation origin)
  if !(source.repeatableScopeForGroupPath move.groupPath).isEmpty then
    throw (.repeatableLocation move.groupPath)
  if !sameModelAttributes source target then throw .otherModelChange
  if !move.sameEmptyGroups origin source target then throw .otherModelChange
  if let some field := move.otherFieldChange? source target then throw (.otherFieldChange field)
  if dateRangePolicies source != dateRangePolicies target then throw .dateRangeOrder
  if origin.head? != move.groupPath.head? then throw (.rootChange origin move.groupPath)
  if let some refusal := move.gatedRequirement? origin source then throw refusal
  if let some nomination := source.nonrepeatableIndexFields.find? (!move.keepsGroup origin ·.1) then
    throw (.indexGroup nomination.1)
  pure origin

end FieldRelocation

/-- The leaves whose verdict a relocation check decides. Neither retains a certificate of its model, so
one leaf denotes a condition in both models. -/
inductive RelocatableLeaf where
  | flat (condition : FlatConditionLeaf)
  | groupPresence (operator : GroupPresenceOperator) (reference : ResolvedGroupReference)
  deriving Repr, DecidableEq

namespace RelocatableLeaf

def toLeaf (model : FlatModel) : RelocatableLeaf → ValidationConditionLeaf model
  | .flat condition => .flat condition
  | .groupPresence operator reference => .groupPresence operator reference

def ofLeaf? (leaf : ValidationConditionLeaf model) : Option RelocatableLeaf :=
  match leaf with
  | .flat condition => if leaf.requiresAddressedValidation then none else some (.flat condition)
  | .groupPresence operator reference => some (.groupPresence operator reference)
  | _ => none

def groupPath? : RelocatableLeaf → Option GroupPath
  | .flat _ => none
  | .groupPresence _ reference => some reference.path

end RelocatableLeaf

namespace FieldRelocation

/-- A condition's tree over covered leaves, or the reason this check does not carry it across. -/
def relocatable (move : FieldRelocation) (origin : GroupPath) :
    ValidationCondition source → Except FieldRelocationRefusal (ConditionTree RelocatableLeaf)
  | .leaf leaf =>
      match RelocatableLeaf.ofLeaf? leaf with
      | none => .error .undecidedCondition
      | some covered =>
          match covered.groupPath?.filter (!move.keepsGroup origin ·) with
          | some group => .error (.groupOperand group)
          | none => .ok (.leaf covered)
  | .and left right => do
      pure (.and (← move.relocatable origin left) (← move.relocatable origin right))
  | .or left right => do
      pure (.or (← move.relocatable origin left) (← move.relocatable origin right))

/-- The same condition over the target model, when the check shows it reads alike there. -/
def relocateCondition (move : FieldRelocation) (origin : GroupPath) (target : FlatModel)
    (condition : ValidationCondition source) :
    Except FieldRelocationRefusal (ValidationCondition target) :=
  (move.relocatable origin condition).map (·.map (RelocatableLeaf.toLeaf target))

end FieldRelocation

end A12UseCases.Transform
