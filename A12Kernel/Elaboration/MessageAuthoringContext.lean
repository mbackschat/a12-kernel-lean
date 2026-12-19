module

public import A12Kernel.Elaboration.ValidationRule
public import A12Kernel.Elaboration.MessageGroupGuard
public import A12Kernel.Elaboration.ParallelFieldRule

@[expose] public section

namespace A12Kernel

inductive MessageAuthoringCore (model : FlatModel) where
  | flat (condition : FlatCondition)
  | validation (condition : ValidationCondition model)
  | parallel (rule : CheckedParallelFieldRule model)

/-- Whether a parallel rule reads `field` other than through an ordinary leaf beside the join: the join
reads every joined side's index field, a pair leaf its operands, and a group leaf every field below its group.
Kernel 31.1.1 admits an index-field value parameter the condition text never names and lists both index
fields among each firing's references
([checkpoint](../../docs/sources/message-parameter-rendering-probes.md#src-unmatched-parallel-side)). -/
def CheckedParallelFieldRule.pairReferencesField (rule : CheckedParallelFieldRule model)
    (field : FieldId) : Bool :=
  rule.pair.groups.indexedSides.any (·.2.id == field) ||
  rule.condition.anyLeaf fun
    | .groupPresence _ reference => reference.referencesField model field
    | .ordinary _ => false
    | leaf => leaf.fields.any fun operand => (rule.pair.declaration operand).id == field

/-- The ordinary leaves beside the join and the one-atom leaves of ordinary comparison atoms, each as
the one-leaf condition whose reference queries already answer for it. -/
def CheckedParallelFieldRule.ordinaryConditions (rule : CheckedParallelFieldRule model) :
    List (ValidationCondition model) :=
  go rule.condition
where
  go : ParallelFieldCondition model → List (ValidationCondition model)
    | .leaf (.ordinary leaf) => [.leaf leaf]
    | .leaf leaf => leaf.atomLeaves.map .leaf
    | .and left right | .or left right => go left ++ go right

def MessageAuthoringCore.referencesField : MessageAuthoringCore model → FieldId → Bool
  | .flat condition => condition.referencesField
  | .validation condition => condition.referencesField
  | .parallel rule => fun field =>
      rule.pairReferencesField field || rule.ordinaryConditions.any (·.referencesField field)

/-- Rule-owned parameters need the actual error declaration as well as the checked condition.
The flat entry point remains available for templates whose parameters do not inspect that path. -/
inductive ValidationMessageCondition (model : FlatModel) where
  | flat (condition : CheckedFlatCondition model)
  | rule (rule : CheckedResolvedValidationRule model)
  /-- A parallel rule beside the group it is declared in. The join binds every read to its row, so
  none is starred, selected or non-iterating, and the condition iterates in parallel
  ([checkpoint](../../docs/sources/message-and-pointer-probes.md#src-message-parameter-surface-and-iteration-gates)). -/
  | parallel (rule : CheckedParallelFieldRule model) (declaringGroup : GroupPath)

instance : Coe (CheckedFlatCondition model) (ValidationMessageCondition model) := ⟨.flat⟩

namespace ValidationMessageCondition

def rowGroup : ValidationMessageCondition model → GroupPath
  | .flat condition => condition.rowGroup
  | .rule checkedRule => checkedRule.condition.declaringGroup
  | .parallel _ declaringGroup => declaringGroup

def core : ValidationMessageCondition model → MessageAuthoringCore model
  | .flat condition => .flat condition.core
  | .rule checkedRule => .validation checkedRule.condition.core
  | .parallel parallelRule _ => .parallel parallelRule

def errorDeclaration? : ValidationMessageCondition model → Option FlatFieldDecl
  | .flat _ => none
  | .rule checkedRule => checkedRule.errorPlacement.fieldDeclaration?
  | .parallel parallelRule _ =>
      let pair := parallelRule.pair
      if pair.errorGroup.isSome then none else some pair.errorDeclaration

/-- Whether the condition iterates two indexed groups in parallel. -/
def parallelIteration : ValidationMessageCondition model → Bool
  | .parallel _ _ => true
  | .flat _ | .rule _ => false

/-- Whether an unkeyed message parameter may name `field`: the condition reads it, and not only
through a semantic-index selection of it. A carrier whose reference metadata is unresolved keeps the
read alone, so this gate only ever narrows the condition's footprint. -/
def messageMember (condition : ValidationMessageCondition model) (field : FieldId) : Bool :=
  condition.core.referencesField field && match condition with
    | .flat _ => true
    | .parallel parallelRule _ => parallelRule.pairReferencesField field
    | .rule checkedRule => checkedRule.condition.core.messageUnselectedReference? field != some false

/-- Whether some read of `field` carries no wildcard. A flat condition writes none. -/
def messageUnstarred? (condition : ValidationMessageCondition model) (field : FieldId) : Option Bool :=
  match condition with
  | .flat _ | .parallel _ _ => some true
  | .rule checkedRule => checkedRule.condition.core.messageUnstarredReference? field

private def anyKnown (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some true) then some true
  else if answers.contains none then none else some false

private def declarationsUnder (model : FlatModel) (group : GroupPath) : List FlatFieldDecl :=
  model.fields.filter (fun declaration => group.isPrefixOf declaration.groupPath)

/-- Whether the condition reads a field below `group`, for carriers whose reads carry one mode. -/
private def readsUnder (condition : ValidationMessageCondition model) (group : GroupPath) : Bool :=
  (declarationsUnder model group).any (condition.core.referencesField ·.id)

/-- A parallel rule's answer: its pair reads carry one mode, and each ordinary leaf beside the join
answers as the ordinary carrier does. -/
private def parallelAnswer (rule : CheckedParallelFieldRule model) (group : GroupPath)
    (ordinary : ValidationCondition model → FieldId → Option Bool) : Option Bool :=
  anyKnown (some ((declarationsUnder model group).any (rule.pairReferencesField ·.id)) ::
    rule.ordinaryConditions.flatMap fun condition =>
      (declarationsUnder model group).map (ordinary condition ·.id))

/-- Ancestor index references inherit each authored entity's mode; querying non-iteration directly
retains a keyed/starred read even beside a plain read (ReferencedIdsUtil.createAllIndexFieldEntityIds). -/
@[no_expose] def indexReferenced? (condition : ValidationMessageCondition model) (group : GroupPath) : Option Bool :=
  match condition with
  | .flat _ => some (condition.readsUnder group)
  | .rule checkedRule => anyKnown ((declarationsUnder model group).map fun declaration =>
      checkedRule.condition.core.messageGroupReference? declaration.id group)
  | .parallel parallelRule _ => parallelAnswer parallelRule group fun ordinary field =>
      ordinary.messageGroupReference? field group

@[no_expose] def indexNonIterating? (condition : ValidationMessageCondition model)
    (group : GroupPath) (level : RepeatableLevel) : Option Bool :=
  match condition with
  | .flat _ => some (condition.readsUnder group)
  | .rule checkedRule => anyKnown ((declarationsUnder model group).map fun declaration =>
      checkedRule.condition.core.messageNonIteratingReference? declaration.id group level)
  | .parallel parallelRule _ => anyKnown (parallelRule.ordinaryConditions.flatMap fun ordinary =>
      (declarationsUnder model group).map fun declaration =>
        ordinary.messageNonIteratingReference? declaration.id group level)

@[no_expose] def selectedGroupReferenced? (condition : ValidationMessageCondition model)
    (group : GroupPath) (key : Option CheckedSemanticIndexKey) : Option Bool :=
  match condition with
  | .flat _ => some false
  | .parallel parallelRule _ => anyKnown (parallelRule.ordinaryConditions.flatMap fun ordinary =>
      (declarationsUnder model group).map fun declaration =>
        ordinary.messageSelectedGroupReference? declaration.id group key)
  | .rule checkedRule => anyKnown ((declarationsUnder model group).map fun declaration =>
      checkedRule.condition.core.messageSelectedGroupReference? declaration.id group key)

@[no_expose] def unkeyedGroupReferenced? (condition : ValidationMessageCondition model)
    (group : GroupPath) (level : RepeatableLevel) : Option Bool :=
  match condition with
  | .flat _ => some (condition.readsUnder group)
  | .rule checkedRule => anyKnown ((declarationsUnder model group).map fun declaration =>
      checkedRule.condition.core.messageUnkeyedReference? declaration.id group level)
  | .parallel parallelRule _ => parallelAnswer parallelRule group fun ordinary field =>
      ordinary.messageUnkeyedReference? field group level

@[no_expose] def nonWildcardGroupReferenced? (condition : ValidationMessageCondition model)
    (group : GroupPath) (level : RepeatableLevel) : Option Bool :=
  match condition with
  | .flat _ => some (condition.readsUnder group)
  | .rule checkedRule => anyKnown ((declarationsUnder model group).map fun declaration =>
      checkedRule.condition.core.messageNonWildcardReference? declaration.id group level)
  | .parallel parallelRule _ => parallelAnswer parallelRule group fun ordinary field =>
      ordinary.messageNonWildcardReference? field group level

@[no_expose] def anySelectedGroupReferenced? (condition : ValidationMessageCondition model) : Option Bool :=
  anyKnown (model.repeatableGroups.map fun group => condition.selectedGroupReferenced? group.path none)

def keyedGroupGuarded (condition : ValidationMessageCondition model)
    (group : GroupPath) (key : CheckedSemanticIndexKey) : Bool :=
  match condition with
  | .flat _ => false
  | .parallel parallelRule _ => parallelRule.condition.iterationGuarded fun
      | .ordinary leaf => ValidationCondition.keyedMessageLeafGuard group key leaf
      | _ => false
  | .rule checkedRule => checkedRule.condition.core.keyedMessageGroupGuarded group key

/-- Whether a leaf beside a parallel join proves that `group`'s joined row exists: a positive presence of a
field or a group inside it, at any depth, though only a field of a nonrepeatable group below it is measured, `AllFieldsFilled` with an operand inside it, or
`AtLeastOneFieldFilled` and `MoreThanOneFieldFilled` with every operand inside it, over two operands or more.
A comparison, a literal one included, a negative presence, a starred operand and every other quantifier prove
nothing ([KF675 rows](../../docs/sources/inbound-handbacks.md#src-inbound-2026-11-05c) and the
[residual rows](../../docs/sources/message-parameter-rendering-probes.md#src-joined-row-proof-residuals)). A
starred, keyed or filtered operand keeps its call an ordinary leaf, which proves nothing; the keyed reading is
measured for a keyed presence inside the group (a12-dmkits `n34g` row S.5), the filtered one is unmeasured. -/
def ParallelFieldLeaf.provesJoinedRow (pair : CheckedParallelFieldPair model) (group : GroupPath)
    (leaf : ParallelFieldLeaf model) : Bool :=
  let inside := fun operand => group.isPrefixOf (pair.declaration operand).groupPath
  match leaf with
  | .presence operand .filled => inside operand
  | .groupPresence .filled reference => group.isPrefixOf reference.path
  | .fill .allFieldsFilled operands => operands.any inside
  | .fill .atLeastOneFieldFilled operands | .fill .moreThanOneFieldFilled operands => operands.all inside
  | _ => false

/-- Whether an unkeyed row token naming `group` passes the join's proof gate. A token for any joined level
needs the condition to prove that level's row, one AND arm or every OR arm carrying the proof, on the guard
algebra the keyed token shares; a rule declared in a joined group is gated alike. Another group, and a condition
joining nothing, is not gated here (Kernel 31.1.1, a12-dmkits `CheckerParallelJoinMessageAgreementTest` at
`c7afca597`). -/
def joinedRowProved (condition : ValidationMessageCondition model) (group : GroupPath) : Bool :=
  match condition with
  | .parallel parallelRule _ =>
      let groups := parallelRule.pair.groups
      if groups.joinedGroups.any (·.path == group) then
        parallelRule.condition.iterationGuarded (ParallelFieldLeaf.provesJoinedRow parallelRule.pair group)
      else true
  | .flat _ | .rule _ => true

/-- Whether a keyed message parameter may name `declaration` under `key`. The key belongs to the
field's nearest indexed group, and the condition must select that group by the same key: either
selecting this field, through a keyed field or a keyed group read containing it, or, for the group's
declared index field, selecting any field of the group. Another field of the group is refused although
the condition keys the group ([checkpoint](../../docs/sources/message-parameter-rendering-probes.md#src-keyed-message-membership-k15)). -/
@[no_expose] def messageKeyedMember? (condition : ValidationMessageCondition model) (declaration : FlatFieldDecl)
    (key : CheckedSemanticIndexKey) : Option Bool :=
  match model.semanticIndexGroupForPath? declaration.groupPath, condition with
  | none, _ | _, .flat _ => some false
  | some group, .parallel parallelRule _ =>
      if group.indexField == some declaration.id then
        condition.selectedGroupReferenced? group.path (some key)
      else anyKnown (parallelRule.ordinaryConditions.map
        (·.messageSelectedGroupReference? declaration.id group.path (some key)))
  | some group, .rule checkedRule =>
      if group.indexField == some declaration.id then
        condition.selectedGroupReferenced? group.path (some key)
      else
        checkedRule.condition.core.messageSelectedGroupReference? declaration.id group.path (some key)

/-- The membership a message field reference needs: the unkeyed gate, or the keyed one under its key. -/
def messageAdmits (condition : ValidationMessageCondition model) (declaration : FlatFieldDecl) :
    Option CheckedSemanticIndexKey → Option Bool
  | none => some (condition.messageMember declaration.id)
  | some key => condition.messageKeyedMember? declaration key

end ValidationMessageCondition
end A12Kernel
