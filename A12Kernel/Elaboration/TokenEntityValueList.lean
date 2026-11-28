module

public import A12Kernel.Elaboration.TokenEntityList

@[expose] public section

/-! # Checked mixed String/Enumeration entity-list value lists

This boundary joins two already-certified homogeneous token entity lists to the immutable checked document. Each resolved operand retains its exact String or stored/category Enumeration declaration projection beside the shared canonical topology, addressed payload, hierarchical extent, filter provenance, and positional relevance. Full validation uses the restartable `ValueListQuantifier.evalValidationUsing`; materialized and partial views retain `evalOrdered`.
-/

namespace A12Kernel

inductive TokenEntityValueListFamily where
  | string
  | enumeration
  deriving Repr, DecidableEq

def FlatTextFieldOperand.valueListFamily :
    FlatTextFieldOperand → TokenEntityValueListFamily
  | .string _ => .string
  | .enumeration _ => .enumeration

namespace CheckedTokenEntityOperand

/-- Every base family this slot reads through. A group declares no family of its own, so it contributes one entry per expanded declaration and the whole-list fold below decides homogeneity across slots and inside a group alike. -/
def valueListFamilies (checked : CheckedTokenEntityOperand model) :
    List TokenEntityValueListFamily :=
  checked.tokenOperands.map FlatTextFieldOperand.valueListFamily

end CheckedTokenEntityOperand

namespace CheckedTokenEntitySource

/-- A field-valued token-list side is homogeneous at the kernel base-family boundary. Different Enumeration declarations and stored/category projections remain compatible members of the Enumeration family.

    `none` for an empty list is unreachable through the checked constructors — a certified group expansion is nonempty and every other slot contributes exactly one entry — and stays the conservative answer rather than a fabricated family. -/
def valueListFamily? (checked : CheckedTokenEntitySource model) :
    Option TokenEntityValueListFamily :=
  match checked.operands.flatMap CheckedTokenEntityOperand.valueListFamilies with
  | [] => none
  | family :: rest =>
      if rest.all (fun candidate => candidate == family) then some family
      else none

/-- The selected stored or category token domain of every Enumeration operand this side reads
through, in operand order. A String operand contributes nothing, so a String-family list yields the
empty list and every membership question over it is vacuously satisfied.

The `.stored` domain is read from the declaration rather than from the operand, because a resolved
stored projection carries only the selection; a `.category` one already carries its own tokens. A
declaration this model cannot resolve, or one carrying no enumeration, contributes the **empty**
domain, which refuses every literal — the closed direction, since the alternative would accept a
literal against a domain that was never read. -/
def selectedTokenDomains (checked : CheckedTokenEntitySource model) :
    List (List String) :=
  checked.operands.flatMap fun operand =>
    operand.tokenOperands.filterMap fun token =>
      match token with
      | .string _ => none
      | .enumeration source =>
          match source.projection with
          | .category mapping => some mapping.categoryTokens
          | .stored =>
              match model.lookupUniqueId source.field.id with
              | .ok declaration =>
                  some (declaration.enumeration.map (·.storedTokens) |>.getD [])
              | .error _ => some []

/-- Whether every literal belongs to the **union** of the selected domains this side exposes.

Vacuously true for a String-family list, which exposes none — the measured Kernel rule constrains a
literal's *value* only where an Enumeration declaration supplies a domain to constrain it against
([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-value-list-quantifier-kind-gate-partitions-three-ways)).

The union is measured, over disjoint declared domains on all three quantifiers
([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-value-list-literal-domain-is-the-union)). This project
previously required membership in **every** selected domain, which refuses a literal the Kernel
admits whenever the operands declare different domains; an equal-domain list cannot tell the two
apart, which is why the reading survived until a disjoint pair was measured.

The empty-domain case keeps its closed direction under the union: a declaration this model cannot
resolve contributes no token, so a list whose only Enumeration operand is unreadable still admits no
literal. -/
def admitsLiterals (checked : CheckedTokenEntitySource model)
    (literals : List String) : Bool :=
  match checked.selectedTokenDomains with
  | [] => true
  | domains => literals.all domains.flatten.contains

end CheckedTokenEntitySource

/-- The established token entity-list syntax currently checks direct and starred stored projections. Projection-bearing checked sources can enter through `assembleTokenEntityValueListSource` without weakening their certificates. -/
structure SurfaceTokenEntityValueListSource where
  quantifier : ValueListQuantifier
  fields : SurfaceTokenEntitySource
  values : SurfaceTokenEntitySource
  deriving Repr, DecidableEq

/-- A two-sided token value list whose direct and starred slots retain exact stored/category projection authoring. -/
structure SurfaceProjectedTokenEntityValueListSource where
  quantifier : ValueListQuantifier
  fields : SurfaceProjectedTokenEntitySource
  values : SurfaceProjectedTokenEntitySource
  deriving Repr, DecidableEq

/-- A parser-independent plural token-entity fields side against decoded String literals. Both base
    families are admitted, the Enumeration one under the declared-token gate its checked form
    carries. -/
structure SurfaceTokenEntityStringLiteralValueListSource where
  quantifier : ValueListQuantifier
  fields : SurfaceTokenEntitySource
  values : List String
  deriving Repr, DecidableEq

/-- A checked two-sided String or Enumeration value list. Both sides share one base family, and exact direct-reference uniqueness spans the complete authored operation. -/
structure CheckedTokenEntityValueListSource (model : FlatModel) where
  quantifier : ValueListQuantifier
  family : TokenEntityValueListFamily
  fields : CheckedTokenEntitySource model
  values : CheckedTokenEntitySource model
  fieldsFamily : fields.valueListFamily? = some family
  valuesFamily : values.valueListFamily? = some family
  uniqueDirectOperands :
    firstDuplicateDirectTokenField?
      (fields.operands ++ values.operands) = none

/-- The measured plural String-literal form after the complete fields side has been resolved,
    certified as one base family, and retained without lowering a group operand into fields.

    **Both families are admitted**, which is the measured rule rather than the narrower String-only
    one this carrier first shipped: an Enumeration field side is legal against String literals
    provided every literal is a declared token, and one that is not draws
    `MVK_INVALID_STRING_CONSTANT_FOR_ENUMERATION_OR_CATEGORY`
    ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-value-list-quantifier-kind-gate-partitions-three-ways)).
    The literal certificate is stated unconditionally because a String side exposes no domain and
    satisfies it vacuously, so one field serves both families without a per-family branch. -/
structure CheckedTokenEntityStringLiteralValueListSource (model : FlatModel) where
  quantifier : ValueListQuantifier
  family : TokenEntityValueListFamily
  fields : CheckedTokenEntitySource model
  fieldsFamily : fields.valueListFamily? = some family
  firstValue : String
  restValues : List String
  literalsAdmitted :
    fields.admitsLiterals (firstValue :: restValues) = true

inductive TokenEntityValueListElabError where
  | fields (error : TokenEntityElabError)
  | values (error : TokenEntityElabError)
  /-- A field-list declaration whose base type differs from the one before it. -/
  | fieldsVaryingBaseType (path : List String)
  /-- A homogeneous field list outside the admitted `{String, Enumeration, Number}` kind set. -/
  | fieldsKindNotStringEnumNumber (path : List String)
  /-- A value-list declaration whose base type differs from the first field's. -/
  | valuesVaryingBaseType (path : List String)
  /-- A repeat across the two lists: an exact repeat, or a group beside its own member. -/
  | crossListRepeat (error : FieldEntityShapeElabError)
  /-- A raw String refused by either list's value validation, where the stored form asks it. -/
  | rawValue (path : List String)
  | mixedFamily
  | duplicateOperand (field : FieldId)
  deriving Repr, DecidableEq

inductive TokenEntityStringLiteralValueListElabError where
  | shape (error : FieldEntityShapeElabError)
  | fields (error : TokenEntityElabError)
  /-- A field-list declaration whose base type differs from the one before it. -/
  | varyingBaseType (path : List String)
  /-- Every slot lies outside the admitted `{String, Enumeration, Number}` kind set. The payload
  is the first slot's path; the class does not depend on which slot it is. -/
  | slotKindNotStringEnumNumber (path : List String)
  /-- Every slot is a Number, which this carrier's kind gate **admits**. The refusal is the literal
  comparison one step later, because this form's values are String literals and a Number slot can
  never match them. Keeping it apart from the gate above is the whole point of the Number row: the
  two outcomes are different Kernel classes, and a reading that sorts kinds into admitted and
  refused reports the gate's class for a kind the Kernel calls admitted. -/
  | slotNumberAgainstStringLiterals (path : List String)
  | unsupportedFieldsFamily (found : Option TokenEntityValueListFamily)
  /-- A literal naming no token in a selected Enumeration domain. The Kernel checks the literal's
  **value** here, which is the one place a value list's own literals are constrained statically. -/
  | literalOutsideSelectedDomain (literals : List String)
  | emptyValues
  deriving Repr, DecidableEq

/-- The kinds this carrier's field slot admits. The partition is exhaustive over `FieldKind` and
    every refusing constructor is measured: DATE, TIME, DATETIME and DATEFRAGMENT on the temporal
    arm, plus DATERANGE, BOOLEAN and CONFIRM
    ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-value-list-slot-kind-set)).

    NUMBER is the separator rather than an eighth refusal. It clears this gate and then draws the
    comparison class against String literals, which is what shows the gate reads the declared kind
    against an admitted set rather than reading the literals' type. Without that row an account
    keyed on "the slot disagrees with the literals" predicts every row here equally well.

    **CUSTOM is the fourth admitted kind, and this partition admits it without a rung.** The Kernel
    admits a CUSTOM slot here on all three shapes, so the diagnostic's three-kind name is a
    misleading oracle for the set. A custom declaration must carry the String kind —
    `customTypeRequiresString` — so its `policy.kind` *is* `.string` and the `true` arm above already
    covers it. That agreement is by construction on both sides: the Kernel admits it because its
    string-likeness test takes a predefined type, and this partition because a custom declaration
    has no separate kind to classify. Locked beside the ordinary String control in
    [`ValueListQuantifierKindGate.lean`](../Conformance/ValueListQuantifierKindGate.lean), because an
    agreement nobody asserted produces no signal when either side changes. -/
private def FlatFieldDecl.valueListSlotKindAdmitted (declaration : FlatFieldDecl) : Bool :=
  match declaration.policy.kind with
  | .string | .enumeration | .number _ => true
  | .boolean | .confirm | .temporal _ _ | .dateRange => false

/-- Whether this slot's whole expansion lies outside the admitted kind set. A group contributes its
    subtree and a field-denoting slot its own declaration, so the test is the same for both — which
    is the measured result: the class is identical for a homogeneous group, a two-field list, and a
    sole field of the same kind. -/
private def ResolvedFieldEntityOperand.refusedKindSlot :
    ResolvedFieldEntityOperand model → Bool
  | operand =>
      let declarations := operand.expansionDeclarations
      !declarations.isEmpty &&
        declarations.all fun declaration => !declaration.valueListSlotKindAdmitted

/-- The path of the first slot when **every** slot is refused-kind, so the list is homogeneous in a
    kind outside this carrier's admitted set.

    Both callers ask the base-type gate first, and the admitted set is a union of whole base types,
    so on a list reaching this gate every slot and the first slot agree. Requiring every slot keeps
    the helper from claiming the class for a mixed list if a caller ever asks it first. -/
private def refusedKindListPath? :
    List (ResolvedFieldEntityOperand model) → Option (List String)
  | [] => none
  | operands =>
      if operands.all ResolvedFieldEntityOperand.refusedKindSlot then
        (operands.head?).map ResolvedFieldEntityOperand.entityPath
      else
        none

/-- Whether this slot's whole expansion is Number, the admitted kind whose refusal is the literal
    comparison rather than the kind gate. -/
private def ResolvedFieldEntityOperand.numberSlot :
    ResolvedFieldEntityOperand model → Bool
  | operand =>
      let declarations := operand.expansionDeclarations
      !declarations.isEmpty &&
        declarations.all fun declaration =>
          match declaration.policy.kind with
          | .number _ => true
          | _ => false

/-- The path of the first slot when every slot is a Number. A group reaches this the same way a
    field does: its expansion is erased by token certification, which reports only that the
    expansion is not a token and so loses the distinction the Kernel draws here. -/
private def numberListPath? :
    List (ResolvedFieldEntityOperand model) → Option (List String)
  | [] => none
  | operands =>
      if operands.all ResolvedFieldEntityOperand.numberSlot then
        (operands.head?).map ResolvedFieldEntityOperand.entityPath
      else
        none

/-- Check the measured plural String-literal form in operator order: the base-type gate, then the
    kind-set gate, then the literal comparison. Both gates are projected before token certification
    erases the rejected expansion's kind; no shared group error is reclassified. -/
@[no_expose] def elaborateTokenEntityStringLiteralValueListSource (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath)
    (authored : SurfaceTokenEntityStringLiteralValueListSource) (writtenGroup : GroupPath := declaringGroup)
    (targetGroup? : Option GroupPath := none) (bindingGroup? : Option GroupPath := none) :
    Except TokenEntityStringLiteralValueListElabError
      (CheckedTokenEntityStringLiteralValueListSource model) := do
  -- **A sole unstarred field is legal here**, on all three quantifiers, where the entity-list
  -- carriers refuse one with `MVK_PARAMSIZE_INVALIDN`
  -- ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-value-list-quantifier-kind-gate-partitions-three-ways)).
  -- The rule is the carrier's, not the shared checker's: comparing fields against *literals* is a
  -- complete question with one field, where comparing them against each other is not.
  let shape ← elaborateFieldEntityShapeIn model declaringGroup
      ((bindingGroup?.or targetGroup?).map model.repeatableScopeForGroupPath |>.getD []) authored.fields
      .soleAllowed targetGroup? (writtenGroup := targetGroup?.getD writtenGroup)
      (groupReadScope := if bindingGroup?.isSome && targetGroup?.isNone then .ruleBound else .scalar)
    |>.mapError .shape
  let (firstValue, restValues) ←
    match authored.values with
    | [] => throw .emptyValues
    | firstValue :: restValues => pure (firstValue, restValues)
  match fieldListBaseTypeMismatch? shape.operands with
  | some path => throw (.varyingBaseType path)
  | none => pure ()
  match refusedKindListPath? shape.operands with
  | some path => throw (.slotKindNotStringEnumNumber path)
  | none => pure ()
  match numberListPath? shape.operands with
  | some path => throw (.slotNumberAgainstStringLiterals path)
  | none => pure ()
  let fields ← certifyTokenEntityShape model declaringGroup shape ((bindingGroup?.or targetGroup?).getD writtenGroup)
    |>.mapError .fields
  match hFamily : fields.valueListFamily? with
  | none => throw (.unsupportedFieldsFamily none)
  | some family =>
      -- The literal gate is the Enumeration side's alone in effect, but it is applied to both
      -- without branching: a String side exposes no domain and passes vacuously, so one call
      -- keeps the rule in one place rather than duplicating it under a family match.
      if hLiterals : fields.admitsLiterals (firstValue :: restValues) = true then
        pure {
          quantifier := authored.quantifier
          family
          fields
          fieldsFamily := hFamily
          firstValue
          restValues
          literalsAdmitted := hLiterals }
      else
        throw (.literalOutsideSelectedDomain (firstValue :: restValues))

namespace TokenEntityStringLiteralValueListElabError

/-- Project the String-literal form's refusals in its gate order: the shared shape classes, the
    base-type class, the kind set's class, the literal comparison's class for a Number slot, the
    field side's own classes, and the Enumeration literal's domain class. `unsupportedFieldsFamily`
    and `emptyValues` claim none. -/
def diagnostic? : TokenEntityStringLiteralValueListElabError →
    Option KernelStaticDiagnostic
  | .shape error => error.diagnostic?
  | .varyingBaseType _ => some .varyingTypesNotAllowed
  | .slotKindNotStringEnumNumber _ => some .onlyStringEnumNumberAllowed
  | .slotNumberAgainstStringLiterals _ => some .invalidTypesForComparison
  -- The field list's value validation, measured on this form against a literal
  -- ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-25g-value-list-order)).
  | .fields (.rawStringValue _) => some .rawTypeOperandInvalid
  -- Delegated rather than dropped: the field side's own projection now carries the three-way kind
  -- partition this carrier's message vocabulary draws.
  | .fields error => error.diagnostic?
  | .literalOutsideSelectedDomain _ =>
      some .invalidStringConstantForEnumerationOrCategory
  -- A String beside an Enumeration differs in base type, so the gate above answers first and the
  -- elaborator never reaches this arm. `emptyValues` is a surface impossibility rather than a gate.
  | .unsupportedFieldsFamily _ | .emptyValues => none

end TokenEntityStringLiteralValueListElabError

namespace TokenEntityValueListElabError

/-- Project a side's refusal through that side's own classes. Each side runs the shared shape gates
    before the cross-side scan, so a root on either side draws the root class, beside its own field
    across the `In` too, where a single list would report the nested duplicate
    ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-24b-dispositions)).

    A side's kind refusal is not the String-literal form's. The field list's own gates answer ahead
    of certification on the stored form, so a field-side kind refusal there is a Number list whose
    value side shares its base type, which no literal opposes. On the projected form it is a list
    certified before it could be gated. Either way it claims no class. A value-side one is always the base-type class, since the fields
    certified as String or Enumeration and the value is neither
    ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-25e-value-list-base-type)). The stored form
    refuses either side's raw String by the construct's value validation
    ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-25g-value-list-order)). The projected form
    certifies the value side before the repeat across the lists that the Kernel asks first, so its
    raw refusal claims no class. A cross-list repeat
    takes the shape's duplicate and containment classes, the exact repeat measured drawing
    `MVK_DUPLICATE_PARAM1` and a group beside its own member `MVK_DUPLICATE_PARAM2`, and a mixed
    family is a base-type mismatch reached only by assembling two checked sides directly. -/
def diagnostic? : TokenEntityValueListElabError → Option KernelStaticDiagnostic
  | .fields (.fieldKindMismatch _ _) => none
  | .values (.fieldKindMismatch _ _) => some .varyingTypesNotAllowed
  | .rawValue _ => some .rawTypeOperandInvalid
  | .crossListRepeat error => error.diagnostic?
  | .fields error | .values error => error.diagnostic?
  | .fieldsVaryingBaseType _ | .valuesVaryingBaseType _ | .mixedFamily =>
      some .varyingTypesNotAllowed
  | .fieldsKindNotStringEnumNumber _ => some .onlyStringEnumNumberAllowed
  | .duplicateOperand _ => some .duplicateParam1

end TokenEntityValueListElabError

/-- Join two already-checked token sides without reconstructing declarations or erasing Enumeration projection identity. -/
def assembleTokenEntityValueListSource
    (quantifier : ValueListQuantifier)
    (fields values : CheckedTokenEntitySource model) :
    Except TokenEntityValueListElabError
      (CheckedTokenEntityValueListSource model) :=
  match hFields : fields.valueListFamily?,
      hValues : values.valueListFamily? with
  | some fieldsFamily, some valuesFamily =>
      if hFamily : fieldsFamily = valuesFamily then
        match hUnique :
            firstDuplicateDirectTokenField?
              (fields.operands ++ values.operands) with
        | some field => throw (.duplicateOperand field)
        | none =>
            pure {
              quantifier
              family := fieldsFamily
              fields
              values
              fieldsFamily := hFields
              valuesFamily := by simpa [hFamily] using hValues
              uniqueDirectOperands := hUnique
            }
      else
        throw .mixedFamily
  | _, _ => throw .mixedFamily

/-- A shape refusal raised as one operand is read, rather than by a check over the whole list. -/
private def FieldEntityShapeElabError.isOperandRead : FieldEntityShapeElabError → Bool
  | .resolve _ | .starPath _ | .groupReference _ | .starredGroup _ | .unboundOperandLevel _ => true
  | _ => false

/-- Check both stored-projection entity-list sides in operator order, then apply the operation-wide
    family and exact-reference gates. The field list meets the base-type and kind-set gates and its
    value validation, and the value list the first field's base type. A repeat across the lists comes
    next, and the value list's value validation last
    ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-25g-value-list-order)). Every operand of both
    lists is read before those gates, so a name resolving to nothing in the value list answers ahead
    of the field list's gates: opposite a raw String it draws the entity class
    ([checkpoint](../../docs/sources/field-value-read-probes.md#src-field-value-read-predictions)).
    A missing member also preempts duplicate subject operands in the retained computation matrix
    ([checkpoint](../../docs/sources/domain-ingestion-probes.md#src-membership-read-order-k13)).
    Wider value-side star/group competing gates remain outside that matrix.

    Each side admits a sole field: the construct does not share the entity-list arity gate
    ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-entity-list-sole-operand-arity)). -/
@[no_expose] def elaborateTokenEntityValueListSource (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath)
    (authored : SurfaceTokenEntityValueListSource) (writtenGroup : GroupPath := declaringGroup)
    (targetGroup? : Option GroupPath := none) (bindingGroup? : Option GroupPath := none) :
    Except TokenEntityValueListElabError
      (CheckedTokenEntityValueListSource model) := do
  let fieldsShape? := elaborateFieldEntityShapeIn model declaringGroup
    ((bindingGroup?.or targetGroup?).map model.repeatableScopeForGroupPath |>.getD []) authored.fields .soleAllowed targetGroup?
    (writtenGroup := targetGroup?.getD writtenGroup)
    (groupReadScope := if bindingGroup?.isSome && targetGroup?.isNone then .ruleBound else .scalar)
  let valuesShape? := elaborateFieldEntityShapeIn model declaringGroup
    ((bindingGroup?.or targetGroup?).map model.repeatableScopeForGroupPath |>.getD []) authored.values .soleAllowed targetGroup?
    (writtenGroup := targetGroup?.getD writtenGroup)
    (groupReadScope := if bindingGroup?.isSome && targetGroup?.isNone then .ruleBound else .scalar)
  if let .error error := fieldsShape? then
    if error.isOperandRead then throw (.fields (.shape error))
  if let .error error := valuesShape? then
    if error.isOperandRead then throw (.values (.shape error))
  let fieldsShape ← fieldsShape? |>.mapError (.fields ∘ .shape)
  match fieldListBaseTypeMismatch? fieldsShape.operands with
  | some path => throw (.fieldsVaryingBaseType path)
  | none => pure ()
  match refusedKindListPath? fieldsShape.operands with
  | some path => throw (.fieldsKindNotStringEnumNumber path)
  | none => pure ()
  let fields := certifyTokenEntityShape model declaringGroup fieldsShape ((bindingGroup?.or targetGroup?).getD writtenGroup)
  -- Number fields leave this token fragment but are inside the Kernel's kind set, so the Kernel
  -- reads the value side next and a String value there draws the base-type class (measured). Only
  -- a different certification refusal is raised ahead of the value side.
  match fields with
  | .error (.fieldKindMismatch _ .number) | .ok _ => pure ()
  | .error (.rawStringValue path) => throw (.rawValue path)
  | .error error => throw (.fields error)
  let valuesShape ← valuesShape? |>.mapError (.values ∘ .shape)
  if let some first := (expandedDeclarations fieldsShape.operands).head? then
    match firstBaseTypeMismatch? first.policy.kind.surfaceKind
        (expandedDeclarations valuesShape.operands) with
    | some path => throw (.valuesVaryingBaseType path)
    | none => pure ()
  if let some error := crossFieldEntityListRepeat? (fieldsShape.operands ++ valuesShape.operands) then
    throw (.crossListRepeat error)
  let fields ← fields.mapError .fields
  let values ← certifyTokenEntityShape model declaringGroup valuesShape
      ((bindingGroup?.or targetGroup?).getD writtenGroup) |>.mapError fun
    | .rawStringValue path => .rawValue path
    | error => .values error
  assembleTokenEntityValueListSource authored.quantifier fields values

/-- Check both projection-bearing token sides through the sole shared entity-list authoring boundary, then apply the operation-wide family and exact-reference gates.

    A side admits a sole slot as the stored-projection form does. Only a sole direct field is
    measured; a sole category projection takes the same rule on the assumption that projection does
    not change the construct's arity, which no row tests.

    Unlike the stored form, this one certifies each side before any base-type or kind-set gate could
    read it, so a field-side kind refusal claims no class here. -/
def elaborateProjectedTokenEntityValueListSource (model : FlatModel)
    (declaringGroup : GroupPath)
    (authored : SurfaceProjectedTokenEntityValueListSource) (writtenGroup : GroupPath := declaringGroup) :
    Except TokenEntityValueListElabError
      (CheckedTokenEntityValueListSource model) := do
  let fields ←
    elaborateProjectedTokenEntitySource model declaringGroup authored.fields .soleAllowed
        (writtenGroup := writtenGroup)
      |>.mapError .fields
  let values ←
    elaborateProjectedTokenEntitySource model declaringGroup authored.values .soleAllowed
        (writtenGroup := writtenGroup)
      |>.mapError .values
  assembleTokenEntityValueListSource authored.quantifier fields values

/-- The rich two-sided addressed token stream consumed by Execute/Transform/Explain clients. -/
structure ResolvedCheckedTokenEntityValueList (model : FlatModel) where
  quantifier : ValueListQuantifier
  family : TokenEntityValueListFamily
  fields : List (ResolvedCheckedTokenEntityOperand model)
  values : List (ResolvedCheckedTokenEntityOperand model)

namespace ResolvedCheckedTokenEntityValueList

/-- Execute through the sole encounter-ordered quantifier evaluator. -/
def evaluate (resolved : ResolvedCheckedTokenEntityValueList model) : Verdict :=
  resolved.quantifier.evalOrdered
    (resolved.fields.map (·.valueListSideAt .validation))
    (resolved.values.map (·.valueListSideAt .validation))

end ResolvedCheckedTokenEntityValueList

/-- Token membership streams retain each declaration's checked projection and the operator's
prefix boundary. Only AtLeastOne opts into sparse traversal (spec/06 §B.3). -/
def CheckedTokenEntitySource.scanValidationMembership
    (source : CheckedTokenEntitySource model) (quantifier : ValueListQuantifier)
    (document : CheckedDocument model) (outer : Env) (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    ValidationValueListScanner .token CheckedAddressingError := fun _ _ consume state =>
  scanValidationValueListOperands (fun operand state => do
    match operand with
    | .star filtered =>
        if let some having := filtered.filter then
          return ← match consume state (.operand true) with
          | .inr result => pure (.inr result)
          | .inl next =>
              filtered.source.scanValidationCells having.condition document outer
                (fun state cell => consume state
                  (.cell true (filtered.operand.checkedValueListCellAt .validation cell.cell)))
                next (if quantifier == .atLeastOne then .sparse else .dense) world
    | _ => pure ()
    let side ← operand.checkedValidationSide (world := world) (missingStarIsOmitted := true) document outer
      (selected := selected)
    pure (side.scanValidationMembership consume state)) source.operands state

namespace CheckedTokenEntityValueListSource

def hasHaving (checked : CheckedTokenEntityValueListSource model) : Bool :=
  checked.fields.hasHaving || checked.values.hasHaving

private def resolveFullFields
    (checked : CheckedTokenEntityValueListSource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) :=
  checked.fields.operands.mapM fun operand =>
    operand.resolveCheckedValidationOperand (world := world) document outer

private def resolveFullValues
    (checked : CheckedTokenEntityValueListSource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) :=
  checked.values.operands.mapM fun operand =>
    operand.resolveCheckedValidationOperand (world := world) document outer

/-- Construct both rich sides in the kernel's operator-specific side order without flattening authored operand boundaries or projection certificates. -/
@[no_expose] def resolveFull (checked : CheckedTokenEntityValueListSource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) :
    Except CheckedAddressingError
      (ResolvedCheckedTokenEntityValueList model) := do
  let (fields, values) ← checked.quantifier.resolveSidesOrdered
    (fun () => checked.resolveFullFields (world := world) document outer)
    (fun () => checked.resolveFullValues (world := world) document outer)
  pure {
    quantifier := checked.quantifier
    family := checked.family
    fields
    values
  }

def evaluateFull (checked : CheckedTokenEntityValueListSource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except CheckedAddressingError Verdict := do
  checked.quantifier.evalValidationUsing
    (checked.fields.scanValidationMembership checked.quantifier document outer world selected)
    (checked.values.scanValidationMembership checked.quantifier document outer world selected)

private def resolvePartialFields
    (checked : CheckedTokenEntityValueListSource model)
    (document : CheckedDocument model) (outer : Env)
    (scope : ValidationRelevanceScope) :=
  checked.fields.operands.mapM fun operand =>
    operand.resolveCheckedPartialValidationOperand document outer scope

private def resolvePartialValues
    (checked : CheckedTokenEntityValueListSource model)
    (document : CheckedDocument model) (outer : Env)
    (scope : ValidationRelevanceScope) :=
  checked.values.operands.mapM fun operand =>
    operand.resolveCheckedPartialValidationOperand document outer scope

/-- Partial validation skips a rule containing any filter before topology, relevance, or target reads; otherwise it constructs the same rich ordered operands with positional nonrelevance. -/
@[no_expose] def evaluatePartial (checked : CheckedTokenEntityValueListSource model)
    (document : CheckedDocument model) (outer : Env)
    (scope : ValidationRelevanceScope) :
    Except CheckedAddressingError PartialHavingValueListResult :=
  if checked.hasHaving then
    pure .skippedHaving
  else do
    let (fields, values) ← checked.quantifier.resolveSidesOrdered
      (fun () => checked.resolvePartialFields document outer scope)
      (fun () => checked.resolvePartialValues document outer scope)
    pure (.evaluated (checked.quantifier.evalOrdered
      (fields.map (·.valueListSideAt .validation))
      (values.map (·.valueListSideAt .validation))))

end CheckedTokenEntityValueListSource

end A12Kernel
