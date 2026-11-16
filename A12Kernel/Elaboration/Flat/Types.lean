module

public import A12Kernel.Semantics.LegalCharset
public import A12Kernel.Semantics.GroupReference
public import A12Kernel.Elaboration.StaticDiagnostic
public import A12Kernel.Semantics.FlatValidation
public import A12Kernel.Semantics.TemporalFormat
public import A12Kernel.Semantics.CustomFieldType
public import A12Kernel.Semantics.CheckedEnumeration
public import A12Kernel.Semantics.StringFieldPolicy
public import A12Kernel.Semantics.NumericTarget
public import A12Kernel.Elaboration.NumericScale
public import A12Kernel.FieldBuckets

@[expose] public section

/-! # A12Kernel.Elaboration.Flat — checked lowering into the flat core

This capsule starts from structured, parser-independent surface paths and conditions. It resolves absolute, parent-relative including explicit turning-point labels, and bare field references against an expanded flat model, rejects unsupported or ambiguous input, and lowers accepted conditions into the existing typed non-repeatable core. A quote-aware structured adapter retains whether each field/group name was single-quoted, validates collisions against an injected exact-language keyword profile, erases only the accepted quote syntax, and then delegates to the same resolver. Concrete EN/DE text parsing, stars, semantic indices, and repeatable evaluation remain outside this fragment.
-/

/-! This focused module owns the parser-independent surface syntax, checked model declarations, and diagnostic types. -/

namespace A12Kernel

namespace FieldId

/-- Return the first authored field identifier whose same identifier occurs again later in the list. -/
def firstDuplicate? : List FieldId → Option FieldId
  | [] => none
  | field :: remaining =>
      if remaining.contains field then some field
      else firstDuplicate? remaining

end FieldId

theorem fieldId_firstDuplicate_none_iff_nodup (fields : List FieldId) :
    FieldId.firstDuplicate? fields = none ↔ fields.Nodup := by
  induction fields with
  | nil => simp [FieldId.firstDuplicate?]
  | cons field remaining inductionHypothesis =>
      by_cases member : field ∈ remaining <;>
        simp [FieldId.firstDuplicate?, member, inductionHypothesis]

inductive PathBase where
  | absolute
  | relative (parents : Nat)
  deriving Repr, DecidableEq

/-- A turning-point label belongs only to a positive relative parent walk. -/
def PathBase.allowsTurningPoint : PathBase → Option String → Bool
  | .absolute, turningPoint => turningPoint.isNone
  | .relative parents, turningPoint => parents > 0 || turningPoint.isNone

/-- A field path after concrete syntax has decoded quoting and path separators. For a
    relative path, `parents = 0`, `groups = []` is the bare-name form and therefore uses
    the documented declaring-group → flag-gated model-wide lookup order. There is no
    implicit ancestor walk; parent lookup requires an explicit `parents > 0`. -/
structure SurfaceFieldPath where
  base : PathBase
  /-- Optional authored name of the group reached by a positive parent count. It validates that turning point but never changes how many levels are crossed. -/
  turningPoint : Option String := none
  groups : List String
  field : String
  deriving Repr, DecidableEq

/-- The exact selected condition language's terminal spellings. Membership is deliberately case-sensitive; callers derive this finite profile from the language version they support. -/
structure PathKeywordProfile where
  reserved : List String
  deriving Repr, DecidableEq

/-- One already-tokenized entity name, retaining whether the author used the grammar's single-quote escape. -/
structure AuthoredPathName where
  text : String
  quoted : Bool := false
  deriving Repr, DecidableEq

/-- A structured field path before keyword-quote validation. Path separators and parent counts have already been decoded, but quote provenance remains available to the checked boundary. -/
structure AuthoredFieldPath where
  base : PathBase
  turningPoint : Option AuthoredPathName := none
  groups : List AuthoredPathName
  field : AuthoredPathName
  deriving Repr, DecidableEq

inductive PathSyntaxError where
  | unquotedKeyword (name : String)
  deriving Repr, DecidableEq

/-- A direct textual field operand or one exact Enumeration category access after concrete syntax has decoded `->`. -/
inductive SurfaceTextFieldOperand where
  | direct (field : SurfaceFieldPath)
  | category (field : SurfaceFieldPath) (name : String)
  deriving Repr, DecidableEq

namespace SurfaceTextFieldOperand

def reference : SurfaceTextFieldOperand → SurfaceFieldPath
  | .direct field | .category field _ => field

def projectionRef : SurfaceTextFieldOperand → EnumerationProjectionRef
  | .direct _ => .stored
  | .category _ name => .category name

end SurfaceTextFieldOperand

inductive SurfaceComparisonOp where
  | equal
  | notEqual
  | less
  | lessEqual
  | greater
  | greaterEqual
  deriving Repr, DecidableEq

/-- Authored operand position of a point-in-time source. `Today` and `Now` comparison syntax permit either side. -/
inductive SurfacePointInTimePosition where
  | left
  | right
  deriving Repr, DecidableEq

inductive SurfaceLiteral where
  | number (value : Rat)
  | boolean (value : Bool)
  | string (value : String)
  | date (components : TemporalComponents) (instant : Instant)
  deriving Repr, DecidableEq

inductive SurfaceScalarKind where
  | number
  | boolean
  | confirm
  | string
  | enumeration
  | temporal (kind : TemporalKind)
  | dateRange
  deriving Repr, DecidableEq

/-- Drop a declaration kind's per-kind configuration, keeping only the surface kind. Several static
gates are decided by the kind alone, so they share this projection rather than each matching the
configured form. -/
def FieldKind.surfaceKind : FieldKind → SurfaceScalarKind
  | .number _ => .number
  | .boolean => .boolean
  | .confirm => .confirm
  | .string => .string
  | .enumeration => .enumeration
  | .temporal kind _ => .temporal kind
  | .dateRange => .dateRange

/-- Whether two declared kinds share the base type the Kernel's field-list checker compares before
    any kind gate, on the value-list quantifiers and on the plural DateRange overlap's scalar slot.

    The four temporal kinds share one base type, and every other kind is its own. A custom
    declaration shares String's, because it carries the String kind (`customTypeRequiresString`).
    Measured: a Date beside a date fragment, a Time beside a DateTime and a String beside a custom
    declaration share one ([inbound](../../../docs/sources/inbound-handbacks.md#inbound-2026-09-25e-value-list-base-type)).
    Every cross pair measured differs. On the field list, an Enumeration beside a String and a
    Boolean beside a Confirm in both orders, and a Number beside a Date, a Number before a String, a
    date range beside a String and a Boolean beside a Date in the order measured
    ([checkpoint](../../../docs/sources/static-admission-and-class-probes.md#src-value-list-base-type-cross-pairs)); a String beside a
    Number (the inbound above) and beside a Date
    ([checkpoint](../../../docs/sources/static-admission-and-class-probes.md#src-value-list-quantifier-kind-gate-partitions-three-ways)).
    Opposite a field value list, a String and an Enumeration in either direction, an Enumeration
    opposite a Number and a Number opposite a String (the cross-pair checkpoint), and a String
    opposite a Number or a Time (the inbound). The pairs no row reaches follow the Kernel's per-type
    base-type match, read rather than measured. -/
def SurfaceScalarKind.sharesValueListBaseType :
    SurfaceScalarKind → SurfaceScalarKind → Bool
  | .temporal _, .temporal _ => true
  | left, right => left == right

/-- Whether a String declaration exposes an evaluation value. Raw Strings retain storage presence but close every checked value-reading route. -/
inductive StringValueMode where
  | evaluated
  | raw
  deriving Repr, DecidableEq

/-- The two model-owned requiredness policies. The first is absolute only without a repeatable ancestor; otherwise it is gated by the nearest repeatable ancestor. -/
inductive RequirednessMode where
  | absoluteOrNearestRepeatableAncestor
  | relativeToParent
  deriving Repr, DecidableEq

namespace SurfaceLiteral

def kind : SurfaceLiteral → SurfaceScalarKind
  | .number _ => .number
  | .boolean _ => .boolean
  | .string _ => .string
  | .date _ _ => .temporal .date

end SurfaceLiteral

inductive SurfaceCondition where
  | compare (op : SurfaceComparisonOp) (field : SurfaceFieldPath)
      (literal : SurfaceLiteral)
  | compareFields (op : SurfaceComparisonOp) (left right : SurfaceFieldPath)
  | compareTextFields (op : SurfaceComparisonOp)
      (left right : SurfaceTextFieldOperand)
  | compareToday (op : SurfaceComparisonOp) (position : SurfacePointInTimePosition)
      (field : SurfaceFieldPath)
  | compareBaseYear (op : SurfaceComparisonOp) (position : SurfacePointInTimePosition)
      (field : SurfaceFieldPath)
  | compareBaseYearRange (op : SurfaceComparisonOp)
      (position : SurfacePointInTimePosition) (endpoint : BaseYearRangeEndpoint)
      (field : SurfaceFieldPath)
  | compareNow (op : SurfaceComparisonOp) (position : SurfacePointInTimePosition)
      (field : SurfaceFieldPath)
  | compareEnumeration (op : SurfaceComparisonOp) (field : SurfaceFieldPath)
      (projection : EnumerationProjectionRef) (literal : String)
  | enumerationValueList (quantifier : ValueListQuantifier)
      (fields : List SurfaceTextFieldOperand) (values : List String)
  | enumerationFieldValueList (quantifier : ValueListQuantifier)
      (fields values : List SurfaceTextFieldOperand)
  | stringValueList (quantifier : ValueListQuantifier)
      (fields : List SurfaceFieldPath) (values : List String)
  | stringFieldValueList (quantifier : ValueListQuantifier)
      (fields values : List SurfaceFieldPath)
  | stringValueMembership (op : ValueListMembershipOp)
      (field : SurfaceFieldPath) (values : List String)
  | stringFieldValueMembership (op : ValueListMembershipOp)
      (field : SurfaceFieldPath) (values : List SurfaceFieldPath)
  | numberValueMembership (op : ValueListMembershipOp)
      (field : SurfaceFieldPath) (values : List Int)
  | numberFieldValueMembership (op : ValueListMembershipOp)
      (field : SurfaceFieldPath) (values : List SurfaceFieldPath)
  | numberFieldValueList (quantifier : ValueListQuantifier)
      (fields values : List SurfaceFieldPath)
  | enumerationValueMembership (op : ValueListMembershipOp)
      (field : SurfaceTextFieldOperand) (values : List String)
  | enumerationFieldValueMembership (op : ValueListMembershipOp)
      (field : SurfaceTextFieldOperand) (values : List SurfaceTextFieldOperand)
  | lengthCompare (op : SurfaceComparisonOp) (field : SurfaceFieldPath)
      (literal : DecodedNumericLiteral)
  | literalCompareLength (literal : DecodedNumericLiteral)
      (op : SurfaceComparisonOp) (field : SurfaceFieldPath)
  | fieldFilled (field : SurfaceFieldPath)
  | fieldNotFilled (field : SurfaceFieldPath)
  | and (left right : SurfaceCondition)
  | or (left right : SurfaceCondition)
  deriving Repr, DecidableEq

/-- One expanded field declaration. `repeatableScope` lists every repeatable ancestor. -/
structure FlatFieldDecl where
  id : FieldId
  groupPath : GroupPath
  name : String
  policy : FieldPolicy
  stringValueMode : StringValueMode := .evaluated
  stringPolicy : StringFieldPolicy := {}
  /-- A String `maxLength` written below `-1`, signed in the members' range. `stringPolicy` holds only
  nonnegative bounds and no law of the type reads a signed one, but a rule reader judging with the
  written maximum does (peer KF556). -/
  stringSignedMaxLength : Option Int := none
  /-- Exact declared pattern source retained independently of condition-pattern execution. String-value consumers receive the declaration capability here and rely on their prepared or caller-checked context for pattern execution. -/
  stringPatternSource : Option String := none
  /-- Client-SPI String capability that bypasses constructor digit-pattern admission (spec/05 §3). This is not an Enumeration declaration or a DM-JSON property. -/
  stringExtensibleEnum : Bool := false
  customType : Option CustomFieldTypeDeclaration := none
  enumeration : Option EnumerationDeclaration := none
  /-- A global field is auto-added with all repetition indices wildcarded to every partial-validation relevant set before rule admission or condition reads. -/
  isGlobal : Bool := false
  /-- Absence means that this field has no model-declared generated mandatory rule. -/
  requiredness : Option RequirednessMode := none
  /-- Resolved Number declaration constraints shared by stored-input checking and computed-target checking. Scale and signedness remain in `policy.kind`; leading-zero permission is input-only. -/
  numericTargetConstraints : NumericTargetConstraints :=
    NumericTargetConstraints.unconstrained
  /-- Complete resolved temporal policy for consumers that need exact stored format, partial precision, or the additional Date check. Absence keeps ordinary temporal reads available but makes such consumers explicitly insufficient. -/
  temporalTargetPolicy : Option TemporalTargetPolicy := none
  /-- Exact already-classified DateRange format and separator sources. Decoded endpoint values do not retain presentation policy. -/
  dateRangePolicy : Option DateRangeDeclarationPolicy := none
  repeatableScope : List RepeatableLevel := []
  deriving Repr, DecidableEq

namespace FlatFieldDecl

def path (declaration : FlatFieldDecl) : List String :=
  declaration.groupPath ++ [declaration.name]

/-- The exact model-owned capability used by every checked String value consumer. Presence deliberately does not use this projection. -/
def toStringValueField? (declaration : FlatFieldDecl) : Option FlatStringField :=
  match declaration.policy.kind, declaration.stringValueMode with
  | .string, .evaluated => some { id := declaration.id }
  | _, _ => none

def isRawString (declaration : FlatFieldDecl) : Bool :=
  declaration.policy.kind == .string && declaration.stringValueMode == .raw

/-- The String `maxLength` as written, in range or not, `-1` read as absent: what a rule reader judges
with (peer KF556), unlike the type's own laws. -/
def writtenStringMaxLength (declaration : FlatFieldDecl) : Option Int :=
  (declaration.stringPolicy.maxLength.map Int.ofNat).orElse fun _ => declaration.stringSignedMaxLength

/-- A Date declaring a partial precision. Only a Date carries one, since the declaration layer
    refuses a partial mode on a Time or a DateTime (`TemporalTargetPolicy.errorFor?`). -/
def isPartiallyKnownDate (declaration : FlatFieldDecl) : Bool :=
  match declaration.policy.kind, declaration.temporalTargetPolicy with
  | .temporal .date _, some policy => policy.partialMode != .full
  | _, _ => false

/-- Convert one expanded declaration to the shared resolved Number-field representation. -/
def toNumberField? (declaration : FlatFieldDecl) : Option FlatNumberField :=
  match declaration.policy.kind with
  | .number info => some { id := declaration.id, info }
  | .boolean | .confirm | .string | .enumeration | .temporal _ _ | .dateRange => none

/-- Whether a Number declaration admits only nonnegative values by signedness or an explicit lower bound. Date and Time constructor fields share this exact static condition. -/
def numberDomainNonnegative (declaration : FlatFieldDecl)
    (source : FlatNumberField) : Bool :=
  if source.info.signed then
    match declaration.numericTargetConstraints.minimum with
    | some minimum => decide (0 ≤ minimum)
    | none => false
  else
    true

/-- Construct the complete computed-Number target policy from this declaration without accepting caller-supplied constraints. -/
def toNumericTargetPolicy? (declaration : FlatFieldDecl) :
    Option NumericTargetPolicy :=
  match declaration.policy.kind with
  | .number info => declaration.numericTargetConstraints.toPolicy? info
  | .boolean | .confirm | .string | .enumeration | .temporal _ _ | .dateRange => none

/-- Convert one expanded declaration to the shared resolved temporal-field representation. -/
def toTemporalField? (declaration : FlatFieldDecl) : Option FlatTemporalField :=
  match declaration.policy.kind with
  | .temporal kind components => some { id := declaration.id, kind, components }
  | .number _ | .boolean | .confirm | .string | .enumeration | .dateRange => none

/-- Recover the complete checked temporal-target policy only when it agrees with this declaration's kind and component shape. -/
def toTemporalTargetPolicy? (declaration : FlatFieldDecl) :
    Option TemporalTargetPolicy :=
  match declaration.policy.kind, declaration.temporalTargetPolicy with
  | .temporal kind components, some policy =>
      if policy.errorFor? kind components == none then some policy else none
  | _, _ => none

/-- Convert one DateRange declaration to its resolved field identity. -/
def toDateRangeField? (declaration : FlatFieldDecl) : Option FlatDateRangeField :=
  match declaration.policy.kind with
  | .dateRange => some { id := declaration.id }
  | .number _ | .boolean | .confirm | .string | .enumeration | .temporal _ _ => none

/-- Recover the exact checked DateRange declaration policy only when it belongs to this kind and satisfies the parser-independent invariants. -/
def toDateRangeDeclarationPolicy? (declaration : FlatFieldDecl) :
    Option DateRangeDeclarationPolicy :=
  match declaration.policy.kind, declaration.dateRangePolicy with
  | .dateRange, some policy =>
      if policy.error? == none then some policy else none
  | _, _ => none

def toPresenceField (declaration : FlatFieldDecl) : FlatField :=
  match declaration.policy.kind with
  | .number info => .number { id := declaration.id, info }
  | .boolean => .boolean { id := declaration.id }
  | .confirm => .confirm { id := declaration.id }
  | .string => .string { id := declaration.id, rawPlaceholder := declaration.isRawString }
  | .enumeration => .enumeration { id := declaration.id }
  | .temporal kind components =>
      .temporal { id := declaration.id, kind, components }
  | .dateRange => .dateRange { id := declaration.id }

/-- Resolve one exact stored/category projection from a legal Enumeration declaration for direct textual comparison. Display labels play no part on kernel 31.1.1, so the operand alone is the whole static result. -/
def toEnumerationTextFieldComparison? (declaration : FlatFieldDecl)
    (projectionRef : EnumerationProjectionRef) :
    Option FlatTextFieldOperand :=
  match declaration.policy.kind, declaration.enumeration with
  | .enumeration, some source =>
      match elaborateEnumeration source with
      | .ok checked =>
          match checked.resolveProjection projectionRef with
          | .ok projection =>
              some (.enumeration {
                field := { id := declaration.id }
                projectionRef
                projection })
          | .error _ => none
      | .error _ => none
  | _, _ => none

/-- Resolve one legal direct String/Enumeration declaration to its stored-value runtime operand. -/
def toTextFieldComparison? (declaration : FlatFieldDecl) :
    Option FlatTextFieldOperand :=
  match declaration.toStringValueField?, declaration.policy.kind,
      declaration.enumeration with
  | some field, .string, none => some (.string field)
  | none, .enumeration, some _ => declaration.toEnumerationTextFieldComparison? .stored
  | _, _, _ => none

/-- Whether this declaration resolves to exactly this direct textual operand. -/
def resolvesTextOperand (declaration : FlatFieldDecl)
    (operand : FlatTextFieldOperand) : Bool :=
  (match operand with
    | .string _ => declaration.toTextFieldComparison?
    | .enumeration operand =>
        declaration.toEnumerationTextFieldComparison? operand.projectionRef) == some operand

end FlatFieldDecl

/-- One repeatable model level with the exact group path on which `*` may be written. A field's `repeatableScope` alone cannot identify that path segment. -/
structure RepeatableGroupDecl where
  level : RepeatableLevel
  path : GroupPath
  /-- Declared maximum row count when the staged model boundary retains it.

  `none` is a **staging** absence, never an unbounded group: a Kernel-valid model always
  declares a finite maximum strictly greater than zero — `1` included — and a group declaring none
  is nonrepeatable rather than unbounded
  ([checkpoint](../../../docs/sources/inbound-group-operand-batches.md#src-repeatability-domain-peer-measurement)).
  Every consumer keeping a `none` branch therefore answers a shape outside that measured domain, and
  the DM reader always retains the maximum; keep those branches total and do not write a clause that depends on their unreachability. -/
  repeatability : Option Nat := none
  /-- The unique direct-child field used for semantic row selection, when declared. -/
  indexField : Option FieldId := none
  deriving Repr, DecidableEq

/-- The group a semantic-index key selects within (`spec/08` §4): a repeatable group, among whose
rows the key chooses, or the root or a fixed group, whose one instance the key accepts or rejects. -/
inductive SemanticIndexGroup where
  | repeatable (group : RepeatableGroupDecl)
  | single (path : GroupPath) (indexField : FieldId)
  deriving Repr, DecidableEq

instance : Coe RepeatableGroupDecl SemanticIndexGroup := ⟨.repeatable⟩

namespace SemanticIndexGroup

def path : SemanticIndexGroup → GroupPath
  | .repeatable group => group.path
  | .single path _ => path

def indexField : SemanticIndexGroup → Option FieldId
  | .repeatable group => group.indexField
  | .single _ field => some field

/-- The level the key selects at. A single instance has none: the enclosing bindings name it. -/
def level? : SemanticIndexGroup → Option RepeatableLevel
  | .repeatable group => some group.level
  | .single _ _ => none

/-- The enclosing levels a selection keeps bound, given the index field's scope: all of it for a
single instance, all but the selected level for a repeatable group. -/
def parentScope (group : SemanticIndexGroup) (indexScope : List RepeatableLevel) : List RepeatableLevel :=
  match group with
  | .repeatable _ => indexScope.dropLast
  | .single _ _ => indexScope

end SemanticIndexGroup

/-- Every element paired with each prefix of its path, the empty one included, in the elements' order:
filed by the prefix, the entries answer which elements lie under a path by one slot read. -/
def prefixEntriesBy (pathOf : α → GroupPath) (xs : List α) : List (GroupPath × α) :=
  xs.flatMap fun x => (List.range ((pathOf x).length + 1)).map fun k => ((pathOf x).take k, x)

/-- Tables over a model's field and repeatable-group lists, so a lookup by field id or by path reads one
slot instead of scanning a list. Each table's equation ties it to the lists it was built from, which is
what lets a lookup through it be proved equal to the list scan it replaces. -/
structure FlatLookup where
  fields : List FlatFieldDecl
  repeatableGroups : List RepeatableGroupDecl
  slots : Nat
  slots_pos : 0 < slots
  byId : Array (List FlatFieldDecl)
  byId_eq : byId = slotted slots (·.id) fields
  /-- Each field with its position in `fields`, filed by id. -/
  byIdAt : Array (List (FlatFieldDecl × Nat))
  byIdAt_eq : byIdAt = slotted slots (·.1.id) fields.zipIdx
  byPath : Array (List FlatFieldDecl)
  byPath_eq : byPath = slotted slots (fun declaration => (hash declaration.path).toNat) fields
  byGroupPath : Array (List RepeatableGroupDecl)
  byGroupPath_eq : byGroupPath = slotted slots (fun group => (hash group.path).toNat) repeatableGroups
  byLevel : Array (List RepeatableGroupDecl)
  byLevel_eq : byLevel = slotted slots (·.level) repeatableGroups
  byIndexField : Array (List RepeatableGroupDecl)
  byIndexField_eq : byIndexField = slotted slots (·.indexField.getD 0) repeatableGroups
  /-- Each repeatable group's level with its model depth, in declaration order; one list per model, so a
  table built from it can be recognised by a pointer test (`FilterDepthTable`). -/
  levelDepths : List (RepeatableLevel × Nat)
  levelDepths_eq : levelDepths = repeatableGroups.map fun group => (group.level, group.path.length)
  /-- Every field under each prefix of its group path, so a group's subtree reads one slot. -/
  subtreeFields : Array (List (GroupPath × FlatFieldDecl))
  subtreeFields_eq : subtreeFields = slotted slots (fun entry => (hash entry.1).toNat) (prefixEntriesBy (·.groupPath) fields)

def FlatLookup.of (fields : List FlatFieldDecl) (repeatableGroups : List RepeatableGroupDecl) : FlatLookup where
  fields
  repeatableGroups
  slots := fields.length + repeatableGroups.length + 1
  slots_pos := Nat.succ_pos _
  byId := _
  byId_eq := rfl
  byIdAt := _
  byIdAt_eq := rfl
  byPath := _
  byPath_eq := rfl
  byGroupPath := _
  byGroupPath_eq := rfl
  byLevel := _
  byLevel_eq := rfl
  byIndexField := _
  byIndexField_eq := rfl
  levelDepths := _
  levelDepths_eq := rfl
  subtreeFields := _
  subtreeFields_eq := rfl

/-- A squashed value is one value, so a model's cached tables never make two models unequal. -/
instance : DecidableEq (Squash α) := fun a b => isTrue (Subsingleton.elim a b)

instance : Repr (Squash α) := ⟨fun _ _ => "_"⟩

structure FlatModel where
  /-- Every field in the model's depth-first declaration order, so a subgroup's fields stand at the
  subgroup's declared position. A group operand's expansion is this list filtered to its subtree, and
  the Kernel reads a group in exactly that order when its first field sets a list's family
  ([inbound](../../../docs/sources/inbound-handbacks.md#inbound-2026-09-26i-expansion-order)). `validate` does not
  check the order: a list that leaves a group's subtree and re-enters it denotes no Kernel model, and
  its expansions follow the list as given, so a fixture locking an expansion keeps each expanded
  group's own fields in depth-first order. -/
  fields : List FlatFieldDecl
  repeatableGroups : List RepeatableGroupDecl := []
  /-- The index field a non-repeatable group declares, by group path. The Kernel admits the declaration.
  A message's `index(...)` parameter reads it
  ([checkpoint](../../../docs/sources/message-and-pointer-probes.md#src-nonrepeatable-index-field-gate)),
  and an empty key arms the generated mandatory check while the group's instance holds content, with no
  uniqueness check (`NonRepeatableIndexFieldGeneratedChecksDiffTest` at a12-dmkits `fecf8552`,
  [inbound](../../../docs/sources/inbound-handbacks.md#src-inbound-2026-10-27)). -/
  nonrepeatableIndexFields : List (GroupPath × FieldId) := []
  /-- The nonrepeatable groups the model declares whose subtree holds no field. The Kernel admits such a
  group and refuses every operand naming it, so it is kept apart from the fields and the repeatable
  declarations that make every other group present: `hasGroupPath` and `groupContributesField`
  deliberately ignore it, and `declaresEmptyGroup` is its one query
  ([checkpoint](../../../docs/sources/group-and-iteration-probes.md#src-empty-declared-group)). -/
  emptyNonrepeatableGroups : List GroupPath := []
  /-- The groups, repeatable or not, whose index nomination names no direct child field. Such a group still
  declares an index, which it cannot supply: a rule using a semantic index over it draws the invalid-index
  class where an undeclared index draws the missing-index class (a12-dmkits
  `GroupIndexAndSortReferenceLawsTest` at `1124b523f`, kernel 31.1.1, measured for a spelling landing on
  the parent's field). Neither `indexField` nor `nonrepeatableIndexFields` holds the group. -/
  unresolvedIndexGroups : List GroupPath := []
  /-- Admitted full-input charset; computed target checks omit this baseline (spec/06 §A.2). -/
  legalCharset : LegalCharset := .defaultBmp
  fieldRefByShortNameAllowed : Bool := false
  baseYear : Option Int := none
  /-- Exact legacy zone id already admitted by the upstream model checker. Absent model configuration is normalized to UTC. -/
  timeZoneId : String := "UTC"
  /-- Lookup tables over `fields` and `repeatableGroups`, built on first use and shared by every copy of
  the model. It carries no meaning: a `Squash` holds one value, so it never separates two models, and a
  lookup reads it only after checking that it was built from the model's current lists, falling back to
  the list scan when a structure update replaced them (`FlatModel.viaLookup`). A model whose lookups
  scanned its lists grew its lowering with its size squared (scaling guard, 2026-11-16). -/
  lookup : Squash (Thunk FlatLookup) := Squash.mk (Thunk.mk fun _ => FlatLookup.of fields repeatableGroups)
  deriving Repr, DecidableEq

def FlatModel.hasBaseYear (model : FlatModel) : Bool := model.baseYear.isSome

/-- Whether a repeatable group declares an index field, resolved or naming no field of the group. -/
def FlatModel.declaresIndex (model : FlatModel) (group : RepeatableGroupDecl) : Bool :=
  group.indexField.isSome || model.unresolvedIndexGroups.contains group.path

/-- The model declares the group with this index: a repeatable group carrying it, or the root or a
fixed group nominating it. -/
def FlatModel.declaresSemanticIndexGroup (model : FlatModel) : SemanticIndexGroup → Bool
  | .repeatable group => model.repeatableGroups.contains group
  | .single path field => model.nonrepeatableIndexFields.contains (path, field)

/-- The indexed group declared at exactly this path, repeatable or not. -/
def FlatModel.semanticIndexGroupAt? (model : FlatModel) (path : GroupPath) : Option SemanticIndexGroup :=
  match model.repeatableGroups.find? fun group => group.path == path && group.indexField.isSome with
  | some group => some (.repeatable group)
  | none => (model.nonrepeatableIndexFields.find? (·.1 == path)).map fun (path, field) => .single path field

/-- Every indexed group at or above `path`, outermost first, repeatable or not. -/
def FlatModel.semanticIndexGroupsOnPath (model : FlatModel) (path : GroupPath) : List SemanticIndexGroup :=
  (List.range path.length).filterMap fun depth => model.semanticIndexGroupAt? (path.take (depth + 1))

/-- The year the Kernel completes a yearless date fragment with: the declared Base Year, else `2000`
(read in the Kernel's runtime source, `getBaseYearOrDefault`). With no Base Year declared, a day
difference over a yearless `MM-dd` value measures a leap default year
([checkpoint](../../../docs/sources/temporal-constant-and-base-year-probes.md#src-yearless-anchor-is-the-base-year)),
and no witness of the exact year is known: `YearFromDate` and `AddDays` over a yearless fragment are
refused at authoring ([checkpoint](../../../docs/sources/temporal-and-message-probes.md#src-partial-date-readers)),
and so is its comparison with a year-bearing date (the comparability partition in
[`kf93`](../../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf93)). -/
def FlatModel.baseYearOrDefault (model : FlatModel) : Int := model.baseYear.getD 2000

/-- The resolved gate of a model-declared required field. -/
inductive RequirednessScope where
  | absolute
  | relativeTo (groupPath : GroupPath)
  deriving Repr, DecidableEq

/-- Where the written field lies relative to the group declaring its computation or rule. The Kernel
    asks this containment question first of every read that leaves a repeatable level unstarred,
    whatever binds that level
    ([inbound](../../../docs/sources/inbound-handbacks.md#inbound-2026-09-24d-star-containment)). -/
inductive WrittenFieldPlacement where
  /-- At or below the declaring group. -/
  | contained
  /-- Outside it, including a declaring group beside the written field's own. -/
  | outside
  deriving Repr, DecidableEq

/-- The index gates a level beside the written field's group meets when the written field lies
    inside the declaring group and both the level's group and the written field's path declare an
    index field ([`kf371`](../../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf371)). The order among
    the three refusals has no separating row: `kf371` reads it from source. -/
inductive ParallelIndexGate where
  /-- The level is not such a level. -/
  | notReached
  /-- Another keyed group lies above it on the operand's own chain, beside the written path. -/
  | multipleIndexFields
  /-- The two index fields differ in name. -/
  | differentName
  /-- They share a name and differ in a pair of kinds the type step splits,
      `FieldKind.indexTypeGate`. -/
  | differentType
  /-- They share a name and a pair of kinds the type step pairs: a legal parallel iteration, which
      the Kernel admits. -/
  | legal
  /-- Either side's group declares an index whose name resolves to no field of its group, which kernel
      31.1.1 builds, the walk settles on and its name stage refuses (unresolved-parallel-index-2026-11-05,
      `u1`, `u4`, `u5`). -/
  | indexFieldInvalid
  /-- A shape no row measures: a keyed group both chains share, a second keyed group on the written
      path, or a pair of kinds `FieldKind.indexTypeGate` leaves unmeasured. -/
  | unmeasured
  deriving Repr, DecidableEq

/-- The gate of a level pair whose index declarations do not both resolve: the index-name class when any of
`groups` nominates an index naming no field of its group, and otherwise a shape no row measures. -/
def FlatModel.unresolvedIndexGate (model : FlatModel) (groups : List RepeatableGroupDecl) : ParallelIndexGate :=
  if groups.any (model.unresolvedIndexGroups.contains ·.path) then .indexFieldInvalid else .unmeasured

/-- A repeatable level a read leaves for its evaluation to bind where the written field does not
    bind it
    ([checkpoint](../../../docs/sources/group-list-and-capacity-probes.md#src-computation-star-binding-gate)). -/
structure UnboundOperandLevel where
  level : RepeatableLevel
  placement : WrittenFieldPlacement
  /-- The level's group lies beside the written field's group, neither below it nor holding it. -/
  parallel : Bool
  /-- The level's group declares an index field. -/
  indexKeyed : Bool
  /-- A repeatable group on the written field's own path declares an index field. -/
  writtenPathKeyed : Bool := false
  /-- The index gate a parallel level meets when both chains are keyed, `notReached` for any other. -/
  parallelGate : ParallelIndexGate := .notReached
  /-- Inside the declaring group, the level's group holds the written field, so the written field
      binds the level and the Kernel admits the read
      ([checkpoint](../../../docs/sources/group-list-and-capacity-probes.md#src-walk-batch-reading-scope)).
      A caller that evaluates at a narrower scope still cannot bind it. -/
  writtenBound : Bool := false
  deriving Repr, DecidableEq

/-- Whether the Kernel admits this level as one side of a legal parallel iteration. The walk then
    asks the next level of the same read ([`kf371`](../../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf371)). -/
def UnboundOperandLevel.parallelIterable (unbound : UnboundOperandLevel) : Bool :=
  unbound.parallelGate == .legal

/-- Whether the walk asks the next level of the read after this one: a legal parallel iteration, or
    a level the written field binds. -/
def UnboundOperandLevel.passesWalk (unbound : UnboundOperandLevel) : Bool :=
  unbound.parallelIterable || unbound.writtenBound

/-- Containment when the written field lies outside the declaring group, whatever the level. Inside
    it, a level parallel to the written field's group draws the index class when it declares an index
    field and the written field's path declares none, and every other level the missing-star class,
    so an index below the written field's group moves nothing
    ([inbound](../../../docs/sources/inbound-handbacks.md#inbound-2026-09-24d-star-containment)). With both chains
    keyed the level meets its index gates
    ([`kf371`](../../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf371)). A legal parallel iteration,
    a level the written field binds, and a shape no row measures claim no class: the Kernel admits
    the first two, and a route refusing them refuses a read it does not evaluate. The written path's
    index is asked before the level's own chain, the reverse of `kf371`'s source-read order; the
    outermost-first walk reaches no measured row where the two orders differ. -/
def UnboundOperandLevel.diagnostic? (unbound : UnboundOperandLevel) :
    Option KernelStaticDiagnostic :=
  match unbound.placement with
  | .outside => some .fieldNotInRuleGroup
  | .contained =>
      if unbound.writtenBound then none
      else if unbound.parallel && unbound.indexKeyed then
        if unbound.writtenPathKeyed then
          match unbound.parallelGate with
          | .multipleIndexFields => some .multipleIndexFields
          | .differentName => some .errorFieldInvalidIndex
          | .differentType => some .errorFieldInvalidIndexType
          | .indexFieldInvalid => some .indexFieldInvalid
          | .notReached | .legal | .unmeasured => none
        else some .errorFieldNoIndex
      else some .noWildcard

/-- Why a presence predicate's field slot naming a group is refused, in the Kernel's gate order: the
    repetition walk, then a root's own class, then the kind gate
    ([inbound](../../../docs/sources/inbound-handbacks.md#inbound-2026-09-24c-field-slot)). -/
inductive GroupFieldSlotRefusal where
  /-- The group crosses a repeatable level the reading rule does not bind. -/
  | unboundLevel (unbound : UnboundOperandLevel)
  /-- A root the walk passes: a fixed root, or a repeatable one the reading rule sits in. -/
  | root
  /-- Any other group, which the walk passes and the kind gate refuses. -/
  | group
  deriving Repr, DecidableEq

def GroupFieldSlotRefusal.diagnostic? : GroupFieldSlotRefusal → Option KernelStaticDiagnostic
  | .unboundLevel unbound => unbound.diagnostic?
  | .root => some .rootGroupReferenced
  | .group => some .noGroupsAllowed

inductive ResolveError where
  | invalidModelPath (path : List String)
  | duplicateFieldId (id : FieldId)
  | duplicateEntityPath (path : List String)
  | customTypeRequiresString (path : List String)
  | rawValueModeRequiresString (path : List String)
  | rawValueModeForbidsCustomType (path : List String)
  | stringPolicyRequiresString (path : List String)
  | stringPolicyForbidsCustomType (path : List String)
  | stringPatternRequiresString (path : List String)
  | stringPatternForbidsCustomType (path : List String)
  | numericTargetConstraintsRequireNumber (path : List String)
  | numericMinimumFractionalDigitsExceedMaximum (path : List String)
      (minimum maximum : Nat)
  -- `fieldScaleCap`: the kernel refuses a declared scale above 14 with a plain MVK-less model
  -- check. Distinct from `maxRoundingPlaces`, which bounds a rounding *argument* at the same
  -- number; `spec/04` names all seven digit quantities separately for exactly this reason.
  | numericFractionalDigitsAboveCap (path : List String) (declared cap : Nat)
  | numericMaximumIntegerDigitsZero (path : List String)
  | temporalTargetPolicyRequiresTemporal (path : List String)
  | invalidTemporalTargetPolicy (path : List String)
      (error : TemporalTargetPolicyError)
  | dateRangeDeclarationPolicyRequired (path : List String)
  | dateRangeDeclarationPolicyRequiresDateRange (path : List String)
  | invalidDateRangeDeclarationPolicy (path : List String)
      (error : DateRangeDeclarationPolicyError)
  | rawStringRequiresLineBreakPermission (path : List String)
  | rawStringForbidsMinimumLength (path : List String)
  | rawStringForbidsPattern (path : List String)
  | stringMinimumExceedsMaximum (path : List String)
  | lineBreakWithSingleCharacterMaximum (path : List String)
  | enumerationMetadataRequiresEnumeration (path : List String)
  | enumerationDeclarationRequired (path : List String)
  | invalidEnumerationDeclaration (path : List String)
      (error : EnumerationDeclarationError)
  | invalidRepeatableGroupPath (path : GroupPath)
  | duplicateRepeatableGroupPath (path : GroupPath)
  | duplicateRepeatableLevel (level : RepeatableLevel)
  | invalidIndexField (groupPath : GroupPath) (field : FieldId)
  | entityHierarchyCollision (fieldPath groupPath : GroupPath)
  | repeatableScopeMismatch (path : List String)
      (expected actual : List RepeatableLevel)
  | unknownRepeatableGroup (path : GroupPath)
  | unknownFieldId (id : FieldId)
  | invalidRuleGroup (path : GroupPath)
  | invalidReference (reference : SurfaceFieldPath)
  | aboveRoot (parents : Nat)
  | invalidEntity (reference : SurfaceFieldPath)
  -- `unknownRootGroup`: an absolute path whose first segment names no declared root is its own
  -- class, reported whatever the rest of the path says, so it is checked before the path's shape
  -- and lookup. A lone segment is included, since the Kernel reads it as a root first.
  | unknownRootGroup (reference : SurfaceFieldPath)
  | ambiguousEntity (path : List String)
  | shortNameNotUnique (name : String)
  | repeatableReference (path : List String)
  -- `unboundOperandLevel`: an operand with a repeatable level its reader does not bind, a fixed
  -- computation target or a validation rule group, carrying what selects the Kernel's class.
  | unboundOperandLevel (path : List String) (unbound : UnboundOperandLevel)
  -- `boundRepeatableReference`: a repeatable operand whose every level the reading rule already
  -- iterates, refused by a fragment that reads nonrepeatable operands only. The Kernel admits that
  -- read, so this is the fragment's boundary rather than `repeatableReference`'s missing wildcard.
  | boundRepeatableReference (path : List String)
  -- `reservedRootGroupName`: A12 reserves exactly one whole name, case-insensitively, and only on
  -- the root carrier. This is a name equality rather than an alphabet rule, which is why it sits
  -- apart from every other name check; `spec/01` §3 names the carriers.
  | reservedRootGroupName (name : String)
  -- `repeatabilityAboveCap`: the ceiling is the declaring carrier's, not one global bound. A single
  -- bound would refuse a legal nested group or accept an illegal root one.
  | repeatabilityAboveCap (path : List String) (declared cap : Nat)
  -- `groupInFieldSlot`: a presence predicate's field operand whose path names a declared group. It
  -- keeps the field miss it displaces, which the versioned public protocol still reports.
  | groupInFieldSlot (path : GroupPath) (refusal : GroupFieldSlotRefusal) (fieldMiss : ResolveError)
  -- `groupInFieldValueRead`: a field-value read `[…]` whose path names a declared group, with the
  -- level the read leaves unbound when the reader's own class answers first. Like the presence slot
  -- it keeps the field miss it displaces, which the versioned public protocol still reports.
  | groupInFieldValueRead (path : GroupPath) (unbound : Option UnboundOperandLevel)
      (fieldMiss : ResolveError)
  -- `rawFieldValueRead` and `partialDateFieldValueRead`: the read's two value gates, asked of the
  -- declaration it resolved to.
  | rawFieldValueRead (path : List String)
  | partialDateFieldValueRead (path : List String)
  -- `categoryReadOfNonEnumeration`: a category read `[F -> C]` whose field declares no Enumeration,
  -- asked once the read's group gate passes.
  | categoryReadOfNonEnumeration (path : List String)
  deriving Repr, DecidableEq

/-- The Kernel class a resolution failure reports, projected once for every wrapping error type.
An unstarred repeatable operand read from a rule locus that does not iterate its level is the
shared missing-wildcard class. From a locus that iterates every level of it the Kernel admits the
read, so a fragment refusing it reports `boundRepeatableReference`, which carries no class
([checkpoint](../../../docs/sources/path-resolution-class-probes.md#src-pattern-and-key-resolver-classes)).
A computation operand into a fixed target, and a validation read placed by its error field, report
`unboundOperandLevel` instead, whose class the written field's position and the outermost unbound
level select.

**This is the one projection that keeps a wildcard, deliberately.** Elsewhere a `_ => none` arm is
the anti-pattern this estate sweeps out, because it silently absorbs a form a later change adds and
hides whether the silence is a local boundary or an unmeasured Kernel refusal. Here the denominator
is 42 arms and all but a handful are **model-declaration validity** failures — a duplicate field id,
a raw String carrying a pattern, an enumeration without a declaration — reached while building the
flat model rather than while refusing a rule. A new arm is overwhelmingly one of those, so the
compile error an exhaustive list would raise is noise in the case that matters least and the list
itself would obscure the arms that do carry a class. Add an explicit arm the moment a resolution
failure is measured to report an `MVK_` class.

The three name-resolution arms were measured together on 2026-09-23 across eight condition carriers
and two computation carriers, each reporting the same class for the same failure, which is what makes
them the resolver's rather than any carrier's
([checkpoint](../../../docs/sources/path-resolution-class-probes.md#src-resolver-failure-classes-every-carrier)).
The short-name ambiguity arm was measured the same way on 2026-09-24, on five condition carriers and
a computation
([checkpoint](../../../docs/sources/path-resolution-class-probes.md#src-short-name-ambiguity-every-carrier)).
The field-value read's group arm was measured on 2026-09-25 on rule comparisons, a scalar value-list
member, a filter body and a computation operation, a root group drawing the group class as any other
group does, and its raw and partial-Date arms on those carriers but a filter body
([checkpoint](../../../docs/sources/field-value-read-probes.md#src-field-value-read-grid)).
The category read's non-Enumeration arm was measured on 2026-09-25 and 2026-09-26 on a comparison, a
membership's subject and member, a value list's field, three computation sources and five entity-list
operators, answering ahead of a raw or partially known field's value gates and of an unknown category
([checkpoint](../../../docs/sources/field-value-read-probes.md#src-field-value-read-predictions)). -/
def ResolveError.diagnostic? : ResolveError → Option KernelStaticDiagnostic
  | .repeatableReference _ => some .noWildcard
  | .unboundOperandLevel _ unbound => unbound.diagnostic?
  | .invalidEntity _ => some .invalidEntity
  | .unknownRootGroup _ => some .invalidRootGroup
  | .aboveRoot _ => some .tooManyParentGroups
  | .shortNameNotUnique _ => some .fieldNameNotUnique
  | .numericMinimumFractionalDigitsExceedMaximum _ _ _ => some .fractDigitsInvalid
  | .groupInFieldSlot _ refusal _ => refusal.diagnostic?
  | .groupInFieldValueRead _ (some unbound) _ => unbound.diagnostic?
  | .groupInFieldValueRead _ none _ => some .noGroupsAllowed
  | .rawFieldValueRead _ => some .rawTypeOperandInvalid
  | .partialDateFieldValueRead _ => some .invalidDateType
  | .categoryReadOfNonEnumeration _ => some .noEnumeration
  | _ => none

/-- The misses a field resolver reports for a path naming a group, which a group-reading site
    displaces into its group class. -/
def ResolveError.isGroupDisplaceableMiss : ResolveError → Bool
  | .invalidEntity _ | .invalidReference _ => true
  | _ => false

inductive AuthoredFieldPathError where
  | syntax (error : PathSyntaxError)
  | resolve (error : ResolveError)
  deriving Repr, DecidableEq

inductive ElabError where
  | resolve (error : ResolveError)
  | unsupportedOperator (op : SurfaceComparisonOp)
  | literalKindMismatch (path : List String) (expected actual : SurfaceScalarKind)
  | illegalConfirmLiteral (path : List String)
  /-- Two comparison operands whose kinds no route here pairs: two fields, or a field beside `Today`,
      `Now`, `BaseYear` or a Base Year range endpoint. Despite the name it is not confined to
      temporal operands; the kinds are what the Kernel's kind arm reads. -/
  | temporalOperandKindMismatch (leftPath rightPath : List String)
      (leftKind rightKind : SurfaceScalarKind)
  | temporalFormatsIncompatible (leftPath rightPath : List String)
  | temporalNowRequiresTime (path : List String)
  | baseYearNotDeclared
  | baseYearScaleMismatch (path : List String) (fieldScale : Nat)
  | temporalLiteralNeedsBaseYear (path : List String)
  | invalidTemporalLiteralComponents (path : List String)
  | rawStringValue (path : List String)
  | rawStringLength (path : List String)
  | rawStringLengthBound (path : List String)
  | lengthOperandKindMismatch (path : List String) (actual : SurfaceScalarKind)
  | enumerationOperand (path : List String) (error : EnumerationOperandError)
  | textFieldOperandKindMismatch (path : List String) (actual : SurfaceScalarKind)
  | emptyValueList (path : List String)
  /-- A multi-field list's operand naming a group, which the Kernel expands and the token entity-list
      route represents; this flat route does not, so it refuses without a class. -/
  | groupOperandOutsideTokenRoute (path : GroupPath)
  | emptyValueListFields
  | emptyValueListValueFields
  | duplicateValueListField (path : List String)
      (projectionRef : EnumerationProjectionRef)
  | duplicateStringValueListField (path : List String)
  | duplicateNumberValueListField (path : List String)
  | incoherentCore
  deriving Repr, DecidableEq

end A12Kernel
