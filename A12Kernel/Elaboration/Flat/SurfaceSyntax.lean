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

/-! Parser-independent surface paths, literals and conditions, before resolution against a flat model. -/

namespace A12Kernel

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

end A12Kernel
