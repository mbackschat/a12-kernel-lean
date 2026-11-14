module

public import A12Kernel.Elaboration.FirstFilledValue
public meta import A12Kernel.Elaboration.FirstFilledValue
public import A12Kernel.Elaboration.NumberEntityList
public meta import A12Kernel.Elaboration.NumberEntityList

@[expose] public section

/-! # Checked nested Number-star consumption locks -/

namespace A12Kernel.Conformance.StarNumberElaboration

open A12Kernel

private def amount : FlatFieldDecl :=
  { id := 7
    groupPath := ["Shop", "Sections", "Items"]
    name := "Amount"
    policy := { kind := .number { scale := 0, signed := false } }
    repeatableScope := [10, 20] }

private def note : FlatFieldDecl :=
  { amount with id := 8, name := "Note", policy := { kind := .string } }

/-- The four kinds the extremum grid added, each declared beside the String in the same starred
    group so one operand helper reaches them all, plus the Date whose class depends on position. -/
private def token : FlatFieldDecl :=
  { amount with
    id := 12, name := "Token", policy := { kind := .enumeration },
    enumeration := some { storedTokens := ["a", "b"] } }

private def flag : FlatFieldDecl :=
  { amount with id := 13, name := "Flag", policy := { kind := .boolean } }

private def signed : FlatFieldDecl :=
  { amount with id := 14, name := "Signed", policy := { kind := .confirm } }

private def span : FlatFieldDecl :=
  { amount with
    id := 15, name := "Span", policy := { kind := .dateRange },
    dateRangePolicy := some { format := "dd.MM.yyyy", separator := "-" } }

/-- A CUSTOM declaration is a String carrying a registered type name, so it reaches the extremum
    gate through the String arm. Locked rather than inherited: the Kernel refuses it at the extrema
    like the bare String, and the custom declaration does not rescue it. -/
private def custom : FlatFieldDecl :=
  { amount with
    id := 17, name := "Cust", policy := { kind := .string },
    customType := some { name := "ProjectCode" } }

private def due : FlatFieldDecl :=
  { amount with
    id := 16, name := "Due",
    policy := { kind := .temporal .date TemporalComponents.fullDate },
    temporalTargetPolicy := some { format := "dd.MM.yyyy" } }

/-- A second Date on the candidate row, so an ordering can pair two orderable non-Number kinds. -/
private def due2 : FlatFieldDecl :=
  { due with id := 19, name := "Due2" }

/-- A scale-2 Number beside the scale-0 `Amount` on the candidate row, for the equality scale gate. -/
private def paid : FlatFieldDecl :=
  { amount with id := 18, name := "Paid", policy := { kind := .number { scale := 2, signed := false } } }

private def sectionLimit : FlatFieldDecl :=
  { id := 9
    groupPath := ["Shop", "Sections"]
    name := "Limit"
    policy := { kind := .number { scale := 0, signed := false } }
    repeatableScope := [10] }

private def otherAmount : FlatFieldDecl :=
  { id := 10
    groupPath := ["Shop", "Other"]
    name := "Amount"
    policy := { kind := .number { scale := 0, signed := false } }
    repeatableScope := [30] }

/-- A String on the sibling repeatable level, for the body comparisons that read a repetition the
    filter does not iterate. -/
private def otherName : FlatFieldDecl :=
  { otherAmount with id := 20, name := "Name", policy := { kind := .string } }

/-- A repeatable level **nested under** the operand's reopened outer level, and off its path. The
    filter gate turns out not to care that its parent level is reopened. -/
private def extraValue : FlatFieldDecl :=
  { id := 11
    groupPath := ["Shop", "Sections", "Extra"]
    name := "Value"
    policy := { kind := .number { scale := 0, signed := false } }
    repeatableScope := [10, 40] }

private def model : FlatModel :=
  { fields := [amount, note, token, flag, signed, span, due, due2, custom, paid, sectionLimit,
      otherAmount, otherName, extraValue]
    repeatableGroups := [
      { level := 20, path := ["Shop", "Sections", "Items"], repeatability := some 2 },
      { level := 10, path := ["Shop", "Sections"], repeatability := some 2 },
      { level := 30, path := ["Shop", "Other"], repeatability := some 2 },
      { level := 40, path := ["Shop", "Sections", "Extra"], repeatability := some 2 }] }

private def source (field : String := "Amount") (outerStar : Bool := true) :
    SurfaceStarFieldPath :=
  { base := .absolute
    groups := [
      { name := "Shop" }, { name := "Sections", starred := outerStar },
      { name := "Items", starred := true }]
    field }

private def document (rows : List RowAddr) : Document :=
  { instantiatedRows := rows, rawCells := fun _ => none }

private def standardRows : List RowAddr := [
  { group := 10, path := [1] }, { group := 20, path := [1, 1] },
  { group := 20, path := [1, 2] }, { group := 10, path := [2] },
  { group := 20, path := [2, 1] }]

private def readAmount (environment : Env) (_ : FieldId) : RawCell :=
  match environment with
  | [(10, 1), (20, 1)] => .parsed (.num 1)
  | [(10, 1), (20, 2)] => .presentEmpty
  | [(10, 2), (20, 1)] => .parsed (.num 3)
  | _ => .empty

private inductive NumberCellSnapshot where
  | present (value : Rat)
  | empty
  | unknown (cause : FormalCause)
  deriving Repr, DecidableEq

private def snapshotCell : ValueListCell .number → NumberCellSnapshot
  | .present value => .present value
  | .empty => .empty
  | .unknown cause => .unknown cause

private def cellsOf (authored : SurfaceStarFieldPath) (rows : List RowAddr)
    (outer : Env := []) (read : Env → FieldId → RawCell := readAmount) :=
  match elaborateStarNumberSource model amount.groupPath (writtenGroup := amount.groupPath) authored with
  | .error _ => none
  | .ok checked => match checked.resolvedValueSide (document rows) outer read with
      | .error _ => none
      | .ok side => some (side.cells.map snapshotCell, side.hasUninstantiatedTail)

private def repetition (origin : HavingOrigin)
    (level : RepeatableLevel) : HavingRepetitionRef :=
  { origin, source := .repeatable level }

private def absoluteField (groups : List String) (field : String) : SurfaceFieldPath :=
  { base := .absolute, groups, field }

private def absoluteGroup (groups : List String) : SurfaceGroupPath :=
  { base := .absolute, groups }

private def surfaceNumber (origin : HavingOrigin) (groups : List String)
    (field : String) : SurfaceHavingNumberRef :=
  { origin, field := absoluteField groups field }

private def surfaceRepetition (origin : HavingOrigin)
    (groups : List String) : SurfaceHavingRepetitionRef :=
  { origin, group := .path (absoluteGroup groups) }

private def surfaceSameParentEarlierChild : SurfaceCorrelatedHaving :=
  .and
    (.compareRepetitions .equal
      (surfaceRepetition .inner ["Shop", "Sections"])
      (surfaceRepetition .outer ["Shop", "Sections"]))
    (.compareRepetitions .less
      (surfaceRepetition .inner ["Shop", "Sections", "Items"])
      (surfaceRepetition .outer ["Shop", "Sections", "Items"]))

/-- The historical diagonal/off-diagonal separator, now authored and checked against the general nested-star environment owner. -/
private def surfaceParentEqualsCapturedParentAndChild :
    SurfaceCorrelatedHaving :=
  .and
    (.compareRepetitions .equal
      (surfaceRepetition .inner ["Shop", "Sections"])
      (surfaceRepetition .outer ["Shop", "Sections"]))
    (.compareRepetitions .equal
      (surfaceRepetition .inner ["Shop", "Sections"])
      (surfaceRepetition .outer ["Shop", "Sections", "Items"]))

private def surfaceEarlierThanCapturedLimit : SurfaceCorrelatedHaving :=
  .compareNumbers .less
    (surfaceNumber .inner ["Shop", "Sections", "Items"] "Amount")
    (surfaceNumber .outer ["Shop", "Sections"] "Limit")

private def sameParentEarlierChild : CorrelatedHaving :=
  .and
    (CorrelatedHaving.compareRepetitions .equal
      (repetition .inner 10) (repetition .outer 10))
    (CorrelatedHaving.compareRepetitions .lessThan
      (repetition .inner 20) (repetition .outer 20))

private def unusedFilterRead (_ : Env) (_ : FieldId) : CheckedCell :=
  formalCheck { kind := .number { scale := 0, signed := false } } .empty

private def numberFilterRead (environment : Env) (fieldId : FieldId) : CheckedCell :=
  let raw :=
    if fieldId == amount.id then
      match environment with
      | [(10, 1), (20, 1)] => .parsed (.num 1)
      | [(10, 1), (20, 2)] => .parsed (.num 2)
      | [(10, 2), (20, 1)] => .parsed (.num 3)
      | _ => .empty
    else if fieldId == sectionLimit.id then
      match environment with
      | (10, 1) :: _ => .parsed (.num 2)
      | (10, 2) :: _ => .parsed (.num 4)
      | _ => .empty
    else
      .rejected .malformed
  formalCheck { kind := .number { scale := 0, signed := false } } raw

private def readSelectedOnly (environment : Env) (_ : FieldId) : RawCell :=
  match environment with
  | [(10, 1), (20, 1)] => .parsed (.num 1)
  | [(10, 2), (20, 1)] => .parsed (.num 3)
  | _ => .rejected .malformed

private def havingCellsOf (outer : Env) :=
  match elaborateStarNumberSource model amount.groupPath (writtenGroup := amount.groupPath) (source) with
  | .error _ => none
  | .ok checked =>
      match checked.resolvedValidationHavingValueSide (document standardRows) outer
          sameParentEarlierChild unusedFilterRead readSelectedOnly with
      | .error _ => none
      | .ok side => some (side.cells.map snapshotCell,
          side.hasUninstantiatedTail, side.hasHaving)

private def authoredHavingCellsOf (outer : Env) :=
  match elaborateStarNumberHavingSource model amount.groupPath (writtenGroup := amount.groupPath) (source)
      surfaceSameParentEarlierChild with
  | .error _ => none
  | .ok checked =>
      match checked.resolvedValueSide (document standardRows) outer
          unusedFilterRead readSelectedOnly with
      | .error _ => none
      | .ok side => some (side.cells.map snapshotCell,
          side.hasUninstantiatedTail, side.hasHaving)

private def authoredNumberHavingCellsOf (outer : Env) :=
  match elaborateStarNumberHavingSource model amount.groupPath (writtenGroup := amount.groupPath) (source)
      surfaceEarlierThanCapturedLimit with
  | .error _ => none
  | .ok checked =>
      match checked.resolvedValueSide (document standardRows) outer
          numberFilterRead readSelectedOnly with
      | .error _ => none
      | .ok side => some (side.cells.map snapshotCell,
          side.hasUninstantiatedTail, side.hasHaving)

private def checkedCrossLevelSelectionsOf (outer : Env) : Option (List Env) :=
  match elaborateStarNumberHavingSource model amount.groupPath (writtenGroup := amount.groupPath) (source)
      surfaceParentEqualsCapturedParentAndChild with
  | .error _ => none
  | .ok checked =>
      match checked.source.source.path.resolveTopology (document standardRows) outer with
      | .error _ => none
      | .ok resolved =>
          some (checked.having.selectEnvironments
            { read := unusedFilterRead } outer resolved.environments)

private def havingErrorOf (declaringGroup : GroupPath)
    (authoredSource : SurfaceStarFieldPath) (having : SurfaceCorrelatedHaving) :=
  match elaborateStarNumberHavingSource model declaringGroup (writtenGroup := declaringGroup) authoredSource having with
  | .ok _ => none
  | .error error => some error

private def relevance (path : List String) (indices : List RelevanceIndex) :
    RelevantEntityPattern :=
  { path, indices }

private inductive PartialSideSnapshot where
  | nonRelevant
  | relevant (cells : List NumberCellSnapshot) (hasUninstantiatedTail : Bool)
  deriving Repr, DecidableEq

private def partialCellsOf (scope : ValidationRelevanceScope)
    (authoredSource : SurfaceStarFieldPath := source) (outer : Env := []) :=
  match elaborateStarNumberSource model amount.groupPath (writtenGroup := amount.groupPath) authoredSource with
  | .error _ => none
  | .ok checked =>
      match checked.resolvedPartialAllRowsValueSide
          (document standardRows) outer scope readAmount with
      | .error _ => none
      | .ok AllRowsValidationStarNumberSide.nonRelevant =>
          some PartialSideSnapshot.nonRelevant
      | .ok (AllRowsValidationStarNumberSide.relevant side) =>
          some (PartialSideSnapshot.relevant
          (side.cells.map snapshotCell) side.hasUninstantiatedTail)

private def partialFirstFilledOf (scope : ValidationRelevanceScope)
    (read : Env → FieldId → RawCell := readAmount) :=
  match elaborateStarNumberSource model amount.groupPath (writtenGroup := amount.groupPath) (source) with
  | .error _ => none
  | .ok checked =>
      match checked.resolvedPartialValidationFirstFilled
          (document standardRows) [] scope read with
      | .error _ => none
      | .ok result => some result

/- The checked consumer preserves canonical nested order, emptiness, and the hierarchical tail. -/
example : cellsOf (source) standardRows = some (
    [.present 1, .empty, .present 3], true) := by
  native_decide

/- An unstarred outer axis is bound by identity before the inner star reopens. -/
example : cellsOf (source (outerStar := false)) standardRows [(10, 2)] =
    some ([.present 3], true) := by
  native_decide

/- All-rows aggregate relevance is a path-level wildcard gate: full validation, an exact fully-wildcarded field, and a nonrepeatable ancestor group admit the unchanged topology-produced stream. -/
example :
    partialCellsOf .full = some (.relevant [.present 1, .empty, .present 3] true) ∧
    partialCellsOf (.partialSet [relevance amount.path
      [.concrete 1, .all, .all, .concrete 1]]) =
        some (.relevant [.present 1, .empty, .present 3] true) ∧
    partialCellsOf (.partialSet [relevance ["Shop"] [.concrete 1]]) =
        some (.relevant [.present 1, .empty, .present 3] true) := by
  native_decide

/- The same gate is asked inside the current rule-iteration subtree. A concrete outer coordinate that agrees with the bound row is retained, while an identifier fixed to another outer row supplies no extent for this iteration. -/
example :
    partialCellsOf (.partialSet [relevance amount.path
      [.concrete 1, .concrete 2, .all, .concrete 1]])
      (source (outerStar := false)) [(10, 2)] =
        some (.relevant [.present 3] true) ∧
    partialCellsOf (.partialSet [relevance amount.path
      [.concrete 1, .concrete 1, .all, .concrete 1]])
      (source (outerStar := false)) [(10, 2)] = some .nonRelevant := by
  native_decide

/- A relevant formally unavailable head is also terminal, so a later nonrelevant cell cannot replace its exact cause. -/
example :
    let malformedHead : Env → FieldId → RawCell := fun environment _ =>
      if environment == [(10, 1), (20, 1)] then .rejected .declaredConstraint
      else .parsed (.num 7)
    partialFirstFilledOf (.partialSet [relevance amount.path
      [.concrete 1, .concrete 1, .concrete 1, .concrete 1]]) malformedHead =
        some (.evaluated (.unavailable .declaredConstraint)) := by
  native_decide

/- Enumerating every actual leaf concretely still does not make an all-rows star fully relevant; nor does wildcarding only its outer repeatable level. -/
example :
    partialCellsOf (.partialSet [
      relevance amount.path [.concrete 1, .concrete 1, .concrete 1, .concrete 1],
      relevance amount.path [.concrete 1, .concrete 1, .concrete 2, .concrete 1],
      relevance amount.path [.concrete 1, .concrete 2, .concrete 1, .concrete 1]]) =
        some .nonRelevant ∧
    partialCellsOf (.partialSet [relevance amount.path
      [.concrete 1, .all, .concrete 1, .concrete 1]]) = some .nonRelevant := by
  native_decide

/- The aggregate extent gate is universal after group-to-field expansion and wildcard dominance: concrete group rows survive beside an unrelated field wildcard, while a concrete identifier for that same field is removed by the broader wildcard. -/
example :
    let fieldWildcard := relevance amount.path
      [.concrete 1, .all, .all, .concrete 1]
    let concreteGroups := [
      relevance ["Shop", "Sections"] [.concrete 1, .concrete 1],
      relevance ["Shop", "Sections"] [.concrete 1, .concrete 2]]
    let concreteSameField := relevance amount.path
      [.concrete 1, .concrete 1, .concrete 1, .concrete 1]
    partialCellsOf (.partialSet (fieldWildcard :: concreteGroups)) =
        some .nonRelevant ∧
      partialCellsOf (.partialSet [fieldWildcard, concreteSameField]) =
        some (.relevant [.present 1, .empty, .present 3] true) := by
  native_decide

/- Relevance does not guess structural alignment or widen a sibling field into an ancestor. -/
example :
    partialCellsOf (.partialSet [relevance amount.path [.all, .all]]) =
        some .nonRelevant ∧
    partialCellsOf (.partialSet [relevance note.path [.all, .all, .all, .all]]) =
        some .nonRelevant := by
  native_decide

/- `FirstFilledValue` tests relevance only when a cell is reached: a relevant present head hides every later nonrelevant cell, while a nonrelevant head suppresses before a later present value. -/
example :
    partialFirstFilledOf (.partialSet [relevance amount.path
      [.concrete 1, .concrete 1, .concrete 1, .concrete 1]]) =
        some (.evaluated (.value 1 false)) ∧
    partialFirstFilledOf (.partialSet [relevance amount.path
      [.concrete 1, .concrete 1, .concrete 2, .concrete 1]]) =
        some .nonRelevant := by
  native_decide

/- A reached relevant empty prefix does not permit skipping the next relevance decision. If that next cell is relevant and present, the ordinary empty-prefix OMISSION polarity survives and the still-later nonrelevant cell remains invisible. -/
example :
    let emptyThenSeven : Env → FieldId → RawCell := fun environment _ =>
      match environment with
      | [(10, 1), (20, 1)] => .presentEmpty
      | [(10, 1), (20, 2)] => .parsed (.num 7)
      | _ => .rejected .malformed
    partialFirstFilledOf (.partialSet [relevance amount.path
      [.concrete 1, .concrete 1, .concrete 1, .concrete 1]]) emptyThenSeven =
        some .nonRelevant ∧
    partialFirstFilledOf (.partialSet [
      relevance amount.path
        [.concrete 1, .concrete 1, .concrete 1, .concrete 1],
      relevance amount.path
        [.concrete 1, .concrete 1, .concrete 2, .concrete 1]]) emptyThenSeven =
        some (.evaluated (.value 7 true)) := by
  native_decide

/- `$` retains the complete captured environment: parent equality restricts the nested scan to the captured parent, while child order selects only earlier children. The malformed target values on every dropped leaf never enter the selected side. -/
example :
    havingCellsOf [(10, 1), (20, 2)] = some ([.present 1], true, true) ∧
    havingCellsOf [(10, 2), (20, 2)] = some ([.present 3], true, true) ∧
      havingCellsOf [(10, 1), (20, 1)] = some ([], true, true) := by
  native_decide

/- Checked authored lowering reaches that same resolved filter without accepting a caller-forged core. -/
example :
    authoredHavingCellsOf [(10, 1), (20, 2)] =
        some ([.present 1], true, true) ∧
      authoredHavingCellsOf [(10, 2), (20, 2)] =
        some ([.present 3], true, true) := by
  native_decide

/- A complete checked outer environment preserves the historical diagonal/off-diagonal discriminator. Collapsing the captured child coordinate to the parent coordinate would make the second result select both children of parent 1. -/
example :
    checkedCrossLevelSelectionsOf [(10, 1), (20, 1)] =
        some [[(10, 1), (20, 1)], [(10, 1), (20, 2)]] ∧
      checkedCrossLevelSelectionsOf [(10, 1), (20, 2)] = some [] := by
  native_decide

/- The depth-wide child bound visits the missing second child of parent 2 (KF528). Its empty Amount compares below the captured Limit, while the captured ancestor still belongs to the outer rule row. -/
example :
    authoredNumberHavingCellsOf [(10, 1), (20, 2)] =
      some ([.present 1, .empty], true, true) := by
  native_decide

/- An uncorrelated filter is legal when an inner reference reaches a reopened level. -/
example :
    (elaborateStarNumberHavingSource model amount.groupPath (writtenGroup := amount.groupPath) (source)
      (.compareRepetitions .less
        (surfaceRepetition .inner ["Shop", "Sections", "Items"])
        (surfaceRepetition .inner ["Shop", "Sections", "Items"]))).isOk = true := by
  native_decide

/- The same general lowering admits a reopened candidate Number against an ancestor value available from the complete captured environment. -/
example :
    (elaborateStarNumberHavingSource model amount.groupPath (writtenGroup := amount.groupPath) (source)
      (.compareNumbers .less
        (surfaceNumber .inner ["Shop", "Sections", "Items"] "Amount")
        (surfaceNumber .outer ["Shop", "Sections"] "Limit"))).isOk = true := by
  native_decide

/- `$`-only/bound-only filters and references requiring unavailable candidate or captured bindings
   fail before runtime; a marked one is refused by the walk, ahead of the filter's own checks. -/
example :
    havingErrorOf amount.groupPath (source (outerStar := false))
        (.compareNumbers .equal
          (surfaceNumber .inner ["Shop", "Sections"] "Limit")
          (surfaceNumber .outer ["Shop", "Sections"] "Limit")) =
        some (.having .missingInner) ∧
      havingErrorOf amount.groupPath (source)
        (.compareNumbers .equal
          (surfaceNumber .inner ["Shop", "Other"] "Amount")
          (surfaceNumber .outer ["Shop", "Sections", "Items"] "Amount")) =
        some (.having (.fieldOutsideEnvironment .inner otherAmount.path
          [10, 20] [30])) ∧
      (match havingErrorOf ["Shop", "Sections"] (source)
          (.compareNumbers .equal
            (surfaceNumber .inner ["Shop", "Sections", "Items"] "Amount")
            (surfaceNumber .outer ["Shop", "Sections", "Items"] "Amount")) with
        | some (.having (.outerLevelUnbound path unbound)) => path == amount.path && unbound.level == 20
        | _ => false) = true ∧
      (match havingErrorOf amount.groupPath (source)
          (.compareRepetitions .equal
            (surfaceRepetition .inner ["Shop", "Sections", "Items"])
            (surfaceRepetition .outer ["Shop", "Other"])) with
        | some (.having (.outerLevelUnbound path unbound)) =>
            path == ["Shop", "Other"] && unbound.level == 30
        | _ => false) = true := by
  native_decide

private def offPathDiagnostic? (origin : HavingOrigin) : Option KernelStaticDiagnostic :=
  match havingErrorOf amount.groupPath (source)
      (.compareNumbers .equal
        (surfaceNumber .inner amount.groupPath "Amount")
        (surfaceNumber origin otherAmount.groupPath "Amount")) with
  | some (.having error) => error.diagnostic?
  | _ => none

example : offPathDiagnostic? .outer = some .noWildcard ∧
    offPathDiagnostic? .inner = some .invalidIterationInSetExpression := by native_decide

private def bodyDiagnostic? (having : SurfaceCorrelatedHaving) : Option KernelStaticDiagnostic :=
  match havingErrorOf amount.groupPath (source) having with
  | some (.having error) => error.diagnostic?
  | _ => none

/- **A body's comparison is raised ahead of the filter's iteration class.** The peer measures it on a
   sibling repetition the filter does not iterate
   ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-25c-filter-body)). Its `Parties/Count` against
   the scale-2 `Paid` draws the scale gate's class, mirrored by `Other/Amount` here. Its control,
   `Parties/Name` against a String literal, draws the iteration class, and so does the sound Number
   twin against `Amount`. Checking each side's environment as it is read names the iteration class
   for all of them. -/
example :
    let sibling := surfaceNumber .inner otherAmount.groupPath "Amount"
    bodyDiagnostic? (.compareNumbers .equal sibling (surfaceNumber .inner amount.groupPath "Paid")) =
        some .invalidCompareDecimalPlaces ∧
      bodyDiagnostic? (.compareNumbers .equal sibling (surfaceNumber .inner amount.groupPath "Amount")) =
        some .invalidIterationInSetExpression ∧
      bodyDiagnostic? (.compareStrings .equal
          { origin := .inner, field := absoluteField otherName.groupPath "Name" } "x") =
        some .invalidIterationInSetExpression := by
  native_decide

/- The peer's other two sibling rows, `Parties/Name` against `Parties/Count`. The ordering draws the
   ordering class ahead of the iteration class. The equality draws
   `MVK_INVALID_COMPARE_TO_ENUM_OR_STRING` in the Kernel, which this Number fragment refuses without a
   class; the lock is that it does not fall back to the iteration class. -/
example :
    let name := surfaceNumber .inner otherName.groupPath "Name"
    let count := surfaceNumber .inner otherAmount.groupPath "Amount"
    bodyDiagnostic? (.compareNumbers .less name count) = some .invalidTypeForComparison ∧
      havingErrorOf amount.groupPath (source) (.compareNumbers .equal name count) =
        some (.having (.equalityFieldNotNumber otherName.path .string)) := by
  native_decide

/- The body comparison precedes the filter-wide iteration check. The H10 both-arm grid
   ([checkpoint](../../docs/sources/having-filter-probes.md#src-having-admission-order)) separates an
   earlier off-path leaf from a later scale defect, in both connective orders. -/
example :
    bodyDiagnostic? (.and
        (.presence .filled { origin := .inner, field := absoluteField otherAmount.groupPath "Amount" })
        (.compareNumbers .equal (surfaceNumber .inner amount.groupPath "Amount")
          (surfaceNumber .inner amount.groupPath "Paid"))) =
      some .invalidCompareDecimalPlaces := by
  native_decide

/- **An equality with a non-Number side leaves this Number fragment and claims no class**, because
   the Kernel judges an equality by its pair and draws `MVK_INVALID_COMPARE_TO_ENUM_OR_STRING` for this
   one ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-25c-filter-body)), a class no ordering gate
   draws. The ordering `[Note] < [Amount]` is the measured String row of the ordering class. -/
example :
    let text := surfaceNumber .inner amount.groupPath "Note"
    let number := surfaceNumber .inner amount.groupPath "Amount"
    bodyDiagnostic? (.compareNumbers .less text number) = some .invalidTypeForComparison ∧
      havingErrorOf amount.groupPath (source) (.compareNumbers .equal text number) =
        some (.having (.equalityFieldNotNumber note.path .string)) ∧
      bodyDiagnostic? (.compareNumbers .equal text number) = none := by
  native_decide

/- **An ordering's class reads both sides** ([KF270](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf270)).
   A Date against a String draws the orderability class whichever side is first. Read off the Date
   side alone it would draw the date class. Two Dates clear both kind gates, so this Number fragment
   refuses them without a class. A Date against a Number field draws the date class in either order,
   as it does outside a filter
   ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-ordering-date-class-reads-the-pair)),
   also measured inside filters on both arms at the
   [H10 checkpoint](../../docs/sources/having-filter-probes.md#src-having-admission-order). -/
example :
    let date := surfaceNumber .inner amount.groupPath "Due"
    let text := surfaceNumber .inner amount.groupPath "Note"
    let number := surfaceNumber .inner amount.groupPath "Amount"
    [bodyDiagnostic? (.compareNumbers .less date text), bodyDiagnostic? (.compareNumbers .less text date),
      bodyDiagnostic? (.compareNumbers .less date (surfaceNumber .inner amount.groupPath "Due2")),
      bodyDiagnostic? (.compareNumbers .less date number),
      bodyDiagnostic? (.compareNumbers .less number date)] =
      [some .invalidTypeForComparison, some .invalidTypeForComparison, none,
        some .invalidCompareToDate, some .invalidCompareToDate] ∧
    havingErrorOf amount.groupPath (source)
        (.compareNumbers .less date (surfaceNumber .inner amount.groupPath "Due2")) =
      some (.having (.orderingFieldNotNumber due.path (.temporal .date) (.temporal .date))) := by
  native_decide

/- **A body's field-value read of a group draws the group class**, measured on the level the filter
   iterates, on a fixed group
   ([checkpoint](../../docs/sources/field-value-read-probes.md#src-field-value-read-grid))
   and on a repeatable group the filter does not iterate
   ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-25g-field-value-read)). A field resolver reports
   the group as a name resolving to nothing, and the reader's missing-star class that the same read
   draws outside a filter would name the level. A group gate asking only repeatable groups leaves the
   fixed one to the field miss. -/
example :
    let ledgerTotal : FlatFieldDecl :=
      { id := 21, groupPath := ["Shop", "Ledger"], name := "Total"
        policy := { kind := .number { scale := 0, signed := false } } }
    let withLedger : FlatModel := { model with fields := model.fields ++ [ledgerTotal] }
    bodyDiagnostic? (.compareNumbers .less (surfaceNumber .inner ["Shop", "Sections"] "Items")
        (surfaceNumber .inner amount.groupPath "Amount")) = some .noGroupsAllowed ∧
      bodyDiagnostic? (.compareNumbers .equal (surfaceNumber .inner amount.groupPath "Amount")
        (surfaceNumber .inner ["Shop", "Sections"] "Items")) = some .noGroupsAllowed ∧
      bodyDiagnostic? (.compareNumbers .less (surfaceNumber .inner ["Shop"] "Other")
        (surfaceNumber .inner amount.groupPath "Amount")) = some .noGroupsAllowed ∧
      (match elaborateStarNumberHavingSource withLedger amount.groupPath
          (writtenGroup := amount.groupPath) (source)
          (.compareNumbers .less (surfaceNumber .inner ["Shop"] "Ledger")
            (surfaceNumber .inner amount.groupPath "Amount")) with
        | .error (.having error) => error.diagnostic?
        | _ => none) = some .noGroupsAllowed := by
  native_decide

/- **A partner whose own read fails answers ahead of the ordering gate**, which is raised where the
   comparison ends ([checkpoint](../../docs/sources/field-value-read-probes.md#src-field-value-read-grid)).
   A String side against a name resolving to nothing draws the name's class in a filter body, from
   either side, as it does outside one. Asking the refused side's kind before its partner's read would
   name the orderability class for the first. -/
example :
    let text := surfaceNumber .inner amount.groupPath "Note"
    let missing := surfaceNumber .inner amount.groupPath "NoSuch"
    bodyDiagnostic? (.compareNumbers .less text missing) = some .invalidEntity ∧
      bodyDiagnostic? (.compareNumbers .less missing text) = some .invalidEntity ∧
      bodyDiagnostic? (.compareNumbers .less text (surfaceNumber .inner amount.groupPath "Amount")) =
        some .invalidTypeForComparison := by
  native_decide

/- A star leaves out every environment holding an over-capacity coordinate, inner or outer, rather
   than reading its cell as unavailable ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-validation-capacity-consumers)).
   An outer row beyond capacity is one no rule iterates, its ordinary checks being suppressed, so its
   empty stream answers no Kernel row and has no declared tail to complete. -/
example :
    let innerRows := standardRows ++ [{ group := 20, path := [1, 3] }]
    let outerRows := standardRows ++ [
      { group := 10, path := [3] }, { group := 20, path := [3, 1] }]
    cellsOf (source) innerRows (read := fun env _ =>
      if env == [(10, 1), (20, 3)] then .parsed (.num 9) else readAmount env amount.id) =
        some ([.present 1, .empty, .present 3], true) ∧
    cellsOf (source (outerStar := false)) outerRows [(10, 3)] (read := fun env _ =>
      if env == [(10, 3), (20, 1)] then .parsed (.num 9) else readAmount env amount.id) =
        some ([], false) := by
  native_decide

/- General checked path admission remains kind-safe for the concrete Number consumer. -/
example :
    (match elaborateStarNumberSource model amount.groupPath (writtenGroup := amount.groupPath) (source "Note") with
    | .error (.fieldNotNumber path) => path == note.path
    | _ => false) = true := by
  native_decide

/- The filter's two out-of-scope gates reach the **computation** arm unchanged, which is a claim
   rather than an inheritance: this route lowers its filter through the same shared step as the
   validation carriers, so agreement is what the shared step predicts and divergence is what the
   two arms have already done elsewhere on evaluation. Measured on the Kernel through
   `computation add --dry-run` over one aggregate source, and the arm reproduces the validation
   2x2 row for row — the scope gate satisfiable by one in-scope conjunct, the other-iteration
   prohibition not ([checkpoint](../../docs/sources/having-filter-probes.md#src-filter-scope-versus-iteration-gates)).
   The two halves are taken on the two shapes this fixture already carries: `Sections/Limit` is an
   unstarred repeatable **ancestor** on the operand's path with the outer star off, and
   `Other/Amount` sits on a **sibling** repeatable level off it. -/

private def surfacePresent (groups : List String) (field : String) : SurfaceCorrelatedHaving :=
  .presence .filled { origin := .inner, field := { base := .absolute, groups, field } }

private def surfaceInScope : SurfaceCorrelatedHaving :=
  surfacePresent amount.groupPath "Amount"

/-- Ancestor on the operand's path, sole: the satisfiable gate. -/
example : havingErrorOf ["Shop"] (source (outerStar := false))
    (surfacePresent sectionLimit.groupPath "Limit") = some (.having .missingInner) := by
  native_decide

example : havingErrorOf ["Shop"] (source (outerStar := false))
    (.and (surfacePresent sectionLimit.groupPath "Limit") surfaceInScope) = none := by
  native_decide

/-- Sibling repeatable level, sole: the other arm, carrying both environments. -/
example : havingErrorOf ["Shop"] (source (outerStar := false))
    (surfacePresent otherAmount.groupPath "Amount") =
      some (.having (.fieldOutsideEnvironment .inner otherAmount.path [10, 20] [30])) := by
  native_decide

/-- The row that makes it two gates on this arm too: the same in-scope conjunct does not rescue it. -/
example : havingErrorOf ["Shop"] (source (outerStar := false))
    (.and (surfacePresent otherAmount.groupPath "Amount") surfaceInScope) =
      some (.having (.fieldOutsideEnvironment .inner otherAmount.path [10, 20] [30])) := by
  native_decide

/- The iteration gate reads **path membership and nothing weaker**, which needed its own witness
   because a plausible rival account — that a level reachable from a reopened one is in reach — fits
   every row measured before this one. It does not hold: a repeatable level nested *under* the
   operand's own reopened outer level, but off its path, is refused sole and beside an in-scope
   conjunct alike, while a field on the reopened outer level itself is admitted as the **sole**
   condition with no conjunct needed. Both rows are Kernel-measured on a two-star operand
   ([checkpoint](../../docs/sources/having-filter-probes.md#src-filter-scope-versus-iteration-gates)). -/

example : model.validate.isOk = true := by
  native_decide

private def surfaceNestedSibling : SurfaceCorrelatedHaving :=
  surfacePresent extraValue.groupPath "Value"

/-- Nested under the reopened outer level and still refused: reachability is not membership. -/
example : havingErrorOf ["Shop"] source surfaceNestedSibling =
    some (.having (.fieldOutsideEnvironment .inner extraValue.path [10, 20] [10, 40])) := by
  native_decide

/-- The in-scope conjunct does not rescue it here either, so it is the iteration gate and not scope. -/
example : havingErrorOf ["Shop"] source (.and surfaceNestedSibling surfaceInScope) =
    some (.having (.fieldOutsideEnvironment .inner extraValue.path [10, 20] [10, 40])) := by
  native_decide

/-- The contrast that makes the row about membership: the **reopened outer** level's own field
    satisfies the scope gate by itself, with both stars on and no conjunct beside it. -/
example : havingErrorOf ["Shop"] source
    (surfacePresent sectionLimit.groupPath "Limit") = none := by
  native_decide

/-! ## The extremum family gate reads the declaration, not the operand form

A starred single-field operand takes the same verdict **and the same Kernel code** as a plain field
of that kind, in either operand position, measured across the whole declared-kind grid
([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-extrema-operand-family-is-positional)). STRING, ENUM,
BOOLEAN, CONFIRM and DATERANGE each draw `MVK_NOT_SORTABLE` leading the list, and every non-Number
kind draws it after a Number — DATE included, which is the one kind whose class depends on its
position. An earlier version of this note added that the sortable leader set was "exactly
`{NUMBER, DATE}`"; that was refuted — the set is `{NUMBER}` plus **every** temporal kind
([provenance](../../docs/sources/inbound-handbacks.md#reviewed-2026-09-07-handback--the-extremum-leader-set-and-the-powers-derived-scale)),
which is why the rows below assert the five refused kinds and never the set's complement.

**A `Having`-filtered star reads the declaration too**, measured on the pairing rather than on the
absolute class: each filtered row below is twinned with the plain-star row it must equal, which is
the claim that survives even where a comparison gate reports before the operand gate
([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-filtered-star-supplies-the-leading-kind)). The filter here is
a presence leaf rather than the measured numeric one, because `SurfaceCorrelatedHaving` carries no
number-against-literal arm; the filter's *content* is not what the gate reads. -/

private def entityDiagnostic (op : NumericAggregateOp)
    (first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand := []) :
    Option KernelStaticDiagnostic :=
  match elaborateNumberEntitySource model ["Shop"] { first, rest } with
  | .ok _ => none
  | .error error => error.aggregateDiagnostic? op

private def starOperand (field : String) : SurfaceFieldEntityOperand :=
  .star (source field)

private def filteredStarOperand (field : String) : SurfaceFieldEntityOperand :=
  .starHaving (source field) surfaceInScope

/-- **The filtered star agrees with the plain star on every leading kind that decides a class.** The
    pairing is the assertion: a filter that changed the gate would break one side of a pair. -/
example :
    (entityDiagnostic .minimum (filteredStarOperand "Note"),
      entityDiagnostic .minimum (starOperand "Note")) =
      (some .notSortable, some .notSortable) := by
  native_decide

/-- The admitted twin, so the pair above is not two refusals that agree by refusing everything. -/
example :
    (entityDiagnostic .minimum (filteredStarOperand "Amount"),
      entityDiagnostic .minimum (starOperand "Amount")) = (none, none) := by
  native_decide

/-- **A filtered Date leads out of this family exactly as a plain one does**, which is the row that
    separates "the filter is transparent" from "a filtered operand is refused uniformly": a uniform
    refusal cannot answer `none` here while answering `notSortable` above. -/
example :
    (entityDiagnostic .minimum (filteredStarOperand "Due"),
      entityDiagnostic .minimum (starOperand "Due")) = (none, none) := by
  native_decide

/-- And in a **later** position the filtered star re-keys with the plain one, so the agreement is not
    an artifact of leading. -/
example :
    (entityDiagnostic .minimum (starOperand "Amount") [filteredStarOperand "Note"],
      entityDiagnostic .minimum (starOperand "Amount") [starOperand "Note"]) =
      (some .notSortable, some .notSortable) := by
  native_decide

/-- A starred String leading the list draws the sortable class, exactly as the plain field does. -/
example : entityDiagnostic .minimum (starOperand "Note") = some .notSortable := by
  native_decide

/-- `MaxValue` reproduces it, so the gate belongs to the extremum pair rather than one keyword. -/
example : entityDiagnostic .maximum (starOperand "Note") = some .notSortable := by
  native_decide

/-- The same starred String **after** a Number keeps the class, through the shared later-operand
    re-keying rather than a second rule. -/
example : entityDiagnostic .minimum (starOperand "Amount") [starOperand "Note"] =
    some .notSortable := by
  native_decide

/-- The admitted control: a starred Number operand is no refusal at all, so the rows above are the
    kind's class and not the starred form failing to resolve. -/
example : entityDiagnostic .minimum (starOperand "Amount") = none := by
  native_decide

/-- A starred path's own refusals reach the aggregate through the shared shape: the resolver's three
    name classes, and a star on a nonrepeatable segment, which answers ahead of a later miss. A relative
    step from the rule's root group lands on the model root and continues as the absolute spelling, so
    it draws that spelling's root class while one step more climbs past it (kernel 31.3.1, KF679). `Sum`,
    `MaxValue`, `FirstFilledValue` and `FieldValuesNotUnique` gave one answer per row
    ([checkpoint](../../docs/sources/path-resolution-class-probes.md#src-starred-path-segment-order)). -/
example :
    let star (groups : List SurfaceStarGroupSegment) (field : String) (base := PathBase.absolute) :
        SurfaceFieldEntityOperand := .star { base, groups, field }
    let items : List SurfaceStarGroupSegment :=
      [{ name := "Sections", starred := true }, { name := "Items", starred := true }]
    entityDiagnostic .sum (star ({ name := "Shop" } :: items) "Nope") = some .invalidEntity ∧
    entityDiagnostic .sum (star ({ name := "Nope" } :: items) "Amount") = some .invalidRootGroup ∧
    entityDiagnostic .sum (star items "Amount" (.relative 1)) = some .invalidRootGroup ∧
    entityDiagnostic .sum (star items "Amount") = some .invalidRootGroup ∧
    entityDiagnostic .sum (star items "Amount" (.relative 2)) = some .tooManyParentGroups ∧
    entityDiagnostic .sum (star ({ name := "Shop", starred := true } :: items) "Amount") =
      some .invalidWildcard ∧
    entityDiagnostic .maximum
        (star [{ name := "Shop", starred := true }, { name := "Nope" }] "Amount") =
      some .invalidWildcard := by
  native_decide

/-- `Sum` draws its own domain class for a starred String in every position, not the extrema's
    ordering class ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-entity-list-kind-empty-and-root-carriers)). -/
example :
    (entityDiagnostic .sum (starOperand "Note"),
      entityDiagnostic .sum (starOperand "Amount") [starOperand "Note"],
      entityDiagnostic .sum (starOperand "Note") [starOperand "Amount"]) =
      (some .noNumber, some .noNumber, some .noNumber) := by
  native_decide

/-- Each of the four kinds the grid added leads no overload, so each draws the sortable class in
    **first** position exactly as the String does. -/
example : entityDiagnostic .minimum (starOperand "Token") = some .notSortable := by
  native_decide

example : entityDiagnostic .minimum (starOperand "Flag") = some .notSortable := by
  native_decide

example : entityDiagnostic .minimum (starOperand "Signed") = some .notSortable := by
  native_decide

example : entityDiagnostic .minimum (starOperand "Span") = some .notSortable := by
  native_decide

/-- **DATE is the one kind whose class depends on its position**, which is what makes the arm's lost
    position observable rather than a tidiness point. A starred Date leading the list is the temporal
    family's, so this gate claims nothing; the same operand after a Number is refused. -/
example : entityDiagnostic .minimum (starOperand "Due") = none := by
  native_decide

example : entityDiagnostic .minimum (starOperand "Amount") [starOperand "Due"] =
    some .notSortable := by
  native_decide

/-- The four added kinds keep the class after a Number too, so the grid holds in both positions. -/
example : entityDiagnostic .minimum (starOperand "Amount") [starOperand "Span"] =
    some .notSortable := by
  native_decide

example : entityDiagnostic .minimum (starOperand "Amount") [starOperand "Flag"] =
    some .notSortable := by
  native_decide

/-- CUSTOM completes the grid: refused at the extrema in both positions, and its distinct-count
    admission is a **different gate's** row rather than this one's, because the two kind domains are
    measured to differ exactly here. -/
example : entityDiagnostic .minimum (starOperand "Cust") = some .notSortable := by
  native_decide

example : entityDiagnostic .minimum (starOperand "Amount") [starOperand "Cust"] =
    some .notSortable := by
  native_decide

private def filledPair (other : FlatFieldDecl) : SurfaceCorrelatedHaving :=
  .fieldFill .allFieldsFilled {
    first := .entity { origin := .inner, field := { base := .absolute, groups := amount.groupPath, field := amount.name } }
    rest := [.entity { origin := .inner, field := { base := .absolute, groups := other.groupPath, field := other.name } }] }

example : havingErrorOf ["Shop"] source (filledPair otherAmount) =
      some (.having (.fieldOutsideEnvironment .inner otherAmount.path [10, 20] [30])) ∧
    havingErrorOf ["Shop"] source (filledPair extraValue) =
      some (.having (.fieldOutsideEnvironment .inner extraValue.path [10, 20] [10, 40])) := by native_decide

example : havingErrorOf ["Shop"] source (.and (filledPair otherAmount)
    (.compareNumbers .less
      { origin := .inner, field := { base := .absolute, groups := otherName.groupPath, field := otherName.name } }
      { origin := .inner, field := { base := .absolute, groups := amount.groupPath, field := amount.name } })) =
      some (.having (.orderingFieldNotNumber otherName.path .string .number)) := by native_decide

private def memberAt (field : FlatFieldDecl) : SurfaceCorrelatedHaving :=
  .literalMembership .included
    { origin := .inner, field := { base := .absolute, groups := field.groupPath, field := field.name } } (.inl [1])

example : havingErrorOf ["Shop"] source (memberAt otherAmount) =
      some (.having (.fieldOutsideEnvironment .inner otherAmount.path [10, 20] [30])) ∧
    havingErrorOf ["Shop"] source (memberAt extraValue) =
      some (.having (.fieldOutsideEnvironment .inner extraValue.path [10, 20] [10, 40])) ∧
    havingErrorOf ["Shop"] source (.and (memberAt otherAmount)
      (.compareNumbers .less
        { origin := .inner, field := { base := .absolute, groups := otherName.groupPath, field := otherName.name } }
        { origin := .inner, field := { base := .absolute, groups := amount.groupPath, field := amount.name } })) =
      some (.having (.orderingFieldNotNumber otherName.path .string .number)) := by native_decide

private def membershipOf (subject member : FlatFieldDecl)
    (operator : ComputationValueListOperator := .scalar .included) : SurfaceCorrelatedHaving :=
  .fieldMembership operator
    { first := .entity { origin := .inner, field := { base := .absolute, groups := subject.groupPath, field := subject.name } }, rest := [] }
    { first := .entity { origin := .inner, field := { base := .absolute, groups := member.groupPath, field := member.name } }, rest := [] }

example : havingErrorOf ["Shop"] source (membershipOf amount otherAmount) =
      some (.having (.fieldOutsideEnvironment .inner otherAmount.path [10, 20] [30])) ∧
    havingErrorOf ["Shop"] source (membershipOf amount extraValue) =
      some (.having (.fieldOutsideEnvironment .inner extraValue.path [10, 20] [10, 40])) ∧
    havingErrorOf ["Shop"] source (membershipOf flag amount) = some (.having (.membershipKind flag.path)) ∧
    havingErrorOf ["Shop"] source (membershipOf amount note) = some (.having (.membershipBaseType note.path)) ∧
    havingErrorOf ["Shop"] source (membershipOf amount amount) = some (.having (.fieldFill (.duplicateOperand amount.id))) := by native_decide

example : havingErrorOf ["Shop"] source (.and (membershipOf amount otherAmount)
    (.compareNumbers .less
      { origin := .inner, field := { base := .absolute, groups := otherName.groupPath, field := otherName.name } }
      { origin := .inner, field := { base := .absolute, groups := amount.groupPath, field := amount.name } })) =
      some (.having (.orderingFieldNotNumber otherName.path .string .number)) := by native_decide

example : bodyDiagnostic? (membershipOf flag { amount with name := "Missing" }) = some .invalidEntity ∧
    bodyDiagnostic? (membershipOf flag { amount with name := "Missing" } (.quantified .no)) = some .invalidEntity := by native_decide

end A12Kernel.Conformance.StarNumberElaboration
