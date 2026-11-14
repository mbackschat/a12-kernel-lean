module

public import A12Kernel.Elaboration.AtLeastOneDateRangeOverlap
public meta import A12Kernel.Elaboration.AtLeastOneDateRangeOverlap
public import A12Kernel.Semantics.DateRangeOverlapOperators
public meta import A12Kernel.Semantics.DateRangeOverlapOperators

@[expose] public section

/-! # Resolved Date-range overlap operator locks

These cases start after authored operands have been expanded and filtered into ordered slots. They separate the any-pair and scalar-versus-list scans, including their different filter-derived polarity rules.
-/

namespace A12Kernel.Conformance.DateRangeOverlapOperators

open A12Kernel

/-! ## Checked `DateRangesOverlap` source admission -/

private def rangeField (id : FieldId) (groupPath : GroupPath) (name : String)
    (scope : List RepeatableLevel := []) (format : String := "yyyy-MM-dd")
    (separator : String := "/") : FlatFieldDecl := {
  id, groupPath, name, repeatableScope := scope
  policy := { kind := .dateRange }
  dateRangePolicy := some { format, separator }
}

private def admissionModel : FlatModel := {
  fields := [
    rangeField 1 ["Form"] "Start",
    rangeField 2 ["Form"] "Finish" [] "dd.MM.yyyy" "-",
    rangeField 3 ["Form", "Rows"] "Window" [10],
    rangeField 4 ["Form"] "Unsupported" [] "dd.MM" "-",
    { id := 5, groupPath := ["Form"], name := "Code",
      policy := { kind := .string },
      stringPolicy := { lineBreaksPermitted := true } },
    { id := 6, groupPath := ["Form", "Rows"], name := "Guard",
      repeatableScope := [10],
      policy := { kind := .number { scale := 0, signed := false } } },
    rangeField 7 ["Form", "Fixed"] "Left",
    rangeField 8 ["Form", "Fixed"] "Right",
    rangeField 9 ["Form", "Periods"] "Window" [11],
    rangeField 10 ["Form", "Periods"] "Grace" [11],
    { id := 11, groupPath := ["Form"], name := "Quantity",
      policy := { kind := .number { scale := 0, signed := false } } },
    { id := 12, groupPath := ["Form"], name := "BackorderQuantity",
      policy := { kind := .number { scale := 0, signed := false } } },
    rangeField 13 ["Form", "Mixed"] "Span",
    { id := 14, groupPath := ["Form", "Mixed"], name := "Count",
      policy := { kind := .number { scale := 0, signed := false } } },
    rangeField 15 ["Lot"] "Term" [12],
    { id := 16, groupPath := ["Lot"], name := "Serial", policy := { kind := .string },
      repeatableScope := [12] }]
  repeatableGroups := [
    { level := 10, path := ["Form", "Rows"], repeatability := some 4 },
    { level := 11, path := ["Form", "Periods"], repeatability := some 3 },
    { level := 12, path := ["Lot"], repeatability := some 3 }]
}

private def direct (field : String) : SurfaceFieldEntityOperand :=
  .field { base := .relative 0, groups := [], field }

private def star (field : String) : SurfaceStarFieldPath := {
  base := .absolute
  groups := [{ name := "Form" }, { name := "Rows", starred := true }]
  field
}

private def periodsStar (field : String) : SurfaceStarFieldPath := {
  base := .absolute
  groups := [{ name := "Form" }, { name := "Periods", starred := true }]
  field
}

private def projected (field : String) : SurfaceFieldEntityOperand :=
  .field { base := .relative 0, groups := [], field } (.projected "Band")

private def selfFilter : SurfaceCorrelatedHaving :=
  .compareNumbers .equal
    { origin := .inner,
      field := { base := .absolute, groups := ["Form", "Rows"], field := "Guard" } }
    { origin := .inner,
      field := { base := .absolute, groups := ["Form", "Rows"], field := "Guard" } }

private def starredRowsGroup : SurfaceFieldEntityOperand :=
  .starredGroup {
    base := .absolute
    groups := [{ name := "Form" }, { name := "Rows", starred := true }]
  }

private def starredPeriodsGroup : SurfaceFieldEntityOperand :=
  .starredGroup {
    base := .absolute
    groups := [{ name := "Form" }, { name := "Periods", starred := true }]
  }

private def checkedSource? (first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand := []) :
    Option (CheckedDateRangesOverlapSource admissionModel) :=
  (elaborateDateRangesOverlapSource admissionModel ["Form"] { first, rest }).toOption

private def admissionError? (first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand := []) :
    Option DateRangesOverlapElabError :=
  match elaborateDateRangesOverlapSource admissionModel ["Form"] { first, rest } with
  | .ok _ => none
  | .error error => some error

/- The operator accepts both canonical full-year policies in one list; it does not require one presentation. -/
example : (checkedSource? (direct "Start") [direct "Finish"]).isSome = true := by
  native_decide

/- A sole star satisfies multiplicity, and a filter stays attached to its exact authored slot. -/
example :
    (checkedSource? (.star (star "Window"))).map (·.hasHaving) = some false ∧
      (checkedSource? (.starHaving (star "Window") selfFilter)).map
        (·.hasHaving) = some true := by
  native_decide

/- Authored groups are an operator-specific refusal even when their whole expansion is DateRange. -/
example :
    (admissionError? (.group (.path {
      base := .absolute, groups := ["Form", "Fixed"] }))).bind
        DateRangesOverlapElabError.diagnostic? = some .noGroupsAllowed ∧
      admissionError? starredRowsGroup =
        some (.groupsNotAllowed ["Form", "Rows"]) := by
  native_decide

/- Shared arity and duplicate gates remain earlier than DateRange certification. -/
example :
    (admissionError? (direct "Start")).bind DateRangesOverlapElabError.diagnostic? =
        some .paramSizeInvalidN ∧
      (admissionError? (direct "Start") [direct "Start"]).bind
        DateRangesOverlapElabError.diagnostic? = some .duplicateParam1 := by
  native_decide

/- Wrong-kind sources fail explicitly instead of becoming empty operands, and a category read of a
DateRange draws the category read's non-Enumeration class ahead of this route's own read-form refusal
([checkpoint](../../docs/sources/field-value-read-probes.md#src-field-value-read-predictions)).
A yearless declaration beside a year-bearing one meets the earlier uniform-year gate, so this
route's policy refusal is reachable only from a uniformly yearless list and is locked with its
payload in `Conformance.DateRangeFragmentOverlap`. -/
example :
    admissionError? (direct "Start") [direct "Code"] =
        some (.sourceNotDateRange ["Form", "Code"] .string) ∧
      (admissionError? (direct "Start") [direct "Unsupported"]).bind
        DateRangesOverlapElabError.diagnostic? = some .dateWithAndWithoutYear ∧
      (admissionError? (projected "Start") [direct "Finish"]).bind
        DateRangesOverlapElabError.diagnostic? = some .noEnumeration := by
  native_decide

/-! ## Checked `AtLeastOneDateRangeOverlaps` source admission -/

private def checkedPluralSource? (scalar first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand := []) :
    Option (CheckedAtLeastOneDateRangeOverlapsSource admissionModel) :=
  (elaborateAtLeastOneDateRangeOverlapsSource admissionModel ["Form"] {
    scalar
    list := { first, rest }
  }).toOption

private def pluralAdmissionError? (scalar first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand := []) :
    Option AtLeastOneDateRangeOverlapsElabError :=
  match elaborateAtLeastOneDateRangeOverlapsSource admissionModel ["Form"] {
      scalar
      list := { first, rest }
    } with
  | .ok _ => none
  | .error error => some error

private def pluralGroupSummary? :
    CheckedAtLeastOneDateRangeOverlapsListOperand admissionModel →
      Option (GroupPath × Bool × List FieldId)
  | .field _ | .keyed .. => none
  | .group source => some (
      source.source.groupPath,
      source.source.isStarred,
      (source.first :: source.rest).map (·.declaration.id))

/- A single direct list field is legal: list nonemptiness is distinct from the singular aggregate's multiplicity gate. -/
example :
    (checkedPluralSource? (direct "Start") (direct "Finish")).isSome = true := by
  native_decide

/- The public certificate keeps the scalar outside the ordered list and preserves field identity. -/
example :
    (checkedPluralSource? (direct "Start") (direct "Finish")
      [.star (star "Window")]).map (fun checked =>
        (checked.scalar.declaration.id,
          checked.operands.map fun operand =>
            operand.fields.map (·.id))) =
      some (1, [[2], [3]]) := by
  native_decide

/- Plain and filtered stars retain their exact filter slot on the list side. -/
example :
    (checkedPluralSource? (direct "Start") (.star (star "Window"))).map
        (·.hasHaving) = some false ∧
      (checkedPluralSource? (direct "Start")
        (.starHaving (star "Window") selfFilter)).map (·.hasHaving) = some true := by
  native_decide

/- Both measured group spellings are admitted in the list slot and retain one authored operand. -/
example :
    (checkedPluralSource? (direct "Start")
      (.group (.path {
        base := .absolute, groups := ["Form", "Fixed"] }))).map
        (·.operands.length) = some 1 ∧
      (checkedPluralSource? (direct "Start") starredPeriodsGroup).map
        (·.operands.length) = some 1 := by
  native_decide

/- Group certificates keep authored group identity and complete declaration order. -/
example :
    (checkedPluralSource? (direct "Start")
      (.group (.path {
        base := .absolute, groups := ["Form", "Fixed"] }))).bind
        (pluralGroupSummary? ·.first) =
          some (["Form", "Fixed"], false, [7, 8]) ∧
      (checkedPluralSource? (direct "Start") starredPeriodsGroup).bind
        (pluralGroupSummary? ·.first) =
          some (["Form", "Periods"], true, [9, 10]) := by
  native_decide

/- **The scalar slot rejects every non-scalar form with one class.** Plain star, filtered star, fixed
   group, starred group and the presence terminal all draw
   `MVK_INVALID_PARAMETER_FOR_DATE_RANGE_COMPARISON`, each against the same form admitted in the
   `In` slot ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-daterange-scalar-slot-rejects-every-nonscalar-form)).
   The paired slots are what make this a property of the **slot** rather than of the form: without
   them a refusal here would be equally well explained by the operator refusing the shape outright,
   which is what the peer's own table measured admitted on the other side. -/
example :
    (pluralAdmissionError? (.star (star "Window")) (direct "Start")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? =
          some .invalidParameterForDateRangeComparison ∧
      (pluralAdmissionError?
        (.group (.path { base := .absolute, groups := ["Form", "Fixed"] }))
        (direct "Start")).bind
          AtLeastOneDateRangeOverlapsElabError.diagnostic? =
            some .invalidParameterForDateRangeComparison := by
  native_decide

/- The scalar wildcard gate precedes list overlap checks, and the filtered spelling draws the same
   class as the plain one — the filter changes the rows selected, never whether the slot holds a
   scalar. -/
example :
    (pluralAdmissionError? (.star (periodsStar "Window"))
      starredPeriodsGroup).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? =
          some .invalidParameterForDateRangeComparison ∧
      (pluralAdmissionError? (.starHaving (star "Window") selfFilter)
        (direct "Start")).bind
          AtLeastOneDateRangeOverlapsElabError.diagnostic? =
            some .invalidParameterForDateRangeComparison := by
  native_decide

/- A **starred** group in the scalar slot draws it too, so the class is not the fixed group's alone.
   A starred group whose expansion mixes kinds draws `MVK_VARYING_TYPES_NOT_ALLOWED` instead, because
   the base-type gate reports before the slot's
   ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-daterange-scalar-slot-rejects-every-nonscalar-form)).
   A fixed group of mixed kinds takes the same gate, read rather than measured on this carrier, an
   assumption SG6 records. The root gate stands ahead of both in the Kernel's checker, read rather
   than measured here too, so a root, fixed or starred, is refused without a class. -/
example :
    (pluralAdmissionError? starredPeriodsGroup (direct "Start")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? =
          some .invalidParameterForDateRangeComparison ∧
      (pluralAdmissionError? starredRowsGroup (direct "Start")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? = some .varyingTypesNotAllowed ∧
      (pluralAdmissionError? (.group (.path { base := .absolute, groups := ["Form", "Mixed"] }))
        (direct "Start")).bind AtLeastOneDateRangeOverlapsElabError.diagnostic? =
          some .varyingTypesNotAllowed ∧
      (pluralAdmissionError? (.group (.path { base := .absolute, groups := ["Form"] }))
        (direct "Start")).map AtLeastOneDateRangeOverlapsElabError.diagnostic? =
          some none ∧
      (pluralAdmissionError?
        (.starredGroup { base := .absolute, groups := [{ name := "Lot", starred := true }] })
        (direct "Start")).map AtLeastOneDateRangeOverlapsElabError.diagnostic? =
          some none := by
  native_decide

/- The Kernel asks the same star-blind root test of the `In` list as of the scalar, so a starred
   repeatable root there takes the class the shared shape gives a fixed root in a list. That class is
   carried to this slot from the entity-list carriers rather than measured on it, as SG6 records. -/
example :
    (pluralAdmissionError? (direct "Start")
      (.starredGroup { base := .absolute, groups := [{ name := "Lot", starred := true }] })).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? = some .rootGroupReferenced := by
  native_decide

/-- The plural source read by a rule declared in `group` with iteration scope `scope`. -/
private def pluralClassAt (group : GroupPath) (scope : List RepeatableLevel)
    (scalar first : SurfaceFieldEntityOperand) (rest : List SurfaceFieldEntityOperand := []) :
    Option (Option KernelStaticDiagnostic) :=
  match elaborateAtLeastOneDateRangeOverlapsSourceIn admissionModel group scope
      { scalar, list := { first, rest } } with
  | .ok _ => none
  | .error error => some error.diagnostic?

/- The `In` list is an entity list of its own before it meets the scalar: its duplicates first, then
   its root, then its base type against the scalar's, then duplicates across both sides
   ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-count-placement-overlap-list-grid)).
   A root-only list holding the scalar draws the root class, fixed or starred, where one pass over
   both sides would find the containment first; `Term In Term, /Lot*` draws the containment inside
   the list and `Term In Term, Serial` the String's base type, neither the scalar's duplicate beside
   it; and `Term In Serial, Serial` draws the list's own duplicate ahead of the base type. -/
example :
    let lot : SurfaceFieldEntityOperand :=
      .starredGroup { base := .absolute, groups := [{ name := "Lot", starred := true }] }
    pluralClassAt ["Lot"] [12] (direct "Term") lot = some (some .rootGroupReferenced) ∧
    pluralClassAt ["Lot"] [12] (direct "Term") (direct "Term") [lot] =
      some (some .duplicateParam2) ∧
    pluralClassAt ["Form"] [] (direct "Start")
      (.group (.path { base := .absolute, groups := ["Form"] })) = some (some .rootGroupReferenced) ∧
    pluralClassAt ["Lot"] [12] (direct "Term") (direct "Term") [direct "Serial"] =
      some (some .varyingTypesNotAllowed) ∧
    pluralClassAt ["Lot"] [12] (direct "Term") (direct "Serial") = some (some .varyingTypesNotAllowed) ∧
    pluralClassAt ["Lot"] [12] (direct "Term") (direct "Serial") [direct "Serial"] =
      some (some .duplicateParam1) := by
  native_decide

/- Every operand is read before the scalar slot's gate: a starred scalar beside a list operand that
   does not resolve draws the resolver's class. The measured row reads an index that cannot be read
   ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-26h-list-reads)), which this surface cannot
   spell; the resolver's miss stands in for it as a failure of the same read, an assumption SG6
   records. -/
example :
    (pluralAdmissionError? (.star (star "Window")) (direct "Nope")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? =
          some .invalidEntity := by
  native_decide

/- The exact measured Number/Number pair maps to `MVK_NO_DATE_RANGE`, since two Numbers share a base
   type. A list opposite a scalar of another base type meets the list's base-type match first: a String
   list opposite a DateRange scalar is measured
   ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-count-placement-overlap-list-grid)),
   and the reverse pair is the same comparison with the roles swapped, not measured. -/
example :
    (pluralAdmissionError? (direct "Quantity")
      (direct "BackorderQuantity")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? = some .noDateRange ∧
      (pluralAdmissionError? (direct "Code") (direct "Start")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? = some .varyingTypesNotAllowed ∧
      (pluralAdmissionError? (direct "Start") (direct "Code")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? = some .varyingTypesNotAllowed := by
  native_decide

/- A yearless declaration beside a year-bearing one meets the uniform-year gate on either side, and
a category read of a DateRange draws the non-Enumeration class
([checkpoint](../../docs/sources/field-value-read-probes.md#src-field-value-read-predictions)).
The measured row reads the category on the scalar side; the list-side row is the same read in the
other slot, which no row measures. -/
example :
    (pluralAdmissionError? (direct "Unsupported") (direct "Finish")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? =
      some .dateWithAndWithoutYear ∧
      (pluralAdmissionError? (direct "Start") (direct "Unsupported")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? =
        some .dateWithAndWithoutYear ∧
      (pluralAdmissionError? (projected "Start") (direct "Finish")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? = some .noEnumeration ∧
      (pluralAdmissionError? (direct "Start") (projected "Finish")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? = some .noEnumeration := by
  native_decide

private def interpreted (declaration : FlatFieldDecl) : FlatFieldDecl :=
  { declaration with
    dateRangePolicy := declaration.dateRangePolicy.map
      ({ · with interpretationOfYear := some .anchorFinish }) }

/-- The admission model plus a direct and a starred year-bearing declaration that carry a year
interpretation, and a yearless month-day one, the profiles the field-walk rows pair with `Finish`. -/
private def interpretedModel : FlatModel :=
  { admissionModel with
    fields := admissionModel.fields ++ [
      interpreted (rangeField 17 ["Form"] "Stamped"),
      rangeField 18 ["Form"] "MonthDay" [] "MM-dd",
      interpreted (rangeField 19 ["Form", "Rows"] "StampedRow" [10])] }

private def interpretedSingular? (first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand) : Option (Option KernelStaticDiagnostic) :=
  match elaborateDateRangesOverlapSource interpretedModel ["Form"] { first, rest } with
  | .ok _ => none
  | .error error => some error.diagnostic?

private def interpretedPlural? (scalar : String) (first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand := []) : Option (Option KernelStaticDiagnostic) :=
  match elaborateAtLeastOneDateRangeOverlapsSource interpretedModel ["Form"] {
      scalar := direct scalar
      list := { first, rest } } with
  | .ok _ => none
  | .error error => some error.diagnostic?

/- Both operators walk every field in authored order, asking its kind and then its year
   interpretation, before the uniform-year gate over the whole list; a repeat answers first. So an
   interpreted declaration is refused beside a year mix wherever it sits, starred included, and beside a
   year-bearing list with no mix at all, and a wrong kind ahead of a mix draws the kind class
   ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-overlap-field-walk-order)). -/
example :
    interpretedPlural? "Stamped" (direct "MonthDay") = some (some .invalidDateRangeFormat) ∧
    interpretedPlural? "Stamped" (direct "Finish") = some (some .invalidDateRangeFormat) ∧
    interpretedPlural? "Finish" (direct "MonthDay") = some (some .dateWithAndWithoutYear) ∧
    interpretedPlural? "Finish" (direct "Stamped") [direct "MonthDay"] =
      some (some .invalidDateRangeFormat) ∧
    interpretedPlural? "Finish" (direct "MonthDay") [direct "Stamped"] =
      some (some .invalidDateRangeFormat) ∧
    interpretedPlural? "Stamped" (direct "Stamped") = some (some .duplicateParam1) ∧
    interpretedPlural? "Finish" (direct "MonthDay") [.star (star "StampedRow")] =
      some (some .invalidDateRangeFormat) ∧
    interpretedSingular? (direct "Stamped") [direct "MonthDay"] =
      some (some .invalidDateRangeFormat) ∧
    interpretedSingular? (direct "Finish") [direct "MonthDay", direct "Stamped"] =
      some (some .invalidDateRangeFormat) ∧
    interpretedSingular? (direct "Finish") [direct "MonthDay"] =
      some (some .dateWithAndWithoutYear) ∧
    interpretedSingular? (direct "Code") [direct "Finish", direct "MonthDay"] =
      some (some .noDateRange) ∧
    interpretedSingular? (direct "Finish") [direct "Stamped", direct "Code"] =
      some (some .invalidDateRangeFormat) ∧
    interpretedSingular? (direct "Stamped") [direct "Stamped"] = some (some .duplicateParam1) ∧
    interpretedSingular? (direct "Finish") [direct "MonthDay", .star (star "StampedRow")] =
      some (some .invalidDateRangeFormat) := by
  native_decide

/- The singular operator's group refusal is asked over the whole list ahead of that walk and of the
   uniform-year gate: a group draws its class beside an interpreted field or a String written before it,
   and beside a year mix
   ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-overlap-field-walk-order)). -/
example :
    let fixedGroup : SurfaceFieldEntityOperand :=
      .group (.path { base := .absolute, groups := ["Form", "Fixed"] })
    interpretedSingular? (direct "Stamped") [fixedGroup] = some (some .noGroupsAllowed) ∧
    interpretedSingular? (direct "Code") [fixedGroup] = some (some .noGroupsAllowed) ∧
    interpretedSingular? (direct "Finish") [direct "MonthDay", fixedGroup] =
      some (some .noGroupsAllowed) := by
  native_decide

/- Exact duplication spans scalar and list, and a group cannot certify by silently dropping its
   wrong-kind field: the base-type match reads a group through the fields it expands to, so the
   starred `Rows` refuses for its Number `Guard`. The expansion is the Kernel's (source-read), and a
   list-side group of mixed kinds has no row of its own. -/
example :
    (pluralAdmissionError? (direct "Start") (direct "Start")).bind
        AtLeastOneDateRangeOverlapsElabError.diagnostic? = some .duplicateParam1 ∧
      pluralAdmissionError? (direct "Start") starredRowsGroup =
        some (.listVaryingBaseType ["Form", "Rows", "Guard"]) := by
  native_decide

/-! ## Checked-document assembly -/

private def prepared :
    PreparedFlatStringContext admissionModel builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler admissionModel).toOption.get (by native_decide)

private def dateValue (epochMillis : Int) (month day : Nat) : DateValue := {
  instant := { epochMillis }
  parts := { year := 2024, month, day }
}

private def rangeValue (startMillis finishMillis : Int)
    (startMonth startDay finishMonth finishDay : Nat) : DateRangeValue := {
  start := dateValue startMillis startMonth startDay
  finish := dateValue finishMillis finishMonth finishDay
}

private def januaryValue :=
  rangeValue 1704067200000 1706659200000 1 1 1 31
private def lateJanuaryValue :=
  rangeValue 1705276800000 1706659200000 1 15 1 31
private def marchValue :=
  rangeValue 1709251200000 1711843200000 3 1 3 31

private def rangeCell (field : FieldId) (path : List Nat)
    (stored : String) (raw : RawCell) : ClassifiedCellInput :=
  { address := { field, path }, stored, raw }

private def document? (rows : List RowAddr)
    (cells : List ClassifiedCellInput) : Option (CheckedDocument admissionModel) :=
  (checkDocument prepared "en_US" { instantiatedRows := rows, cells }).toOption

private def evaluated? (first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand) (rows : List RowAddr)
    (cells : List ClassifiedCellInput) :
    Option (CheckedDateRangesOverlapResult admissionModel) := do
  let source ← checkedSource? first rest
  let document ← document? rows cells
  (source.evaluateCheckedDocument document []).toOption

private def verdict? (first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand) (rows : List RowAddr)
    (cells : List ClassifiedCellInput) : Option Verdict :=
  (evaluated? first rest rows cells).map (·.verdict)

private def evaluatedPlural? (scalar first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand) (rows : List RowAddr)
    (cells : List ClassifiedCellInput) :
    Option (CheckedAtLeastOneDateRangeOverlapsResult admissionModel) := do
  let source ← checkedPluralSource? scalar first rest
  let document ← document? rows cells
  (source.evaluateCheckedDocument document []).toOption

private def pluralVerdict? (scalar first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand) (rows : List RowAddr)
    (cells : List ClassifiedCellInput) : Option Verdict :=
  (evaluatedPlural? scalar first rest rows cells).map (·.verdict)

private def overlapCoreAddresses? : ResolvedDateRangeOverlapCore →
    Option (List (FieldId × List Nat))
  | .addressed core => some (core.addressedCells.map fun cell =>
      (cell.address.field, cell.address.path))
  | .selected (.value cells) => some (cells.map fun cell =>
      (cell.address.field, cell.address.path))
  | .selected .empty => some []
  | .selected (.unknown _) | .selected (.poison _) => none

private def pluralListAddresses? (scalar first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand) (rows : List RowAddr)
    (cells : List ClassifiedCellInput) :
    Option (List (List (FieldId × List Nat))) :=
  (evaluatedPlural? scalar first rest rows cells).bind fun result =>
    result.operands.mapM fun operand => overlapCoreAddresses? operand.core

private def directOverlapCells : List ClassifiedCellInput := [
  rangeCell 1 [] "2024-01-01/2024-01-31" (.parsed (.dateRange januaryValue)),
  rangeCell 2 [] "15.01.2024-31.01.2024" (.parsed (.dateRange lateJanuaryValue))]

/- Direct fields use one checked document and retain their addresses for Explain. -/
example :
    verdict? (direct "Start") [direct "Finish"] [] directOverlapCells =
        some (.fired .value) ∧
      (evaluated? (direct "Start") [direct "Finish"] [] directOverlapCells).bind
        (fun result => result.operands.mapM fun operand =>
          overlapCoreAddresses? operand.core) =
        some [[(1, [])], [(2, [])]] := by
  native_decide

private def row1 : RowAddr := { group := 10, path := [1] }

private def rows12 : List RowAddr := [
  row1, { group := 10, path := [2] }]

/- A disjoint direct field cannot hide the star's later internal pair. -/
example :
    verdict? (direct "Start") [.star (star "Window")] rows12 [
      rangeCell 1 [] "2024-03-01/2024-03-31" (.parsed (.dateRange marchValue)),
      rangeCell 3 [1] "2024-01-01/2024-01-31" (.parsed (.dateRange januaryValue)),
      rangeCell 3 [2] "2024-01-15/2024-01-31" (.parsed (.dateRange lateJanuaryValue))] =
        some (.fired .value) := by
  native_decide

/- Repeating one star keeps duplicate occurrences, so one filled row can pair with itself. -/
example :
    verdict? (.star (star "Window")) [.star (star "Window")] [row1] [
      rangeCell 3 [1] "2024-01-01/2024-01-31" (.parsed (.dateRange januaryValue))] =
        some (.fired .value) := by
  native_decide

/- A formally unavailable direct cell is skipped before a later star-internal match. -/
example :
    verdict? (direct "Start") [.star (star "Window")] rows12 [
      rangeCell 1 [] "broken" (.rejected .dateRangeSeparator),
      rangeCell 3 [1] "2024-01-01/2024-01-31" (.parsed (.dateRange januaryValue)),
      rangeCell 3 [2] "2024-01-15/2024-01-31" (.parsed (.dateRange lateJanuaryValue))] =
        some (.fired .value) := by
  native_decide

private def filteredSource : SurfaceFieldEntityOperand :=
  .starHaving (star "Window") selfFilter

/- Only a kept filtered occurrence taints the later direct match; an empty filtered cell or extent is inert. -/
example :
    verdict? filteredSource [direct "Start", direct "Finish"] [row1] (
      directOverlapCells ++ [
        rangeCell 3 [1] "2024-03-01/2024-03-31" (.parsed (.dateRange marchValue)),
        { address := { field := 6, path := [1] }, stored := "1",
          raw := .parsed (.num 1) }]) = some (.fired .omission) ∧
      verdict? filteredSource [direct "Start", direct "Finish"] [row1] (
        directOverlapCells ++ [
          { address := { field := 6, path := [1] }, stored := "1",
            raw := .parsed (.num 1) }]) = some (.fired .value) ∧
      verdict? filteredSource [direct "Start", direct "Finish"] []
        directOverlapCells = some (.fired .value) := by
  native_decide

/-! ## Checked plural-overlap assembly -/

/- A skipped scalar terminates before the internally overlapping list is resolved. -/
example :
    (evaluatedPlural? (direct "Start") (.star (star "Window")) [] rows12 [
      rangeCell 1 [] "broken" (.rejected .dateRangeSeparator),
      rangeCell 3 [1] "2024-01-01/2024-01-31" (.parsed (.dateRange januaryValue)),
      rangeCell 3 [2] "2024-01-15/2024-01-31"
        (.parsed (.dateRange lateJanuaryValue))]).map
          (fun result =>
            (result.verdict, result.source.operands.length,
              result.operands.length)) =
        some (.notFired, 1, 0) := by
  native_decide

/- The first direct match stops before the later filtered star, while the checked source retains both authored operands. -/
example :
    pluralVerdict? (direct "Start") (direct "Finish") [filteredSource]
      [row1] (directOverlapCells ++ [
        rangeCell 3 [1] "2024-01-15/2024-01-31"
          (.parsed (.dateRange lateJanuaryValue)),
        { address := { field := 6, path := [1] }, stored := "1",
          raw := .parsed (.num 1) }]) = some (.fired .value) ∧
      pluralListAddresses? (direct "Start") (direct "Finish")
        [filteredSource] [row1] (directOverlapCells ++ [
          rangeCell 3 [1] "2024-01-15/2024-01-31"
            (.parsed (.dateRange lateJanuaryValue)),
          { address := { field := 6, path := [1] }, stored := "1",
            raw := .parsed (.num 1) }]) =
          some [[(2, [])]] ∧
      (evaluatedPlural? (direct "Start") (direct "Finish")
        [filteredSource] [row1] (directOverlapCells ++ [
          rangeCell 3 [1] "2024-01-15/2024-01-31"
            (.parsed (.dateRange lateJanuaryValue)),
          { address := { field := 6, path := [1] }, stored := "1",
            raw := .parsed (.num 1) }])).map
          (fun result =>
            (result.source.operands.length, result.operands.length)) =
          some (2, 1) ∧
      pluralVerdict? (direct "Start") filteredSource [] [row1] [
        rangeCell 1 [] "2024-01-01/2024-01-31"
          (.parsed (.dateRange januaryValue)),
        rangeCell 3 [1] "2024-01-15/2024-01-31"
          (.parsed (.dateRange lateJanuaryValue)),
        { address := { field := 6, path := [1] }, stored := "1",
          raw := .parsed (.num 1) }] = some (.fired .omission) := by
  native_decide

/- An earlier filtered but disjoint operand does not taint a later direct match. -/
example :
    pluralVerdict? (direct "Start") filteredSource [direct "Finish"] [row1] [
      rangeCell 1 [] "2024-01-01/2024-01-31"
        (.parsed (.dateRange januaryValue)),
      rangeCell 2 [] "15.01.2024-31.01.2024"
        (.parsed (.dateRange lateJanuaryValue)),
      rangeCell 3 [1] "2024-03-01/2024-03-31"
        (.parsed (.dateRange marchValue)),
      { address := { field := 6, path := [1] }, stored := "1",
        raw := .parsed (.num 1) }] = some (.fired .value) := by
  native_decide

private def periodsRows12 : List RowAddr := [
  { group := 11, path := [1] }, { group := 11, path := [2] }]

/- Fixed groups retain declaration order and reach both direct fields. -/
example :
    pluralVerdict? (direct "Start")
      (.group (.path {
        base := .absolute, groups := ["Form", "Fixed"] })) [] [] [
          rangeCell 1 [] "2024-01-01/2024-01-31"
            (.parsed (.dateRange januaryValue)),
          rangeCell 7 [] "2024-03-01/2024-03-31"
            (.parsed (.dateRange marchValue)),
          rangeCell 8 [] "2024-01-15/2024-01-31"
            (.parsed (.dateRange lateJanuaryValue))] = some (.fired .value) ∧
      pluralListAddresses? (direct "Start")
        (.group (.path {
          base := .absolute, groups := ["Form", "Fixed"] })) [] [] [
            rangeCell 1 [] "2024-01-01/2024-01-31"
              (.parsed (.dateRange januaryValue)),
            rangeCell 7 [] "2024-03-01/2024-03-31"
              (.parsed (.dateRange marchValue)),
            rangeCell 8 [] "2024-01-15/2024-01-31"
              (.parsed (.dateRange lateJanuaryValue))] =
          some [[(7, []), (8, [])]] := by
  native_decide

/- A starred group reaches the second declaration in the second row. -/
example :
    pluralVerdict? (direct "Start") starredPeriodsGroup [] periodsRows12 [
      rangeCell 1 [] "2024-01-01/2024-01-31"
        (.parsed (.dateRange januaryValue)),
      rangeCell 9 [1] "2024-03-01/2024-03-31"
        (.parsed (.dateRange marchValue)),
      rangeCell 9 [2] "2024-03-01/2024-03-31"
        (.parsed (.dateRange marchValue)),
      rangeCell 10 [1] "2024-03-01/2024-03-31"
        (.parsed (.dateRange marchValue)),
      rangeCell 10 [2] "2024-01-15/2024-01-31"
        (.parsed (.dateRange lateJanuaryValue))] = some (.fired .value) ∧
      pluralListAddresses? (direct "Start") starredPeriodsGroup []
        periodsRows12 [
          rangeCell 1 [] "2024-01-01/2024-01-31"
            (.parsed (.dateRange januaryValue)),
          rangeCell 9 [1] "2024-03-01/2024-03-31"
            (.parsed (.dateRange marchValue)),
          rangeCell 9 [2] "2024-03-01/2024-03-31"
            (.parsed (.dateRange marchValue)),
          rangeCell 10 [1] "2024-03-01/2024-03-31"
            (.parsed (.dateRange marchValue)),
          rangeCell 10 [2] "2024-01-15/2024-01-31"
            (.parsed (.dateRange lateJanuaryValue))] =
        some [[(9, [1]), (9, [2]), (10, [1]), (10, [2])]] := by
  native_decide

private def date2024 (month day : Nat)
    (admissible : (FullDate.ofYmd? 2024 month day).isSome) : FullDate :=
  (FullDate.ofYmd? 2024 month day).get admissible

private def jan1 := date2024 1 1 (by native_decide)
private def jan15 := date2024 1 15 (by native_decide)
private def jan31 := date2024 1 31 (by native_decide)
private def feb1 := date2024 2 1 (by native_decide)
private def feb15 := date2024 2 15 (by native_decide)
private def feb28 := date2024 2 28 (by native_decide)
private def mar1 := date2024 3 1 (by native_decide)
private def mar31 := date2024 3 31 (by native_decide)

private def january : ResolvedDateRange :=
  { start := jan1, finish := jan31 }

private def lateJanuary : ResolvedDateRange :=
  { start := jan15, finish := jan31 }

private def february : ResolvedDateRange :=
  { start := feb1, finish := feb28 }

private def lateFebruary : ResolvedDateRange :=
  { start := feb15, finish := feb28 }

private def march : ResolvedDateRange :=
  { start := mar1, finish := mar31 }

private def operand (hasFilter : Bool)
    (slots : List ResolvedDateRangeSlot) : ResolvedDateRangeOperand :=
  { slots, hasFilter }

private def plain (ranges : List ResolvedDateRange) : ResolvedDateRangeOperand :=
  operand false (ranges.map .kept)

private def filtered (ranges : List ResolvedDateRange) : ResolvedDateRangeOperand :=
  operand true (ranges.map .kept)

/- A disjoint first operand cannot hide an internal pair in a later operand. -/
example :
    evalDateRangesOverlap [plain [march], plain [january, lateJanuary]] =
      .fired .value := by
  native_decide

/- Equal values arriving through two operand positions remain two occurrences. -/
example :
    evalDateRangesOverlap [plain [january], plain [january]] =
      .fired .value := by
  native_decide

/- A single occurrence cannot form a pair. -/
example : evalDateRangesOverlap [plain [january]] = .notFired := by
  native_decide

/- A filtered operand contributes polarity only after a kept occurrence is reached. -/
example :
    evalDateRangesOverlap
      [operand true [.skipped], plain [january, lateJanuary]] =
      .fired .value := by
  native_decide

/- A kept filtered occurrence taints a later any-pair firing even when it is disjoint. -/
example :
    evalDateRangesOverlap
      [filtered [march], plain [january, lateJanuary]] =
      .fired .omission := by
  native_decide

/- A filtered current occurrence contributes polarity before it is compared with the seen prefix. -/
example :
    evalDateRangesOverlap
      [plain [january], filtered [lateJanuary]] =
      .fired .omission := by
  native_decide

/- A filter after the first match is never reached. -/
example :
    evalDateRangesOverlap
      [plain [january, lateJanuary], filtered [march]] =
      .fired .value := by
  native_decide

/- Reordering can preserve truth while changing the any-pair polarity. -/
example :
    evalDateRangesOverlap
        [filtered [march], plain [january, lateJanuary]] =
          .fired .omission ∧
      evalDateRangesOverlap
        [plain [january, lateJanuary], filtered [march]] =
          .fired .value := by
  native_decide

/- Pairwise-disjoint occurrences do not fire. -/
example :
    evalDateRangesOverlap [plain [january, february, march]] =
      .notFired := by
  native_decide

/- Internal list overlap cannot rescue a skipped scalar. -/
example :
    evalAtLeastOneDateRangeOverlaps .skipped
      [plain [january, lateJanuary]] = .notFired := by
  native_decide

/- Internal list overlap also cannot rescue a kept but disjoint scalar. -/
example :
    evalAtLeastOneDateRangeOverlaps (.kept march)
      [plain [january, lateJanuary]] = .notFired := by
  native_decide

/- A filtered disjoint list operand does not taint a later unfiltered match. -/
example :
    evalAtLeastOneDateRangeOverlaps (.kept january)
      [filtered [march], plain [lateJanuary]] =
        .fired .value := by
  native_decide

/- Polarity comes from the list operand containing the first match. -/
example :
    evalAtLeastOneDateRangeOverlaps (.kept january)
      [plain [march], filtered [lateJanuary]] =
        .fired .omission := by
  native_decide

/- A later filtered match is irrelevant after an earlier unfiltered match. -/
example :
    evalAtLeastOneDateRangeOverlaps (.kept january)
      [plain [lateJanuary], filtered [january]] =
        .fired .value := by
  native_decide

/- A scalar with no matching list occurrence does not fire. -/
example :
    evalAtLeastOneDateRangeOverlaps (.kept january)
      [plain [lateFebruary, march]] = .notFired := by
  native_decide

end A12Kernel.Conformance.DateRangeOverlapOperators
