module

public import A12Kernel.Elaboration.ValidationRule
public meta import A12Kernel.Elaboration.ValidationRule

@[expose] public section

/-! # Iterated unconfigured yearless DateRange condition locks

These cases exercise the DateRange condition carriers whose **value domain** is a retained yearless
label rather than a resolved date, read at the rule's own row. The model declares no Base Year, so
nothing completes a label into a range.

Their static verdicts are the Kernel rows in the yearless-locus checkpoint. The locus rule reaches
these carriers unchanged, and the separate refusal of a yearless endpoint against a complete date
literal fires from inside the repeated group too, which is what keeps the two gates distinguishable.
-/

namespace A12Kernel.Conformance.IteratedYearlessDateRangeCondition

open A12Kernel

/-! ## An unconfigured yearless endpoint pair at the iterating row -/

private def path (groups : List String) (field : String) : SurfaceFieldPath :=
  { base := .absolute, groups, field }

private def yearlessRange (id : FieldId) (groupPath : GroupPath)
    (name : String) (scope : List RepeatableLevel := []) : FlatFieldDecl := {
  id, groupPath, name, repeatableScope := scope
  policy := { kind := .dateRange }
  dateRangePolicy := some { format := "MM", separator := "/" }
}

private def rowMonths := yearlessRange 9 ["Form", "Rows"] "RowMonths" [10]
private def scalarMonths := yearlessRange 10 ["Form"] "ScalarMonths"
private def otherMonths : FlatFieldDecl := {
  yearlessRange 11 ["Form"] "OtherMonths" with
  dateRangePolicy := some { format := "MM-dd", separator := "/" }
}

/-- No Base Year, so a yearless declaration stays a retained label pair rather than being
completed into an exact range. -/
private def yearlessModel : FlatModel := {
  fields := [rowMonths, scalarMonths, otherMonths]
  repeatableGroups := [
    { level := 10, path := ["Form", "Rows"], repeatability := some 5 }]
  timeZoneId := "UTC"
}

private def yearlessPair? (rowGroup : GroupPath)
    (left : SurfaceFieldPath) (leftBound : DateRangeBound)
    (right : SurfaceFieldPath) (rightBound : DateRangeBound)
    (comparison : TemporalComparisonOp := .equal) :
    Except ValidationConditionAssemblyError
      (CheckedValidationCondition yearlessModel) :=
  CheckedValidationCondition.fromIteratedDateRangeBoundPair yearlessModel
    rowGroup left leftBound right rightBound comparison

private def rowMonthsPath := path ["Form", "Rows"] "RowMonths"
private def scalarMonthsPath := path ["Form"] "ScalarMonths"

/- An unconfigured yearless endpoint reaches the same locus rule as an exact one: admitted from
inside the repeated group, refused from outside it. The pair lands in the yearless domain because
the exact owner refuses the policy, which is the same preference order the scalar carrier uses. -/
example :
    (yearlessPair? ["Form", "Rows"] rowMonthsPath .start scalarMonthsPath
        .start).isOk = true ∧
      (yearlessPair? ["Form", "Rows"] rowMonthsPath .finish scalarMonthsPath
        .finish .before).isOk = true ∧
      (match yearlessPair? ["Form"] rowMonthsPath .start scalarMonthsPath
          .start with
        | .error (.fieldReference (.repeatableReference path)) =>
            path == rowMonths.path
        | _ => false) = true := by
  native_decide

private def yearlessCell (field : FieldId) (path : List Nat)
    (stored : String) : ClassifiedCellInput := {
  address := { field, path }
  stored
  raw :=
    match yearlessModel.lookupUniqueId field with
    | .ok declaration =>
        match declaration.toDateRangeDeclarationPolicy? with
        | some policy =>
            (classifyStoredDateRangeForModel yearlessModel.timeZoneId
              yearlessModel.baseYear policy stored).toOption.getD .empty
        | none => .empty
    | .error _ => .empty
}

private def yearlessRowVerdicts? (leftBound rightBound : DateRangeBound)
    (data : DocumentData) : Option (List (Env × Verdict)) := do
  let checked ← (yearlessPair? ["Form", "Rows"] rowMonthsPath leftBound
    scalarMonthsPath rightBound).toOption
  let rule ← (assembleResolvedValidationRule yearlessModel checked rowMonths.id
    "iteratedYearlessPair" .error { parts := [] }).toOption
  let prepared ← (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler yearlessModel).toOption
  let document ← (checkDocument prepared "en_US" data).toOption
  let outcomes ← (rule.evalOrdinaryRepeatableFull document).toOption
  pure (outcomes.map fun entry => (entry.1, entry.2.verdict))

private def yearlessData : DocumentData := {
  instantiatedRows := [{ group := 10, path := [1] }, { group := 10, path := [2] }]
  cells := [
    yearlessCell scalarMonths.id [] "06/09",
    yearlessCell rowMonths.id [1] "06/09",
    yearlessCell rowMonths.id [2] "07/09"]
}

/- Each row compares its own retained labels: the matching start label fires and the differing one
does not, with the label completion by authored position supplied by the shared yearless owner. -/
example :
    yearlessRowVerdicts? .start .start yearlessData =
      some [([(10, 1)], .fired .value), ([(10, 2)], .notFired), ([(10, 3)], .notFired), ([(10, 4)], .notFired), ([(10, 5)], .notFired)] ∧
    yearlessRowVerdicts? .finish .finish yearlessData =
      some [([(10, 1)], .fired .value), ([(10, 2)], .fired .value), ([(10, 3)], .notFired), ([(10, 4)], .notFired), ([(10, 5)], .notFired)] := by
  native_decide

/-! ## The unconfigured yearless overlap at the iterating row -/

private def yearlessOperand (groups : List String) (field : String) :
    SurfaceFieldEntityOperand :=
  .field { base := .absolute, groups, field }

private def yearlessOverlap? (rowGroup : GroupPath)
    (first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand) :
    Except ValidationConditionAssemblyError
      (CheckedValidationCondition yearlessModel) :=
  CheckedValidationCondition.fromIteratedYearlessDateRangeOverlap yearlessModel
    rowGroup { first, rest }

private def bareMonths := yearlessOperand ["Form", "Rows"] "RowMonths"
private def scalarMonthsOperand := yearlessOperand ["Form"] "ScalarMonths"

/- The label-domain overlap reaches the same locus rule, in either slot, and keeps the shared
whole-list gates: a sole operand is refused for multiplicity and a repeated one for duplication. -/
example :
    (yearlessOverlap? ["Form", "Rows"] bareMonths [scalarMonthsOperand]).isOk =
        true ∧
      (yearlessOverlap? ["Form", "Rows"] scalarMonthsOperand [bareMonths]).isOk =
        true ∧
      (match yearlessOverlap? ["Form"] bareMonths [scalarMonthsOperand] with
        | .error (.fieldReference (.unboundOperandLevel path _)) =>
            path == rowMonths.path
        | _ => false) = true ∧
      (yearlessOverlap? ["Form", "Rows"] bareMonths []).isOk = false ∧
      (yearlessOverlap? ["Form", "Rows"] bareMonths [bareMonths]).isOk =
        false := by
  native_decide

private def yearlessOverlapRowVerdicts?
    (first : SurfaceFieldEntityOperand) (rest : List SurfaceFieldEntityOperand)
    (data : DocumentData) : Option (List (Env × Verdict)) := do
  let checked ← (yearlessOverlap? ["Form", "Rows"] first rest).toOption
  let rule ← (assembleResolvedValidationRule yearlessModel checked rowMonths.id
    "iteratedYearlessOverlap" .error { parts := [] }).toOption
  let prepared ← (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler yearlessModel).toOption
  let document ← (checkDocument prepared "en_US" data).toOption
  let outcomes ← (rule.evalOrdinaryRepeatableFull document).toOption
  pure (outcomes.map fun entry => (entry.1, entry.2.verdict))

/- Each row's own label pair is scanned against the scalar one: an overlapping row fires and a
disjoint row does not, with the month extents supplied by the shared yearless interval owner. -/
example :
    yearlessOverlapRowVerdicts? bareMonths [scalarMonthsOperand] {
      instantiatedRows := [
        { group := 10, path := [1] }, { group := 10, path := [2] }]
      cells := [
        yearlessCell scalarMonths.id [] "06/09",
        yearlessCell rowMonths.id [1] "08/11",
        yearlessCell rowMonths.id [2] "10/12"] } =
      some [([(10, 1)], .fired .value), ([(10, 2)], .notFired), ([(10, 3)], .notFired), ([(10, 4)], .notFired), ([(10, 5)], .notFired)] := by
  native_decide

/- A row with no stored label pair skips its slot, so the scan cannot fire on absence. -/
example :
    yearlessOverlapRowVerdicts? bareMonths [scalarMonthsOperand] {
      instantiatedRows := [{ group := 10, path := [1] }]
      cells := [yearlessCell scalarMonths.id [] "06/09"] } =
      some [([(10, 1)], .notFired), ([(10, 2)], .notFired), ([(10, 3)], .notFired), ([(10, 4)], .notFired), ([(10, 5)], .notFired)] := by
  native_decide

/-! ## The plural yearless overlap at the iterating row -/

private def yearlessPlural? (rowGroup : GroupPath)
    (scalar : SurfaceFieldEntityOperand)
    (first : SurfaceFieldEntityOperand)
    (rest : List SurfaceFieldEntityOperand := []) :
    Except ValidationConditionAssemblyError
      (CheckedValidationCondition yearlessModel) :=
  CheckedValidationCondition.fromIteratedYearlessDateRangePluralOverlap
    yearlessModel rowGroup { scalar, list := { first, rest } }

/- Either side may hold the operand the rule iterates, the all-scalar shape is admitted at a
non-iterating locus, and the same condition is refused as a repeatable reference from outside the
repeated group. -/
example :
    (yearlessPlural? ["Form", "Rows"] bareMonths scalarMonthsOperand).isOk =
        true ∧
      (yearlessPlural? ["Form", "Rows"] scalarMonthsOperand bareMonths).isOk =
        true ∧
      (yearlessPlural? ["Form"] scalarMonthsOperand
        (yearlessOperand ["Form"] "OtherMonths")).isOk = true ∧
      (match yearlessPlural? ["Form"] bareMonths scalarMonthsOperand with
        | .error (.fieldReference (.unboundOperandLevel path _)) =>
            path == rowMonths.path
        | _ => false) = true := by
  native_decide

/- The scalar side keeps the plural operator's own shape rule, so a starred or group scalar is
refused there while the list admits both. -/
example :
    (yearlessPlural? ["Form", "Rows"]
        (.star { base := .absolute
                 groups := [{ name := "Form" }, { name := "Rows", starred := true }]
                 field := "RowMonths" })
        scalarMonthsOperand).isOk = false ∧
      (yearlessPlural? ["Form", "Rows"] scalarMonthsOperand
        (.star { base := .absolute
                 groups := [{ name := "Form" },
                   { name := "Rows", starred := true }]
                 field := "RowMonths" })).isOk = true := by
  native_decide

private def yearlessPluralRowVerdicts? (scalar : SurfaceFieldEntityOperand)
    (first : SurfaceFieldEntityOperand) (data : DocumentData) :
    Option (List (Env × Verdict)) := do
  let checked ← (yearlessPlural? ["Form", "Rows"] scalar first).toOption
  let rule ← (assembleResolvedValidationRule yearlessModel checked rowMonths.id
    "iteratedYearlessPlural" .error { parts := [] }).toOption
  let prepared ← (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler yearlessModel).toOption
  let document ← (checkDocument prepared "en_US" data).toOption
  let outcomes ← (rule.evalOrdinaryRepeatableFull document).toOption
  pure (outcomes.map fun entry => (entry.1, entry.2.verdict))

/- The scalar-versus-list scan runs per row in the label domain: the overlapping row fires and the
disjoint row does not, and an unusable scalar terminates before the list is read. -/
example :
    yearlessPluralRowVerdicts? bareMonths scalarMonthsOperand {
      instantiatedRows := [
        { group := 10, path := [1] }, { group := 10, path := [2] }]
      cells := [
        yearlessCell scalarMonths.id [] "06/09",
        yearlessCell rowMonths.id [1] "08/11",
        yearlessCell rowMonths.id [2] "10/12"] } =
      some [([(10, 1)], .fired .value), ([(10, 2)], .notFired), ([(10, 3)], .notFired), ([(10, 4)], .notFired), ([(10, 5)], .notFired)] ∧
    yearlessPluralRowVerdicts? bareMonths scalarMonthsOperand {
      instantiatedRows := [{ group := 10, path := [1] }]
      cells := [yearlessCell scalarMonths.id [] "06/09"] } =
      some [([(10, 1)], .notFired), ([(10, 2)], .notFired), ([(10, 3)], .notFired), ([(10, 4)], .notFired), ([(10, 5)], .notFired)] := by
  native_decide

/-! ## A filter on a yearless overlap operand -/

private def yearlessFilterModel : FlatModel := { yearlessModel with
  fields := yearlessModel.fields ++ [
    { id := 12, groupPath := ["Form", "Rows"], name := "Guard", repeatableScope := [10]
      policy := { kind := .number { scale := 0, signed := true } } },
    { id := 13, groupPath := ["Form"], name := "Quantity"
      policy := { kind := .number { scale := 0, signed := true } } }] }

private def filteredMonths : SurfaceFieldEntityOperand :=
  .starHaving
    { base := .absolute, groups := [{ name := "Form" }, { name := "Rows", starred := true }]
      field := "RowMonths" }
    (.compareNumbers .equal
      { origin := .inner, field := path ["Form", "Rows"] "Guard" }
      { origin := .outer, field := path ["Form"] "Quantity" })

/- Both yearless overlap operators keep a filtered star's filter, so the rule holds a `Having` filter
   and skips under partial validation as every filtered rule does. -/
example :
    ((CheckedValidationCondition.fromIteratedYearlessDateRangeOverlap yearlessFilterModel ["Form"]
        { first := filteredMonths, rest := [scalarMonthsOperand] }).toOption.map
      (·.hasHaving)) = some true ∧
    ((CheckedValidationCondition.fromIteratedYearlessDateRangePluralOverlap yearlessFilterModel
        ["Form"] { scalar := scalarMonthsOperand, list := { first := filteredMonths, rest := [] } }
      ).toOption.map (·.hasHaving)) = some true := by
  native_decide

end A12Kernel.Conformance.IteratedYearlessDateRangeCondition
