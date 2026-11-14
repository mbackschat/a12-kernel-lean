module

public import A12Kernel.Elaboration.FullDateFirstFilledComputation
public meta import A12Kernel.Elaboration.FullDateFirstFilledComputation
public import A12Kernel.Elaboration.FullDateInput
public meta import A12Kernel.Elaboration.FullDateInput
public import A12Kernel.Elaboration.OmittingDateInput
public meta import A12Kernel.Elaboration.OmittingDateInput

@[expose] public section

/-! # Exact-address repeatable component-omitting Date `FirstFilledValue` locks -/

namespace A12Kernel.Conformance.DateFragmentFirstFilledComputationRows

open A12Kernel

private def fragmentField (id : FieldId) (name : String)
    (groupPath : GroupPath) (scope : List RepeatableLevel)
    (format : String := "MM") : FlatFieldDecl := {
  id, name, groupPath, repeatableScope := scope
  policy := { kind := .temporal .date (TemporalComponents.ofFormat format) }
  temporalTargetPolicy := some { format }
}

private def source := fragmentField 1 "Month"
  ["Projects", "Choices"] [10, 20]
private def target := fragmentField 2 "SelectedMonth"
  ["Projects", "Tasks"] [10, 30]
private def yearSource := fragmentField 3 "Year"
  ["Projects", "Choices"] [10, 20] "yyyy"
private def yearTarget := fragmentField 4 "SelectedYear"
  ["Projects", "Tasks"] [10, 30] "yyyy"
private def yearMonthSource := fragmentField 5 "YearMonth"
  ["Projects", "Choices"] [10, 20] "yyyy-MM"
private def yearMonthTarget := fragmentField 6 "SelectedYearMonth"
  ["Projects", "Tasks"] [10, 30] "yyyy-MM"
private def monthDaySource := fragmentField 7 "MonthDay"
  ["Projects", "Choices"] [10, 20] "MM-dd"
private def monthDayTarget := fragmentField 8 "SelectedMonthDay"
  ["Projects", "Tasks"] [10, 30] "MM-dd"
private def fixedTarget := fragmentField 9 "FixedMonth" ["Summary"] []
private def unrelated := fragmentField 10 "UnrelatedMonth" ["Summary"] []

private def fullDateTarget : FlatFieldDecl := {
  id := 11
  name := "FullDate"
  groupPath := ["Projects", "Tasks"]
  repeatableScope := [10, 30]
  policy := { kind := .temporal .date TemporalComponents.fullDate }
  temporalTargetPolicy := some { format := "yyyy-MM-dd" }
}

private def model : FlatModel := {
  fields := [source, target, yearSource, yearTarget, yearMonthSource,
    yearMonthTarget, monthDaySource, monthDayTarget, fixedTarget, unrelated,
    fullDateTarget]
  timeZoneId := "UTC"
  repeatableGroups := [
    { level := 10, path := ["Projects"], repeatability := some 3 },
    { level := 20, path := ["Projects", "Choices"], repeatability := some 2,
      indexField := some source.id },
    { level := 30, path := ["Projects", "Tasks"], repeatability := some 2 }]
}

private def siblingStar (field : String) : SurfaceStarFieldPath := {
  base := .relative 1
  groups := [{ name := "Choices", starred := true }]
  field
}

private def targetStar : SurfaceStarFieldPath := {
  base := .relative 1
  groups := [{ name := "Tasks", starred := true }]
  field := target.name
}

private def operation? :
    Option (CheckedFullDateFirstFilledComputation model) :=
  (checkFullDateFirstFilledComputation model
    ["Projects", "Tasks"] target.id (.star (siblingStar source.name))).toOption

private def elabError? (checked : Except
    FullDateFirstFilledComputationElabError
    (CheckedFullDateFirstFilledComputation model)) :=
  match checked with
  | .error cause => some cause
  | .ok _ => none

/- A repeatable target admits the four fragment controls exercised here over a sibling star and separates carrier identity and self-reference. A fixed target takes the fixed shape, where this relative sibling star from an unrelated group lands on the model root and names no root group there, and one step further climbs past it (kernel 31.3.1, KF679). -/
example : operation?.isSome = true ∧
    (checkFullDateFirstFilledComputation model
      ["Projects", "Tasks"] yearTarget.id
      (.star (siblingStar yearSource.name))).toOption.isSome = true ∧
    (checkFullDateFirstFilledComputation model
      ["Projects", "Tasks"] yearMonthTarget.id
      (.star (siblingStar yearMonthSource.name))).toOption.isSome = true ∧
    (checkFullDateFirstFilledComputation model
      ["Projects", "Tasks"] monthDayTarget.id
      (.star (siblingStar monthDaySource.name))).toOption.isSome = true ∧
    elabError? (checkFullDateFirstFilledComputation model
      ["Projects", "Tasks"] target.id
      (.star (siblingStar yearSource.name))) =
        some (.shape (.sourceCarrier yearSource.path)) ∧
    elabError? (checkFullDateFirstFilledComputation model
      ["Projects", "Tasks"] fullDateTarget.id
      (.star (siblingStar source.name))) =
        some (.shape (.sourceCarrier source.path)) ∧
    elabError? (checkFullDateFirstFilledComputation model
      ["Summary"] fixedTarget.id (.star (siblingStar source.name))) =
        some (.shape (.site (.source (.resolve (.unknownRootGroup
          { base := .relative 1, groups := ["Choices"], field := source.name }))))) ∧
    elabError? (checkFullDateFirstFilledComputation model
      ["Summary"] fixedTarget.id (.star ({ siblingStar source.name with base := .relative 2 }))) =
        some (.shape (.site (.source (.resolve (.aboveRoot 2))))) ∧
    elabError? (checkFullDateFirstFilledComputation model
      ["Projects", "Tasks"] target.id (.star targetStar)) =
        some (.shape (.site (.starPlacement (.targetSelfReference target.id)))) := by
  native_decide

private def prepared :
    PreparedFlatStringContext model builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler model).toOption.get (by native_decide)

private def fragmentRaw (text : String) : RawCell :=
  match certifyOmittingDateInputField source with
  | .ok checked =>
      match checked.classifyStoredForModel .utc model.baseYear text with
      | .admitted value =>
          match (value.earliestCivil? model.baseYearOrDefault).bind
              ModelZone.ConcreteProfile.utc.resolveStoredDate? with
          | some date => .parsed (.temporal (.date date))
          | none => .rejected .dateFormat
      | .rejected cause => .rejected cause
      | .presentEmpty => .presentEmpty
  | .error _ => .rejected .dateFormat

private def rows : List RowAddr := [
  { group := 10, path := [1] }, { group := 10, path := [2] },
  { group := 10, path := [3] },
  { group := 20, path := [1, 1] }, { group := 20, path := [1, 2] },
  { group := 20, path := [2, 1] }, { group := 20, path := [2, 2] },
  { group := 30, path := [2, 2] }, { group := 30, path := [1, 1] },
  { group := 30, path := [3, 1] }, { group := 30, path := [2, 1] },
  { group := 30, path := [1, 2] }]

private def cell (field : FieldId) (path : List Nat) (stored : String)
    (raw : RawCell) : ClassifiedCellInput := {
  address := { field, path }, stored, raw
}

private def address (field : FieldId) (path : List Nat) : CellAddr :=
  { field, path }

private def documentWithRows? (selectedRows : List RowAddr)
    (cells : List ClassifiedCellInput) :
    Option (CheckedDocument model) :=
  (checkDocument prepared "en_US" {
    instantiatedRows := selectedRows, cells }).toOption

private def document? (cells : List ClassifiedCellInput) :
    Option (CheckedDocument model) :=
  documentWithRows? rows cells

private def input? : Option (CheckedDocument model) := document? [
  cell source.id [1, 2] "06" (fragmentRaw "06"),
  cell source.id [2, 1] "XX" (.rejected .malformed),
  cell source.id [2, 2] "07" (fragmentRaw "07"),
  cell target.id [1, 1] "06" (fragmentRaw "06"),
  cell target.id [1, 2] "05" (fragmentRaw "05"),
  cell target.id [2, 1] "05" (fragmentRaw "05"),
  cell target.id [3, 1] "05" (fragmentRaw "05")]

/- Physical target encounter order is preserved, each row scans only its enclosing sibling extent, and the component-omitting target renders the selected Date. -/
example : (do
    let operation ← operation?
    let input ← input?
    let outcomes ← operation.execute input |>.toOption
    pure (outcomes.map fun entry => (entry.targetField, entry.outcome))) = some [
      (address target.id [2, 2], .poison .malformed),
      (address target.id [1, 1], .accepted ⟨"06", by decide⟩),
      (address target.id [3, 1], .noValue),
      (address target.id [2, 1], .poison .malformed),
      (address target.id [1, 2], .accepted ⟨"06", by decide⟩)] := by
  native_decide

example : (do
    let operation ← operation?
    let input ← documentWithRows? [] []
    operation.execute input |>.toOption) = some [] := by
  native_decide

private structure ResultApplicationSummary where
  values : List (CellAddr × String)
  changes : List (CellAddr × String)
  errors : List (CellAddr × String)
  cleared : List CellAddr
  residual : List FormalCause
  row11 : FullDateTargetState
  row12 : FullDateTargetState
  row21 : FullDateTargetState
  row22 : FullDateTargetState
  row31 : FullDateTargetState
  unrelatedState : FullDateTargetState
  deriving Repr, DecidableEq

private def resultApplicationSummary? : Option ResultApplicationSummary := do
  let operation ← operation?
  let input ← input?
  let destination ← document? [
    cell target.id [1, 1] "04" (fragmentRaw "04"),
    cell target.id [1, 2] "04" (fragmentRaw "04"),
    cell target.id [2, 1] "04" (fragmentRaw "04"),
    cell unrelated.id [] "03" (fragmentRaw "03")]
  let result ← operation.executeResult input [.malformed] |>.toOption
  let applied ← result.applyToChecked destination |>.toOption
  pure {
    values := result.fullDate.withoutErrors.map fun item =>
      (item.targetField, item.value.text)
    changes := result.fullDate.withChanges.map fun item =>
      (item.targetField, item.value.text)
    errors := result.fullDate.withErrors.map fun item =>
      (item.targetField, item.attempted.text)
    cleared := result.fullDate.cleared
    residual := result.fullDate.formalErrorsInOperands
    row11 := applied (address target.id [1, 1])
    row12 := applied (address target.id [1, 2])
    row21 := applied (address target.id [2, 1])
    row22 := applied (address target.id [2, 2])
    row31 := applied (address target.id [3, 1])
    unrelatedState := applied (address unrelated.id [])
  }

/- Exact source classification keeps the source-identical token inert, applies the changed sibling, and retains clears only for source-filled targets in a separate destination. -/
example : resultApplicationSummary? = some {
    values := [
      (address target.id [1, 1], "06"),
      (address target.id [1, 2], "06")]
    changes := [(address target.id [1, 2], "06")]
    errors := []
    cleared := [address target.id [3, 1], address target.id [2, 1]]
    residual := [.malformed]
    row11 := .presentValue ⟨"04", by decide⟩
    row12 := .presentValue ⟨"06", by decide⟩
    row21 := .presentEmpty
    row22 := .absent
    row31 := .presentEmpty
    unrelatedState := .presentValue ⟨"03", by decide⟩
  } := by
  native_decide

private def formalFinding (path : List Nat)
    (cause : FormalCause) : ComputationFormalInputFinding := {
  address := address source.id path
  cause
}

private structure FormalInputSummary where
  planOperands : List FieldId
  planTargets : List FieldId
  findingsExact : Bool
  values : List (CellAddr × String)
  changes : List (CellAddr × String)
  errorsEmpty : Bool
  cleared : List CellAddr
  deriving Repr, DecidableEq

private def formalInputSummary? : Option FormalInputSummary := do
  let operation ← operation?
  let plan ← operation.formalInputPlan.toOption
  let input ← documentWithRows? [
      { group := 10, path := [1] }, { group := 10, path := [2] },
      { group := 20, path := [1, 1] },
      { group := 20, path := [2, 1] },
      { group := 20, path := [2, 2] },
      { group := 30, path := [1, 1] },
      { group := 30, path := [2, 1] }] [
    cell source.id [1, 1] "06" (fragmentRaw "06"),
    cell source.id [2, 1] "07" (fragmentRaw "07"),
    cell source.id [2, 2] "07" (fragmentRaw "07"),
    cell target.id [1, 1] "05" (fragmentRaw "05"),
    cell target.id [2, 1] "05" (fragmentRaw "05")]
  let result ← operation.executeResultWithFormalInputs input |>.toOption
  let findings := result.fullDate.formalErrorsInOperands
  pure {
    planOperands := plan.operandFields
    planTargets := plan.computedFields
    findingsExact := findings.length == 2 &&
      findings.contains (formalFinding [2, 1] .duplicateIndex) &&
      findings.contains (formalFinding [2, 2] .duplicateIndex)
    values := result.fullDate.withoutErrors.map fun item =>
      (item.targetField, item.value.text)
    changes := result.fullDate.withChanges.map fun item =>
      (item.targetField, item.value.text)
    errorsEmpty := result.fullDate.withErrors.isEmpty
    cleared := result.fullDate.cleared
  }

/- Selected component-omitting Date index preparation keeps the rendered clean value while duplicate keys remain eager findings and poison only the reached parent-local scan. -/
example : formalInputSummary? = some {
    planOperands := [source.id, target.id, yearTarget.id, yearMonthTarget.id, monthDayTarget.id, fullDateTarget.id]
    planTargets := [target.id]
    findingsExact := true
    values := [(address target.id [1, 1], "06")]
    changes := [(address target.id [1, 1], "06")]
    errorsEmpty := true
    cleared := [address target.id [2, 1]]
  } := by
  native_decide

end A12Kernel.Conformance.DateFragmentFirstFilledComputationRows
