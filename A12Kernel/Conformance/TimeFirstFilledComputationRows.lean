module

public import A12Kernel.Elaboration.TimeFirstFilledComputation
public meta import A12Kernel.Elaboration.TimeFirstFilledComputation

@[expose] public section

/-! # Exact-address repeatable Time `FirstFilledValue` locks -/

namespace A12Kernel.Conformance.TimeFirstFilledComputationRows

open A12Kernel

private def timeField (id : FieldId) (name : String)
    (groupPath : GroupPath) (scope : List RepeatableLevel)
    (format : String := "HH:mm:ss") : FlatFieldDecl := {
  id, name, groupPath, repeatableScope := scope
  policy := { kind := .temporal .time TemporalComponents.time }
  temporalTargetPolicy := some { format }
}

private def source := timeField 1 "Clock" ["Projects", "Choices"] [10, 20]
private def dateTimeSource : FlatFieldDecl := {
  id := 2, name := "Stamp", groupPath := ["Projects", "Choices"]
  repeatableScope := [10, 20]
  policy := { kind := .temporal .dateTime TemporalComponents.now }
  temporalTargetPolicy := some { format := "yyyy-MM-dd'T'HH:mm:ss" }
}
private def target := timeField 3 "SelectedClock" ["Projects", "Tasks"] [10, 30]
private def wrongFormatTarget := timeField 4 "WrongClock"
  ["Projects", "Tasks"] [10, 30] "yyyy-MM-dd"
private def fixedTarget := timeField 5 "FixedClock" ["Summary"] []
private def unrelated := timeField 6 "UnrelatedClock" ["Summary"] []

/-- A **DATE**-declared repeatable target at the complete-clock format and component set. The Kernel
admits a clock computation into it exactly as into the TIME-declared target beside it, from the
target's own declaring group and from the root alike
([checkpoint](../../docs/sources/repeatable-temporal-computation-probes.md#src-temporal-computed-target-gate-reads-format-not-kind)). -/
private def clockShapedDateTarget : FlatFieldDecl :=
  { id := 7, name := "SelectedDateShaped", groupPath := ["Projects", "Tasks"]
    repeatableScope := [10, 30]
    policy := { kind := .temporal .date TemporalComponents.time }
    temporalTargetPolicy := some { format := "HH:mm:ss" } }

private def model : FlatModel := {
  fields := [source, dateTimeSource, target, wrongFormatTarget, fixedTarget,
    unrelated, clockShapedDateTarget]
  repeatableGroups := [
    { level := 10, path := ["Projects"], repeatability := some 4 },
    { level := 20, path := ["Projects", "Choices"], repeatability := some 3,
      indexField := some source.id },
    { level := 30, path := ["Projects", "Tasks"], repeatability := some 3 }]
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
    Option (CheckedTimeFirstFilledComputation model) :=
  (checkTimeFirstFilledComputation model
    ["Projects", "Tasks"] target.id (.star (siblingStar source.name))).toOption

private def elabError? (checked : Except
    TimeFirstFilledComputationElabError
    (CheckedTimeFirstFilledComputation model)) :=
  match checked with
  | .error cause => some cause
  | .ok _ => none

/- A repeatable whole-second Time target admits one sibling Time star and rejects a target read through the reopened axis; a date-format target fails its carrier. A fixed target takes the fixed shape, where this relative sibling star from an unrelated group lands on the model root and names no root group there, and one step further climbs past it (kernel 31.3.1, KF679). -/
example : operation?.isSome = true ∧
    elabError? (checkTimeFirstFilledComputation model
      ["Projects", "Tasks"] target.id
      (.star (siblingStar dateTimeSource.name))) =
        some (.shape (.sourceCarrier dateTimeSource.path)) ∧
    elabError? (checkTimeFirstFilledComputation model
      ["Projects", "Tasks"] wrongFormatTarget.id
      (.star (siblingStar source.name))) =
        some (.shape (.targetCarrier wrongFormatTarget.path)) ∧
    elabError? (checkTimeFirstFilledComputation model
      ["Summary"] fixedTarget.id (.star (siblingStar source.name))) =
        some (.shape (.site (.source (.resolve (.unknownRootGroup
          { base := .relative 1, groups := ["Choices"], field := source.name }))))) ∧
    elabError? (checkTimeFirstFilledComputation model
      ["Summary"] fixedTarget.id (.star ({ siblingStar source.name with base := .relative 2 }))) =
        some (.shape (.site (.source (.resolve (.aboveRoot 2))))) ∧
    elabError? (checkTimeFirstFilledComputation model
      ["Projects", "Tasks"] target.id (.star targetStar)) =
        some (.shape (.site (.starPlacement (.targetSelfReference target.id)))) := by
  native_decide

private def prepared :
    PreparedFlatStringContext model builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler model).toOption.get (by native_decide)

private def clock (hour minute second : Nat)
    (valid : hour < 24 ∧ minute < 60 ∧ second < 60) : TimeOfDay :=
  ⟨hour, minute, second, valid⟩

private def timeValue (epochMillis : Int) (value : TimeOfDay) : RawCell :=
  .parsed (.temporal (.time { epochMillis } value))

private def selectedClock := clock 10 11 12 (by decide)
private def laterClock := clock 13 14 15 (by decide)
private def seedClock := clock 12 34 56 (by decide)
private def unrelatedClock := clock 6 0 0 (by decide)

private def rows : List RowAddr := [
  { group := 10, path := [1] }, { group := 10, path := [2] },
  { group := 10, path := [3] }, { group := 10, path := [4] },
  { group := 20, path := [1, 1] }, { group := 20, path := [1, 2] },
  { group := 20, path := [2, 1] }, { group := 20, path := [4, 1] },
  { group := 20, path := [4, 2] },
  { group := 30, path := [1, 1] }, { group := 30, path := [1, 2] },
  { group := 30, path := [2, 1] }, { group := 30, path := [3, 1] },
  { group := 30, path := [4, 1] }]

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
  cell source.id [1, 2] "01:02:03" (timeValue 0 selectedClock),
  cell source.id [2, 1] "13:14:15" (timeValue 47655000 laterClock),
  cell source.id [4, 1] "bad" (.rejected .dateFormat),
  cell source.id [4, 2] "16:17:18"
    (timeValue 58638000 (clock 16 17 18 (by decide))),
  cell target.id [1, 1] "10:11:12" (timeValue 36672000 selectedClock),
  cell target.id [1, 2] "12:34:56" (timeValue 45296000 seedClock),
  cell target.id [3, 1] "12:34:56" (timeValue 45296000 seedClock),
  cell target.id [4, 1] "12:34:56" (timeValue 45296000 seedClock)]

private def stored (text : String) (nonempty : text ≠ "" := by decide) :
    StoredTime := { text, nonempty }

/- Every physical target row scans only its enclosing project's sibling extent. The selected parsed clock, not stored text or transport instant, reaches target rendering. -/
example : (do
    let operation ← operation?
    let input ← input?
    let outcomes ← operation.execute input |>.toOption
    pure (outcomes.map fun entry => (entry.targetField, entry.outcome))) = some [
      (address target.id [1, 1], .accepted (stored "10:11:12")),
      (address target.id [1, 2], .accepted (stored "10:11:12")),
      (address target.id [2, 1], .accepted (stored "13:14:15")),
      (address target.id [3, 1], .noValue),
      (address target.id [4, 1], .poison .dateFormat)] := by
  native_decide

private structure ResultApplicationSummary where
  values : List (CellAddr × String)
  changes : List (CellAddr × String)
  cleared : List CellAddr
  residual : List FormalCause
  noError : Bool
  row11 : TimeTargetState
  row12 : TimeTargetState
  row21 : TimeTargetState
  row31 : TimeTargetState
  row41 : TimeTargetState
  unrelatedState : TimeTargetState
  deriving Repr, DecidableEq

private def resultApplicationSummary? : Option ResultApplicationSummary := do
  let operation ← operation?
  let input ← input?
  let destination ← document? [
    cell target.id [1, 1] "07:00:00"
      (timeValue 25200000 (clock 7 0 0 (by decide))),
    cell unrelated.id [] "06:00:00"
      (timeValue 21600000 unrelatedClock)]
  let result ← operation.executeResult input [.dateFormat] |>.toOption
  let applied ← result.applyToChecked destination |>.toOption
  pure {
    values := result.time.withoutErrors.map fun item =>
      (item.targetField, item.value.text)
    changes := result.time.withChanges.map fun item =>
      (item.targetField, item.value.text)
    cleared := result.time.cleared
    residual := result.time.formalErrorsInOperands
    noError := result.time.noErrorOccurred
    row11 := applied (address target.id [1, 1])
    row12 := applied (address target.id [1, 2])
    row21 := applied (address target.id [2, 1])
    row31 := applied (address target.id [3, 1])
    row41 := applied (address target.id [4, 1])
    unrelatedState := applied (address unrelated.id [])
  }

/- Accepted values are retained, source-identical input produces no changed action, and clean exhaustion or poison clears only source-filled exact targets in a separate destination. -/
example : resultApplicationSummary? = some {
    values := [
      (address target.id [1, 1], "10:11:12"),
      (address target.id [1, 2], "10:11:12"),
      (address target.id [2, 1], "13:14:15")]
    changes := [
      (address target.id [1, 2], "10:11:12"),
      (address target.id [2, 1], "13:14:15")]
    cleared := [address target.id [3, 1], address target.id [4, 1]]
    residual := [.dateFormat]
    noError := false
    row11 := .presentValue (stored "07:00:00")
    row12 := .presentValue (stored "10:11:12")
    row21 := .presentValue (stored "13:14:15")
    row31 := .presentEmpty
    row41 := .presentEmpty
    unrelatedState := .presentValue (stored "06:00:00")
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
    cell source.id [1, 1] "UNRENDERED-CLOCK"
      (timeValue 86400000 selectedClock),
    cell source.id [2, 1] "DUPLICATE-STORED-KEY"
      (timeValue 172800000 laterClock),
    cell source.id [2, 2] "DUPLICATE-STORED-KEY"
      (timeValue 259200000 (clock 16 17 18 (by decide))),
    cell target.id [1, 1] "12:34:56" (timeValue 45296000 seedClock),
    cell target.id [2, 1] "12:34:56" (timeValue 45296000 seedClock)]
  let result ← operation.executeResultWithFormalInputs input |>.toOption
  let findings := result.time.formalErrorsInOperands
  pure {
    planOperands := plan.operandFields
    planTargets := plan.computedFields
    findingsExact := findings.length == 2 &&
      findings.contains (formalFinding [2, 1] .duplicateIndex) &&
      findings.contains (formalFinding [2, 2] .duplicateIndex)
    values := result.time.withoutErrors.map fun item =>
      (item.targetField, item.value.text)
    changes := result.time.withChanges.map fun item =>
      (item.targetField, item.value.text)
    errorsEmpty := result.time.withErrors.isEmpty
    cleared := result.time.cleared
  }

/- Selected Time-index preparation compares stored identity, while a clean computation selects clock identity, discards the transport instant, and renders through the target. Duplicate keys poison only their reached parent-local scan. -/
example : formalInputSummary? = some {
    planOperands := [source.id, target.id, wrongFormatTarget.id, clockShapedDateTarget.id]
    planTargets := [target.id]
    findingsExact := true
    values := [(address target.id [1, 1], "10:11:12")]
    changes := [(address target.id [1, 1], "10:11:12")]
    errorsEmpty := true
    cleared := [address target.id [2, 1]]
  } := by
  native_decide


/- **The addressed target gate reads the format, not the kind**, and the wrong-format sibling shows
   it still gates: a DATE-declared repeatable target at the complete clock is admitted, while the
   TIME-declared `yyyy-MM-dd` one beside it is refused. Dropping the kind test widened this carrier
   by the cross-kind cell and by nothing else. -/
example :
    ((checkTimeFirstFilledComputation model ["Projects", "Tasks"]
        clockShapedDateTarget.id (.star (siblingStar source.name))).toOption.isSome,
      (checkTimeFirstFilledComputation model ["Projects", "Tasks"]
        wrongFormatTarget.id (.star (siblingStar source.name))).toOption.isSome) =
    (true, false) := by
  native_decide

end A12Kernel.Conformance.TimeFirstFilledComputationRows
