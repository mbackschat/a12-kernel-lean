module

public import A12Kernel.Elaboration.AddressedDateFromDateTime
public meta import A12Kernel.Elaboration.AddressedDateFromDateTime
public import A12Kernel.Elaboration.FullDateComputationApplication
public meta import A12Kernel.Elaboration.FullDateComputationApplication

@[expose] public section

/-! # Repeatable `DateFromDateTime` locks

A DateTime source at the target scope or an enclosing scope computes one full-Date target per physically instantiated row. The cases retain both exact addresses, separate clean absence from row-local formal poison, and pin two-level enclosing-row correlation. -/

namespace A12Kernel.Conformance.AddressedDateFromDateTime

open A12Kernel

private def temporalField (id : FieldId) (name : String) (kind : TemporalKind)
    (components : TemporalComponents) (format : String) : FlatFieldDecl := {
  id, name, groupPath := ["Schedule", "Slots"], repeatableScope := [10]
  policy := { kind := .temporal kind components }
  temporalTargetPolicy := some { format, partialMode := .full }
}

private def source := temporalField 1 "SlotStamp" .dateTime TemporalComponents.now "yyyy-MM-dd'T'HH:mm:ss"
private def target := temporalField 2 "SlotDate" .date TemporalComponents.fullDate "yyyy-MM-dd"
private def rootTarget : FlatFieldDecl := {
  target with id := 3, name := "PlannedDate", groupPath := ["Schedule"], repeatableScope := [] }
private def outerSource : FlatFieldDecl := {
  source with id := 4, name := "ScheduleStamp", groupPath := ["Schedule"], repeatableScope := [] }
/-- A real declared group strictly below the target's own group, so the placement separator refuses
a genuine group rather than an invented path. -/
private def detailStamp : FlatFieldDecl := {
  source with id := 5, name := "DetailStamp", groupPath := ["Schedule", "Slots", "Detail"] }

private def model : FlatModel := {
  fields := [source, target, rootTarget, outerSource, detailStamp]
  timeZoneId := "Europe/Berlin"
  repeatableGroups := [{
    level := 10, path := ["Schedule", "Slots"], repeatability := some 5
  }]
}

private def prepared : PreparedFlatStringContext model builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler model).toOption.get (by native_decide)

private def bare (field : String) : SurfaceFieldPath :=
  { base := .relative 0, groups := [], field }

private def parent (field : String) : SurfaceFieldPath :=
  { base := .relative 1, groups := [], field }

private def operation? : Option (CheckedAddressedDateFromDateTime model) :=
  (checkAddressedDateFromDateTime model ["Schedule", "Slots"] target.id
    (bare "SlotStamp")).toOption

private def outerOperation? : Option (CheckedAddressedDateFromDateTime model) :=
  (checkAddressedDateFromDateTime model ["Schedule", "Slots"] target.id
    (parent "ScheduleStamp")).toOption

/-- The same root source and repeatable target, declared one group above the target instead of at it. -/
private def ancestorOperation? : Option (CheckedAddressedDateFromDateTime model) :=
  (checkAddressedDateFromDateTime model ["Schedule"] target.id
    (bare "ScheduleStamp")).toOption

private def momentAt (day hour minute : Nat) : Option TemporalValue := do
  let wall ← LocalDateTime.ofYmdHms? 2024 6 day hour minute 0
  let instant ← ModelZone.ConcreteProfile.europeBerlin.resolveLocal? wall
  pure (.dateTime instant wall.date.civil.parts wall.time)

private def sourceCell (row : Nat) (stored : String) (raw : RawCell) : ClassifiedCellInput :=
  { address := { field := source.id, path := [row] }, stored, raw }

private def outerCell (stored : String) (raw : RawCell) : ClassifiedCellInput :=
  { address := { field := outerSource.id, path := [] }, stored, raw }

private def input? (rowCount : Nat) (cells : List ClassifiedCellInput) :
    Option (CheckedDocument model) :=
  (checkDocument prepared "en_US" {
    instantiatedRows := (List.range rowCount).map fun i => { group := 10, path := [i + 1] }
    cells
  }).toOption

private def outcomes? (rowCount : Nat) (cells : List ClassifiedCellInput) :
    Option (List (CellAddr × CellAddr × FullDateTargetOutcome)) := do
  let operation ← operation?
  let input ← input? rowCount cells
  let outcomes ← (operation.execute input).toOption
  pure (outcomes.map fun entry => (entry.sourceField, entry.targetField, entry.outcome))

private def outerOutcomes? (rowCount : Nat) (cells : List ClassifiedCellInput) :
    Option (List (CellAddr × CellAddr × FullDateTargetOutcome)) := do
  let operation ← outerOperation?
  let input ← input? rowCount cells
  let outcomes ← (operation.execute input).toOption
  pure (outcomes.map fun entry => (entry.sourceField, entry.targetField, entry.outcome))

private def ancestorOutcomes? (rowCount : Nat) (cells : List ClassifiedCellInput) :
    Option (List (CellAddr × CellAddr × FullDateTargetOutcome)) := do
  let operation ← ancestorOperation?
  let input ← input? rowCount cells
  let outcomes ← (operation.execute input).toOption
  pure (outcomes.map fun entry => (entry.sourceField, entry.targetField, entry.outcome))

private def address (field : FieldId) (row : Nat) : CellAddr := { field, path := [row] }

private def accepted (text : String) (nonempty : text ≠ "" := by decide) : FullDateTargetOutcome := .accepted { text, nonempty }

private def dateAt (day : Nat) : Value :=
  match momentAt day 0 0 with
  | some (.dateTime instant parts _) =>
      .temporal (.date { instant, parts })
  | _ => .temporal (.date {
      instant := { epochMillis := 0 }
      parts := { year := 2024, month := 6, day }
    })

private def targetCell (row : Nat) (stored : String) (day : Nat) :
    ClassifiedCellInput := {
  address := address target.id row
  stored
  raw := .parsed (dateAt day)
}

private def rootTargetCell (stored : String) (day : Nat) :
    ClassifiedCellInput := {
  address := { field := rootTarget.id, path := [] }
  stored
  raw := .parsed (dateAt day)
}

private structure ResultApplicationSummary where
  values : List (CellAddr × String)
  changes : List (CellAddr × String)
  errors : List CellAddr
  cleared : List CellAddr
  residual : List FormalCause
  row1 : FullDateTargetState
  row2 : FullDateTargetState
  unrelated : FullDateTargetState
  deriving Repr, DecidableEq

private def resultApplicationSummary? (input destination : CheckedDocument model)
    (residualMessages : List FormalCause := []) :
    Option ResultApplicationSummary := do
  let operation ← operation?
  let result ← operation.executeResult input residualMessages |>.toOption
  let applied ← result.applyToChecked destination |>.toOption
  pure {
    values := result.fullDate.withoutErrors.map fun item =>
      (item.targetField, item.value.text)
    changes := result.fullDate.withChanges.map fun item =>
      (item.targetField, item.value.text)
    errors := result.fullDate.withErrors.map (·.targetField)
    cleared := result.fullDate.cleared
    residual := result.fullDate.formalErrorsInOperands
    row1 := applied (address target.id 1)
    row2 := applied (address target.id 2)
    unrelated := applied { field := rootTarget.id, path := [] }
  }

/- The same-scope operation is admitted. The scalar carrier is the measured missing-wildcard control. -/
example : operation?.isSome = true ∧
    (match elaborateDateFromDateTimeComputation model source.id rootTarget.id with
      | .error (.source (.source (.repeatableReference path))) => path == source.path
      | _ => false) = true := by
  native_decide

/- Two rows retain their own source and target keys and extract their own wall-label dates. -/
example :
    outcomes? 2 [
      sourceCell 1 "2024-06-15T00:30:00"
        (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide)))),
      sourceCell 2 "2024-06-16T13:45:00"
        (.parsed (.temporal (momentAt 16 13 45 |>.get (by native_decide))))
    ] = some [
      (address source.id 1, address target.id 1, accepted "2024-06-15"),
      (address source.id 2, address target.id 2, accepted "2024-06-16")
    ] := by
  native_decide

/- Clean absence and formal invalidity remain distinct row-local outcomes with exact source pointers. -/
example :
    outcomes? 3 [
      sourceCell 1 "2024-06-15T00:30:00"
        (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide)))),
      sourceCell 3 "bad" (.rejected .dateFormat)
    ] = some [
      (address source.id 1, address target.id 1, accepted "2024-06-15"),
      (address source.id 2, address target.id 2, .noValue),
      (address source.id 3, address target.id 3, .poison .dateFormat)
    ] := by
  native_decide

example : outcomes? 0 [] = some [] := by
  native_decide

/- Exact row keys keep source-relative unchanged and changed actions distinct even when both rows share one target field ID. -/
example : (do
    let input ← input? 2 [
      sourceCell 1 "2024-06-15T00:30:00"
        (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide)))),
      sourceCell 2 "2024-06-16T13:45:00"
        (.parsed (.temporal (momentAt 16 13 45 |>.get (by native_decide)))),
      targetCell 1 "2024-06-15" 15,
      targetCell 2 "2024-06-01" 1]
    let destination ← input? 2 [
      targetCell 1 "2024-06-10" 10,
      targetCell 2 "2024-06-11" 11,
      rootTargetCell "2024-06-20" 20]
    resultApplicationSummary? input destination [.malformed]) = some {
      values := [
        (address target.id 1, "2024-06-15"),
        (address target.id 2, "2024-06-16")]
      changes := [(address target.id 2, "2024-06-16")]
      errors := []
      cleared := []
      residual := [.malformed]
      row1 := .presentValue ⟨"2024-06-10", by decide⟩
      row2 := .presentValue ⟨"2024-06-16", by decide⟩
      unrelated := .presentValue ⟨"2024-06-20", by decide⟩
    } := by
  native_decide

/- Row-local exhaustion and poison both become retained clears when their immutable source targets were filled, and they materialize exact absent destination states without claiming row topology. -/
example : (do
    let input ← input? 2 [
      sourceCell 2 "bad" (.rejected .dateFormat),
      targetCell 1 "2024-06-05" 5,
      targetCell 2 "2024-06-06" 6]
    let destination ← input? 2 [rootTargetCell "2024-06-20" 20]
    resultApplicationSummary? input destination) = some {
      values := []
      changes := []
      errors := []
      cleared := [address target.id 1, address target.id 2]
      residual := []
      row1 := .presentEmpty
      row2 := .presentEmpty
      unrelated := .presentValue ⟨"2024-06-20", by decide⟩
    } := by
  native_decide

/- A root source is read once at its own address and reaches every physical target row. -/
example :
    outerOperation?.isSome = true ∧
    outerOutcomes? 2 [
      outerCell "2024-06-15T00:30:00"
        (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide))))
    ] = some [
      ({ field := outerSource.id, path := [] }, address target.id 1, accepted "2024-06-15"),
      ({ field := outerSource.id, path := [] }, address target.id 2, accepted "2024-06-15")
    ] := by
  native_decide

/- Placement is containment, not group equality: an ancestor declaring group admits the repeatable target, a declared group strictly below it does not, and an unrepresentable declaring group is refused before containment can vacuously admit everything. -/
example :
    ancestorOperation?.isSome = true ∧
    (match checkAddressedDateFromDateTime
        model ["Schedule", "Slots", "Detail"] target.id (bare "DetailStamp") with
      | .error (.targetOutsideDeclaringGroup path declaringGroup) =>
          path == target.path && declaringGroup == ["Schedule", "Slots", "Detail"]
      | _ => false) = true ∧
    (match checkAddressedDateFromDateTime model [] target.id (bare "SlotStamp") with
      | .error (.targetLookup (.invalidRuleGroup group)) => group == []
      | _ => false) = true ∧
    (match checkAddressedDateFromDateTime model ["Other"] target.id (bare "SlotStamp") with
      | .error (.targetOutsideDeclaringGroup path _) => path == target.path
      | _ => false) = true := by
  native_decide

/- A regression guard, not a measurement. Execution reads the target's own repeatable scope and the resolved source declaration, never the declaring group, so these two runs agree by construction; the example fails only if a future execute path starts consulting `declaringGroup`. The Kernel's own correlation invariance under an ancestor declaration is measured separately at the [declaring-group gate checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-computation-declaring-group-gate). -/
example : (do
    let ancestorDeclared ← ancestorOutcomes? 2 [
      outerCell "2024-06-15T00:30:00"
        (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide))))]
    let ownGroupDeclared ← outerOutcomes? 2 [
      outerCell "2024-06-15T00:30:00"
        (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide))))]
    pure (ancestorDeclared == ownGroupDeclared)) = some true := by
  native_decide

/- A formal root failure poisons every reached row while retaining the one root source address. -/
example :
    outerOutcomes? 2 [outerCell "bad" (.rejected .dateFormat)] = some [
      ({ field := outerSource.id, path := [] }, address target.id 1, .poison .dateFormat),
      ({ field := outerSource.id, path := [] }, address target.id 2, .poison .dateFormat)
    ] := by
  native_decide

private def nestedSource : FlatFieldDecl := {
  source with id := 11, name := "MilestoneStamp", groupPath := ["Project", "Milestones"], repeatableScope := [10] }

private def nestedTarget : FlatFieldDecl := {
  target with id := 12, name := "TaskDate", groupPath := ["Project", "Milestones", "Tasks"], repeatableScope := [10, 20] }

private def nestedModel : FlatModel := {
  fields := [nestedSource, nestedTarget]
  timeZoneId := "Europe/Berlin"
  repeatableGroups := [
    { level := 10, path := ["Project", "Milestones"], repeatability := some 5 },
    { level := 20, path := ["Project", "Milestones", "Tasks"],
      repeatability := some 5 }]
}

private def nestedPrepared :
    PreparedFlatStringContext nestedModel builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler nestedModel).toOption.get (by native_decide)

private def nestedOperation? : Option (CheckedAddressedDateFromDateTime nestedModel) :=
  (checkAddressedDateFromDateTime nestedModel ["Project", "Milestones", "Tasks"]
    nestedTarget.id (parent "MilestoneStamp")).toOption

/-- The same nested operation declared at the **repeatable** ancestor `["Project", "Milestones"]`,
whose own operand spelling is bare rather than parent-relative from that base. -/
private def nestedAncestorOperation? :
    Option (CheckedAddressedDateFromDateTime nestedModel) :=
  (checkAddressedDateFromDateTime nestedModel ["Project", "Milestones"]
    nestedTarget.id (bare "MilestoneStamp")).toOption

private def nestedSourceCell (outer : Nat) (stored : String)
    (raw : RawCell) : ClassifiedCellInput :=
  { address := { field := nestedSource.id, path := [outer] }, stored, raw }

private def nestedOutcomes? (rows : List RowAddr)
    (cells : List ClassifiedCellInput) :
    Option (List (CellAddr × CellAddr × FullDateTargetOutcome)) := do
  let operation ← nestedOperation?
  let input ← (checkDocument nestedPrepared "en_US" {
    instantiatedRows := rows, cells }).toOption
  let outcomes ← (operation.execute input).toOption
  pure (outcomes.map fun entry => (entry.sourceField, entry.targetField, entry.outcome))

private def nestedRows : List RowAddr :=
  [{ group := 10, path := [1] }, { group := 10, path := [2] },
    { group := 20, path := [1, 1] }, { group := 20, path := [1, 2] },
    { group := 20, path := [2, 1] }, { group := 20, path := [2, 2] }]

private def nestedAncestorOutcomes? (rows : List RowAddr)
    (cells : List ClassifiedCellInput) :
    Option (List (CellAddr × CellAddr × FullDateTargetOutcome)) := do
  let operation ← nestedAncestorOperation?
  let input ← (checkDocument nestedPrepared "en_US" {
    instantiatedRows := rows, cells }).toOption
  let outcomes ← (operation.execute input).toOption
  pure (outcomes.map fun entry => (entry.sourceField, entry.targetField, entry.outcome))

private def nestedSourceAddress (outer : Nat) : CellAddr :=
  { field := nestedSource.id, path := [outer] }

private def nestedTargetAddress (outer inner : Nat) : CellAddr :=
  { field := nestedTarget.id, path := [outer, inner] }

/- Two distinct enclosing values separate own-row correlation from reading the first source globally
or borrowing the leaf path for a middle-level source. -/
example :
    nestedOperation?.isSome = true ∧
    nestedOutcomes? nestedRows [
      nestedSourceCell 1 "2024-06-15T00:30:00"
        (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide)))),
      nestedSourceCell 2 "2024-06-16T23:45:00"
        (.parsed (.temporal (momentAt 16 23 45 |>.get (by native_decide))))
    ] = some [
      (nestedSourceAddress 1, nestedTargetAddress 1 1, accepted "2024-06-15"),
      (nestedSourceAddress 1, nestedTargetAddress 1 2, accepted "2024-06-15"),
      (nestedSourceAddress 2, nestedTargetAddress 2 1, accepted "2024-06-16"),
      (nestedSourceAddress 2, nestedTargetAddress 2 2, accepted "2024-06-16")
    ] := by
  native_decide

/- Containment admits a **repeatable** ancestor, a composition equality never reached: the middle
`["Project", "Milestones"]` group repeats and still takes a target two levels of repetition deep, and
outer-row correlation survives it. The root `["Project"]` is refused on the source channel rather than
the placement channel, because the operand is still spelled for the middle base — the same pair of
codes the [declaring-group gate checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-computation-declaring-group-gate)
records as the origin of the superseded parenthood reading. -/
example :
    nestedAncestorOperation?.isSome = true ∧
    nestedAncestorOutcomes? nestedRows [
      nestedSourceCell 1 "2024-06-15T00:30:00"
        (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide)))),
      nestedSourceCell 2 "2024-06-16T23:45:00"
        (.parsed (.temporal (momentAt 16 23 45 |>.get (by native_decide))))
    ] = some [
      (nestedSourceAddress 1, nestedTargetAddress 1 1, accepted "2024-06-15"),
      (nestedSourceAddress 1, nestedTargetAddress 1 2, accepted "2024-06-15"),
      (nestedSourceAddress 2, nestedTargetAddress 2 1, accepted "2024-06-16"),
      (nestedSourceAddress 2, nestedTargetAddress 2 2, accepted "2024-06-16")
    ] ∧
    (match checkAddressedDateFromDateTime nestedModel ["Project"]
        nestedTarget.id (bare "MilestoneStamp") with
      | .error (.source (.source (.invalidEntity reference))) =>
          reference.field == "MilestoneStamp"
      | _ => false) = true := by
  native_decide

/- A malformed enclosing source poisons only its own leaves; the sibling enclosing row still
computes both values. -/
example :
    nestedOutcomes? nestedRows [
      nestedSourceCell 1 "bad" (.rejected .dateFormat),
      nestedSourceCell 2 "2024-06-16T23:45:00"
        (.parsed (.temporal (momentAt 16 23 45 |>.get (by native_decide))))
    ] = some [
      (nestedSourceAddress 1, nestedTargetAddress 1 1, .poison .dateFormat),
      (nestedSourceAddress 1, nestedTargetAddress 1 2, .poison .dateFormat),
      (nestedSourceAddress 2, nestedTargetAddress 2 1, accepted "2024-06-16"),
      (nestedSourceAddress 2, nestedTargetAddress 2 2, accepted "2024-06-16")
    ] := by
  native_decide

/- Clean absence follows the same enclosing-row boundary without becoming poison. -/
example :
    nestedOutcomes? nestedRows [
      nestedSourceCell 2 "2024-06-16T23:45:00"
        (.parsed (.temporal (momentAt 16 23 45 |>.get (by native_decide))))
    ] = some [
      (nestedSourceAddress 1, nestedTargetAddress 1 1, .noValue),
      (nestedSourceAddress 1, nestedTargetAddress 1 2, .noValue),
      (nestedSourceAddress 2, nestedTargetAddress 2 1, accepted "2024-06-16"),
      (nestedSourceAddress 2, nestedTargetAddress 2 2, accepted "2024-06-16")
    ] := by
  native_decide

/- An enclosing row with no physical leaves creates no implicit target outcomes. -/
example :
    nestedOutcomes?
      [{ group := 10, path := [1] }, { group := 10, path := [2] },
        { group := 20, path := [2, 1] }, { group := 20, path := [2, 2] }]
      [nestedSourceCell 1 "2024-06-15T00:30:00"
          (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide)))),
        nestedSourceCell 2 "2024-06-16T23:45:00"
          (.parsed (.temporal (momentAt 16 23 45 |>.get (by native_decide))))] = some [
      (nestedSourceAddress 2, nestedTargetAddress 2 1, accepted "2024-06-16"),
      (nestedSourceAddress 2, nestedTargetAddress 2 2, accepted "2024-06-16")
    ] := by
  native_decide

private def thirdLevelSource : FlatFieldDecl := {
  source with id := 21, name := "MilestoneStamp", groupPath := ["Project", "Milestones"], repeatableScope := [10] }

private def thirdLevelTarget : FlatFieldDecl := {
  target with id := 22, name := "SubtaskDate", groupPath := ["Project", "Milestones", "Tasks", "Subtasks"], repeatableScope := [10, 20, 30] }

private def thirdLevelModel : FlatModel := {
  fields := [thirdLevelSource, thirdLevelTarget]
  timeZoneId := "Europe/Berlin"
  repeatableGroups := [
    { level := 10, path := ["Project", "Milestones"], repeatability := some 5 },
    { level := 20, path := ["Project", "Milestones", "Tasks"],
      repeatability := some 5 },
    { level := 30, path := ["Project", "Milestones", "Tasks", "Subtasks"],
      repeatability := some 5 }]
}

private def thirdLevelPrepared :
    PreparedFlatStringContext thirdLevelModel builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler thirdLevelModel).toOption.get (by native_decide)

private def thirdLevelOperation? :
    Option (CheckedAddressedDateFromDateTime thirdLevelModel) :=
  (checkAddressedDateFromDateTime thirdLevelModel
    ["Project", "Milestones", "Tasks", "Subtasks"] thirdLevelTarget.id {
      base := .absolute, groups := ["Project", "Milestones"]
      field := "MilestoneStamp"
    }).toOption

private def thirdLevelSourceCell (outer : Nat) (stored : String)
    (raw : RawCell) : ClassifiedCellInput :=
  { address := { field := thirdLevelSource.id, path := [outer] }, stored, raw }

private def thirdLevelOutcomes? (rows : List RowAddr)
    (cells : List ClassifiedCellInput) :
    Option (List (CellAddr × CellAddr × FullDateTargetOutcome)) := do
  let operation ← thirdLevelOperation?
  let input ← (checkDocument thirdLevelPrepared "en_US" {
    instantiatedRows := rows, cells }).toOption
  let outcomes ← operation.execute input |>.toOption
  pure (outcomes.map fun entry =>
    (entry.sourceField, entry.targetField, entry.outcome))

private def thirdLevelRows : List RowAddr :=
  [{ group := 10, path := [1] }, { group := 10, path := [2] },
    { group := 20, path := [1, 1] }, { group := 20, path := [1, 2] },
    { group := 20, path := [2, 1] },
    { group := 30, path := [1, 1, 1] }, { group := 30, path := [1, 1, 2] },
    { group := 30, path := [1, 2, 1] }, { group := 30, path := [2, 1, 1] }]

private def thirdLevelSourceAddress (outer : Nat) : CellAddr :=
  { field := thirdLevelSource.id, path := [outer] }

private def thirdLevelTargetAddress (outer middle inner : Nat) : CellAddr :=
  { field := thirdLevelTarget.id, path := [outer, middle, inner] }

/-- Target leaves reached over the third-level rows plus a supplied extension, each projected to its
    exact coordinates and whether it received the extracted date.

    The Boolean is the whole separator: an excluded row is **present** with a clear, so a projection
    of coordinates alone would now pass on every document. Every source this fixture fills is a
    complete DateTime, so `false` means the row was excluded, never that the extraction failed. -/
private def thirdLevelPathsWith (extra : List RowAddr)
    (extraCells : List ClassifiedCellInput := []) :
    Option (List (List Nat × Bool)) := do
  let entries ← thirdLevelOutcomes? (thirdLevelRows ++ extra) ([
    thirdLevelSourceCell 1 "2024-06-15T00:30:00"
      (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide)))),
    thirdLevelSourceCell 2 "2024-06-16T23:45:00"
      (.parsed (.temporal (momentAt 16 23 45 |>.get (by native_decide))))] ++ extraCells)
  pure (entries.map fun entry =>
    (entry.2.1.path, match entry.2.2 with | .accepted _ => true | _ => false))

/- **The over-limit exclusion is level-independent across three repetition axes, and it clears rather
   than skips.** Every level is declared `max 5`. A sixth row excludes its own subtree from the
   computation at the inner, middle, and outer level alike — the row still receives an outcome, and
   that outcome carries no value — while the in-capacity rows beside it in the same document all
   compute. The middle case is the one a leaf-only test gets wrong: `[1, 6, 1]` is excluded although
   the leaf's own coordinate is `1`, and `[1, 3, 1]` beside it is kept, so the decision is the whole
   environment rather than the target level's coordinate. The last case fills the source at outer 6
   as well, so its `false` cannot be read as a missing source. Measured on kernel 30.8.1 across both
   codegen strategies on this same `Milestones`/`Tasks`/`Subtasks` shape with all three capacities at
   two, where four documents differing only in which level overflows produce an identical eight-leaf
   computed result and report the excess rows cleared
   ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-over-limit-computation-target)). -/
private def overInner : Option (List (List Nat × Bool)) :=
  thirdLevelPathsWith [{ group := 30, path := [1, 1, 3] }]

private def overInnerSaturated : Option (List (List Nat × Bool)) :=
  thirdLevelPathsWith
    [{ group := 30, path := [1, 1, 3] }, { group := 30, path := [1, 1, 4] },
     { group := 30, path := [1, 1, 5] }, { group := 30, path := [1, 1, 6] }]

private def overMiddle : Option (List (List Nat × Bool)) :=
  thirdLevelPathsWith
    [{ group := 20, path := [1, 3] }, { group := 20, path := [1, 4] },
     { group := 20, path := [1, 5] }, { group := 20, path := [1, 6] },
     { group := 30, path := [1, 3, 1] }, { group := 30, path := [1, 6, 1] }]

private def overOuter : Option (List (List Nat × Bool)) :=
  thirdLevelPathsWith
    [{ group := 10, path := [3] }, { group := 10, path := [4] },
     { group := 10, path := [5] }, { group := 10, path := [6] },
     { group := 20, path := [6, 1] }, { group := 30, path := [6, 1, 1] }]
    [thirdLevelSourceCell 6 "2024-06-17T08:09:10"
      (.parsed (.temporal (momentAt 17 8 9 |>.get (by native_decide))))]

example :
    [overInner, overInnerSaturated, overMiddle, overOuter] =
    [some [([1, 1, 1], true), ([1, 1, 2], true), ([1, 2, 1], true), ([2, 1, 1], true),
           ([1, 1, 3], true)],
      some [([1, 1, 1], true), ([1, 1, 2], true), ([1, 2, 1], true), ([2, 1, 1], true),
            ([1, 1, 3], true), ([1, 1, 4], true), ([1, 1, 5], true), ([1, 1, 6], false)],
      some [([1, 1, 1], true), ([1, 1, 2], true), ([1, 2, 1], true), ([2, 1, 1], true),
            ([1, 3, 1], true), ([1, 6, 1], false)],
      some [([1, 1, 1], true), ([1, 1, 2], true), ([1, 2, 1], true), ([2, 1, 1], true),
            ([6, 1, 1], false)]] := by
  native_decide

/- A source two axes above the target keeps its own outer address while each physical leaf retains all three coordinates. -/
example : thirdLevelOperation?.isSome = true ∧
    thirdLevelOutcomes? thirdLevelRows [
      thirdLevelSourceCell 1 "2024-06-15T00:30:00"
        (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide)))),
      thirdLevelSourceCell 2 "2024-06-16T23:45:00"
        (.parsed (.temporal (momentAt 16 23 45 |>.get (by native_decide))))
    ] = some [
      (thirdLevelSourceAddress 1, thirdLevelTargetAddress 1 1 1,
        accepted "2024-06-15"),
      (thirdLevelSourceAddress 1, thirdLevelTargetAddress 1 1 2,
        accepted "2024-06-15"),
      (thirdLevelSourceAddress 1, thirdLevelTargetAddress 1 2 1,
        accepted "2024-06-15"),
      (thirdLevelSourceAddress 2, thirdLevelTargetAddress 2 1 1,
        accepted "2024-06-16")
    ] := by
  native_decide

/- A malformed outer source poisons only its descendant leaves across two deeper axes. -/
example : thirdLevelOutcomes? thirdLevelRows [
    thirdLevelSourceCell 1 "bad" (.rejected .dateFormat),
    thirdLevelSourceCell 2 "2024-06-16T23:45:00"
      (.parsed (.temporal (momentAt 16 23 45 |>.get (by native_decide))))
  ] = some [
    (thirdLevelSourceAddress 1, thirdLevelTargetAddress 1 1 1,
      .poison .dateFormat),
    (thirdLevelSourceAddress 1, thirdLevelTargetAddress 1 1 2,
      .poison .dateFormat),
    (thirdLevelSourceAddress 1, thirdLevelTargetAddress 1 2 1,
      .poison .dateFormat),
    (thirdLevelSourceAddress 2, thirdLevelTargetAddress 2 1 1,
      accepted "2024-06-16")
  ] := by
  native_decide

/- Ancestor rows without a physical third-level target row produce no implicit outcomes. -/
example : thirdLevelOutcomes?
    [{ group := 10, path := [1] }, { group := 10, path := [2] },
      { group := 20, path := [1, 1] }, { group := 20, path := [2, 1] },
      { group := 30, path := [2, 1, 1] }]
    [thirdLevelSourceCell 1 "2024-06-15T00:30:00"
      (.parsed (.temporal (momentAt 15 0 30 |>.get (by native_decide)))),
    thirdLevelSourceCell 2 "2024-06-16T23:45:00"
      (.parsed (.temporal (momentAt 16 23 45 |>.get (by native_decide))))] = some [
      (thirdLevelSourceAddress 2, thirdLevelTargetAddress 2 1 1,
        accepted "2024-06-16")
    ] := by
  native_decide

end A12Kernel.Conformance.AddressedDateFromDateTime
