module

public import A12Kernel.Elaboration.BooleanFirstFilledComputation
public meta import A12Kernel.Elaboration.BooleanFirstFilledComputation
public import A12Kernel.Elaboration.DocumentComputationStep
public meta import A12Kernel.Elaboration.DocumentComputationStep

@[expose] public section

/-! # Exact-address repeatable Boolean `FirstFilledValue` locks -/

namespace A12Kernel.Conformance.BooleanFirstFilledComputationRows

open A12Kernel

private def booleanField (id : FieldId) (name : String)
    (groupPath : GroupPath) (scope : List RepeatableLevel) : FlatFieldDecl := {
  id, name, groupPath, repeatableScope := scope
  policy := { kind := .boolean }
}

private def source := booleanField 1 "Decision"
  ["Projects", "Choices"] [10, 20]

private def target := booleanField 2 "Selected"
  ["Projects", "Tasks"] [10, 30]

private def unrelated := booleanField 3 "Unrelated" ["Summary"] []

private def fixedTarget := booleanField 4 "Fixed" ["Summary"] []

private def confirmSource : FlatFieldDecl := {
  source with id := 5, name := "Confirmed", policy := { kind := .confirm }
}

private def nestedSource := booleanField 6 "NestedDecision"
  ["Projects", "Choices", "Details"] [10, 20, 40]

private def unboundTarget := booleanField 7 "UnboundSelected"
  ["OtherTasks"] [50]

private def rootSource := booleanField 8 "GlobalDecision"
  ["GlobalChoices"] [60]

private def peerSource := booleanField 9 "PeerDecision"
  ["Projects", "Tasks"] [10, 30]

private def model : FlatModel := {
  fields := [source, target, unrelated, fixedTarget, confirmSource, nestedSource,
    unboundTarget, rootSource, peerSource]
  repeatableGroups := [
    { level := 10, path := ["Projects"], repeatability := some 4 },
    { level := 20, path := ["Projects", "Choices"], repeatability := some 3,
      indexField := some source.id },
    { level := 30, path := ["Projects", "Tasks"], repeatability := some 3 },
    { level := 40, path := ["Projects", "Choices", "Details"],
      repeatability := some 3 },
    { level := 50, path := ["OtherTasks"], repeatability := some 3 },
    { level := 60, path := ["GlobalChoices"], repeatability := some 3 }]
}

private def siblingStar (field : String) : SurfaceStarFieldPath := {
  base := .relative 1
  groups := [{ name := "Choices", starred := true }]
  field
}

private def nestedSiblingStar : SurfaceStarFieldPath := {
  base := .relative 1
  groups := [
    { name := "Choices", starred := true },
    { name := "Details", starred := true }]
  field := nestedSource.name
}

private def selfStar : SurfaceStarFieldPath := {
  base := .relative 1
  groups := [{ name := "Tasks", starred := true }]
  field := target.name
}

private def peerStar : SurfaceStarFieldPath := {
  base := .relative 1
  groups := [{ name := "Tasks", starred := true }]
  field := peerSource.name
}

private def absoluteSiblingStar : SurfaceStarFieldPath := {
  base := .absolute
  groups := [
    { name := "Projects" },
    { name := "Choices", starred := true }]
  field := source.name
}

/-- The sibling star as it must be spelled from the ancestor `["Projects"]` rather than from the
target's own group: same operand, one fewer level of parent walk. -/
private def respelledSiblingStar : SurfaceStarFieldPath := {
  base := .relative 0
  groups := [{ name := "Choices", starred := true }]
  field := source.name
}

private def rootStar : SurfaceStarFieldPath := {
  base := .absolute
  groups := [{ name := "GlobalChoices", starred := true }]
  field := rootSource.name
}

private def operation? :
    Option (CheckedBooleanFirstFilledComputation model) :=
  (checkBooleanFirstFilledComputation model
    ["Projects", "Tasks"] target.id (.star (siblingStar source.name))).toOption

/- A repeatable target has no whole-document step, which reads and writes one root address: the
row carrier runs it through `execute` at every row instead. -/
example :
    (operation?.map fun operation => (CheckedDocumentComputationStep.ofBooleanFirstFilled? operation).isNone) =
      some true := by
  native_decide

private def elabError? (checked :
    Except BooleanFirstFilledComputationElabError
      (CheckedBooleanFirstFilledComputation model)) :
    Option BooleanFirstFilledComputationElabError :=
  match checked with
  | .error cause => some cause
  | .ok _ => none

/- Placement is containment, not parenthood, and it is separate from operand resolution. The ancestor
`["Projects"]` admits the target with an absolute operand and with the operand re-spelled for that base; both
admissions are Kernel-measured at the
[declaring-group gate checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-computation-declaring-group-gate).
`["Projects", "Choices"]` is the discriminating refusal: it is a declared group that shares the target's
enclosing `["Projects"]` prefix without containing the target, so an account keyed on a shared first segment
or on any common-ancestor test still admits it, and only containment refuses it. That is the shape the
checkpoint's operand-bearing row measured. The complementary direction — a declared group strictly *below*
the target — is separated by the other families named in
[SG4](../../docs/SEMANTICS-GAPS.md#sg4--computation-scheduling-and-state-transition). -/
example :
    (checkBooleanFirstFilledComputation model
      ["Projects"] target.id (.star absoluteSiblingStar)).toOption.isSome = true ∧
    (checkBooleanFirstFilledComputation model
      ["Projects"] target.id (.star respelledSiblingStar)).toOption.isSome = true ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects", "Choices"] target.id (.star absoluteSiblingStar)) =
        some (.site (.repeatableTarget (.targetOutsideDeclaringGroup target.path ["Projects", "Choices"]))) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Summary"] target.id (.star absoluteSiblingStar)) =
        some (.site (.repeatableTarget (.targetOutsideDeclaringGroup target.path ["Summary"]))) := by
  native_decide

/- Keeping the target-relative spelling while moving to the ancestor fails in the *source*, not the placement,
so the two causes stay separable. One parent from a one-segment declaring group lands on the model root, where
`Choices` names no root group, and a second parent climbs past the root (kernel 31.3.1, KF679; kernel 31.1.1
refused the first walk as above the root). -/
example :
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects"] target.id (.star (siblingStar source.name))) =
        some (.site (.source (.resolve (.unknownRootGroup
          { base := .relative 1, groups := ["Choices"], field := source.name })))) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects"] target.id (.star { siblingStar source.name with base := .relative 2 })) =
        some (.site (.source (.resolve (.aboveRoot 2)))) := by
  native_decide

/- Containment is checked against a representable declaring group, never on its own: `[]` is a prefix of every
path, so containment alone would treat it as containing everything. An empty segment is refused here too,
though that cell is about the reported cause rather than admission, since no declaration path can contain one. -/
example :
    elabError? (checkBooleanFirstFilledComputation model
      [] target.id (.star absoluteSiblingStar)) =
        some (.site (.repeatableTarget (.target (.invalidRuleGroup [])))) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects", ""] target.id (.star absoluteSiblingStar)) =
        some (.site (.repeatableTarget (.target (.invalidRuleGroup ["Projects", ""])))) := by
  native_decide

/- A repeatable Boolean target requires one Boolean star axis and no target self-read, and a non-Boolean target is refused before placement. A fixed target takes the fixed shape, where this relative sibling star from an unrelated group lands on the model root and names no root group there, and one step further climbs past it (kernel 31.3.1, KF679). -/
example :
    operation?.isSome = true ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Summary"] fixedTarget.id (.star (siblingStar source.name))) =
        some (.site (.source (.resolve (.unknownRootGroup
          { base := .relative 1, groups := ["Choices"], field := source.name })))) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Summary"] fixedTarget.id (.star ({ siblingStar source.name with base := .relative 2 }))) =
        some (.site (.source (.resolve (.aboveRoot 2)))) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects", "Choices"] confirmSource.id (.star (siblingStar source.name))) =
        some (.targetKind confirmSource.path .confirm) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects", "Tasks"] target.id (.star (siblingStar confirmSource.name))) =
        some (.sourceKind confirmSource.path .confirm) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects", "Tasks"] target.id (.star nestedSiblingStar)) =
        some (.site (.starPlacement (.sourceShape nestedSource.path))) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["OtherTasks"] unboundTarget.id (.star absoluteSiblingStar)) =
        some (.site (.starPlacement (.sourceScope source.path))) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects", "Tasks"] target.id (.star rootStar)) =
        some (.site (.starPlacement (.sourceScope rootSource.path))) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects", "Tasks"] target.id (.star peerStar)) =
        some (.site (.starPlacement (.sourceScope peerSource.path))) ∧
    elabError? (checkBooleanFirstFilledComputation model
      ["Projects", "Tasks"] target.id (.star selfStar)) =
        some (.site (.starPlacement (.targetSelfReference target.id))) := by
  native_decide

private def prepared :
    PreparedFlatStringContext model builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler model).toOption.get (by native_decide)

private def rows : List RowAddr :=
  [{ group := 10, path := [1] }, { group := 10, path := [2] },
    { group := 10, path := [3] }, { group := 10, path := [4] },
    { group := 20, path := [1, 1] }, { group := 20, path := [2, 1] },
    { group := 20, path := [4, 1] },
    { group := 30, path := [2, 1] }, { group := 30, path := [1, 2] },
    { group := 30, path := [4, 2] }, { group := 30, path := [1, 1] },
    { group := 30, path := [3, 1] }, { group := 30, path := [4, 1] },
    { group := 30, path := [3, 2] }]

private def cell (field : FieldId) (path : List Nat)
    (stored : String) : ClassifiedCellInput := {
  address := { field, path }
  stored
  raw := classifyStoredBooleanText stored
}

private def documentWithRows? (selectedRows : List RowAddr)
    (cells : List ClassifiedCellInput) :
    Option (CheckedDocument model) :=
  (checkDocument prepared "en_US" {
    instantiatedRows := selectedRows, cells }).toOption

private def document? (cells : List ClassifiedCellInput) :
    Option (CheckedDocument model) :=
  documentWithRows? rows cells

private def address (field : FieldId) (path : List Nat) : CellAddr :=
  { field, path }

private def input? : Option (CheckedDocument model) :=
  document? [
    cell source.id [1, 1] "false",
    cell source.id [2, 1] "true",
    cell source.id [4, 1] "TRUE",
    cell target.id [1, 1] "false",
    cell target.id [1, 2] "true",
    cell target.id [3, 1] "true",
    cell target.id [4, 1] "false",
    cell unrelated.id [] "true"]

private structure RuntimeProjection where
  changes : List (CellAddr × Bool)
  cleared : List CellAddr
  deriving Repr, DecidableEq

private def runtimeModel : FlatModel := { model with
  repeatableGroups := model.repeatableGroups.map fun group => { group with
    indexField := none
    repeatability := if group.level == 10 then some 7 else group.repeatability
  }
}

private def runtimePrepared : PreparedFlatStringContext runtimeModel builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler runtimeModel).toOption.get (by native_decide)

private def runtimeProjection? (seeded : Bool) : Option RuntimeProjection := do
  let operation ← (checkBooleanFirstFilledComputation runtimeModel
    ["Projects", "Tasks"] target.id (.star (siblingStar source.name))).toOption
  let sources : List (List (Option String)) := [
    [none, some "false"], [some "true"], [], [some "false"],
    [some "maybe", some "false"], [some "false", some "maybe"], [some "true"]]
  let targetSeeds : List (List Nat × String) := [
    ([1, 1], "false"), ([1, 2], "true"), ([2, 1], "true"), ([3, 1], "false"),
    ([4, 1], "true"), ([5, 1], "true"), ([6, 1], "true")]
  let sourceRows := sources.zipIdx |>.flatMap fun (texts, parent) =>
    [{ group := 10, path := [parent + 1] : RowAddr }] ++
      (texts.zipIdx.map fun (_, index) =>
        { group := 20, path := [parent + 1, index + 1] })
  let sourceCells := sources.zipIdx |>.flatMap fun (texts, parent) =>
    texts.zipIdx.flatMap fun (text, index) =>
      (text.map fun stored => cell source.id [parent + 1, index + 1] stored).toList
  let input ← (checkDocument runtimePrepared "en_US" {
    instantiatedRows := sourceRows ++ targetSeeds.map fun (path, _) => { group := 30, path }
    cells := sourceCells ++ (if seeded then
      targetSeeds.map fun (path, stored) => cell target.id path stored else [])
  }).toOption
  let result ← operation.executeResult input ([] : List FormalCause) |>.toOption
  pure {
    changes := result.boolean.withChanges.map fun item => (item.targetField, item.value)
    cleared := result.boolean.cleared
  }

example : runtimeProjection? true = some {
    changes := [(address target.id [1, 2], false), (address target.id [4, 1], false),
      (address target.id [6, 1], false)]
    cleared := [address target.id [3, 1], address target.id [5, 1]]
  } ∧ runtimeProjection? false = some {
    changes := [(address target.id [1, 1], false), (address target.id [1, 2], false),
      (address target.id [2, 1], true), (address target.id [4, 1], false),
      (address target.id [6, 1], false)]
    cleared := []
  } := by
  native_decide

/- Moving the declaration to an ancestor changes admission, never correlation: the ancestor-declared
operations produce the same rows, in the same order, with the same values as the declaration at the target's
own group. The [declaring-group gate checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-computation-declaring-group-gate)
measures that invariance against the Kernel across the containment range on both codegen strategies; this
locks it for the executable account, which is what makes widening admission safe for the correlation clause. -/
example : (do
    let own ← operation?
    let ancestorAbsolute ← (checkBooleanFirstFilledComputation model
      ["Projects"] target.id (.star absoluteSiblingStar)).toOption
    let ancestorRespelled ← (checkBooleanFirstFilledComputation model
      ["Projects"] target.id (.star respelledSiblingStar)).toOption
    let input ← input?
    let ownOutcomes ← own.execute input |>.toOption
    let absoluteOutcomes ← ancestorAbsolute.execute input |>.toOption
    let respelledOutcomes ← ancestorRespelled.execute input |>.toOption
    let view := fun (entries : List _) =>
      entries.map fun entry => (entry.targetField, entry.result)
    pure ((view absoluteOutcomes == view ownOutcomes)
      && (view respelledOutcomes == view ownOutcomes))) = some true := by
  native_decide

/- Each target row scans only its enclosing parent's sibling source rows. False remains a value, an empty sibling extent yields no value, and malformed content poisons only that parent. -/
example : (do
    let operation ← operation?
    let input ← input?
    let outcomes ← operation.execute input |>.toOption
    pure (outcomes.map fun entry => (entry.targetField, entry.result))) = some [
      (address target.id [2, 1], .value true),
      (address target.id [1, 2], .value false),
      (address target.id [4, 2], .poison .booleanToken),
      (address target.id [1, 1], .value false),
      (address target.id [3, 1], .noValue),
      (address target.id [4, 1], .poison .booleanToken),
      (address target.id [3, 2], .noValue)] := by
  native_decide

private structure ResultApplicationSummary where
  values : List (CellAddr × Bool)
  changes : List (CellAddr × Bool)
  cleared : List CellAddr
  row11 : BooleanTargetState
  row12 : BooleanTargetState
  row21 : BooleanTargetState
  row31 : BooleanTargetState
  row32 : BooleanTargetState
  row41 : BooleanTargetState
  row42 : BooleanTargetState
  unrelatedState : BooleanTargetState
  deriving Repr, DecidableEq

private def resultApplicationSummary? : Option ResultApplicationSummary := do
  let operation ← operation?
  let input ← input?
  let destination ← document? [
    cell target.id [1, 1] "true",
    cell target.id [2, 1] "false",
    cell target.id [4, 1] "true",
    cell unrelated.id [] "false"]
  let result ← operation.executeResult input
    ([.booleanToken] : List FormalCause) |>.toOption
  let applied := result.applyToChecked destination
  pure {
    values := result.boolean.withoutErrors.map fun item =>
      (item.targetField, item.value)
    changes := result.boolean.withChanges.map fun item =>
      (item.targetField, item.value)
    cleared := result.boolean.cleared
    row11 := applied (address target.id [1, 1])
    row12 := applied (address target.id [1, 2])
    row21 := applied (address target.id [2, 1])
    row31 := applied (address target.id [3, 1])
    row32 := applied (address target.id [3, 2])
    row41 := applied (address target.id [4, 1])
    row42 := applied (address target.id [4, 2])
    unrelatedState := applied (address unrelated.id [])
  }

/- Result classification uses immutable exact target state, then changed values and retained clears apply to a separate destination without disturbing unchanged or unrelated cells. -/
example : resultApplicationSummary? = some {
    values := [
      (address target.id [2, 1], true),
      (address target.id [1, 2], false),
      (address target.id [1, 1], false)]
    changes := [
      (address target.id [2, 1], true),
      (address target.id [1, 2], false)]
    cleared := [address target.id [3, 1], address target.id [4, 1]]
    row11 := .presentValue true
    row12 := .presentValue false
    row21 := .presentValue true
    row31 := .presentEmpty
    row32 := .absent
    row41 := .presentEmpty
    row42 := .absent
    unrelatedState := .presentValue false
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
  values : List (CellAddr × Bool)
  changes : List (CellAddr × Bool)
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
    cell source.id [1, 1] "false",
    cell source.id [2, 1] "true",
    cell source.id [2, 2] "true",
    cell target.id [1, 1] "true",
    cell target.id [2, 1] "false"]
  let result ← operation.executeResultWithFormalInputs input |>.toOption
  let findings := result.boolean.formalErrorsInOperands
  pure {
    planOperands := plan.operandFields
    planTargets := plan.computedFields
    findingsExact := findings.length == 2 &&
      findings.contains (formalFinding [2, 1] .duplicateIndex) &&
      findings.contains (formalFinding [2, 2] .duplicateIndex)
    values := result.boolean.withoutErrors.map fun item =>
      (item.targetField, item.value)
    changes := result.boolean.withChanges.map fun item =>
      (item.targetField, item.value)
    cleared := result.boolean.cleared
  }

/- Selected Boolean-index preparation stays eager while runtime poison remains parent-local: a unique `false` is a value and a reached duplicate clears only its source-filled target. -/
example : formalInputSummary? = some {
    planOperands := [source.id, target.id, peerSource.id]
    planTargets := [target.id]
    findingsExact := true
    values := [(address target.id [1, 1], false)]
    changes := [(address target.id [1, 1], false)]
    cleared := [address target.id [2, 1]]
  } := by
  native_decide

end A12Kernel.Conformance.BooleanFirstFilledComputationRows
