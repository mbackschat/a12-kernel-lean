module

public import A12Kernel.Elaboration.CustomFirstFilledComputation
public meta import A12Kernel.Elaboration.CustomFirstFilledComputation

@[expose] public section

/-! # Direct one-star Custom `FirstFilledValue` computation locks -/

namespace A12Kernel.Conformance.CustomFirstFilledComputation

open A12Kernel

private def customType : CustomFieldTypeDeclaration := { name := "ReviewCode" }
private def otherType : CustomFieldTypeDeclaration := { name := "OtherCode" }

private def customField (id : FieldId) (groups : GroupPath) (name : String)
    (scope : List RepeatableLevel := [])
    (declared : CustomFieldTypeDeclaration := customType) : FlatFieldDecl := {
  id
  groupPath := groups
  name
  policy := { kind := .string }
  customType := some declared
  repeatableScope := scope
}

private def target := customField 1 ["Review"] "FirstCode"
private def source := customField 2 ["Review", "Rows"] "Code" [10]
private def ordinary : FlatFieldDecl := {
  source with id := 3, name := "Ordinary", customType := none
}
private def other :=
  customField 4 ["Review", "Rows"] "OtherCode" [10] otherType
private def repeatedTarget :=
  customField 5 ["Review", "Rows"] "RepeatedTarget" [10]
private def nestedSource :=
  customField 6 ["Review", "Rows", "Details"] "NestedCode" [10, 20]
private def unrelated := customField 7 ["Review"] "Unrelated"


private def model : FlatModel := {
  fields := [target, source, ordinary, other, repeatedTarget, nestedSource,
    unrelated]
  repeatableGroups := [
    { level := 10, path := ["Review", "Rows"], repeatability := some 4 },
    { level := 20, path := ["Review", "Rows", "Details"],
      repeatability := some 3 }]
}

private def star (field : String) : SurfaceStarFieldPath := {
  base := .absolute
  groups := [{ name := "Review" }, { name := "Rows", starred := true }]
  field
}

private def nestedStar : SurfaceStarFieldPath := {
  base := .absolute
  groups := [
    { name := "Review" },
    { name := "Rows", starred := true },
    { name := "Details", starred := true }]
  field := "NestedCode"
}

private def rejection : RegisteredCustomRejection := {
  projectCode := "REVIEW_CODE_INVALID"
}

private def validator : RegisteredCustomFieldValidator := fun value _ =>
  if value == "BAD" then some rejection else none

private def world : World := {
  now := { epochMillis := 0 }
  customFieldValidator? := fun name =>
    if name == customType.name || name == otherType.name then some validator else none
}

private def checked? (targetField : FieldId) (authored : SurfaceStarFieldPath) :=
  (checkCustomFirstFilledComputation model ["Review"] targetField (.star authored)).toOption

/-- The same check with the declaring group varied instead of the target, which is how a target
outside the declaring group is expressed under a single model root. -/
private def checkedAt? (declaringGroup : GroupPath) (targetField : FieldId)
    (authored : SurfaceStarFieldPath) :=
  (checkCustomFirstFilledComputation model declaringGroup targetField (.star authored)).toOption

private def prepared :
    PreparedFlatStringContext model builtinStringPatternCompiler :=
  (prepareFlatStringContext world builtinStringPatternCompiler model).toOption.get
    (by native_decide)

private def input? (sourceStored : Option String) : Option (CheckedDocument model) :=
  let sourceCell := sourceStored.map fun stored => {
    address := { field := source.id, path := [1] }
    stored
    raw := RawCell.parsed (.str stored)
  }
  (checkDocument prepared "en_US" {
    instantiatedRows := [{ group := 10, path := [1] }]
    cells := [{
      address := { field := target.id, path := [] }
      stored := "SEED"
      raw := .parsed (.str "SEED")
    }] ++ sourceCell.toList
  }).toOption

private def result? (sourceStored : Option String) :
    Option StringTargetOutcome := do
  let operation ← checked? target.id (star "Code")
  let input ← input? sourceStored
  let [entry] ← operation.execute input |>.toOption | none
  pure entry.outcome

private def document? (targetStored sourceStored : Option String)
    (unrelatedStored : String := "KEEP") : Option (CheckedDocument model) :=
  let placed (field : FlatFieldDecl) (stored : String)
      (path : List Nat := []) : ClassifiedCellInput := {
    address := { field := field.id, path }
    stored
    raw := RawCell.parsed (.str stored)
  }
  checkDocument prepared "en_US" {
    instantiatedRows := [{ group := 10, path := [1] }]
    cells := (targetStored.map (placed target)).toList ++
      (sourceStored.map (fun stored => placed source stored [1])).toList ++
      [placed unrelated unrelatedStored]
  } |>.toOption

private def resultView? (input : CheckedDocument model) := do
  let operation ← checked? target.id (star "Code")
  operation.executeResult input ([] : List FormalCause) |>.toOption

private def root (field : FieldId) : CellAddr := { field, path := [] }

/- The externally measured empty selection clears a seeded target, while the filled source reuses its checked payload. -/
example :
    result? none = some .noValue ∧
      result? (some "A7") = some (.accepted ⟨"A7", by decide⟩) := by
  native_decide

example :
    result? (some "A\r\nB") = some (.accepted ⟨"A\nB", by decide⟩) ∧
      result? (some "A\r\r\nB") = some (.accepted ⟨"A\r\nB", by decide⟩) := by
  native_decide

/- A reached registered rejection poisons through the already prepared checked cell; this branch remains externally uncalibrated. -/
example :
    result? (some "BAD") =
      some (.poison (.registeredCustomValidation rejection)) := by
  native_decide

/- The checked boundary admits a string-like direct single-level starred source on a fixed target, an ordinary String and another Custom type alike. Placement is not part of that boundary. Declaring at `["Review", "Rows"]` puts the fixed target *above* the declaring group, which the checkpoint's `star-rowgroup` row measures as admitted: a star aggregate derives no iteration, so the Kernel's containment gate cannot fire. An unrepresentable declaring group is still refused, and so is the repeatable target, whose direct star reopens its own row rather than a sibling. Varying the declaring group rather than the target's group keeps the fixture to one model root, as an authored A12 model is. -/
example :
    (checked? target.id (star "Code")).isSome = true ∧
      (checkedAt? ["Review", "Rows"] target.id (star "Code")).isSome = true ∧
      (checkedAt? [] target.id (star "Code")).isNone = true ∧
      (checked? target.id (star "Ordinary")).isSome = true ∧
      (checked? target.id (star "OtherCode")).isSome = true ∧
      (checked? repeatedTarget.id (star "Code")).isNone = true ∧
      (checked? target.id nestedStar).isNone = true := by
  native_decide

/- A source-relative unchanged token remains inert against a different destination value. -/
example : (do
    let input ← document? (some "A7") (some "A7")
    let destination ← document? (some "OLD") none
    let result ← resultView? input
    let applied ← result.applyToChecked destination |>.toOption
    pure (result.string.withChanges, applied (root target.id),
      applied (root unrelated.id))) =
  some ([], .presentValue ⟨"OLD", by decide⟩,
    .presentValue ⟨"KEEP", by decide⟩) := by
  native_decide

/- A changed accepted token overwrites only the checked Custom target. -/
example : (do
    let input ← document? (some "SEED") (some "A7")
    let destination ← document? (some "OLD") none
    let result ← resultView? input
    let applied ← result.applyToChecked destination |>.toOption
    pure (result.string.withErrors, applied (root target.id),
      applied (root unrelated.id))) =
  some ([], .presentValue ⟨"A7", by decide⟩,
    .presentValue ⟨"KEEP", by decide⟩) := by
  native_decide

/- Exhaustion clears a source-filled target and its retained action materializes an absent destination target. -/
example : (do
    let input ← document? (some "SEED") none
    let destination ← document? none none
    let result ← resultView? input
    let applied ← result.applyToChecked destination |>.toOption
    pure (result.string.cleared, applied (root target.id),
      applied (root unrelated.id))) =
  some ([root target.id], .presentEmpty,
    .presentValue ⟨"KEEP", by decide⟩) := by
  native_decide

/- A reached registered rejection stays cause-blind poison in the result channels and clears only the target on application. -/
example : (do
    let input ← document? (some "SEED") (some "BAD")
    let destination ← document? (some "OLD") none
    let result ← resultView? input
    let applied ← result.applyToChecked destination |>.toOption
    pure (result.string.withoutErrors, result.string.withErrors,
      result.string.cleared, applied (root target.id), applied (root unrelated.id))) =
  some ([], [], [root target.id], .presentEmpty,
    .presentValue ⟨"KEEP", by decide⟩) := by
  native_decide

private def rejectedTargetErrors (code : String) : Option (List (String × StringTargetError)) := do
  let callbackWorld : World := {
    now := { epochMillis := 0 }
    customFieldValidator? := fun _ => some (fun value _ =>
      if value == "A\nB" then some { projectCode := code } else none) }
  let prepared ← (prepareFlatStringContext callbackWorld builtinStringPatternCompiler model).toOption
  let input ← (checkDocument prepared "en_US" {
    instantiatedRows := [{ group := 10, path := [1] }]
    cells := [{
      address := { field := source.id, path := [1] }, stored := "A\r\nB",
      raw := .parsed (.str "A\r\nB") }] }).toOption
  let operation ← checked? target.id (star "Code")
  let view ← (operation.executeResult input ([] : List FormalCause)).toOption
  pure (view.string.withErrors.map fun error => (error.attempted.text, error.cause))

/- Unmeasured on 31.1.1. A `testIDNummer` target rejection keeps the attempted text and its code in the error channel exactly as an ordinary code does. -/
example : rejectedTargetErrors "testIDNummer" =
    some [("A\nB", .custom { projectCode := "testIDNummer" })] ∧
    rejectedTargetErrors "REJECT" =
    some [("A\nB", .custom { projectCode := "REJECT" })] := by native_decide

end A12Kernel.Conformance.CustomFirstFilledComputation
