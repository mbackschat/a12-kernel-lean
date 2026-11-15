module

public import A12Kernel.Conformance.Elaboration.Support
public meta import A12Kernel.Conformance.Elaboration.Support

@[expose] public section

/-! # Flat model validation witnesses

`FlatModel.validate` names one witness for each violation, and every elaborator reports it, so which witness
is named when several compete is observable. These cases lock each pass's choice among competing
violations: the first declaration whose key recurs later, the first group path a colliding field prefixes,
the first field whose scope mismatches and the first group whose index field is invalid. They keep the
choice fixed should a pass change its algorithm
([performance programme](../../../docs/PLAN.md#performance-and-scalability)). -/

namespace A12Kernel.Conformance.Elaboration.ModelValidation

open A12Kernel
open A12Kernel.Conformance.Elaboration.Support

private def failure (model : FlatModel) : Option ResolveError :=
  match model.validate with
  | .error error => some error
  | .ok () => none

private def number (id : FieldId) (group : GroupPath) (name : String)
    (scope : List RepeatableLevel := []) : FlatFieldDecl :=
  { quantityDecl with id, groupPath := group, name, repeatableScope := scope }

private def group (level : RepeatableLevel) (path : GroupPath) (index : Option FieldId := none) :
    RepeatableGroupDecl :=
  { level, path, indexField := index }

example : failure model = none := by native_decide

/- Ids 1 and 2 both recur; the field at position 1 is the first whose id recurs later. -/
example : failure { fields := [number 3 ["P"] "A", number 1 ["P"] "B", number 2 ["P"] "C",
    number 2 ["P"] "D", number 1 ["P"] "E"] } = some (.duplicateFieldId 1) := by native_decide

example : failure { fields := [number 0 ["P"] "A", number 1 ["P"] "B", number 2 ["P"] "C",
    number 3 ["P"] "C", number 4 ["P"] "B"] } = some (.duplicateEntityPath ["P", "B"]) := by native_decide

example : failure { fields := [], repeatableGroups := [group 3 ["P", "G3"], group 1 ["P", "G1"],
    group 2 ["P", "G2"], group 4 ["P", "G2"], group 5 ["P", "G1"]] } =
    some (.duplicateRepeatableGroupPath ["P", "G1"]) := by native_decide

example : failure { fields := [], repeatableGroups := [group 3 ["P", "G3"], group 1 ["P", "G1"],
    group 2 ["P", "G2"], group 2 ["P", "G4"], group 1 ["P", "G5"]] } =
    some (.duplicateRepeatableLevel 1) := by native_decide

/- `A` and `X` both name a group's ancestor; `A` comes first, and of the two group paths below it the one a
field's group contributes precedes the repeatable group's. -/
example : failure { fields := [number 0 ["P"] "A", number 1 ["P"] "X", number 2 ["P", "X", "Z"] "b",
    number 3 ["P", "A", "Q"] "c"], repeatableGroups := [group 7 ["P", "A", "R"]] } =
    some (.entityHierarchyCollision ["P", "A"] ["P", "A", "Q"]) := by native_decide

private def scopeMismatch : FlatModel where
  fields := [number 0 ["P"] "A", number 1 ["P", "R"] "B", number 2 ["P", "R"] "C" (scope := [9])]
  repeatableGroups := [group 7 ["P", "R"]]

example : failure scopeMismatch = some (.repeatableScopeMismatch ["P", "R", "B"] [7] []) := by native_decide

/- `R`'s index field is its own child; `S`'s lies in `R` and `T`'s is undeclared, so `S` is the first invalid. -/
private def indexFields : FlatModel where
  fields := [number 1 ["P", "R"] "K" (scope := [7]), number 2 ["P", "R"] "L" (scope := [7])]
  repeatableGroups := [group 7 ["P", "R"] (some 1), group 8 ["P", "S"] (some 2), group 9 ["P", "T"] (some 99)]

example : failure indexFields = some (.invalidIndexField ["P", "S"] 2) := by native_decide

end A12Kernel.Conformance.Elaboration.ModelValidation
