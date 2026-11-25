module

public import A12Kernel.Reference.Dm.ParallelValidation
public meta import A12Kernel.Reference.Dm.ParallelValidation
public import A12Kernel.Reference.Dm.Document
public meta import A12Kernel.Reference.Dm.Document

@[expose] public section

/-! # Joins of three and four keyed groups

Reader-to-evaluator locks for rules joining more than two keyed repeatable groups below one parent.
The model reduces `J3R_DM`, `J3O_DM` and `J4K_DM` to each group's key and one Number; every
expectation is the error pointer, message type and reference channels both Kernel 31.3.1 engines
report on the same documents
([three-group checkpoint](../../../docs/sources/key-join-and-parallel-probes.md#src-three-group-join),
[gates checkpoint](../../../docs/sources/key-join-and-parallel-probes.md#src-three-group-gates),
`runtime`). The documents separate a key every group carries, a key one partner lacks, and a key
only the partners carry, which binds the error side's unmatched sentinel.
-/

namespace A12Kernel.Dm.ParallelPartnerJoinLocks
open Lean

private def keyed (level first : Nat) (name : String) : List FlatFieldDecl := [
  { id := first, name := "Dept", groupPath := ["Form", name], repeatableScope := [level], policy := { kind := .string } },
  { id := first + 1, name := "Head", groupPath := ["Form", name], repeatableScope := [level],
    policy := { kind := .number { scale := 0, signed := true } } }]

private def groups : List (String × Nat × Nat) :=
  [("Demand", 10, 1), ("Supply", 20, 3), ("Extra", 30, 5), ("Fourth", 40, 7)]

private def model : FlatModel := {
  fields := groups.flatMap fun (name, level, first) => keyed level first name
  repeatableGroups := groups.map fun (name, level, first) =>
    { level, path := ["Form", name], repeatability := some 3, indexField := some first } }

private def dm : DmModel := {
  flat := model, rules := [], computations := [], conditionLanguage := "en_US", refusals := [] }

private def rule (condition : String) : DmRule := {
  group := ["Form"], name := "Join", errorCode := "JOIN", severity := "ERROR",
  errorEntityRelPath := "../Demand/Head", condition }

private def document (rows : List (String × List (String × String))) : Json :=
  .mkObj [("Form", .mkObj (rows.map fun (name, keyed) =>
    (name, .arr (keyed.map fun (key, head) => Json.mkObj [("Dept", .str key), ("Head", .str head)]).toArray)))]

private def world : World := { now := { epochMillis := 0 } }

/-- One message: its error pointer, its type and its sorted reference channels. -/
private structure Finding where
  pointer : String
  messageType : String
  references : ParallelReferenceError ⊕ (List String × List String)
  deriving DecidableEq

private abbrev Fired := Option (List Finding)

/-- Each message's error pointer, type and sorted reference channels, or none when the rule is not a
checked join. -/
private def fired (condition : String) (rows : List (String × List (String × String))) : Fired := do
  let input ← (readDocument dm (document rows)).toOption
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler model).toOption
  let checked ← (checkDocument prepared "en_US" input.data).toOption
  let .parallel plan ← (checkValidationRule dm .english (rule condition)).toOption | none
  let messages ← (runParallelRuleReferences checked plan).toOption
  let sorted := fun (pointers : List MessagePointer) =>
    (pointers.map (renderFieldPointer model)).eraseDups.mergeSort (compare · · != .gt)
  pure (messages.map fun (message, references) =>
    let observed := observe model message
    ⟨observed.pointer, observed.messageType, match references with
      | .ok r => .inr (sorted r.referenced, sorted r.fillToFix)
      | .error error => .inl error⟩)

private def filled (names : List String) : String :=
  " And ".intercalate (names.map fun name => s!"FieldFilled({name}/Head)")

-- `J3R_DM` and `J3O_DM`: `Demand` keyed A, B, C, `Supply` keyed B, A and `Extra` keyed C, A.
private def three : List (String × List (String × String)) :=
  [("Demand", [("A", "1"), ("B", "2"), ("C", "3")]), ("Supply", [("B", "2"), ("A", "1")]),
    ("Extra", [("C", "3"), ("A", "1")])]

private def matchedA : List String :=
  ["Form/Demand/Dept", "Form/Demand/Head", "Form/Extra[2]/Dept", "Form/Extra[2]/Head",
    "Form/Supply[2]/Dept", "Form/Supply[2]/Head"]

-- Three presences and the three-group list fire once, at the key every group carries.
example : fired (filled ["Demand", "Supply", "Extra"]) three =
    some [⟨"Form/Demand/Head", "VALUE_ERROR", .inr (matchedA, [])⟩] ∧
  fired "AllGroupsFilled(Demand, Supply, Extra)" three =
    some [⟨"Form/Demand/Head", "VALUE_ERROR", .inr (matchedA, [])⟩] := by native_decide

-- An `Or` of two pairs fires for a key one partner lacks, that partner bound at its sentinel.
example : fired s!"({filled ["Demand", "Supply"]}) Or ({filled ["Demand", "Extra"]})" three = some [
    ⟨"Form/Demand/Head", "VALUE_ERROR", .inr (matchedA, [])⟩,
    ⟨"Form/Demand[2]/Head", "VALUE_ERROR", .inr (["/Form[1]/Extra[-5]/Dept", "/Form[1]/Extra[-5]/Head",
      "Form/Demand[2]/Dept", "Form/Demand[2]/Head", "Form/Supply/Dept", "Form/Supply/Head"], [])⟩,
    ⟨"Form/Demand[3]/Head", "VALUE_ERROR", .inr (["/Form[1]/Supply[-5]/Dept", "/Form[1]/Supply[-5]/Head",
      "Form/Demand[3]/Dept", "Form/Demand[3]/Head", "Form/Extra/Dept", "Form/Extra/Head"], [])⟩] := by native_decide

-- `J4K_DM`: `Demand` keyed A, B, `Supply` keyed D, A, `Extra` keyed A, D and `Fourth` keyed D, A.
private def four (withFourth : Bool) : List (String × List (String × String)) :=
  [("Demand", [("A", "1"), ("B", "2")]), ("Supply", [("D", "4"), ("A", "1")]), ("Extra", [("A", "1"), ("D", "4")])] ++
    if withFourth then [("Fourth", [("D", "4"), ("A", "1")])] else []

private def missing (fourth : List String) : Finding :=
  ⟨"/Form[1]/Demand[-5]/Head", "OMISSION_ERROR", .inr (["/Form[1]/Demand[-5]/Dept", "/Form[1]/Demand[-5]/Head",
    "Form/Extra[2]/Dept", "Form/Extra[2]/Head"] ++ fourth ++ ["Form/Supply/Dept", "Form/Supply/Head"],
    ["/Form[1]/Demand[-5]/Dept", "/Form[1]/Demand[-5]/Head"])⟩

-- Four presences fire at the key all four carry; the key only the partners carry binds `Demand`'s
-- sentinel, so its absence fires there as an omission naming the partners' rows.
example : fired (filled ["Demand", "Supply", "Extra", "Fourth"]) (four true) =
    some [⟨"Form/Demand/Head", "VALUE_ERROR", .inr (["Form/Demand/Dept", "Form/Demand/Head",
      "Form/Extra/Dept", "Form/Extra/Head", "Form/Fourth[2]/Dept", "Form/Fourth[2]/Head",
      "Form/Supply[2]/Dept", "Form/Supply[2]/Head"], [])⟩] ∧
  fired s!"FieldNotFilled(Demand/Head) And {filled ["Supply", "Extra"]}" (four true) = some [missing []] ∧
  fired s!"FieldNotFilled(Demand/Head) And {filled ["Supply", "Extra", "Fourth"]}" (four true) =
    some [missing ["Form/Fourth/Dept", "Form/Fourth/Head"]] := by native_decide

-- Without `Fourth` rows its presence holds of no key, so the rules reading it are silent.
example : fired (filled ["Demand", "Supply", "Extra", "Fourth"]) (four false) = some [] ∧
  fired s!"FieldNotFilled(Demand/Head) And {filled ["Supply", "Extra", "Fourth"]}" (four false) = some [] ∧
  fired s!"FieldNotFilled(Demand/Head) And {filled ["Supply", "Extra"]}" (four false) = some [missing []] := by
  native_decide

end A12Kernel.Dm.ParallelPartnerJoinLocks
