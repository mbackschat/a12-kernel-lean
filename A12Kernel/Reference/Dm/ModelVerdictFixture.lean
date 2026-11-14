module

public import A12Kernel.Reference.Dm.Model
public import A12Kernel.Reference.Dm.ModelConsistencyRead
public import A12Kernel.Reference.Dm.FieldTypeDeclarationRead
public import A12Kernel.Reference.Dm.ComputationCheck
public import A12Kernel.Reference.Dm.Replay
public import A12Kernel.Reference.Dm.PossibleCauseCheck

@[expose] public section

/-! # What the readers and static checks make of one model, compared whole

Two lock modules state their rows as an equality between a model and its twin: the retired variant
members and the reader binding laws. The comparator lives here once, so a row means the same thing in
both. -/

namespace A12Kernel.Dm

open Lean A12Kernel

/-- Everything the readers and the static checks make of a model, rendered so that `==` compares it whole:
the model with its declaration admission, the consistency outcome, the declaration notifications, each
rule's and computation's static verdict, and the possible-cause reference classes of each rule drawing one. -/
structure ModelVerdict where
  built : String
  consistency : String
  declarations : String
  statics : List String
  possibleCauses : List String
  deriving BEq, Repr

private def staticVerdict {α} : Lowering α → String
  | .ok _ => "ok"
  | .error refusal => s!"refused {refusal.construct} {refusal.kernelClass?.getD "-"}"

/-- The verdict of `json` across the three readers and the rule, computation and possible-cause checks. -/
@[no_expose] def modelVerdict (json : Json) : ModelVerdict :=
  let built := readModelWithAdmission json
  let (statics, possibleCauses) := match built with
    | .error _ => ([], [])
    | .ok dm =>
      (dm.rules.map (staticVerdict <| checkValidationRule dm .english ·) ++
          dm.computations.map (staticVerdict <| checkComputation dm .english ·),
        dm.rules.filterMap fun rule => match possibleCauseRefusals dm .english rule with
          | .ok [] => none
          | .ok refusals => some s!"{rule.name}: {refusals.map (·.kernelCode)}"
          | .error reason => some s!"{rule.name}: unjudged: {reason}")
  { built := reprStr built
    consistency := reprStr (checkModelConsistency json)
    declarations := reprStr (fieldTypeDeclarationNotifications json fun _ => .compiled fun _ => true)
    statics, possibleCauses }

end A12Kernel.Dm
