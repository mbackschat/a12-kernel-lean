module

public import A12Kernel.Semantics.StarAddressing
public meta import A12Kernel.Semantics.StarAddressing

@[expose] public section

namespace A12Kernel.Conformance.StarAddressing

open A12Kernel

private def outer : StarAxis := { level := 10, repeatability := some 2 }
private def inner : StarAxis := { level := 20, repeatability := some 2 }
private def allRows : StarPath := { axes := [outer, inner], firstStar := 0 }

/-- The same two axes with only the inner level starred: level `10` is bound, `20` is reopened. -/
private def innerStarOnly : StarPath := { allRows with firstStar := 1 }

private def partialDocument : Document where
  instantiatedRows := [
    { group := 20, path := [1, 2] },
    { group := 10, path := [2] },
    { group := 20, path := [2, 1] },
    { group := 10, path := [1] },
    { group := 20, path := [1, 1] }]
  rawCells := fun _ => none

private def completeDocument : Document :=
  { partialDocument with instantiatedRows :=
      { group := 20, path := [2, 2] } :: partialDocument.instantiatedRows }

private def envsAndTail (path : StarPath) (document : Document) (environment : Env) :=
  match path.resolveTopology document environment with
  | .error _ => none
  | .ok resolved => some (resolved.environments, resolved.domain.hasOpenTail)

private def excludedParentDocument : Document := { completeDocument with
  instantiatedRows := { group := 10, path := [3] } :: completeDocument.instantiatedRows }

private def operandSnapshot (path : StarPath) (document : Document) (environment : Env) :=
  (path.resolveInCapacity document environment).toOption.map fun resolved =>
    (resolved.environments, resolved.domain.hasOpenTail)

example : (operandSnapshot allRows excludedParentDocument [] ==
    operandSnapshot allRows completeDocument [] &&
    operandSnapshot innerStarOnly excludedParentDocument [(10, 3)] == some ([], false) &&
    operandSnapshot innerStarOnly excludedParentDocument [(20, 1), (10, 3)] == some ([], false) &&
    operandSnapshot innerStarOnly { instantiatedRows := [], rawCells := fun _ => none }
      [(10, 3)] == some ([], false)) = true := by native_decide

private def rejectsAs (expected : StarAddressingError)
    (path : StarPath) (document : Document := partialDocument) (environment : Env := []) : Bool :=
  match path.resolveTopology document environment with
  | .error actual => actual == expected
  | .ok _ => false

private inductive EnvPathSnapshot where
  | path (coordinates : List Nat)
  | missing (level : RepeatableLevel)
  | duplicate (level : RepeatableLevel)
  | zero (level : RepeatableLevel)
  deriving Repr, DecidableEq

private def envPathSnapshot (environment : Env)
    (scope : List RepeatableLevel) : EnvPathSnapshot :=
  match environment.pathForScope scope with
  | .ok coordinates => .path coordinates
  | .error (.missingBinding level) => .missing level
  | .error (.duplicateBinding level) => .duplicate level
  | .error (.zeroBinding level) => .zero level

/- A complete environment projects an arbitrary model scope by named level and in scope order; extra/deeper bindings do not become part of an ancestor address. Missing, repeated, and zero coordinates are distinct structural failures. -/
example :
    let environment : Env := [(20, 2), (30, 3), (10, 1)]
    envPathSnapshot environment [10, 20] = .path [1, 2] ∧
      envPathSnapshot environment [20] = .path [2] := by
  native_decide

example :
    envPathSnapshot [(10, 1)] [40] = .missing 40 := by
  native_decide

example :
    envPathSnapshot [(10, 1), (10, 2)] [10] = .duplicate 10 := by
  native_decide

example :
    envPathSnapshot [(10, 0)] [10] = .zero 10 := by
  native_decide

/- Caller-supplied plans and raw bindings fail closed before row enumeration. -/
example :
    rejectsAs (.invalidStarPosition 1 1) { axes := [outer], firstStar := 1 } ∧
    rejectsAs (.duplicateAxis 10) { axes := [outer, outer], firstStar := 0 } ∧
    rejectsAs (.invalidRepeatability 10)
      { axes := [{ outer with repeatability := some 0 }], firstStar := 0 } ∧
    rejectsAs (.invalidBinding 10 0) { axes := [outer, inner], firstStar := 1 }
      partialDocument [(10, 0)] := by
  native_decide

/- Storage encounter order cannot change canonical nested coordinate order. -/
example : envsAndTail allRows partialDocument [] = some (
    [[(10, 1), (20, 1)], [(10, 1), (20, 2)], [(10, 2), (20, 1)]], true) := by
  native_decide

/- Exhausting each finite axis under every actual parent closes the hierarchical tail. -/
example : envsAndTail allRows completeDocument [] = some (
    [[(10, 1), (20, 1)], [(10, 1), (20, 2)],
      [(10, 2), (20, 1)], [(10, 2), (20, 2)]], false) := by
  native_decide

/- A level above the first star remains bound by identity; deeper outer bindings are discarded. -/
example : envsAndTail innerStarOnly partialDocument [(10, 2), (20, 9)] =
    some ([[(10, 2), (20, 1)]], true) := by
  native_decide

/- Bound outer levels use the shared named lookup: unrelated binding order is irrelevant, while a duplicate required level fails structurally. -/
example :
    envsAndTail innerStarOnly partialDocument
        [(30, 9), (10, 2), (20, 9)] =
      some ([[(10, 2), (20, 1)]], true) ∧
    rejectsAs (.duplicateBinding 10) innerStarOnly
      partialDocument [(10, 1), (10, 2)] := by
  native_decide

/- A same-level star reopens the current level instead of correlating it. -/
example :
    let path : StarPath := { axes := [outer], firstStar := 0 }
    envsAndTail path partialDocument [(10, 2)] = some ([[(10, 1)], [(10, 2)]], false) := by
  native_decide

/- Over-limit rows remain addressable so later formal checking can classify them; they do not manufacture a missing declared row. -/
example :
    let document : Document := {
      instantiatedRows := (List.range 3).map fun offset => { group := 10, path := [offset + 1] }
      rawCells := fun _ => none }
    let path : StarPath := { axes := [outer], firstStar := 0 }
    envsAndTail path document [] = some ([[(10, 1)], [(10, 2)], [(10, 3)]], false) := by
  native_decide

/- Positional reuse across unrelated branches is rejected as a missing named binding. -/
example :
    let path : StarPath := { axes := [outer, inner], firstStar := 1 }
    (match path.resolveTopology partialDocument [(99, 2)] with
    | .error (.missingBinding 10) => true
    | _ => false) = true := by
  native_decide

/- A gap is invalid topology rather than a silently reordered or flattened row set. -/
example :
    let document : Document := {
      instantiatedRows := [{ group := 10, path := [1] }, { group := 10, path := [3] }]
      rawCells := fun _ => none }
    let path : StarPath := { axes := [outer], firstStar := 0 }
    (match path.resolveTopology document [] with
    | .error (.nonprefixRows 10 [] [1, 3]) => true
    | _ => false) = true := by
  native_decide

/- A syntactically deep inner row cannot be silently dropped when its parent row is absent. -/
example :
    let document : Document := {
      instantiatedRows := [{ group := 10, path := [1] }, { group := 20, path := [2, 1] }]
      rawCells := fun _ => none }
    (match allRows.resolveTopology document [] with
    | .error (.orphanRow 20 [2, 1] 10) => true
    | _ => false) = true := by
  native_decide

/- The shared bridge derives cells from the same environment order as the tree. -/
example :
    (match allRows.resolveTopology partialDocument [] with
    | .error _ => []
    | .ok resolved =>
        (resolved.toResolvedSide (kind := .number)
          (fun env => .present (env.foldl (fun n binding => n + binding.2) 0))).cells.map
            fun cell => match cell with | .present value => some value | _ => none) =
      [some 2, some 3, some 3] := by
  native_decide

/- The correspondence is a successful-resolution guarantee, not an invariant of arbitrary caller-constructed topology values. -/
example :
    ¬ ReopenedStarDomain.EnvironmentCorrespondence
      [] [] .selectedLeaf [] := by
  intro correspondence
  cases correspondence

/- A one-star path over the same two-level tree: level `10` is **bound** and level `20` is reopened.
   Every candidate inherits the bound coordinate at `10` unchanged and varies only at `20`, which is
   why a filter's `$` marker is redundant on a non-reopened level — the Kernel admits both spellings
   there and they fire on identical rows
   ([checkpoint](../../docs/sources/having-filter-probes.md#src-bare-outer-reference-redundant-marker)).
   `starPath_resolveInCapacity_agreeOutsideReopened` is the universal form; these two rows are the separator,
   because a *single* captured coordinate would satisfy the agreement vacuously. -/

example : (innerStarOnly.boundEnvironment [(10, 2)]).toOption = some [(10, 2)] := by
  native_decide

example :
    envsAndTail innerStarOnly completeDocument [(10, 2)]
      = some ([[(10, 2), (20, 1)], [(10, 2), (20, 2)]], false) := by
  native_decide

/-- The other captured row moves every candidate's inherited coordinate with it, so the inheritance
    is read from the prefix rather than fixed by the document. -/
example :
    envsAndTail innerStarOnly completeDocument [(10, 1)]
      = some ([[(10, 1), (20, 1)], [(10, 1), (20, 2)]], false) := by
  native_decide

example : (innerStarOnly.axes.drop innerStarOnly.firstStar).map (·.level) = [20] := by
  native_decide

end A12Kernel.Conformance.StarAddressing
