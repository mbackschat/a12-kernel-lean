module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableContainingLocks
public meta import A12Kernel.Reference.Dm.ComputationTableContainingLocks

@[expose] public section

/-! # A self-group read beside a producer it does not retain, in another table of the analysis

The [self-group capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/MANIFEST.sha256)
runs FC1b's `self-group` controls. Root `Dst` holds a stored Number `Z` and targets `E`, reading
`[/Aux/Sub/C] >= 1`, and `E5`, reading `GroupFilled(/Aux/Sub)`, each giving 1, then `[/Dst/Z] >= 0`, giving 2.
Root `Aux` holds a stored `A`, a fixed `Sub` of `C` giving 1 under `GroupFilled(/Aux)`, a self-group read,
and `Y` with `GroupFilled(/Aux) => 3` and a second declaration giving 2. In `QSelf…` that second declaration is
unconditional; spec/09 §1.1 omits the absent condition, so `Y` protects `Aux`, `C`'s read does not retain `Y`
and `Y`'s read does not retain `C`, leaving the pair unordered while `Y` fills `Aux` on every document. In
`QSelfOk…` it is guarded by `GroupFilled(/Aux)` too, so `Y` fills only an `Aux` already holding content.

The Kernel runs computed fields in the least topological order of their full names
([spec/09 §1.1](../../../spec/09-computations.md#11-group-derived-scheduling-dependencies)). `CY` and `YC`
declare `Sub` before or after `Y`, `Aux…` declares `Aux` before `Dst`, and `B…` renames `Y` to `B`: only the
rename moves the producer ahead of `C`, which then reads `Aux` filled on every document. `QSelfDeep` and
`QSelfDeepRule` rename `C` to `Z`, its computation `ZComp` or `AComp`, and `QSelfFlat` moves `C` into `Aux`, its
computation `ZComp`; `QOrderKahn` separates Kahn's walk from a depth-first sort and `QOrderPass` from a sweep
in name order running each field as soon as its producers have run. `QSelfOkE` and
`QSelfOkE5` replay `E` and `E5` as FC1 `tables` does; `QSelfOkC` replays `C` with its computation dropped and
its probes and copy in a new root `Tdg`. -/

namespace A12Kernel.Dm.ComputationTableSelfGroupLocks

open Lean ComputeCapture ComputationTableControlLocks ComputationTableContainingLocks

/-- A model or replay of the capture, with its request and artifact. -/
private def files : String → Option (String × String × String)
  | "CY" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfCY.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfCY.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfCY.json")
  | "YC" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfYC.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfYC.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfYC.json")
  | "AuxCY" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfAuxCY.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfAuxCY.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfAuxCY.json")
  | "AuxYC" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfAuxYC.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfAuxYC.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfAuxYC.json")
  | "BCY" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfBCY.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfBCY.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfBCY.json")
  | "BYC" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfBYC.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfBYC.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfBYC.json")
  | "Deep" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfDeep.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfDeep.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfDeep.json")
  | "DeepRule" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfDeepRule.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfDeepRule.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfDeepRule.json")
  | "Flat" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfFlat.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfFlat.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfFlat.json")
  | "Kahn" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QOrderKahn.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QOrderKahn.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QOrderKahn.json")
  | "Pass" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QOrderPass.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QOrderPass.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QOrderPass.json")
  | "OkCY" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfOkCY.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfOkCY.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfOkCY.json")
  | "OkYC" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfOkYC.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfOkYC.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfOkYC.json")
  | "OkE" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfOkE.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfOkE.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfOkE.json")
  | "OkE5" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfOkE5.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfOkE5.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfOkE5.json")
  | "OkC" => some (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfOkC.json", include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/request-QSelfOkC.json",
      include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/artifact-QSelfOkC.json")
  | _ => none

/-- One agreeing run of a model or replay. -/
private def capture (name : String) : Option (List (List ComputedOutcome)) := do
  let (model, request, artifact) ← files name
  agreedOutcomes model request artifact

/-- `E`'s value on the document lacking both roots, the capture's first row. -/
private def eWithoutRoots (name : String) : Option (Option String) := do
  pure ((← capture name).head?.bind (valueAt · "Dst/E"))

/-- Every model agrees with the Kernel on every row. Declaration order moves neither producer; the names do:
with `Y`, `C` runs first and clears where `Aux` holds no stored content, so `E` selects its second
alternative there; with `B`, `B`'s unconditional 2 fills `Aux` first and `E` holds 1. `Deep`, `DeepRule` and
`Flat` separate the full name from the simple name, the computation's name and its id: each runs the
self-group reader first, as only the full name orders it. -/
example : (["CY", "YC", "AuxCY", "AuxYC", "BCY", "BYC", "Deep", "DeepRule", "Flat"].mapM eWithoutRoots) ==
    some [some "value 2", some "value 2", some "value 2", some "value 2", some "value 1", some "value 1",
      some "value 2", some "value 2", some "value 2"] := by
  native_decide

/-- In `QOrderKahn`, `A` reads `Z` and each of `A` and `M` omits the other from its read of `Aux`. Taking the
least ready full name runs `M` before `Z` and `A`, so `A` reads `Aux` filled and holds `Z` + 1 on every
document; a depth-first sort visiting fields by name would run `A` before `M`, on an empty `Aux`. -/
example : ((capture "Kahn").map fun rows => rows.map (valueAt · "Aux/A")) ==
    some [some "value 2", some "value 2", some "value 2"] := by
  native_decide

/-- In `QOrderPass`, `/R/A` and `/R/Y` read `R`, omit each other and wait for `/R/Mid/Z`, which clears without
`/S/W`. Kahn runs the least ready name after `Z`, so `A` runs on an empty `R` and clears, where a sweep in name
order running each field as soon as its producers have run would run `Y` after `Z` and `A` would hold 1. -/
example : ((capture "Pass").map fun rows => rows.map (valueAt · "R/A")) == some [none, none, some "value 1"] := by
  native_decide

/-- The DM reader's walk (`kernelOrderedSteps`) against its definition, the plan's order over the steps sorted
by full name, on every model; `QOrderKahn` sorts `A` before its producer `Z`. -/
private def ordersAgree (name : String) : Option Bool := do
  let (modelText, _, _) ← files name
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let validity := dm.flat.checkValidity
  have : FlatModel.Validity dm.flat := ⟨.pure validity, rfl⟩
  let lowered ← lowered? dm
  let steps := lowered.map (·.toMixedStep builtinStringPatternCompiler)
  let key := fun (step : MixedComputationStep dm.flat builtinStringPatternCompiler) =>
    ((dm.flat.fieldWithId? step.targetField).map fun field => "/" ++ "/".intercalate field.path).getD ""
  let sorted := steps.mergeSort fun a b => !decide (key b < key a)
  let reference := computationAuthoredOrder MixedComputationStep.targetField (mixedComputationDependencies sorted)
    sorted.length sorted
  pure ((kernelOrderedSteps steps).map (·.targetField) ==
    reference.map (·.targetField))

example : ["CY", "YC", "AuxCY", "AuxYC", "BCY", "BYC", "Deep", "DeepRule", "Flat", "Kahn", "Pass", "OkCY", "OkYC",
    "OkE", "OkE5", "OkC"].all (ordersAgree · == some true) := by
  native_decide

/-- With `Y` guarded by `GroupFilled(/Aux)` in both declarations, `Y` fills only an `Aux` already holding
content, so either order leaves `C`'s read unchanged and both declaration orders agree; the replays of `E` and
`E5` beside their tables, and of `C` from `Tdg`, read what `QSelfOkCY` shows. `C`'s lone alternative falls
through wherever `Aux` holds no stored content, a gap. -/
example : (do
    let original ← capture "OkCY"
    let other ← capture "OkYC"
    let e := under (← capture "OkE") "Dst/"
    let e5 := under (← capture "OkE5") "Dst/"
    let c := under (← capture "OkC") "Tdg/"
    pure (original == other,
      ← answersOver e "E", faithful original e "E" "Dst/E" false,
      ← answersOver e5 "E5", faithful original e5 "E5" "Dst/E5" false,
      ← answersOver c "C" 1, faithful original c "C" "Aux/Sub/C" true (alternatives := 1))) ==
    some (true, answer true [true, true] true false false, true, answer true [true, true] true false false, true,
      answer true [true] false true false, true) := by
  native_decide

end A12Kernel.Dm.ComputationTableSelfGroupLocks
