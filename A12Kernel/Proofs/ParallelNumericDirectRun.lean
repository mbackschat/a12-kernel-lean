module

public import A12Kernel.Elaboration.ParallelNumericDirectRun
public import A12Kernel.Proofs.ParallelComputationClearingPlan
import all A12Kernel.Elaboration.ParallelNumericDirectRun
import all A12Kernel.Proofs.ParallelComputationClearingPlan

@[expose] public section

/-! # Direct parallel Number-computation laws -/

namespace A12Kernel

theorem checkedIsolatedParallelNumericDirectRun_wellFormed
    (checked : CheckedIsolatedParallelNumericDirectRun model) :
    checked.WellFormed :=
  ⟨checkedParallelNumericTargetRoute_wellFormed checked.route,
    fun additional _ =>
      checkedParallelNumericTargetRoute_wellFormed additional,
    checked.routeTargetsCoherent, checked.guardExcludesTarget,
    checked.expressionExcludesTarget, checked.guardAdmitted,
    checked.expressionOperandsAdmitted,
    checked.expressionAdmitted, checked.expressionAuthoring,
    checked.operandScopesAvailable,
    checked.operationScaleOwned, checked.operationScaleAdmitted⟩

/-- A checked repeatable Number operation's guard bans no read of its own target and its expression
does not read it; a positive read of the target's containing group stays admitted. -/
theorem checkedIsolatedParallelNumericDirectRun_excludes_target
    (checked : CheckedIsolatedParallelNumericDirectRun model) :
    checked.forbidsField checked.route.targetField = false := by
  simp [CheckedIsolatedParallelNumericDirectRun.forbidsField,
    checked.guardExcludesTarget, checked.expressionExcludesTarget]

/-- Executable-target filtering preserves the primary join's target field. -/
theorem parallelNumericExecutableTargets_own_primary_target
    (primary : CheckedParallelTargetJoin model)
    (additional : List (CheckedParallelTargetJoin model))
    (preliminary : CheckedIndexPreliminary model)
    (targets : List ParallelNumericTargetCoverage)
    (executed :
      CheckedIsolatedParallelNumericDirectRun.executableTargets
        primary additional preliminary = .ok targets) :
    ∀ target ∈ targets,
      target.address.field = primary.targetField := by
  unfold CheckedIsolatedParallelNumericDirectRun.executableTargets
    CheckedIsolatedParallelNumericDirectRun.targetCoverage at executed
  cases primaryResult : primary.targetCoverage preliminary with
  | error error =>
      simp [primaryResult, Except.mapError, Bind.bind, Except.bind]
        at executed
  | ok primaryCoverage =>
      simp [primaryResult, Except.mapError, Bind.bind, Except.bind]
        at executed
      split at executed
      · contradiction
      · change Except.ok _ = Except.ok targets at executed
        cases executed
        rename_i _ coverage covered
        split at covered
        · contradiction
        · change Except.ok _ = Except.ok coverage at covered
          cases covered
          intro target member
          obtain ⟨original, primaryMember, rfl⟩ :=
            List.mem_map.mp (List.mem_filter.mp member).1
          exact parallelTargetJoin_coverage_owns_target
            primary preliminary primaryCoverage primaryResult original primaryMember

/-- Executable-target filtering preserves exact address uniqueness from primary coverage. -/
theorem parallelNumericExecutableTargets_addresses_nodup
    (primary : CheckedParallelTargetJoin model)
    (additional : List (CheckedParallelTargetJoin model))
    (preliminary : CheckedIndexPreliminary model)
    (targets : List ParallelNumericTargetCoverage)
    (executed :
      CheckedIsolatedParallelNumericDirectRun.executableTargets
        primary additional preliminary = .ok targets) :
    (targets.map (·.address)).Nodup := by
  unfold CheckedIsolatedParallelNumericDirectRun.executableTargets
    CheckedIsolatedParallelNumericDirectRun.targetCoverage at executed
  cases primaryResult : primary.targetCoverage preliminary with
  | error error =>
      simp [primaryResult, Except.mapError, Bind.bind, Except.bind]
        at executed
  | ok primaryCoverage =>
      simp [primaryResult, Except.mapError, Bind.bind, Except.bind]
        at executed
      split at executed
      · contradiction
      · change Except.ok _ = Except.ok targets at executed
        cases executed
        rename_i _ coverage covered
        split at covered
        · contradiction
        · change Except.ok _ = Except.ok coverage at covered
          cases covered
          apply (List.filter_sublist.map (fun target : ParallelNumericTargetCoverage => target.address)).nodup
          simpa [List.map_map, Function.comp_def] using parallelTargetJoin_coverage_addresses_nodup
            primary preliminary primaryCoverage primaryResult

end A12Kernel
