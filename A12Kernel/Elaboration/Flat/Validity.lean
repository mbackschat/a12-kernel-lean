module

public import A12Kernel.Elaboration.Flat.Model

@[expose] public section

/-! # Model validity as evidence

Every elaborator refuses an invalid model, so each resolution used to run `FlatModel.validate`, whose passes
scan the whole model pairwise. Lowering a model resolves every operand of every computation and rule, about
25 resolutions each, so the check dominated lowering and grew with the model's size squared per resolution
([performance programme](../../../docs/PLAN.md#performance-and-scalability)). `validate` itself stays as it
is: conformance cases reduce it in the kernel, which a faster form built on well-founded recursion would
block ([LF228](../../../docs/LEAN-FINDINGS.md)).

Elaborators instead read the check's outcome from a `FlatModel.Validity` instance. The low-priority default
instance runs the check where it is read, so a caller that installs nothing behaves as before, and every
theorem stated without an instance speaks of that default. A caller that elaborates a whole model checks it
once: it binds the outcome with `let validity := model.checkValidity`, installs `⟨.pure validity, rfl⟩` with
`have`, never `let`, and passes that instance on. Installing `FlatModel.Validity.run model` directly is not
enough: a lambda that closes over the instance and is passed to a specialized loop such as `List.mapM`
receives a copy of the instance's term, and with it the check, in every iteration
([LF229](../../../docs/LEAN-FINDINGS.md)). Every instance equals `checkValidity` (`FlatModel.Validity.check_eq`), so which instance an
elaborator receives never changes its result, and a function that does not pass the evidence on is only
slower. -/

namespace A12Kernel

/-- A check's outcome, with its proof on success. -/
def checkedOutcome (outcome : Except ResolveError Unit) : Except ResolveError (PLift (outcome = .ok ())) :=
  match outcome with
  | .ok () => .ok ⟨rfl⟩
  | .error error => .error error

theorem checkedOutcome_of_ok {outcome : Except ResolveError Unit} (valid : outcome = .ok ()) :
    checkedOutcome outcome = .ok ⟨valid⟩ := by
  subst valid
  rfl

theorem checkedOutcome_map (outcome : Except ResolveError Unit) :
    (checkedOutcome outcome).map (fun _ => ()) = outcome := by
  cases outcome <;> rfl

/-- `validate`'s outcome, with its proof on success. -/
def FlatModel.checkValidity (model : FlatModel) : Except ResolveError (PLift (model.validate = .ok ())) :=
  checkedOutcome model.validate

/-- Evidence of `validate`'s outcome for `model`, read by elaborators in place of running it. The compiler
must not specialize a function on it: specializing copies the instance's term, and with it the check, into
every loop the function runs ([LF229](../../../docs/LEAN-FINDINGS.md)). The outcome is a thunk because an
instance argument is built at the call: a strict field made every call that synthesizes the default run
the check whether or not the callee reads it, and checking the scaling guard's rules grew from 7.9 to
180G instructions at 64 blocks once evidence-taking callees spread below callers that install none
(2026-11-28). -/
@[nospecialize] class FlatModel.Validity (model : FlatModel) : Type where
  check : Thunk (Except ResolveError (PLift (model.validate = .ok ())))
  check_eq : check.get = model.checkValidity

/-- Run the check where the evidence is read: the default for a caller that installs nothing, which then
runs the check once per call that reads it. -/
instance (priority := low) FlatModel.Validity.run (model : FlatModel) : FlatModel.Validity model :=
  ⟨.mk fun _ => model.checkValidity, rfl⟩

/-- `validate`'s outcome as the evidence in scope reports it. -/
def FlatModel.validated (model : FlatModel) [validity : FlatModel.Validity model] : Except ResolveError Unit :=
  validity.check.get.map fun _ => ()

theorem FlatModel.validated_eq (model : FlatModel) [validity : FlatModel.Validity model] :
    model.validated = model.validate := by
  unfold validated
  rw [validity.check_eq]
  exact checkedOutcome_map _

theorem FlatModel.validate_of_validated {model : FlatModel} [FlatModel.Validity model]
    (valid : model.validated = .ok ()) : model.validate = .ok () :=
  model.validated_eq ▸ valid

theorem FlatModel.isOk_of_validated {model : FlatModel} [FlatModel.Validity model]
    (valid : model.validated.isOk = true) : model.validate.isOk = true :=
  model.validated_eq ▸ valid

end A12Kernel
