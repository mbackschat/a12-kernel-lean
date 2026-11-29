module

public import A12Kernel.Reference.Dm.Compute

@[expose] public section

namespace A12Kernel.Dm

/-- Lower the complete model or refuse before execution. Dropping a refused producer would expose
its stale stored value; dropping another declaration for the same target would truncate its
alternative table (spec/09 §§1, 3.1). `runComputations`
remains a fragment evaluator and cannot certify completeness against a DM model. -/
def lowerModelComputations (model : DmModel) [FlatModel.Validity model.flat] (language : Language) :
    Lowering (List (LoweredComputation model.flat)) := do
  admitDeclarations model.declarations
  if !model.refusals.isEmpty then
    throw { construct := "ComputationModel", detail := "model contains refused declarations" }
  let views := JoinedViews.of model.flat
  model.computations.mapM fun computation =>
    (lowerComputationIn model.flat views language computation).map (·.2)

/-- Run the complete model, or refuse it before execution. -/
def runModelComputations (model : DmModel) (language : Language) (world : World)
    (prepared : PreparedFlatStringContext model.flat compilePattern)
    (checked : CheckedDocument model.flat) : Lowering (List ComputedOutcome) := do
  let lowered ← lowerModelComputations model language
  if lowered.isEmpty then return []
  runComputations world prepared checked lowered

end A12Kernel.Dm
