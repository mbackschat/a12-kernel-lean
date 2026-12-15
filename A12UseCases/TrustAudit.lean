import A12UseCases
import A12Kernel.Trust.Environment

/-!
The use cases' share of the trust audit: every declaration outside the `Conformance/` folders, then the
registry of their public theorems. `A12Kernel/TrustAudit.lean` owns the theory's.
-/

open Lean Lean.Elab Command

private def isAuditedUseCaseModule (moduleName : Name) : Bool :=
  moduleName.getRoot == `A12UseCases && !moduleName.components.contains `Conformance

run_cmd do
  let (moduleCount, declarationCount) ←
    A12Kernel.Trust.auditImportedModules isAuditedUseCaseModule
  logInfo m!"environment trust audit passed: {declarationCount} declarations in {moduleCount} modules"

#print axioms A12UseCases.Transform.FieldRelocation.relates_of_check
#print axioms A12UseCases.Transform.FieldRelocation.relocatedDocuments_agree
#print axioms A12UseCases.Transform.FieldRelocation.relocatedRequirements
#print axioms A12UseCases.Transform.FieldRelocation.relocatedFindings
#print axioms A12UseCases.Transform.FieldRelocation.relocatable_covers
#print axioms A12UseCases.Transform.FieldRelocation.relocation_preserves_validation
#print axioms A12UseCases.Transform.FieldRelocation.rename_crosses_every_group
