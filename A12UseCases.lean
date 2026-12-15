module

/-
Root of the `A12UseCases` library: what is built on the `A12Kernel` theory for one consumer task, kept
apart from it. `docs/ARCHITECTURE.md` states the layout and the one-way dependency.
-/
public import A12UseCases.Transform.FieldRelocation.Check
public import A12UseCases.Transform.FieldRelocation.Proofs.Relation
public import A12UseCases.Transform.FieldRelocation.Proofs.Documents
public import A12UseCases.Transform.FieldRelocation.Proofs.Rules
public import A12UseCases.Transform.FieldRelocation.Conformance.Check
