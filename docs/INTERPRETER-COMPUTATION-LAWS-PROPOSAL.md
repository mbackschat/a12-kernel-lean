# A Lean-proved computation law as an interpreter property

> **Status:** temporary upstream proposal, item IV-P8b of the [interpreter verification checklist](PLAN.md#interpreter-verification-checklist), carried to a12-dmkits by the owner under the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits' handback is accepted, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks a12-dmkits to check one more law this repository proves in Lean as a property of a12-dmkits' interpreter, and to show that it catches a seeded defect. It is one of the two computation laws IV-P8 deferred after two implementer dry runs left their hypotheses open; this request states its hypotheses. The properties, scenarios and tests are a12-dmkits'; this repository supplies the law, its hypotheses and the checks below.

Work starts from a12-dmkits `7048c7a26295e58b198a0b6b68f2af1c510a7b8d` or a successor, beside the four properties IV-P8's handback added at `6e4e02e54`. The interpreter is the `:interpreter` module through its public calls `validate` and `compute` (`DmInterpreter`), on the JVM and on JS, as the existing property pack runs. As for IV-P8, "generated" means curated model scenarios with documents from the pack's deterministic seeds; no model generator or shrinker is requested.

A passing property is evidence over its samples, not a proof that the interpreter satisfies the law. The law's kernel correspondence is the Lean account's, cited below; this request does not re-measure the kernel.

## Law

The law names its Lean theorems in `A12Kernel/Proofs/` at the revision that carries this file, states its hypotheses, and says what to observe, what the scenarios must produce and which seeded defect must turn it red.

### C2 — a computed target's stored value is never read

- **Theorems:** `repeatableNumberPlan_read_pending` and `repeatableNumberPlan_read_completed` (`RepeatableNumberPlan.lean`) for repeatable Number plans, and `scalarComputationRun_documentFor_find_listed` (`ScalarComputationRun.lean`) for scalar runs, where a pending target is absent from the document a later step reads. No single theorem states the end-to-end law; the property is their consequence inside Lean. The account is [spec/09 §3.1](../spec/09-computations.md#31-a-precondition-clear-cascades-as-empty): a compute call strips every computed field's stored value, which then fills no group and is not counted.
- **Law:** every computed target's result is unchanged when the stored values of computed targets change.
- **Result:** the target's typed value after applying `compute(D)`'s outcomes to `D`, as `applyComputations` does: a VALUE action's value, empty after a CLEARED or ERRORED action, and otherwise the stored value, which then equals the computed one by typed equality or is empty beside a clean no value. The change actions themselves are not compared, since they legitimately read the stored value. Values compare by Number value and scale.
- **Hypotheses:** acyclic computations, which the interpreter admits; only the values of computed target cells change, never which cells or rows are placed, since a placement changes group content, so every group and row is placed explicitly, an absent target cell counts as empty, and no row exists only for its target cell; the stored values range over empty, filled and malformed.
- **Scenarios:** producer and consumer chains of Number computations, and at least one consumer that reads group presence beside a producer, such as an alternative whose precondition is `NoGroupFilled` over a fixed group holding only the producer's target, with a fallback alternative, where the producer computes a clean no value, its precondition false, while its stored cell is filled. A value or count consumer such as `NumberOfFilledFields` does not serve: the interpreter reads a cleared producer as empty there whether or not the strip ran, so only a presence read lets a skipped strip show.
- **Seeded defect:** group-presence consumers see a computed target's stored value: the interpreter skips its step that strips computed target cells before group content is judged (IF332).

## Not requested

- The computed Number target's self-validation typing, held back as IV-P8c until this repository corrects its growth model for an all-empty `Sum`, which [spec/03 A.3](../spec/03-empty-and-required.md#a3-what-an-all-empty-selection-folds-to-the-aggregate-identities) makes able to shrink.
- Validity following ERROR severity alone, which `DmInterpreter` exposes no verdict for, and negation exclusivity and exhaustiveness, which need a rule negator outside the multiplatform pack.
- Re-measuring the kernel; shapes beyond each law's hypotheses; a model generator or a shrinker.

## Acceptance

1. C2 runs as a property over a12-dmkits' deterministic samples on the JVM and on JS and passes at the handback revision.
2. The seeded defect, applied in a scratch change that is not committed, turns the property red; the handback records the red run.
3. The scenarios reach every case the Scenarios line requires.
4. The existing property pack, IV-P8's four properties and `:interpreter:check` still pass.

## Handback

Return the following:
- the revision;
- the test names;
- the sample counts;
- the red run of the seeded defect;
- a failure of the law, with its first failing model and document, as an observation for this repository rather than a fix;
- any hypothesis that the interpreter's public calls cannot express.
