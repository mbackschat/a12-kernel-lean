# Two Lean-proved computation laws as interpreter properties

> **Status:** temporary upstream proposal, items IV-P8b and IV-P8c of the [interpreter verification checklist](../PLAN.md#interpreter-verification-checklist), carried to a12-dmkits by the owner under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits' handback is accepted, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks a12-dmkits to check two more laws this repository proves in Lean as properties of a12-dmkits' interpreter, and to show for each that it catches a seeded defect. They are the two computation laws IV-P8 deferred after implementer dry runs left their hypotheses open; this request states those hypotheses. The properties, scenarios and tests are a12-dmkits'; this repository supplies the laws, their hypotheses and the checks below.

Work starts from a12-dmkits `6dbe30737df999f82ac40b02743806d567f7f19b` or a successor, beside the IV-P8 properties P1–P4 with their N1 and N2 controls that IV-P8's handback added at `6e4e02e54` (`PartialCompletionLawPropertyTest`, `RuleMetadataLawPropertyTest`, `RequiredComputationLawPropertyTest`). The interpreter is the `:interpreter` module through its public calls `validate`, `compute` and `applyComputations` (`DmInterpreter`), on the JVM and on Kotlin/JS, as the existing property pack runs. As for IV-P8, "generated" means curated model scenarios with documents from the pack's deterministic seeds; no model generator or shrinker is requested.

A passing property is evidence over its samples, not a proof that the interpreter satisfies the law. A law's kernel correspondence is the Lean account's, cited below; this request does not re-measure the kernel.

## Laws

Each law names its Lean theorems in `A12Kernel/Proofs/` at the revision that carries this file, states its hypotheses, and says what to observe, what the scenarios must produce and which seeded defect must turn it red. "Type" is `MsgType.VALUE` or `MsgType.OMISSION`.

### C1 — the computed Number target's self-validation message

- **Theorems:** `computedNumberSelfValidation_notFired_iff`, `_closed_value`, `_below_omission_iff`, `_above_omission_iff`, `_above_value` and `starredChannels_separate_at_capacity` (`ComputationSelfValidation.lean`), whose `below` and `above` name the computed value's side of the stored one, the reverse of this law's wording; the account is [spec/09 §6](../../spec/09-computations.md#6-the-implicit-validation-rule-precisely) with the `Sum` directions of [spec/03 A.3](../../spec/03-empty-and-required.md#a3-what-an-all-empty-selection-folds-to-the-aggregate-identities).
- **Law:** under `validate`, a computed Number target whose stored value differs from its computed value under the normalized comparison carries its implicit message, and one whose stored value is equal carries none. With one alternative the target carries at most one message with its computation's code. When the stored value is above the computed one, the message types OMISSION exactly when some operand can still rise; when it is below, exactly when some operand can still fall; VALUE otherwise.
- **Rise and fall:** a filled-group count rises while a fixed group it counts is empty or a starred group it counts is below its declared capacity, and never falls. A `Sum` rises while a row can be added or one of the summed field's cells in an instantiated row is empty; while it can rise it also falls if none of those cells holds a value, a present `0` counting as a value, or if the summed field is signed, that is not `positivesOnly`.
- **Computed value:** the operation evaluated over `D` as stored, as `validate` reads it. Under these hypotheses no operand reads a computed cell, so it equals the value `applyComputations(D)` writes to the target, which the property may read. A starred count counts every instantiated row within capacity, an empty one included ([spec/02 A.4.8](../../spec/02-logic-and-formal-errors.md#a48-numberoffilledgroups)).
- **Hypotheses:**
  - The rule is decided: the stored target is filled with a formally valid value, since a malformed one draws its format finding and no implicit message; and no operand cell draws a formal finding, a sign in a `positivesOnly` field included, so no operand group holds only malformed content, which validation leaves undecided while the computation counts it. Operand groups hold only Number fields, each cell absent or holding a valid value.
  - No operand is a computed field, and no operand group holds one, so the operation reads the same cells under `validate` as under `compute`.
  - One alternative with no precondition and no common precondition, no tolerance band, `Exact` rounding, and no row beyond the declared capacity.
  - Every computation is named, declares no `errorCode`, and the property finds its implicit message by that name as the message code.
  - The target is a nonrepeatable, signed Number field, so a seed below a computed `0` can be stored.
  - The operands combine with `+` only, so each operand's rise moves the computed value up and its fall moves it down.
  - The operands are of these kinds: `NumberOfFilledGroups` over two fixed groups, or over a fixed group beside a starred group (one fixed group alone is refused with `MVK_PARAMSIZE_INVALIDGN`); `NumberOfFilledGroups` over a starred group; and a single-operand `Sum(G*/F)`, signed or `positivesOnly`. A fixed group has no repeatable ancestor or descendant, so a group such as `G*/Fixed` is out of scope, and holds at least one field. A starred group `G` has finite declared capacity, no starred ancestor and no `Having` filter, and `F` is declared directly in `G`.
  - The operand groups are pairwise disjoint, none is the root, and the target lies outside every one of them.
  - Every Number field and the target declare scale 0, so no comparison meets the scale gate of [spec/04 §1.2](../../spec/04-numbers-and-decimals.md#12-the-equality-scale-gate-and-its-waiver), whose `none` capability of `Sum` is unmeasured.
- **Observe:** the implicit message's presence and type under `validate`.
- **Scenarios:** Number computations over the operand kinds above; stored values equal to, above and below the computed value; starred groups below and at capacity, with empty and filled rows; a signed and a `positivesOnly` `Sum`, each with the stored target below the computed value, with no row, all rows empty, a present `0` beside an empty cell and every cell filled below capacity; at least one scenario each where a message types OMISSION and VALUE on either side of the computed value.
- **Seeded defect:** the type ignores the side: a stored value below the computed one types as if it were above, reading rise in place of fall, wherever the interpreter derives this typing.

### C2 — a computed target's stored value is never read

- **Theorems:** `repeatableNumberPlan_read_pending` and `repeatableNumberPlan_read_completed` (`RepeatableNumberPlan.lean`) for repeatable Number plans, and `scalarComputationRun_documentFor_find_listed` (`ScalarComputationRun.lean`) for scalar runs, where a pending target is absent from the document a later step reads. No single theorem states the end-to-end law; the property is their consequence inside Lean. The account is [spec/09 §3.1](../../spec/09-computations.md#31-a-precondition-clear-cascades-as-empty): a compute call strips every computed field's stored value, which then fills no group and is not counted.
- **Law:** every computed target's result is unchanged when the stored values of computed targets change.
- **Result:** the target's typed value in `applyComputations(D)`: a retained VALUE action's value, empty after a retained CLEARED or ERRORED action, and otherwise the stored value, which then equals the computed one by typed equality or is empty beside a clean no value. The change actions themselves are not compared, since they legitimately read the stored value. Values compare by Number value and scale.
- **Hypotheses:** acyclic computations, which the interpreter admits; a computed target cell may vary over absent, empty, filled and malformed, absent counting as empty; no other cell, and no group or row placement, changes between variants, since a placement changes group content, so every group and row is placed explicitly and no row exists only for its target cell.
- **Scenarios:** producer and consumer chains of Number computations, and at least one consumer that reads group presence beside a producer, such as an alternative whose precondition is `NoGroupFilled` over a fixed group holding only the producer's target, with a fallback alternative, where the producer computes a clean no value, its precondition false, while its stored cell is filled. A value or count consumer such as `NumberOfFilledFields` does not serve: the interpreter reads a cleared producer as empty there whether or not the strip ran, so only a presence read lets a skipped strip show.
- **Seeded defect:** group-presence consumers see a computed target's stored value: the interpreter skips its step that strips computed target cells before group content is judged (IF332).

## Not requested

- A fixed group below a starred level as a C1 operand, whose rise is per reopened instance rather than per group; a nested, filtered or multi-operand `Sum`; scales other than 0.
- Validity following ERROR severity alone, which `DmInterpreter` exposes no verdict for, and negation exclusivity and exhaustiveness, which need a rule negator outside the multiplatform pack.
- Re-measuring the kernel; shapes beyond each law's hypotheses; a model generator or a shrinker.

## Acceptance

1. C1 and C2 each run as a property over a12-dmkits' deterministic samples on the JVM and on JS and pass at the handback revision.
2. Each seeded defect, applied in a scratch change that is not committed, turns its property red; the handback records the red run.
3. The scenarios reach every case the Scenarios lines require.
4. The existing property pack, IV-P8's P1–P4, N1 and N2 and `:interpreter:check` still pass.

## Handback

Return the following:
- the revision;
- the test names per law;
- the sample counts;
- the red runs of the seeded defects;
- any law that fails, with its first failing model and document, as an observation for this repository rather than a fix;
- any hypothesis that the interpreter's public calls cannot express.
