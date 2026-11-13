# Q1 rule reachability in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, item Q2-P11 of the [Q2 preparation checklist](PLAN.md#q2-preparation-checklist), carried to a12-dmkits by the owner under the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, adds **rule reachability** to the test data generator: for one authored rule of a model, whether some document makes it fire, with a witness document when one does. A rule no document fires is dead. a12-dmkits' [feature gaps](../../a12-rulekit/docs/FEATURE-GAPS.md#4-deferred--out-of-scope--wont-build) record its condition-level precursor as Q1, deferred behind a reopen trigger, and the generator spec excludes "Q1 condition reachability"; the owner's consumer order of 2026-10-30 reopens it, Q2-P8 restates it at rule level, and it takes a fresh gap ID there.

The question reuses the generator a12-dmkits handed back for Q2-P10 at `d2ac4c039`, implementation `3f4574c17`: profile `test-data-v1`, kernel 31.3.1, DM 29.8.0, the encoder, solver protocol, model check and row bounds, unchanged in meaning, and the interpreter replay, whose acceptance check Q1 replaces by the firing check below. `model generate-test-data` and `model detect-contradictions` keep their semantics and result bytes. Work starts from `feature/q2` at `2b724e0f1` or a successor.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| The question | [Q2-P11 `question`](PLAN.md#q2-preparation-checklist) | `reachable` in [`RuleReachabilityControlLocks.lean`](../A12Kernel/Reference/Dm/RuleReachabilityControlLocks.lean), over every listed document, a superset of the searched ones; on the control capture the two give the same answers |
| Why a firing, not a condition's truth | [Q2-P11 `level`](PLAN.md#q2-preparation-checklist) | — |
| What a result names | [Q2-P11 `result`](PLAN.md#q2-preparation-checklist) | — |
| Separating controls | [Q2-P11 `controls`](PLAN.md#q2-preparation-checklist), [controls checkpoint](sources/kernel-31-calibration-probes.md#src-q1-reachability-controls) | [`RuleReachabilityControlLocks.lean`](../A12Kernel/Reference/Dm/RuleReachabilityControlLocks.lean) |

In short: a rule `ρ` fires on a document when full validation reports its message, at any severity, INFO and WARNING included. The model's other rules constrain nothing, since firing is not acceptance: they may fire beside `ρ`, at any severity. Firing includes the content gate of [spec/03 §A.4](../spec/03-empty-and-required.md#a4-the-row-gate--where-the-substitutions-stop), which decides whether `ρ` is evaluated at a root without content. The pointers decide where this summary is shorter.

## The searched documents

The searched documents are exactly those the generator searches for Q2 under `test-data-v1`'s sample form: within its row bounds, every cell unfilled or holding a value inside its Q2-P3 domain, and every absolute-required cell of an instantiated row filled. Absent and present-empty cells are one unfilled state there, as the generator already decodes them. So `solverReportedUnsatWithinBounds` means that no searched document fires `ρ`. Two kinds of document are not searched: one holding a formally invalid value and one leaving a required cell empty. Whether a rule can fire only on such a document is not established in this repository.

## Responsibilities

- **a12-dmkits** encodes "`ρ` fires" in place of the acceptance relation, constrains no other rule, and replays each decoded witness through the interpreter: the witness is `verifiedSat` only when the replay holds a message whose `rulePath` is `ρ`'s; a replay the interpreter does not support stays `replayRejected`.
- **Repeatable groups.** `ρ` fires when it fires in any frame its iteration visits. No gate checks this, since no control holds a repeatable group.
- **Admission is the generator's.** It stays whole-model, so a model the generator refuses answers every rule with that refusal.
- **A rule the encoder skips as eliminated metadata,** a whole-rule `Length` comparison over a raw field ([spec/06 §A.1](../spec/06-strings-and-enumerations.md#a1-raw-type-strings-novaluevalidation)), never fires: its firing is encoded as false and submitted like any other goal, so the solver answers it. No gate checks this, since no control holds a raw field.
- **This repository** owns the semantics in `spec/` and the contract in Q2-P11, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Public surface

Recommended, a12-dmkits deciding: a verb of its own, for example `model detect-dead-rules`, asking every authored rule of the model by default and one rule given by its element path, repeatable. It is not an option of `model detect-contradictions`, which asks whether the model accepts documents, a different question. A path naming no authored rule is a usage error, not a result.

## Versioned bytes of a result

Per rule: its element path, its severity, and the generator's result for the question under the generator's labels. On `verifiedSat` the result carries the witness document and the interpreter's message set. On `solverReportedUnsatWithinBounds` it carries `declaredCapacities` and `searchedRowBounds`. A Q1 result names no acceptance relation, since none applies. The result names its own contract revision, the a12-kernel-lean revision the hand-off pins, in a field of its own. The byte layout is a12-dmkits'.

## Acceptance gates

1. **Controls.** For the retained control model [`QReach.json`](../evidence/kernel-31.3.1/captures/q1-controls-2026-11-13/QReach.json): `Dead`, `BoundDead`, `GateDead` and `RequiredDead` are answered `solverReportedUnsatWithinBounds`; `Live`, `LiveWarning`, `BoundLive`, `Unbounded`, `EmptyLive` and `RequiredLive` are answered `verifiedSat`.
2. **Witness agreement.** Every witness of gate 1 fires its rule under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1, both strategies agreeing; on the kernel side a firing is the rule's code, unique in the control model.
3. **Seeded mutations.** One mutant at each named seam is killed by a control answer. A kill is any answer other than the expected one, `replayRejected` included.
   - Either acceptance relation kept as a constraint, so other rules constrain the search: killed by `LiveWarning`, which fires only where `Live` fires beside it at ERROR, and under the message-free relation also by `Live`.
   - The existing `severity != ERROR` skip applied to `ρ`, so a WARNING or INFO `ρ` is encoded as never firing: killed by `LiveWarning`.
   - A root without content gated for every rule, ignoring the rules that can fire on empty: killed by `EmptyLive`, which fires only where neither `N` nor `M` is filled.
   - The content gate ignored for content-only rules: killed by `GateDead`.
   - A declared `maxValue` left out of the cell domain: killed by `BoundDead`.
   - The required-filled constraint dropped, so a required cell is searched empty and read as plain empty: killed by `RequiredDead`.

## Handback

The committed a12-dmkits revision and the one command that runs gates 1 to 3, together with the test data generator's gates 1 to 4, Q2-P9's and Q2-P10's gates still passing at that revision. Per control rule: the answer and its witness. The mutation kill table. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Condition-level truth behind the gates; documents holding formally invalid values or leaving a required cell empty; partial validation; co-firing of two rules; computations and Q3; certified UNSAT.
