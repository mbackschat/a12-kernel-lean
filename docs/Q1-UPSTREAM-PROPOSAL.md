# Q1 rule reachability in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, item Q2-P11 of the [Q2 preparation checklist](PLAN.md#q2-preparation-checklist), carried to a12-dmkits by the owner under the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, adds **rule reachability** to the test data generator: for one authored rule of a model, whether some document makes it fire, with a witness document when one does. A rule no document fires is dead. a12-dmkits' [feature gaps](../../a12-rulekit/docs/FEATURE-GAPS.md#4-deferred--out-of-scope--wont-build) record this question as Q1, deferred behind a reopen trigger; the owner's consumer order of 2026-10-30 reopens it, and it takes a fresh gap ID there.

The question reuses the generator a12-dmkits handed back for Q2-P10 at `d2ac4c039`, implementation `3f4574c17`: profile `test-data-v1`, kernel 31.3.1, DM 29.8.0, the encoder, solver protocol, interpreter replay, model check and row bounds, unchanged in meaning. `model generate-test-data` and `model detect-contradictions` keep their semantics and result bytes. Work starts from `feature/q2` at `2b724e0f1` or a successor.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| The question | [Q2-P11 `question`](PLAN.md#q2-preparation-checklist) | `reachable` in [`RuleReachabilityControlLocks.lean`](../A12Kernel/Reference/Dm/RuleReachabilityControlLocks.lean) |
| Why a firing, not a condition's truth | [Q2-P11 `level`](PLAN.md#q2-preparation-checklist) | — |
| What a result names | [Q2-P11 `result`](PLAN.md#q2-preparation-checklist) | — |
| Separating controls | [Q2-P11 `controls`](PLAN.md#q2-preparation-checklist), [controls checkpoint](sources/kernel-31-calibration-probes.md#src-q1-reachability-controls) | [`RuleReachabilityControlLocks.lean`](../A12Kernel/Reference/Dm/RuleReachabilityControlLocks.lean) |

In short: a rule `ρ` fires on a document when full validation reports its message, whatever its severity. The model's other rules constrain nothing, since firing is not acceptance: they may fire beside `ρ`, at any severity. Firing includes every gate the kernel applies before a condition counts: the content gate of spec/03 §A.4, a formal finding making a cell not-check-relevant, and a required empty cell being not-check-relevant (spec/02 §B.2). The pointers decide where this summary is shorter.

## The searched documents

The searched documents are those the generator already represents: within `test-data-v1`'s row bounds, each cell absent, present and empty, or holding a value inside its Q2-P3 domain. Unlike Q2, a required cell may be empty, since an empty required cell is part of what decides firing. A document holding a formally invalid value is not searched: `solverReportedUnsatWithinBounds` therefore means that no searched document fires the rule, not that no document whatever does. Whether a rule can fire only on a document with an invalid value is not established in this repository.

## Responsibilities

- **a12-dmkits** encodes "`ρ` fires" in place of the acceptance relation, keeps every other rule unconstrained, and replays each decoded witness through the interpreter: the witness is `verifiedSat` only when the replay's message set holds `ρ`'s message.
- **This repository** owns the semantics in `spec/` and the contract in Q2-P11, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Public surface

Recommended, a12-dmkits deciding: a verb of its own, for example `model detect-dead-rules`, asking every authored rule of the model by default and one rule given by its element path, repeatable. It is not an option of `model detect-contradictions`, which asks whether the model accepts documents, a different question. A path naming no authored rule is a usage error, not a result.

## Versioned bytes of a result

Per rule: its element path, its severity, and the generator's result for the question under the generator's labels. On `verifiedSat` the result carries the witness document and the interpreter's message set. On `solverReportedUnsatWithinBounds` it carries `declaredCapacities` and `searchedRowBounds`. The result names its own contract revision, the a12-kernel-lean revision the hand-off pins, in a field of its own. The byte layout is a12-dmkits'.

## Acceptance gates

1. **Controls.** For the retained control model [`QReach.json`](../evidence/kernel-31.3.1/captures/q1-controls-2026-11-13/QReach.json): `Dead`, `BoundDead`, `GateDead` and `RequiredDead` are answered `solverReportedUnsatWithinBounds`; `Live`, `LiveWarning`, `BoundLive`, `Unbounded`, `EmptyLive` and `RequiredLive` are answered `verifiedSat`.
2. **Witness agreement.** Every witness of gate 1 fires its rule under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1, both strategies agreeing.
3. **Seeded mutations.** One mutant at each named seam is killed by a control answer:
   - the acceptance relation kept, so other rules constrain the search, killed by `Live`, which fires only where `LiveWarning` fires beside it;
   - only ERROR rules counted as firing, killed by `LiveWarning`;
   - a required empty cell read as an ordinary empty cell, killed by `RequiredDead`;
   - a rule evaluated only at a root holding a filled cell, killed by `EmptyLive`, which fires only where neither `N` nor `M` is filled;
   - declared bounds left out of the cell domains, killed by `BoundDead`.

## Handback

The committed a12-dmkits revision and the one command that runs gates 1 to 3, together with the test data generator's gates 1 to 4, Q2-P9's and Q2-P10's gates still passing at that revision. Per control rule: the answer and its witness. The mutation kill table. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Condition-level truth behind the gates; documents holding formally invalid values; partial validation; co-firing of two rules; computations and Q3; certified UNSAT.
