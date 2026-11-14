# FC5 and FC6: parent-relative requiredness and the global role in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of items FC5 and FC6 of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, narrows the `relativeRequiredness` refusal and retires the `globalRoles` refusal of the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, under a new profile `test-data-v6`: `test-data-v5`, FC4's profile, with a field required only if its parent group is filled admitted outside nested models, and the global role admitted everywhere. On 2026-11-08, five retained capture models were refused for relative requiredness alone ([Q2-P1 `count-excluded`](../PLAN.md#q2-preparation-checklist)); on 2026-11-13 no retained model used the global role ([FC6](../PLAN.md#q2-full-coverage-programme)).

The work builds on FC4's request, sent as `a12-kernel-lean-agent-20261114T154947Z-fc4-nested-repetition`; it starts from the revision that lands FC4, or rebases on it if it starts earlier. Everything FC4 leaves unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, computations, the world, the index checks and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| The relative mode's generated rule and its parent | [spec/03 §B.1](../../spec/03-empty-and-required.md#b1-the-generated-rule-precisely), [§B.2](../../spec/03-empty-and-required.md#b2-required-manifests-as-a-formal-error), [FC5 `semantics`](../PLAN.md#q2-full-coverage-programme) | [`RequirednessSampleControlLocks.lean`](../../A12Kernel/Reference/Dm/RequirednessSampleControlLocks.lean) |
| The global role under full validation | [spec/10 §5.1](../../spec/10-validation-and-polarity.md#51-the-relevant-set), [FC6 `semantics`](../PLAN.md#q2-full-coverage-programme) | [`GlobalRoleLocks.lean`](../../A12Kernel/Reference/Dm/GlobalRoleLocks.lean) |
| Separating controls | [relative-requiredness](../sources/kernel-31-calibration-probes.md#src-fc5-relative-requiredness) and [global-role](../sources/kernel-31-calibration-probes.md#src-fc6-global-role) checkpoints | the two lock modules |

In short: a field required under `relativeToParent` draws an ERROR `mandatoryField` where its direct parent holds content, a fixed group's admitted content, a repeatable group's row, a created but empty one included, or the root's content, and never on an empty document; once drawn, the empty cell is a formal finding to authored rules, as an absolute requiredness's is. The global flag changes nothing under full validation. The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes the relative mode's generated check so that the solver's model agrees with the interpreter's evaluation; how it represents it is its choice. Where its interpreter's account differs from the captures below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.**
  - `relativeRequiredness`: the token stays and narrows to a field required under `relativeToParent` in a model holding a repeatable group below another; such a model stays refused under it (FC4b). Every other such field is admitted when the model passes the 31.3.1 model check and the profile's other checks admit it.
  - `globalRoles`: the token retires; a field declaring `global` is admitted as the same field without it.
  - `order`: a remaining `relativeRequiredness` refusal keeps the place and bytes `test-data-v5` gives the token.
  - `interpreterSupport`: a construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct.
- **Constraints.** A relative requiredness is the existing removable `Required` member, removed by writing the field optional, as an absolute requiredness is. In every operation, `model detect-dead-rules`' required-filled cells included, it constrains the search as an absolute one does: its cell is filled wherever its parent holds content. The global flag is no constraint.
- **Reach.** The captures measure String fields under one level of repetition with a fixed, repeatable or root parent; other field kinds and parent placements the admission reaches rest on spec/03 §B.1's general clause, whose content notion is [spec/07 §5.1](../../spec/07-repetition-and-iteration.md#51-group-presence)'s.
- **Profile and bytes.** `test-data-v6` replaces `test-data-v5`, which retires.
  - `changed`: results change only their `profile`, the generator result's and Q2-P9's explanation's `contractRevision`, the schema constants naming them, the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and the retired `globalRoles` token in the token table of a12-dmkits' model-analysis specification: the profile reads `test-data-v6`, and both contract revisions read the a12-kernel-lean revision the sending message pins. Q2-P10's and Q2-P11's own contract-revision fields keep their pins, as does Q3's `computationContractRevision`; Q3's `model analyze-computations` keeps refusing a model with a relative requiredness or a global field with the token Q3 gives it under `test-data-v5`, so `globalRoles` survives only in Q3's refusals, and otherwise changes as the generator's results do. CLI help, the option list and schema descriptions follow.
  - `unchanged`: for every input `test-data-v5` answers or refuses other than under `relativeRequiredness` or `globalRoles`, apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version), every other byte, so the earlier gates and their contract checkers pass after those updates. A model `test-data-v5` refused under either token is answered, or refused under the first token it still draws in v5's order.
  - `spec-delta`: [SPEC-2026-11-14-12](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-12), the root parent's content gate, is this request's semantic basis; gate 3 requires the interpreter's agreement on its `RRoot` rows, stricter than the entry's own acceptance, and the handback states whether the interpreter agreed or was corrected.
  - `fail-closed fixture`: Q2's fail-closed gate-4 fixtures for both tokens in `ProfileGateFixtures.kt`, `GLOBAL_ROLES`, a global String `Code` in a root `Parcel`, and `RELATIVE_REQUIREDNESS`, a String `Code` required only if its parent is present in a root `Parcel`, both with no rule, are admitted, each answering `verifiedSat` under both relations and joining gate 2 as a further control whose witness replays. The `globalRoles` row is removed with its token, and the `relativeRequiredness` row takes a fixture the narrowed token still refuses: a String required only if its parent is present, in the inner group of a model FC4's fragment admits, with no rule. The other rows stay.
- **This repository** owns the semantics in `spec/` and the contract in FC5 and FC6, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** For the models of the [relative-requiredness capture](../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14) and the [global-role capture](../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14) the table names, at the clock `2026-11-14T23:30:00.700Z`, the two operations of the table under both acceptance relations:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `RFixedRel`, `RRowRel` | `verifiedSat`, its witness judged by gate 2 | no contradiction |
   | `RFixedAbs` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the requiredness of `/P/A/F` and the rule `/P/Forbid` |
   | `RRowAbs` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the requiredness of `/P/C/K/F` and the rules `/P/NeedRow` and `/P/Forbid` |
   | `RRep` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the requiredness of `/P/C/F` and the rules `/P/NeedRow` and `/P/Forbid` |
   | `RRoot` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the requiredness of `/P/F` and the rules `/P/NeedZ` and `/P/Forbid` |
   | `GFlat`, `GRow` | `verifiedSat`, its witness judged by gate 2 | no contradiction |

   And each captured single-removal model answers `verifiedSat` under `model generate-test-data` under both relations, except `RFixedAbs-noNeedZ` and `RRowAbs-noNeedZ`, which stay `solverReportedUnsatWithinBounds` since `NeedZ` is no member of their explanations; each explanation's irreducibility is verified on the generator's own reduced models.

2. **Witness agreement.** Every witness gate 1 returns, the single-removal models' included, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** The interpreter's message codes, multiplicity and the generated `mandatoryField` included, equal the Kernel's on the relative-requiredness capture's 78 rows and the global-role capture's 22, read from this repository at the pinned revision.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding, is killed by a control answer. A kill is any answer other than the expected one, a changed witness value and `replayRejected` included.
   - The relative mode read as the absolute one: killed by `RFixedRel`.
   - The relative parent read as the nearest repeatable ancestor: killed by `RRowRel`.
   - A root parent's requirement firing on an empty document: killed by `RRoot`'s explanation.
   - A repeatable parent's created but empty row read as no content: killed by `RRep`.
   - A global field's cells never filled, each one's filled flag asserted false: killed by `GFlat`, which then answers `solverReportedUnsatWithinBounds`, since its required `G` must be filled.

## Handback

The committed a12-dmkits revision and the one command that runs this request's acceptance gates 1 to 4, together with the test data generator's gates 1 to 4 and Q2-P9's, Q2-P10's, Q2-P11's, FC1's, FC2's, FC3's, FC4's and Q3's gates, still passing at that revision. Per control: each answer and its witness or explanation. The mutation kill table. The list of constructs refused under `interpreterSupport`. Per SPEC entry of `spec-delta`, the interpreter's agreement or correction. A public API change as an observation. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A relative requiredness in a nested model (FC4b), every other refusal `test-data-v5` keeps, partial validation, where the global role acts (FC10), the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); Q3's analysis; certified UNSAT.
