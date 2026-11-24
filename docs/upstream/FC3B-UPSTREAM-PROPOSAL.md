# FC3b: index defaults in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC3b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261119T202507Z-fc3b-index-defaults` at `7c3f6f1bd3987eb59d910720eec01453e159471a`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model whose Enumeration index declares a typeable declared value as its `sValue`, equal as written to one of its declared values and storable in the key without a formal finding, which `test-data-v11` and `test-data-v12` refuse under the feature `indexRoles`. It does so under a new profile `test-data-v13`, defined by [FC3b](../MODEL-ANALYSIS-CONTRACT.md#fc3b-index-defaults): `test-data-v12` with that refusal lifted wherever FC3's `fragment` admits the same index without its `sValue`, except the shapes the contract's `refused` lists. Every other non-empty `sValue`, as the contract's `typeable` defines it, stays refused and is FC3d's. Every other `indexRoles` refusal stays, and Q3 keeps refusing every index declaring a non-empty `sValue`.

The work builds on FC2b's request, `test-data-v12`; it starts from the revision that lands FC2b's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Where a default is staged, what reads it, and how a compute call reads it | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) and [spec/10 §5.3](../../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set), ledger entry [`SPEC-2026-11-14-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-04) | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |
| What is admitted and what stays refused | [FC3b](../MODEL-ANALYSIS-CONTRACT.md#fc3b-index-defaults) | gate 1 |
| Answer controls | the [forcing checkpoint](../sources/fc3b-index-default-probes.md#src-fc3b-index-default-force)'s `DForce`, `DForceRep` and their goal models | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean), locking the captured rows the answers derive from |
| Refusal controls | the [index-default checkpoint](../sources/kernel-31-calibration-probes.md#src-fc3-index-default)'s `IPad` for Q1 and Q2, and the [table-admission checkpoint](../sources/fc1b-computation-table-probes.md#src-fc1b-table-admission)'s `GateDefault` for Q3 | their rows by [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) and [`ComputationTableAdmissionLocks`](../../A12Kernel/Reference/Dm/ComputationTableAdmissionLocks.lean); no Lean lock decides a refusal |
| Evaluation rows | the [index-default](../sources/kernel-31-calibration-probes.md#src-fc3-index-default), [default reads](../sources/fc3b-index-default-probes.md#src-fc3b-index-default-reads) and [forcing](../sources/fc3b-index-default-probes.md#src-fc3b-index-default-force) checkpoints | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |

In short:
- Full validation stages the `sValue`, as written, into an empty key's cell in a repeatable group's lone row, and in each non-repeatable nominating group's instance where its mandatory check would fire, which the default replaces. Rule conditions then read that cell; the key's formal check reads the stored one.
- A key declaring a requiredness, sibling rows, and an absent or empty group instance receive no default.
- A compute call reads a lone row's default, and a non-repeatable default only where the computations' referenced fields give the group content.
- The captures measure five readers of the default. The contract's `readers` states, marked unverified, that every other admitted reader reads the staged value as it reads the same value typed.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from `SPEC-2026-11-14-04` or the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names. FC3's handback replayed the index-default capture report-only and found three rows differing, `DComp`'s `empty` in its computation outcome and `DNest`'s and `DRoot`'s `emptyN` in validation; gate 3 requires them.
- **Predicted differences.** Staging into an empty group instance predicts that the forcing capture's `emptyN` rows of `DForce`, `DForceGoal` and `DForceGoalNoB` differ too: derived from a12-dmkits' source at `eeac382bcfb06513155b8764c3259e37b57c3c26`, not run.
- **Admission reads the model's JSON.** An `sValue` that is not a JSON string, and a `requirednessConfig` whose mode is blank, unknown or `notRequired`, are judged as written, not through a reader that converts the one to text or maps the other to no requiredness. The Kernel's model reader rejects those three modes, so such a model answers `modelCheck`, which precedes `indexRoles`, while the index predicate still refuses them on its own. An absent, `null` or empty `sValue` declares no default, as `test-data-v12` reads it.
- **Profile and bytes.** `test-data-v13` replaces `test-data-v12`, which retires, and `test-data-v13-with-smt2` replaces `test-data-v12-with-smt2`.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v13`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result for a model whose `indexRoles` refusal came only from an Enumeration index's non-empty `sValue`, now an answer, a refusal later in the order, or the same `indexRoles` refusal where the model holds a `refused` shape.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v12` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-14-04` is this request's semantic basis for index defaults. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at their requests' clock, `2026-11-14T23:30:00.700Z`, through the operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced.

   | Model | `model generate-test-data` | `model detect-contradictions --field` |
   |---|---|---|
   | [`DForce`](../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForce.json) | `verifiedSat`: no `N` holding content | `/P/N/V`: `solverReportedUnsatWithinBounds`, explained by `KisA`, `KisB` and `N`'s index declaration together |
   | [`DForceRep`](../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceRep.json) | `verifiedSat`: no `R` row | `/P/R/V`: `solverReportedUnsatWithinBounds`, explained by `KisA`, `KisB` and `R`'s index declaration together |
   | [`IPad`](../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/IPad.json) | refused, `indexRoles` | `/P/N/V`: refused, `indexRoles` |

   In `DForce` and `DForceRep` the rules `KisA`, `[K] == "A"`, and `KisB`, `[K] == "B"`, reject both declared values, and the `sValue` `A` makes an empty key read `A`. So a non-repeatable `N` holding content, and any `R` row, is rejected, and `V` can never be filled. Each single removal of the three explanation members admits a document filling `V`, as the forcing capture measures on the goal models, so each member is necessary. The goal models are that capture's `DForceGoal` and `DForceRepGoal`, the goal rule declared in the root as [field fillability](../MODEL-ANALYSIS-CONTRACT.md#q2-field-fillability) states. `IPad`'s `sValue` ` A` equals no declared value.

   Q3's `model analyze-computations` refuses [`GateDefault`](../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateDefault.json), whose fixed `N` nominates `K` with the declared `sValue` `A` read by `Echo := [N/K]`, with the feature `indexRoles`.
2. **Witness agreement.** Every gate-1 witness is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read the five captures from this repository at the pinned revision: the [index-default](../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/), [default reads](../../evidence/kernel-31.3.1/captures/fc3b-index-default-reads-2026-11-19/), [goal](../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/), [control rows](../../evidence/kernel-31.3.1/captures/fc3b-index-default-rows-2026-11-19/) and [forcing](../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/) captures. Each request runs at its own clock. On each of their 106 rows the interpreter's messages equal the Kernel's in code, multiplicity and referenced fields, and where the row observes `compute` its computed outcomes and formal-error channel equal the Kernel's.
   - The control rows capture's request names `IPadRep.json`, read from the index-default capture.
   - The rows of padded and blank `sValue` models are the interpreter's alone, since the generator refuses those models.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding or its admission and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal and `replayRejected` included. The interpreter's own seams are gate 3's.
   - A declared `sValue` still refused: killed by `DForce`.
   - A non-repeatable nomination's empty key read as empty, with neither default nor mandatory check: killed by `DForce`'s `--field /P/N/V`, whose witness with an empty key replays rejected.
   - A repeatable lone row's empty key read as empty, with neither default nor mandatory check: killed by `DForceRep`'s `--field /P/R/V`.
   - The index declaration missing from the removable constraints: killed by either `--field` explanation.
   - Every non-empty `sValue` admitted, the `typeable` predicate dropped whole: killed by `IPad`.
   - Q3 admitting an index with an `sValue`: killed by `GateDefault`.

   No gate-1 answer separates these generator seams; gate 3 checks only the interpreter on the evaluation rows, and gate 2 catches a generator mutant here only if it changes a witness:
   - A default staged in each of several sibling rows: `DRep`'s `twoEmpty`, `DComp`'s `repTwo`, `DGoal`'s `rTwo`, and `DForceRep`'s `twoRows`.
   - A default staged for a key declaring a requiredness: `DRootMand`'s `empty`.
   - A non-repeatable default staged in an absent or empty group instance: the `noN` and `emptyN` rows of `DNest` and `DRoot`, `DGoal`'s `noN`, and `DForce`'s `none` and `emptyN`.
   - Field fillability's goal rule not reading the default: `DGoal`'s `nV` and `rLone`, where `FieldNotFilled(N/K)` and `NumberOfFilledFields(R*/K) == 0`, the goal rules' forms, read the declared default as filled.
   - A finer change to the `typeable` predicate that `IPad` does not separate, such as its equality alone made trimmed or one of its typeability tests dropped: `IPad`'s ` A` is refused by its leading-space test whether or not the equality trims, and no gate-1 model holds an `sValue` such as `A` followed by a tab, equal to no declared `A` as written, or a declared value only those tests refuse. The handback names each admission test of `typeable` with an input it refuses, a unit input of the predicate sufficing.
   - A `refused` shape other than `IPad`'s admitted, or a refusal broader than `refused`: no gate-1 model holds such a shape, and the handback names each refusal with its admission test.
   - Q1's reading of a default, which no gate here answers.

   A compute call's reading of a default is the interpreter's alone, gate 3's `DComp` and `DGoal` rows.

   A mutant that stages no default but keeps the mandatory check is no seam here. Under the contract's `readers`, unverified beyond its five measured readers, the typeable default reads as the same value typed: such a mutant answers as expected, its witness at most holding the key typed where the table forces nothing about it, and gate 2 accepts that witness.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, Q3 and every FC1b request landed by then. It reports:
- per control, each answer and its witness or explanation;
- the mutation kill table;
- per `refused` shape, the admission test that refuses it, and per admission test of `typeable`, an input it refuses;
- the inputs an interpreter correction changed from their `test-data-v12` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Q3's reading of a default, an `sValue` that is no typeable declared value (FC3d), the other `refused` shapes, a default under a partial call (FC10b), the shapes FC3c lists, a compute call's operand errors beside a formally invalid referenced field, a gated Q1 answer on an admitted model, the retained corpus's closure (FC12) and certified UNSAT.
