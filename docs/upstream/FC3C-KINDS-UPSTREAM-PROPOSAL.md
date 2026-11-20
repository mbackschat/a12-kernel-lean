# FC3c kinds: temporal, Boolean, Confirm, leading-zero Number and custom index keys in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `kinds` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T055112Z-fc3c-kinds` at `794c79ba0d907dbb4ef279948ccd7e6ee1c90199`. The wording fixes after the third, blocker-free dry run, gate 1's reasoning, the admission and storage mutants, the empty-key reason and the measured placements, are unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model whose index nominations `test-data-v20` admits but for their key kinds, each key a Date, Time, DateTime, date range or date fragment, a Boolean, a Confirm, a Number allowing leading zeros or a custom type, registered or not, which `test-data-v20` refuses under the feature `indexRoles`. It does so under a new profile `test-data-v21`, defined by [FC3c index key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-kinds): `test-data-v20` with that refusal lifted for exactly a model that `test-data-v21`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every new model.

The work builds on FC3c's `depth` request, `test-data-v20`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Each key kind's identity under the uniqueness check, and a rejected key's exclusion from it | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), ledger entry [`SPEC-2026-11-20-01`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-20-01) | [`IndexKindLocks`](../../A12Kernel/Reference/Dm/IndexKindLocks.lean) |
| What is admitted and what stays refused | [FC3c index key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-kinds) | gate 1 |
| Contradiction and witness controls | `CKDate`, `CKTime`, `CKDateTime`, `CKRange`, `CKFrag`, `CKBool`, `CKConfirm`, `CKLz`, `CKCustom` and `CKBoolS` of the [kind-control](../sources/fc3c-index-key-probes.md#src-fc3c-kind-controls) checkpoint, with the contradiction controls' single-removal models | `IndexKindLocks` for codes and acceptance; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- Any key kind is admitted on any nomination `test-data-v20` admits, admission deciding from the model alone; one format per temporal kind, a repeatable group below a non-repeatable root and one registered pattern are measured, and other formats, every other placement of these kinds, an unregistered custom key and two document texts stored as one are assumed alike, **unverified**.
- Two keys are equal when their stored texts, after the reader's folding and conversion, are, but Number keys, leading-zero ones included, when their values are: `007` beside `7` collide. A key the formal check or its validator rejects meets no uniqueness check, and a Confirm key is `true` or formally invalid.
- In a new model a keyed read, a non-empty `sValue`, a computation, a rule touching two unnested repeatable groups and Q3 draw `indexRoles`, every earlier refusal preceding, a temporal configuration's in Q1 and Q2 among them; any later refusal now answers.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from `SPEC-2026-11-20-01` or from the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v21` replaces `test-data-v20`, which retires, and `test-data-v21-with-smt2` replaces `test-data-v20-with-smt2`. Should another request take `test-data-v21` first, this request takes the next free number as the contract's `profile` states: every `test-data-v20` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v21` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v21`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v20` answers with `indexRoles` for a model that `test-data-v21`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v20` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-20-01` is this request's semantic basis. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at the clock `2026-11-14T23:30:00.700Z`, `CKCustom` and its removals with the registry its requests carry, through the operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced. Every contradiction control's explanation lists no constraint fixed by admission.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`CKDate`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDate.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two`, `Pin` and the index declaration of `/P/R` |
   | [`CKTime`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKTime.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two`, `Pin` and the index declaration of `/P/R` |
   | [`CKDateTime`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDateTime.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two`, `Pin` and the index declaration of `/P/R` |
   | [`CKRange`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKRange.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two`, `Pin` and the index declaration of `/P/R` |
   | [`CKFrag`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKFrag.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two`, `Pin` and the index declaration of `/P/R` |
   | [`CKLz`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKLz.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two`, `Pin` and the index declaration of `/P/R` |
   | [`CKBool`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKBool.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Three` and the index declaration of `/P/R` |
   | [`CKConfirm`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKConfirm.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R` |
   | [`CKCustom`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKCustom.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R` |
   | [`CKBoolS`](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKBoolS.json) | `verifiedSat`: two rows of `R`, one keyed `true` and one `false` | `verifiedSat` |

   In every contradiction control `Two` asks two rows of `R`, or `Three` three, and forbids `Z`. `Pin` holds the key at one value through component extractors, or by `[K] != 7` in `CKLz`, a Number allowing leading zeros; the Boolean has two values for three rows, the Confirm one valid value, and `CKCustom`'s registered pattern `A` one valid text. So every document the row count, `Pin`, the kind's domain or validator and the mandatory check accept holds two equal keys, which the uniqueness check rejects, `CKLz`'s keys being equal by value whatever their leading zeros.

   Each single removal of a member accepts a document, as the capture's `-without-` models measure (`empty` without the row count, `same` or `three` without the index, `other` without `Pin`), so each member is necessary, and every removal passes the model check, as the capture's `model-check.json` records. A kind's formal domain and a registered validator are no constraints. In `CKBoolS` `Two` asks two Boolean rows, so every accepted document keys them `true` and `false`.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock and registry, both strategies agreeing.
3. **Evaluation.** Read these 136 rows from this repository at the pinned revision, each request at its own clock and registry: every request of the [kind-control capture](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/) and of the [kinds capture](../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/). On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: every new kind still refused: killed by every control; one new kind still refused: killed by that kind's controls.
   - Encoding: one key storage the encoder arms, such as the temporal, Boolean and Confirm, Number or custom one, left unarmed: killed by the contradiction controls of the kinds it stores, which then answer `replayRejected` or fail.
   - Encoding: every new kind's uniqueness armed but its mandatory check left unarmed: killed by `CKBool`, `CKConfirm` and `CKCustom`, whose rows could then leave the key empty.
   - Encoding: a Number allowing leading zeros compared by its text: killed by `CKLz`, whose rows could then be keyed `007` and `7`, as the encoding's kept leading-zero text allows.
   - Encoding: a Confirm key admitted as `false`: killed by `CKConfirm`, whose two rows could then be keyed apart, a witness or `replayRejected`.
   - Encoding: a custom key's registry ignored, any text admitted: killed by `CKCustom`, whose two rows could then be keyed apart, a witness or `replayRejected`.
   - Explanation's constraint classification: an index declaration of a new model classified as fixed: killed by the explanations of the nine contradiction controls, each of which names it and lists no constraint fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - one temporal or leading-zero Number kind's mandatory check alone left unarmed, since its control stays unsatisfiable: an empty key reads the fillable `0` through the extractors and `[K] != 7` ([spec/03 §A](../../spec/03-empty-and-required.md)), so `Pin` rejects it too; the handback names an encoding test of each such kind with an empty key;
   - other temporal formats, a fixed nomination of these kinds, two document texts stored as one, a custom key's line-break spelling, an unregistered custom key, and a rejected key meeting the uniqueness check, which no accepted document holds;
   - the refusals of a keyed read, a non-empty `sValue`, a computation, a touching rule and Q3 in a new model, the partial refusal a new model now draws and a later refusal now answering one: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, `placements`, `spellings`, `second`, `joins`, `root` and `depth`, FC3c `pointers` if landed, Q3 and every FC1b request landed by then.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v21` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile. These include the original request's profile-gate fixture `refused: index roles`, a Date index with no rule, which at `test-data-v21` answers as an admitted model, the profile gate taking instead an input still refused under `indexRoles` that passes the model check, such as a computation beside a Date key, which the handback names with its model check; and every earlier admission test whose refused input is a nomination of a kind this profile admits, such as FC3's temporal, Boolean, Confirm, leading-zero Number or custom-typed index.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission, or its witness;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v20` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction, and for `SPEC-2026-11-20-01` the a12-dmkits revision whose KF669 row and `CustomTestRangeLawsTest` test name no longer state `uniqueIndex` beside a rejection;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A keyed read, a non-empty `sValue` or a computation in a new model, a rule touching two unnested repeatable groups in one, Q3 over one, a nomination under a partial call (FC10b), nested repetition (FC4b), FC3c's `pointers`, the retained corpus's closure (FC12) and certified UNSAT.
