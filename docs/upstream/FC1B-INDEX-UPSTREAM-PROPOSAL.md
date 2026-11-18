# FC1b: index models in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `index` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to models whose index nominations the generator's `indexRoles` admits, which Q3's model-level admission refuses today. [FC1b `index`](../PLAN.md#q2-full-coverage-programme) owns the boundary. A model whose rule holds a keyed or semantic-index read, a computation's generated rule included, keeps its `indexRoles` refusal, as the generator's own check reads (FC3c). Nominating a computation's target as a key keeps the model check's `modelCheck` refusal (amended 2026-11-18). `indexRoles` still refuses a model with a computation declared inside a fixed nomination, or inside a row below one, that reads that nomination's key: a compute call's reading of such a key is unmeasured. Every other refusal stays as Q3 draws it, `nestedRepetition` included: at `d1cbfecb39caddb7831e7eea6bef62ad35b93e2b` one `admitIndices` flag admits both index nominations and nested repetition, and Q3 lifts only the first.

The work builds on FC1b's `admission` request, sent as `a12-kernel-lean-agent-20261115T072524Z-fc1b-admission`; it starts from the revision that lands it, or rebases on it if it starts earlier. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q2-P12](../PLAN.md#q2-preparation-checklist) and FC1 `tables`, as FC1b `admission` leaves them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, and why it is sound | [FC1b `index`](../PLAN.md#q2-full-coverage-programme) | — |
| An index's checks, and a compute call's read of a key | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), [SPEC-2026-11-14-04](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-04) | [`ComputationTableAdmissionLocks`](../../A12Kernel/Reference/Dm/ComputationTableAdmissionLocks.lean) |
| Controls | [table admission](../sources/fc1b-computation-table-probes.md#src-fc1b-table-admission) `index`, [index layouts](../sources/fc1b-computation-table-probes.md#src-fc1b-index-layouts) | the same |

In short:
- Q3's searched documents hold every index's generated checks, as Q2-P11's do: an instantiated row's key is filled and unique, and a fixed nomination's key is filled wherever its group holds content, as validation judges content.
- A compute call reads a key by spec/03 §B.4. An empty or duplicated row key is poison. A fixed nomination's empty key draws `mandatoryField` and is poison only where its group holds content as the compute call judges it: through referenced filled fields, or, for a nomination inside a repeatable row whose computation reads its key, through any filled field of the nomination; a row below it only through a referenced field of that row's group, and never through a computed field, wherever its declaration lies.
- That judgement counts no more stored content than validation's in each layout `indexRoles` admits, so within the searched documents a key read is filled wherever either check would fire, a table placed in a nominating group included, the replay's probes there adding no content.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A model `indexRoles` refuses keeps that refusal, with no detail, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over index models and replays each witness, as for Q3. Where its interpreter's account differs from the captures below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained model [`QIndex.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/QIndex.json), each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`. The lock judges the captured documents whose full validation draws no index finding, which hold a witness for every "yes". They cover each key unfilled and at each token beside its group's other field absent or filled, and two rows of `R` at every pair of empty and filled keys. `NTT` lies in the root `Probe`, `RTT` at `/Probe/R/RTT`.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `NTT` | yes | yes, yes | no | yes | no |
   | `RTT`, in `R` | yes | yes, yes | no | no | no |

   The model's probe targets (`NTGuard`, `NTAlt<i>`, `RTGuard`, `RTAlt<i>` and their status probes `…S`) are admitted targets too; their answers are not gated.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute`, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes and formal-error channel equal the Kernel's on every row of the [layout capture](../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15)'s six models and the [inner capture](../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15)'s six, and its computed outcomes, formal-error channel and validation codes on `QIndex`'s rows, each read from this repository at the pinned revision. Equality is required; the ledger's per-row record of a differing account does not suffice here. For these rows this is the acceptance of [SPEC-2026-11-14-04](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-04).
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included.
   - A model still refused for its index nominations: killed by `NTT`.
   - The index's generated checks left out of the searched documents: killed by `RTT`'s `gap`, a witness at an empty row key that the replay rejects, or by its `aborts`, depending on how the encoding reads an unchecked key.
   - A fixed nomination's key required always, whatever its group holds: killed by `NTT`'s `gap`, or by its `aborts` where the encoding reads the unfilled key as poison.

   Two seams change no control's answer. The compute call's content judged over every stored cell of the group changes none, since within the searched documents the key is filled wherever validation's check fires; gate 3 judges the interpreter on it. A row key's uniqueness check left out changes an answer only where a witness happens to duplicate a key. Both stay unguarded for the encoder, and the handback states how the encoding reads a key and which index checks the searched documents hold.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- per SPEC entry of gate 3, the interpreter's agreement or correction;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): tables over dates and times, declarations and reads across row scopes, joins and row-ranging aggregates, the group reads the replay disturbs, Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: a model declaring an index default, which `indexRoles` refuses until FC3b; keyed and semantic-index reads (FC3c); documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
