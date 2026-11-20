# FC3c second: two index nominations in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `second` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T021112Z-fc3c-second` at `8c59382b5dc9e74e4193cebec9e64dea2ed23f4a`. The wording fixes after the fourth, blocker-free dry run, to the owners of touching rules and of Q3, the starred-read premise and the sibling-key assumption, are unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model holding two index nominations in one of three measured pairs, which `test-data-v16` refuses under the feature `indexRoles` because more than one nomination lies on or below a repeatable group. It does so under a new profile `test-data-v17`, defined by [FC3c second index nominations](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-second): `test-data-v16` with that refusal lifted for exactly a model that `test-data-v17`'s `profile` admits and its `refused` does not refuse, every other refused nomination keeping its refusal. Q3 keeps refusing every model holding such a pair.

The work builds on FC3c's `spellings` request, `test-data-v16`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which checks each nomination of a pair arms, and their scope | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), ledger entry [`SPEC-2026-11-19-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-19-04) | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) and [`IndexSecondLocks`](../../A12Kernel/Reference/Dm/IndexSecondLocks.lean) |
| What is admitted and what stays refused | [FC3c second index nominations](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-second) | gate 1 |
| Contradiction controls | `CTwoU`, `CTwoNestM` and `CTwoSibM` of the [placement control](../sources/fc3c-index-key-probes.md#src-fc3c-placement-controls) checkpoint and `CTwoU1`, `CTwoNestU` and `CTwoSibM1` of the [second-nomination](../sources/fc3c-index-key-probes.md#src-fc3c-second) checkpoint, with their single-removal models | the two locks, locking the captured rows the answers derive from; a removal of the pair's other index is checked by the model check alone, as the captures' `model-check.json` record |
| Witness controls | `CTwoNestS`, `CTwoSibS` and `CTwoRS` of the [second-nomination](../sources/fc3c-index-key-probes.md#src-fc3c-second) checkpoint | the two locks |
| Refusal control | the second-nomination checkpoint's `PJoin0`, which passes the model check | its rows locked as Lean's account; no Lean lock decides a profile refusal |
| Evaluation rows | the requests gate 3 names | the two locks |

In short, the contract deciding where this is shorter:
- A model whose nominations are exactly one pair is admitted: a repeatable group directly below the root with a fixed group directly inside it, two fixed groups directly inside one unindexed repeatable group, or two repeatable groups directly below the same root; each written by its field's name, the model otherwise within FC3's `fragment` but for its count of nominations on or below a repeatable group and a `nested` pair's indexed parent. A Number key is assumed to arm as the measured String and Enumeration keys do, **unverified**.
- Each nomination arms its own group kind's checks within its own group: a fixed nomination's key is checked for presence only, and two repeatable siblings' keys for uniqueness each within its own group, measured where the key fields share a name, key fields named apart assumed alike, **unverified**.
- Beside a pair a keyed read, a default, a computation, a rule touching two unnested repeatable groups, its declaring group, error target and unstarred reads lying at or below both, a read of such a group itself included, and Q3 are refused; two or more nominations on or below a repeatable group other than exactly a listed pair, a spelled nomination beside another and a pair beside a `test-data-v15` placement keep their `test-data-v16` refusal, and a model `test-data-v16` admits keeps its answer.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from `SPEC-2026-11-19-04` on these pairs or from the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v17` replaces `test-data-v16`, which retires, and `test-data-v17-with-smt2` replaces `test-data-v16-with-smt2`. Should another request take `test-data-v17` first, this request takes the next free number as the contract's `profile` states: every `test-data-v16` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v17` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v17`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result for a model that `test-data-v17`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v16` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-19-04` is this request's semantic basis for two nominations; its other parts are FC3c's `placements`, `spellings` and `root` requests'. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at their requests' clock, `2026-11-14T23:30:00.700Z`, through the operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`CTwoU`](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R2` |
   | [`CTwoU1`](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoU1.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R1` |
   | [`CTwoNestU`](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoNestU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R` |
   | [`CTwoNestM`](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoNestM.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `KFill`, `NeedW` and the index declaration of `/P/R/N` |
   | [`CTwoSibM`](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoSibM.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `KFill`, `NeedW` and the index declaration of `/P/U/N2` |
   | [`CTwoSibM1`](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoSibM1.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `KFill`, `NeedW` and the index declaration of `/P/U/N1` |
   | [`CTwoNestS`](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoNestS.json) | `verifiedSat`: two rows of `R`, keyed apart, each holding `N` keyed `A` | `verifiedSat` |
   | [`CTwoSibS`](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoSibS.json) | `verifiedSat`: two rows of `U`, each holding `N1` keyed `A` | `verifiedSat` |
   | [`CTwoRS`](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoRS.json) | `verifiedSat`: a row of `R1` and a row of `R2`, each keyed `A` | `verifiedSat` |
   | [`PJoin0`](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/PJoin0.json) | refused, `indexRoles` | refused, `indexRoles` |

   Every contradiction control's explanation lists no constraint fixed by admission. In `CTwoU`, `CTwoNestM` and `CTwoSibM` the explained index is the pair's second in element pre-order, a group before the groups inside it: `R2` after `R1`, `R/N` after `R`, and `U/N2` after `U/N1`; in `CTwoU1`, `CTwoNestU` and `CTwoSibM1` it is the first, `R1`, `R` and `U/N1`.

   In `CTwoU`, `CTwoU1` and `CTwoNestU` `Two` asks two rows of the explained group, indexed by a one-value Enumeration: rows keyed by that value draw the uniqueness check and rows with an empty key the mandatory check, so its index declaration rejects every document `Two` accepts within the declared values. In `CTwoNestM`, `CTwoSibM` and `CTwoSibM1` `NeedW` asks a filled `W` of the explained group while `KFill` forbids its key, so the mandatory check rejects every document. Each single removal of a member accepts a document, as the captures' `-without-` models measure, so each member is necessary; the pair's other index declaration is no member, since the named members alone already reject every document. Every removal, the non-members' included, passes the model check, as the two captures' `model-check.json` record.

   In the witness controls `NeedTwo` or `NeedBoth` asks two filled keys of a one-value Enumeration in two scopes, so every accepted document holds the same key in both: two rows of the parent repeatable group in `CTwoNestS` and `CTwoSibS`, and the two siblings in `CTwoRS`.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 101 rows from this repository at the pinned revision, each request at its own clock: the requests of `PTwoNest`, `PTwoSib` and `PTwoR` in the [placement capture](../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/), those of `CTwoU`, `CTwoNestM` and `CTwoSibM` with their `-without-` models in the [placement control capture](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/), and those of `CTwoNestS`, `CTwoSibS` and `CTwoRS`, and of `CTwoU1`, `CTwoNestU` and `CTwoSibM1` with their `-without-` models, in the [second-nomination capture](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/). On each row the interpreter's messages equal the Kernel's in code, multiplicity and referenced fields. `PJoin0`'s rows are FC3c `joins`'.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a pair still refused: killed by every control but `PJoin0`.
   - Encoding: only the first nomination of a pair in element pre-order encoded: killed by `CTwoU`, `CTwoNestM` and `CTwoSibM`.
   - Encoding: only the second nomination encoded: killed by `CTwoU1`, `CTwoNestU` and `CTwoSibM1`.
   - Encoding: a fixed nomination's uniqueness check armed across its parent's rows: killed by `CTwoNestS` where that parent is indexed and by `CTwoSibS` where it is not, each then answering `solverReportedUnsatWithinBounds`.
   - Encoding: two repeatable siblings' uniqueness checks merged when their key fields share a name: killed by `CTwoRS`.
   - Explanation's constraint classification: a pair's second index declaration classified as fixed or left out of the removable constraints: killed by the explanations of `CTwoU`, `CTwoNestM` and `CTwoSibM`, each of which names it as a member and lists no constraint fixed by admission; the first declaration so treated: killed likewise by `CTwoU1`, `CTwoNestU` and `CTwoSibM1`.
   - Admission: a rule touching two unnested repeatable groups admitted beside a pair: killed by `PJoin0`.
   - Admission: a starred read counted as touching its group: killed by `CTwoRS`, whose `NeedBoth` reads both siblings starred.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - The refusals beside a pair, of a keyed read, a default and a computation, Q3's refusal, and the kept refusals of a third nomination, any other pair, a spelled nomination beside another and a pair beside a `test-data-v15` placement: the handback names each admission test with a refused and an admitted input.
   - The touching refusal's arms by declaring group, by error target, by a read of a group itself, by a `$` read and by a `SumOfTerms` term's unstarred read, and its exclusion of a filter's candidate-local reads, which `PJoin0`'s unstarred field read does not separate: the handback names an admission test of each.
   - Q1's reading of a pair, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, `placements` and `spellings`, FC3c `pointers` if landed, Q3 and every FC1b request landed by then. It reports:
- per control, each answer and its explanation or witness;
- the mutation kill table;
- per admission test of `pairs` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v16` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A third nomination, any pair `pairs` does not list, a spelled nomination beside another and a pair beside a `test-data-v15` placement (FC3c `depth`), a rule touching both groups of a `repeatable siblings` pair and no other repeatable group (FC3c `joins`), Q3 over a `repeatable siblings` pair (FC1b `joins`), any other touching rule beside a pair, a keyed read, default or computation beside a pair and Q3 over another pair (no owner yet), a nomination under a partial call (FC10b), FC3c's `root`, `kinds` and `pointers`, a gated Q1 answer on an admitted model, the retained corpus's closure (FC12) and certified UNSAT.
