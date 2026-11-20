# FC3c root: an index on a repeatable root in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `root` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T034140Z-fc3c-root` at `6753dfd5f2c1aa8f4c30992f84c70383256849dd`. The wording fixes after the fifth, blocker-free dry run, to the exception's members and its admission tests, the retired `placements` mutant, the created-empty kill and the `nestedRepetition` condition, are unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model whose only index nomination is declared on a repeatable root group itself, which `test-data-v18` refuses under the feature `indexRoles`. It does so under a new profile `test-data-v19`, defined by [FC3c index on a repeatable root](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-root): `test-data-v18` with that refusal lifted for exactly a model that `test-data-v19`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every model holding such a nomination.

The work builds on FC3c's `joins` request, `test-data-v18`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which checks the nomination arms across the root's instances | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), ledger entry [`SPEC-2026-11-19-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-19-04) | [`IndexRootLocks`](../../A12Kernel/Reference/Dm/IndexRootLocks.lean) and [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |
| What is admitted and what stays refused | [FC3c index on a repeatable root](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-root) | gate 1 |
| Contradiction, witness and refusal controls | `CRootU`, `CRootM`, `CRootS` and `PRootN` of the [root](../sources/fc3c-index-key-probes.md#src-fc3c-root) checkpoint, and `PRoot` of the [placement](../sources/fc3c-index-key-probes.md#src-fc3c-placements) checkpoint, an unforced witness control, with the contradiction controls' single-removal models; `PRootN` is checked by the model check alone, as the capture's `model-check.json` records | `IndexRootLocks`, locking the captured rows the answers derive from |
| Evaluation rows | the requests gate 3 names | `IndexRootLocks` and `IndexSampleControlLocks` for codes and acceptance; the captured Kernel artifacts for referenced fields and addresses |

In short, the contract deciding where this is shorter:
- A model whose only nomination is declared on a repeatable root group itself and otherwise meets FC3's `fragment` is admitted; a Number key is assumed to arm as the measured String and Enumeration keys do, **unverified**.
- The nomination arms a repeatable group's checks across the root's instances: each instance holding content or created empty needs a key, and instances sharing a key draw the uniqueness check.
- A second nomination anywhere, a keyed read of the root, a default, a computation and Q3 draw `indexRoles`, a shape the model check refuses keeping `modelCheck`; a repeatable group inside the root keeps `nestedRepetition`, and any other refusal later in the order than `indexRoles` now answers.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from `SPEC-2026-11-19-04` on a repeatable root or from the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v19` replaces `test-data-v18`, which retires, and `test-data-v19-with-smt2` replaces `test-data-v18-with-smt2`. Should another request take `test-data-v19` first, this request takes the next free number as the contract's `profile` states: every `test-data-v18` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v19` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v19`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v18` answers with `indexRoles` for a model that `test-data-v19`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers, such as `numberProfile` or `modelCheck`, keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v18` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-19-04` is this request's semantic basis for a repeatable root; its other parts are FC3c's `placements`, `spellings` and `second` requests'. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at their requests' clock, `2026-11-14T23:30:00.700Z`, through the operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`CRootU`](../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P`, no constraint fixed by admission |
   | [`CRootM`](../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootM.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `KFill`, `NeedV` and the index declaration of `/P`, no constraint fixed by admission |
   | [`CRootS`](../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootS.json) | `verifiedSat`: two instances of `P`, keyed `A` and `B` | `verifiedSat` |
   | [`PRoot`](../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PRoot.json) | `verifiedSat` | `verifiedSat` |
   | [`PRootN`](../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/PRootN.json) | refused, `indexRoles` | refused, `indexRoles` |

   In `CRootU` `Two` asks two instances of `P`, keyed by a one-value Enumeration: instances keyed by that value draw the uniqueness check and instances with an empty key the mandatory check, so the index declaration rejects every document `Two` accepts within the declared values. In `CRootM` `NeedV` asks a filled `V` of some instance while `KFill` forbids its key, so the mandatory check rejects every document. Each single removal accepts a document, as the capture's `-without-` models measure (`empty` or `twoA` in `CRootU`, `w`, `wk` or `empty` in `CRootM`), so each member is necessary; every removal passes the model check, as the capture's `model-check.json` records. In `CRootS` `Two` asks two instances, whose keys the two-value Enumeration and the uniqueness check force apart.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 40 rows from this repository at the pinned revision, each request at its own clock: those of `CRootU` and `CRootM`, each with its `-without-` models, and of `CRootS` in the [root capture](../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/), and that of `PRoot` in the [placement capture](../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/). On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a root nomination still refused: killed by every control but `PRootN`.
   - Admission: a second nomination beside a root nomination admitted: killed by `PRootN`.
   - Encoding: the root's uniqueness check left out or confined to one instance: killed by `CRootU`.
   - Encoding: the root's mandatory check left out: killed by `CRootM`.
   - Encoding: the root's checks armed as a fixed group's, mandatory only where content lies and no uniqueness: killed by `CRootU`.
   - Encoding: a created-empty instance's mandatory check left out: expected to be killed by `CRootU`, two created-empty instances satisfying `Two` by [spec/02 §A.4.8](../../spec/02-logic-and-formal-errors.md#a48-numberoffilledgroups)'s row count, which is unmeasured on a repeatable root read from another root, **unverified** at the Kernel; the kill rests on the generator counting rows as spec/02 states, so a surviving mutant is a defect the handback reports.
   - Explanation's constraint classification: the root's index declaration classified as fixed: killed by the explanations of `CRootU` and `CRootM`, each of which names it and lists no constraint fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - the refusals of a keyed read of the root, a default, a computation and Q3: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a root nomination, and field and entity fillability over one, such as `--field /P/K`, which no gate here answers;
   - the refusal a partial call now draws, `partialOutsideFragment` in place of `indexRoles`, and a refusal later in the order than `indexRoles` that now answers a model holding a root nomination, such as `root-iteration`'s `contentFreeRepeatableRoot`: the handback names an admission test of each;
   - the witness of `CRootU` without its index, which may be two instances created empty and counted by `Two` from the second root, a count the capture measures on instances holding a key or a value (`twoA`, `twoV`), never on instances created empty: **unverified**, and replayed by gate 2.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, `placements`, `spellings`, `second` and `joins`, FC3c `pointers` if landed, Q3 and every FC1b request landed by then.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v19` admits is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile, such as `PRootN`'s. These include `placements`' `PRoot` row, which at `test-data-v19` answers `verifiedSat` under both operations, as gate 1 states; its mutant admitting a repeatable root's nomination, which `test-data-v19` retires, its seam taken by this request's mutant admitting a second nomination, killed by `PRootN`; and every earlier admission test whose refused input is a sole nomination on a repeatable root, FC3's arm refusing one among them.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission, or its witness;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v18` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A second nomination beside a root nomination (FC3c `depth`), a keyed read of the root, a default or a computation beside one, Q3 over one, a nomination under a partial call (FC10b), a repeatable group inside a repeatable root (FC4b), FC3c's `kinds` and `pointers`, the retained corpus's closure (FC12) and certified UNSAT.
