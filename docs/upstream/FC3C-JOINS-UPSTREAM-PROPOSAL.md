# FC3c joins: keyed joins of two indexed repeatable siblings in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `joins` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T024707Z-fc3c-joins` at `ba66f6ff03a1c15bc70b35a44430fba3d6053f4c`. The wording fixes after the second, blocker-free dry run, to the joined `-5` member's wire form, `second`'s exceptions, the Q1 tests, `PJoin0`'s place among the controls and gate 3's address comparison, are unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model whose `repeatable siblings` index pair is joined by one or more validation rules of a narrow shape, which `test-data-v17` refuses under the feature `indexRoles` because the rule touches both siblings. It does so under a new profile `test-data-v18`, defined by [FC3c keyed joins](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins): `test-data-v17` with that refusal lifted for exactly a model that `test-data-v18`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every model holding a joining rule.

The work builds on FC3c's `second` request, `test-data-v17`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a joining rule iterates and reads the joined rows | [spec/07 §2.1](../../spec/07-repetition-and-iteration.md#21-frames), [§2.3](../../spec/07-repetition-and-iteration.md#23-join-construction) and [§2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row) | [`IndexJoinLocks`](../../A12Kernel/Reference/Dm/IndexJoinLocks.lean) |
| The index checks beside the join | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), ledger entry [`SPEC-2026-11-19-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-19-04) | [`IndexSecondLocks`](../../A12Kernel/Reference/Dm/IndexSecondLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed joins](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins) | gate 1 |
| Contradiction, witness and refusal controls | `JOuterU`, `JPartnerU`, `JMatchS`, `JApartS` and `PJoin1` of the [join](../sources/fc3c-index-key-probes.md#src-fc3c-joins) checkpoint, and `PJoin0` of the [second-nomination](../sources/fc3c-index-key-probes.md#src-fc3c-second) checkpoint, an unforced witness control locked by `IndexSecondLocks`, with the contradiction controls' single-removal models; the index removals are checked by the model check alone, as the capture's `model-check.json` records | the lock, locking the captured rows the answers derive from |
| Evaluation rows | the requests gate 3 names | `IndexJoinLocks` and `IndexSecondLocks` for codes and acceptance; the captured Kernel artifacts for referenced fields and pointers |

In short, the contract deciding where this is shorter:
- Beside a `repeatable siblings` pair keyed both by String or both by Enumeration, Q1 and Q2 admit rules declared directly in one sibling, reporting on a field directly in it, whose condition combines `FieldFilled` and `FieldNotFilled` leaves with `And` and `Or`, each leaf reading a field directly in either sibling unstarred and at least one the other sibling's.
- Such a rule is evaluated once per key either sibling holds: a key on both sides binds both rows, and a key on one side reads the other side's fields as empty, the error side's at its `-5` address; keys pair by equal value, so disjoint Enumerations never pair, equal Enumeration values pairing **unverified** for a join.
- Every document Q1 and Q2 search holds the index checks, so every sibling row holds a filled, unique key and the join's duplicate- and empty-key rules never decide an answer; Q3 keeps refusing.
- A joined sibling's index declaration is fixed by admission, since its removal fails the model check.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/07 §2 on these models or from the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v18` replaces `test-data-v17`, which retires, and `test-data-v18-with-smt2` replaces `test-data-v17-with-smt2`. Should another request take `test-data-v18` first, this request takes the next free number as the contract's `profile` states: every `test-data-v17` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v18` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v18`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result for a model that `test-data-v18`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v17` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: spec/07 §2.1, §2.3 and §2.4 are this request's semantic basis for the join, and `SPEC-2026-11-19-04` for the index checks beside it. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at their requests' clock, `2026-11-14T23:30:00.700Z`, through the operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`JOuterU`](../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JOuterU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `J`, `NeedV` and `NoR2`, the index declarations of `/P/R1` and `/P/R2` fixed by admission |
   | [`JPartnerU`](../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JPartnerU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `J`, `NeedR2V` and `NoR1`, the index declarations of `/P/R1` and `/P/R2` fixed by admission |
   | [`JMatchS`](../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JMatchS.json) | `verifiedSat`: a row of `R1` holding `V`, and for each such row a row of `R2` of the same key holding `V` | `verifiedSat` |
   | [`JApartS`](../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/JApartS.json) | `verifiedSat`: a row of `R1` keyed `A` and a row of `R2` keyed `B`, each holding `V` | `verifiedSat` |
   | [`PJoin0`](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/PJoin0.json) | `verifiedSat` | `verifiedSat` |
   | [`PJoin1`](../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/PJoin1.json) | refused, `indexRoles` | refused, `indexRoles` |

   In `JOuterU` `NeedV` asks a filled `V` of `R1` and `NoR2` forbids a filled row of `R2`, while a row created empty draws its mandatory check, so the `R1` row's key has no partner and `J`, reading the partner's `V` as empty, fires on it. In `JPartnerU` `NeedR2V` asks a filled `V` of `R2` and `NoR1` forbids a filled row of `R1`, so the `R2` row's key has no `R1` row and `J`, reading the unmatched error side's `V` as empty, fires at its `-5` address. Each single removal of a rule accepts a document, as the capture's `-without-` models measure (`v`, `empty` or `matched` in `JOuterU`, `w`, `empty` or `matched` in `JPartnerU`), so each rule is necessary, and the index declarations' removals fail the model check, as the capture's `model-check.json` records.

   In `JMatchS` `J` fires on an `R1` row holding `V` whose key no `R2` row holding `V` carries. In `JApartS` the two one-value Enumerations never pair, so `J` never reads both `V`s filled on one visit, while `NeedV` and `NeedR2V` each ask a filled `V`.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 41 rows from this repository at the pinned revision, each request at its own clock: the requests of `JMatchS`, `JApartS`, and `JOuterU` and `JPartnerU` with their run `-without-` models in the [join capture](../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/), and that of `PJoin0` in the [second-nomination capture](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/), whose rule is of the `joining` shape. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation, the `-5` address included. `PJoin1`'s rows are FC3c `joins`' later requests'.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a joining rule still refused: killed by every control but `PJoin1`.
   - Admission: a value comparison between the siblings admitted: killed by `PJoin1`.
   - Encoding: only keys both sides hold visited, an inner join: killed by `JOuterU` and `JPartnerU`.
   - Encoding: only the error side's keys visited: killed by `JPartnerU`.
   - Encoding: an unmatched side's fields left unconstrained, or read so that neither presence leaf fires on them: killed by `JOuterU` and `JPartnerU`.
   - Encoding: rows paired by position, or every pair of rows visited: killed by `JApartS`, which then answers `solverReportedUnsatWithinBounds`.
   - Explanation's constraint classification: a joined index declaration classified as removable: killed by the explanations of `JOuterU` and `JPartnerU`, each of which lists both as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - an error side declared in the second sibling, an `Or` connective, matched Enumeration keys and several joining rules in one model;
   - a matched visit reading the partner at the error row's slot rather than at the row its key selects, which a witness keyed in slot order does not separate: the handback names an encoding test whose matched key lies at different slots on the two sides;
   - the refusals of other key kinds, of touching rules outside the shape besides `PJoin1`'s comparison, and of Q3 over a joining rule: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a joining rule, which no gate here answers: the handback names Q1 tests answering `JApartS`' `J` dead and `JMatchS`' and `JPartnerU`' `J` live, each live answer with a witness whose replay fires `J`; a rule live only through a partner-only visit stays unseparated.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, `placements`, `spellings` and `second`, FC3c `pointers` if landed, Q3 and every FC1b request landed by then. From `second`'s gates, its `PJoin0` row, its touching mutant and any touching admission test whose refused input has the `joining` shape are excepted: at `test-data-v18` `PJoin0` answers `verifiedSat` under both operations, as gate 1 states, `PJoin1` kills that mutant instead, and such a test takes a refused input outside the shape, such as `PJoin1`'s. It reports:
- per control, each answer and its explanation, with its constraints fixed by admission, or its witness;
- the mutation kill table;
- per admission test of `joining` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v17` answer;
- per semantic basis of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Joining rules of any other shape, such as a value comparison, `Not`, a group operand, a starred or keyed read, a filter or a read outside the two siblings; keys of another kind or of two kinds; Q3 over a joining rule (FC1b `joins`); a join under a frame or beside nested repetition (FC4b); a partial call (FC10b); the retained corpus's closure (FC12) and certified UNSAT.
