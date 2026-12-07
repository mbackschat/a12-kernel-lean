# FC3c keyed reads of a fixed-siblings pair's groups in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the last keyed-read part of item FC3c's `beside` of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [keyed-beside request](FC3C-KEYED-BESIDE-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed read in FC3c keyed reads' positions of either fixed group of an FC3c `fixed siblings` pair, from a rule declared in the unindexed repeatable group holding the pair. It does so under a new profile `test-data-v47`, defined by [FC3c keyed reads of a fixed-siblings pair's groups](../MODEL-ANALYSIS-CONTRACT.md#fc3c-fixed-siblings): `test-data-v46` with the `indexRoles` refusal of such a read lifted for exactly a model that `test-data-v47`'s `new` admits and its `refused` does not refuse. Q3 keeps its refusal, and a partial call draws the refusal the contract's `profile` gives it.

The work builds on the newest profile the requests before it land, at least the keyed-beside request's `test-data-v46`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a keyed read selects a fixed group's instance, at a slot without a row included | [spec/08 §4](../../spec/08-paths-and-references.md#4-rows-are-addressed-by-semantic-key-never-by-position-), changed by [SPEC-2026-12-04-05](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-05) | [`IndexFixedSiblingsLocks`](../../A12Kernel/Reference/Dm/IndexFixedSiblingsLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed reads of a fixed-siblings pair's groups](../MODEL-ANALYSIS-CONTRACT.md#fc3c-fixed-siblings) | gate 1 |
| Contradiction control | `KFsValU` of the [fixed-siblings checkpoint](../sources/fc3c-index-key-probes.md#src-fc3c-fixed-siblings), with its single removals | `IndexFixedSiblingsLocks` |
| Evaluation rows | the capture gate 3 names | as above |

In short, the contract deciding where this is shorter:
- Admitted: a keyed read in the `value`, `field presence` and `group presence` positions of either fixed group of a `fixed siblings` pair, the rule declared directly in the unindexed repeatable group `U` holding the pair.
- Each slot reads its own instance; a slot without a row, which the rule walks, reads a clean no-match.
- The model check refuses an unguarded negative position in such a rule, and every keyed read of a `nested` pair's fixed group from its repeatable group, so no `nested` read is admitted.
- Measured: String keys by a literal key, as the contract's `measured` lists; every other new model is assumed alike, **unverified**. A read in another position, a rule declared elsewhere, a keyed read in a computation, Q3 and a partial call stay refused.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/08 §4 or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v47` replaces `test-data-v46`, which retires, and `test-data-v47-with-smt2` replaces `test-data-v46-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v46` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v47` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v47`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result, a partial call's included, that `test-data-v46` answers for a model holding a construct `test-data-v47`'s `profile` admits, now as `test-data-v47`'s `profile` states: the answer `test-data-v46`'s admission check gives when run in its existing order with this request's admissions applied, an answer, the first refusal later in that order, or the same refusal written as that check already writes it for the first construct it still refuses, its detail included; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v46` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: [SPEC-2026-12-04-05](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-05): spec/08 §4 now states that a fixed group's column at a declared slot without a row is empty. Q1 and Q2 reach it whenever a document holds fewer rows than `U`'s capacity, so the generator's encoding and the interpreter both read it; gate 3 requires the interpreter's agreement on the capture's rows, and the handback states whether it agreed or was corrected, the entry's disposition following it.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Control.** Run `KFsValU` of the [fixed-siblings capture](../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. It answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly `J`, `PinN`, `ZOff` and `NeedRow`, and lists the index declaration `/P/U/F`'s as fixed by admission, and `/P/U/B`'s too, whose single removal leaves a keyed read of a lone `F` that `test-data-v47` refuses.

   `U` is an unindexed repeatable group of three slots below `P`, holding `F` nominating `FK` and `B` nominating `BK`. `J` is `[F/FN For "a"] == 7 And FieldNotFilled(Z)` and `PinN` its `!= 7` twin, both declared in `U`; `ZOff` forbids `Z`, and `NeedRow`, declared in `P`, asks a row. Each single removal accepts a document, as the capture's `-without-` models measure, every removal passing the model check, as its `model-check.json` records; a witness of the removals other than `NeedRow`'s fills all three slots, since `PinN` fires on a slot without a row.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 36 rows from this repository at the pinned revision: every request of the [fixed-siblings capture](../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/), each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation. The rows include each slot without a row, and `KFsReadB`'s reads of the second fixed group.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a keyed read of a `fixed siblings` group still refused: killed by the control.
   - Encoding: a keyed read of `F` read as selecting no instance: killed by the explanation, which then needs no `J`.
   - Explanation's constraint classification: the index declaration classified as removable: killed by the explanation, which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a slot without a row left unevaluated, under which a removal's witness may hold one row, which the kernel rejects at gate 2;
   - a read of `F` resolved through the other fixed group's column; gate 3's `KFsReadB` rows separate it;
   - every model the contract's `measured` leaves assumed;
   - the refusals `refused` keeps, and the model check's for a `nested` pair: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v47` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- the control's answers and explanation;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v46` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A keyed read in a position FC3c keyed reads' `reads` does not list; a rule declared in `P`, in a fixed group or iterating a further level; a read of a `nested` pair's fixed group, which the model check refuses; any change to the admission of a nomination beside a further one; a keyed read in a computation; Q3 over a model holding one, FC1b `index`'s; a partial call; the retained corpus's closure (FC12) and certified UNSAT.
