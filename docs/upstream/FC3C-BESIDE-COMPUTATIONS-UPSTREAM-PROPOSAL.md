# FC3c and FC4b computations beside index nominations in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the computation half of item FC3c's `beside` and FC4b's computations beside a nomination, merged, of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [FC10b merged request](../MODEL-ANALYSIS-CONTRACT.md#fc10b-remaining)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model holding a computation beside an index nomination, wherever FC3c or FC4b admits that nomination, when its computations' generated rules are rules the profile admits beside it. It does so under a new profile `test-data-v45`, defined by [FC3c and FC4b computations beside index nominations](../MODEL-ANALYSIS-CONTRACT.md#fc3c-beside-computations): `test-data-v44` with the `indexRoles` and `nestedRepetition` refusals of a computation beside a nomination lifted for exactly a model that `test-data-v45`'s `new` admits and its `refused` does not refuse. Q3 answers as before, and a partial call answers as the contract's `profile` gives it.

The work builds on the newest profile the requests before it land, at least the FC10b merged request's `test-data-v44`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a computation beside a nomination reads the key | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), changed by [SPEC-2026-12-04-03](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-03) | [`IndexBesideComputationLocks`](../../A12Kernel/Reference/Dm/IndexBesideComputationLocks.lean) |
| What is admitted and what stays refused | [FC3c and FC4b computations beside index nominations](../MODEL-ANALYSIS-CONTRACT.md#fc3c-beside-computations) | gate 1 |
| Contradiction controls | the seven controls of the [control checkpoint](../sources/fc3c-index-key-probes.md#src-fc3c-beside-computation-controls), with their single removals | `IndexBesideComputationLocks` |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- Admitted: a computation beside a nomination FC3c or FC4b admits, where replacing each computation by its generated rule leaves a model `test-data-v44` admits.
- Each computation acts as its generated rule beside the nomination's checks. A stored computed value in the nominating group is content for its check, and a stored copy of an empty key draws no generated finding.
- Measured: a bare copy of a String, Date or Boolean key at eight placements, as the contract's `measured` lists. Every other new model is assumed alike, **unverified**. A keyed read in a computation stays refused. A partial call answers as the contract's `profile` gives it: inside FC10b's partial shapes it is answered, assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/03 §B.4, spec/04 and spec/01's S-value law or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v45` replaces `test-data-v44`, which retires, and `test-data-v45-with-smt2` replaces `test-data-v44-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v44` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v45` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v45`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result, a partial call's included, that `test-data-v44` answers for a model holding a construct `test-data-v45`'s `profile` admits, now as `test-data-v45`'s `profile` states: the answer `test-data-v44`'s admission check gives when run in its existing order with this request's admissions applied, an answer, the first refusal later in that order, or the same refusal written as that check already writes it for the first construct it still refuses, its detail included; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v44` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: [SPEC-2026-12-04-03](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-03): spec/03 §B.4 now states how a computation beside a nomination reads the key at each measured placement. Gate 3 requires the interpreter's agreement on both captures' rows; the handback states whether it agreed or was corrected, and the entry's disposition follows it.
- **This repository** owns the semantics in `spec/` and the contract in FC3c and FC4b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [control capture](../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the members the table names.

   | Model | Explanation members |
   |---|---|
   | `BInnerU`, `BSpelledU`, `BDateU`, `BBoolU` | `ReqV`, `ReqEcho`, `NoEq`, the computation `cE` and `N`'s index declaration |
   | `BSelfU` | `ReqEcho`, `NoEq`, the computation `cE` and the root's index declaration |
   | `BInnerRepU`, `BNestedU` | `NeedV`, `ReqE`, `NoEq`, the computation `cR` and the repeatable group's index declaration |

   In the fixed controls `ReqV` asks content in the nominating group, so its index asks the key; `ReqEcho` asks the copy filled and `NoEq` forbids it equal to a filled key, so only the copy's generated rule, disagreeing, remains. `BInnerU`'s `N` lies inside a fixed `F`, `BSpelledU`'s nominates `./K`, and `BDateU` and `BBoolU` copy a Date and a Boolean key. `BSelfU` nominates the root's own key, the copy itself being content. `BInnerRepU` and `BNestedU` ask a row holding `V`, in a repeatable group inside a fixed group and in the inner group of a nested model, and ask that row's copy filled and unequal.

   Each single removal accepts a document, as the capture's `-without-` models measure: with the index removed, a key left empty beside a stored copy is accepted, the copy's generated rule silent. Every removal passes the model check, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 317 rows from this repository at the pinned revision, each at its own clock: every request of the [reader capture](../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/), 76 rows observing `validateFull` and `compute`, and of the control capture, 241. On each row the interpreter's messages and, where the request observes `compute`, computed outcomes equal the Kernel's, messages in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding or its admission and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a computation beside a nomination still refused: killed by the seven controls.
   - Encoding: a nomination's checks dropped where a computation stands beside it: killed by the seven controls, an empty key beside a stored copy then accepted.
   - Encoding: the generated rule reading the nominated key as empty: killed by the seven controls, a filled copy then escaping it.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a stored copy of an empty key read as disagreeing, which only makes a control's rules fire more; gate 3's `echoOnly` and `rEOnly` rows separate it;
   - a stored computed value not counted as content, which no control asks; gate 3's `a` rows separate it;
   - a row's copy bound to another row's key, which the controls' one-row witnesses do not reach; gate 3's two-row rows separate it;
   - every model the contract's `measured` leaves assumed;
   - the refusals `refused` keeps: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v45` admits, or answers with a refusal later in the order than `indexRoles` or `nestedRepetition`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v44` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A keyed or semantic-index read in a computation; a computation whose generated rule the profile refuses beside the model, a touching rule across a pair among them; Q3 over a model holding a nomination FC1b `index` does not admit; a fillability call over a new nested model; the retained corpus's closure (FC12) and certified UNSAT.
