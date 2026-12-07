# FC15 root iteration in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, item FC15 of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [keyed depth request](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-depth)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a rule iterating a repeatable root, refused only because it reads a second root or puts a count on a comparison's small side, when the Kernel's negative-condition guard admits it, and runs it where the Kernel does. It does so under a new profile `test-data-v41`, defined by [FC15 root iteration](../MODEL-ANALYSIS-CONTRACT.md#fc15-root-iteration): `test-data-v40` with the `contentFreeRepeatableRoot` refusal lifted for exactly a model that `test-data-v41`'s `profile` admits and its `refused` does not refuse. A computation the refusal names keeps it in Q1, Q2 and Q3, and a rule it names for another reason keeps it too, as the contract's `refused` lists. The `nestedRepetition` profile and Q3's tables, which share the refusal's predicate, keep `test-data-v40`'s answers.

The work builds on the newest profile the requests before it land, at least the keyed depth request's `test-data-v40`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Where such a rule runs | [spec/07 §1.3](../../spec/07-repetition-and-iteration.md#13-evaluation-domains)'s root dispatch and declared product, changed by [SPEC-2026-11-27-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-27-01) | [`RootIterationLocks`](../../A12Kernel/Reference/Dm/RootIterationLocks.lean) |
| What is admitted and what stays refused | [FC15 root iteration](../MODEL-ANALYSIS-CONTRACT.md#fc15-root-iteration) | gate 1 |
| Contradiction controls | the five controls of the [dispatch](../sources/model-structure-and-declaration-probes.md#src-root-iteration-dispatch) checkpoint, with their single-removal models | [`RootIterationLocks`](../../A12Kernel/Reference/Dm/RootIterationLocks.lean) for codes and acceptance; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- A rule declared in a repeatable root `P` that reads a second root, or puts a count on a comparison's small side, is admitted when the Kernel's negative-condition guard admits it at `P`'s level and it iterates no other repeatable level.
- It bypasses root dispatch: it runs at every declared slot of `P` while its declared product is at most five, and at `P[1]` and the occupied slots beyond that, a missing instance's fields reading empty. So `[N] < 5 And [/Q/O] > 5` fires at both slots of a `P` of two holding no instance, while a positive presence or value comparison of `P`'s fields beside it still needs that content.
- Measured: only the two captures' models, a `P` of two, three or seven slots. For every other newly admitted model, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. A rule the guard refuses, a rule also iterating a nested level, a partial call over a newly admitted model, a rule the refusal names for any other reason as well, and Q1, Q2 and Q3 over a computation the refusal names stay refused, as the contract's `refused` lists.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/07 §1.3 or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v41` replaces `test-data-v40`, which retires, and `test-data-v41-with-smt2` replaces `test-data-v40-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v40` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v41` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v41`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 full-call result that `test-data-v40` answers with `contentFreeRepeatableRoot` for a model holding a rule `test-data-v41`'s `profile` admits, now the answer `test-data-v40`'s admission check gives when run in its existing order with this request's admissions applied: an answer, the first refusal later in that order, or the same refusal written as that check already writes it for the first construct it still refuses, its detail included; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v40` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: [SPEC-2026-11-27-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-27-01): spec/07 §1.3 now states where such a rule runs, which the dispatch capture measures. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected, and the entry's disposition follows it.
- **This repository** owns the semantics in `spec/` and the contract in FC15, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [dispatch capture](../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the rules the table names.

   | Model | Explanation members |
   |---|---|
   | `KRAndU` | `J`, `NeedV`, `PinO`, `ZOff` |
   | `KRCountU` | `J`, `NeedV`, `PinW`, `ZOff` |
   | `KRNegU` | `J`, `NeedW`, `PinV`, `ZOff` |
   | `KRNeU` | `J`, `NeedV`, `PinO`, `PinV`, `ZOff` |
   | `KRNumNU` | `J`, `PinO`, `PinN`, `ZOff` |

   Each model holds a repeatable root `P` of two, with Strings `V` and `W` and a Number `N`, beside a fixed root `Q` with a Number `O` and a String `Z`. `J` is declared in `P` and reads `Q`; every rule but `ZOff` ends `And FieldNotFilled(/Q/Z)` or `And FieldNotFilled(Z)`, and `ZOff` forbids `Z`. `NeedV` and `NeedW`, declared in `Q`, forbid every document whose `P` holds no `V` or no `W`, `PinO` every one whose `O` is absent or at most five, and `PinV`, `PinW` and `PinN` each the content `J` does not cover. In `KRNumNU`, `J` is `[N] < 5 And [/Q/O] > 5`, which fires at both slots of `P` over a document holding no `P`, so `PinN`, `[N] >= 5` in `P`, covers the rest.

   Each single removal of a rule accepts a document, as the capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 234 rows from this repository at the pinned revision: every request of the [dispatch capture](../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/) and of the [root-iteration capture](../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/), each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding or its admission and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a rule iterating a repeatable root and reading a second root still refused: killed by the five controls.
   - Encoding: such a rule run only at the instances the document creates: killed by `KRNumNU`, whose document holding no `P` then escapes every rule.
   - Encoding: a missing instance's Number read as UNKNOWN rather than empty: killed by `KRNumNU` likewise. Read as a filled value of 5 or more it is unseparated: `PinN` then fires at the missing slots in `J`'s place, leaving the same explanation.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - the declared-product rule ignored for a `P` of more than five slots, which no control declares; gate 3's `RNumQ7` rows separate it;
   - a positive presence or value comparison read as holding over a missing instance, which only makes a control's rules fire more; gate 3's `RAnd3` and `RAnd7` rows separate it;
   - every model the contract's `measured` leaves assumed, a `P` of four or five among them;
   - the refusals `refused` keeps, and of a partial call and Q3: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v41` admits, or answers with a refusal later in the order than `contentFreeRepeatableRoot`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation;
- the mutation kill table;
- per admission test of `profile`, `partial` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v40` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A rule iterating a repeatable root that the negative-condition guard refuses, or that also iterates a nested repetition level (FC4b); a partial call over a newly admitted model (FC10b); Q1, Q2 and Q3 over a computation the `root-iteration` refusal names, left to a later FC15 request once a capture measures it; a rule that refusal names for a custom condition or a licensed negative, beside a second-root read or not, its dispatch unmeasured; the retained corpus's closure (FC12) and certified UNSAT.
