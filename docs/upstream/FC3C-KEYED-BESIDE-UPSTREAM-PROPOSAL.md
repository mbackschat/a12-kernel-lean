# FC3c keyed reads beside every admitted nomination in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the keyed-read half of item FC3c's `beside` of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [computations-beside request](FC3C-BESIDE-COMPUTATIONS-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed read in FC3c keyed reads' positions of a nomination spelled as a path, of a repeatable group of an FC3c `second` pair, or of a root nominating its own key. It does so under a new profile `test-data-v46`, defined by [FC3c keyed reads beside every admitted nomination](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-beside): `test-data-v45` with the `indexRoles` refusal of such a read lifted for exactly a model that `test-data-v46`'s `new` admits and its `refused` does not refuse. Q3 keeps its refusal, and a partial call draws the refusal the contract's `profile` gives it.

The work builds on the newest profile the requests before it land, at least the computations-beside request's `test-data-v45`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a keyed read selects at each placement | [spec/08 §4](../../spec/08-paths-and-references.md#4-rows-are-addressed-by-semantic-key-never-by-position-), §4.2 changed by [SPEC-2026-12-04-04](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-04) | [`IndexBesideKeyedLocks`](../../A12Kernel/Reference/Dm/IndexBesideKeyedLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed reads beside every admitted nomination](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-beside) | gate 1 |
| Contradiction controls | the ten controls of the [keyed-beside checkpoint](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-beside), with their single removals | `IndexBesideKeyedLocks` |
| Evaluation rows | the capture gate 3 names | as above |

In short, the contract deciding where this is shorter:
- Admitted: a keyed read in the `value`, `field presence` and `group presence` positions of a nomination spelled `./K`, of either group of a `repeatable siblings` pair or the repeatable group of a `nested` pair, or of a repeatable or non-repeatable root nominating its own key, the rule declared in a non-repeatable root and iterating nothing.
- Each reads as a nomination directly below the root does. At a root, keyed group presence ignores a compromised column, which no searched document holds.
- Measured: String keys by a literal key, as the contract's `measured` lists; every other new model is assumed alike, **unverified**. A read in another position, of a fixed group of a pair, in a computation, Q3 and a partial call stay refused.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/03 §B.4, spec/04 and spec/01's S-value law or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v46` replaces `test-data-v45`, which retires, and `test-data-v46-with-smt2` replaces `test-data-v45-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v45` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v46` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v46`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result, a partial call's included, that `test-data-v45` answers for a model holding a construct `test-data-v46`'s `profile` admits, now as `test-data-v46`'s `profile` states: the answer `test-data-v45`'s admission check gives when run in its existing order with this request's admissions applied, an answer, the first refusal later in that order, or the same refusal written as that check already writes it for the first construct it still refuses, its detail included; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v45` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: [SPEC-2026-12-04-04](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-04): spec/08 §4.2 now states that a root's keyed group presence ignores its index column's compromise. No document Q1 or Q2 searches holds a compromised column, so the change reaches the interpreter's evaluation only; gate 3 requires its agreement on the capture's rows, and the handback states whether it agreed or was corrected, the entry's disposition following it.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [keyed-beside capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the rules the table names, and lists the index declaration of the nomination it reads as fixed by admission.

   | Model | Explanation members |
   |---|---|
   | `KSpValU`, `KPsValU`, `KPnValU` | `J`, `PinN`, `Cn`, `ZOff` |
   | `KRrValU`, `KSfValU` | `J`, `PinN`, `ZOff` |
   | `KSpGU`, `KPsGU`, `KPnGU`, `KRrGU`, `KSfGU` | `J`, `GF`, `ZOff` |

   The nomination read is `/P/R` spelled `./K` in `KSp*`, `/P/R` beside a repeatable sibling `/P/S` in `KPs*`, `/P/R` holding a fixed nomination `/P/R/F` in `KPn*`, the repeatable root `/P` in `KRr*` and the non-repeatable root `/P` in `KSf*`, the rules of the last two declared in a second root `Q`. Each rule but `ZOff` ends `And FieldNotFilled(Z)`, and `ZOff` forbids `Z`. `ValU`'s `J` is `[G/N For "a"] == 7`, `PinN` forbids any other value, and `Cn` asks it filled. Without `Cn`, the empty document draws no message in `KSp`, `KPs` and `KPn`, the rules on `P` staying silent, while in `KRr` and `KSf` it draws `PinN` on `Q`, as the [keyed-beside checkpoint](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-beside) records; so `Cn` is needed in the first three and redundant in the last two. `GU`'s `J` is `GroupNotFilled(G For "a")` and `GF` its opposite.

   Each single removal of a member accepts a document, and removing `Cn` from `KRrValU` or `KSfValU` accepts none, as the capture's `-without-` models measure; every removal passes the model check, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 352 rows from this repository at the pinned revision: every request of the [keyed-beside capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/), each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation. The rows include `KRr2`'s and `KSf3`'s compromised root columns and `KBs` and `KBn`, a repeatable and a fixed nomination side by side below the root, whose admission this request leaves as `test-data-v45` decides it.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a keyed read at these placements still refused: killed by the ten controls.
   - Encoding: a keyed read at a new placement read as selecting no instance: killed by each `ValU`'s explanation, which then needs no `J`.
   - Encoding: a spelled nomination read as naming no key field: killed by `KSpValU`'s explanation likewise.
   - Explanation's constraint classification: the index declaration classified as removable: killed by the ten controls' explanations, each of which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a read of `R` resolved through its sibling's or inner group's column, which the controls' witnesses do not reach; gate 3's `KPs` and `KPn` rows separate it;
   - a root's group presence read under the compromise, which no searched document holds; gate 3's `KRr2` and `KSf3` rows separate it;
   - every model the contract's `measured` leaves assumed;
   - the refusals `refused` keeps: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v46` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v45` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A keyed read in a position FC3c keyed reads' `reads` does not list, at these placements; a read of a `nested` pair's fixed group or of a `fixed siblings` pair; a rule declared in a repeatable group or in the read group, or iterating; a keyed read in a computation; Q3 over a model holding one, FC1b `index`'s; a partial call; any change to the admission of a repeatable and a fixed nomination side by side; the retained corpus's closure (FC12) and certified UNSAT.
