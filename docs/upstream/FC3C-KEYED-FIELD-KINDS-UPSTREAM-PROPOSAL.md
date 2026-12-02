# FC3c keyed values of further field kinds in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, a further keyed request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [keyed list-function request](FC3C-KEYED-LIST-OPERANDS-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed String, Enumeration, Boolean or Date value read in the comparisons, `Length` and value list the contract names, wherever the earlier keyed requests admit a keyed Number value comparison. It does so under a new profile `test-data-v40`, defined by [FC3c keyed values of further field kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-field-kinds): `test-data-v39` with that refusal lifted for exactly a model that `test-data-v40`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every model holding a keyed read in a computation.

The work builds on the newest profile the requests before it land, at least the keyed list-function request's `test-data-v39`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a keyed value of these kinds compares | [spec/08 §4.1](../../spec/08-paths-and-references.md#41-what-a-semantic-index-read-yields) and [spec/03](../../spec/03-empty-and-required.md)'s blank-root gate, unchanged | [`IndexKeyedKindLeafLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed values of further field kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-field-kinds) | gate 1 |
| Contradiction controls | the ten controls of the [field-kind](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-field-kinds) checkpoint, with their single-removal models and their check-only index-removal models, which only the model check reads | [`IndexKeyedKindLeafLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafLocks.lean) for codes, acceptance and the index removals' classes; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- A keyed read `[G/F For k]` of a String field may stand under `==` or `!=`, inside `Length` and as a value list's first operand; of an Enumeration field under `==` or `!=`; of a Boolean field under `==`; of a Date field under the six comparisons; each against a literal or field of its kind, wherever a keyed Number value comparison is admitted.
- A selected filled cell compares by its value. An empty cell, a key no row carries, an empty field key and an absent group are not given, so no comparison of these kinds over them fires, `!=` included, while `Length` reads them as `0`. A compromised column reads UNKNOWN, and over a root holding nothing no comparison fires.
- Measured: only the field-kind capture's models, String keys. For every other newly admitted model, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. A keyed Time, DateTime, date fragment, Date Range, Confirm or custom read, any other position of these kinds and a function over one keep `indexRoles`, as does Q3 over a keyed read in a computation.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/08 §4.1 or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v40` replaces `test-data-v39`, which retires, and `test-data-v40-with-smt2` replaces `test-data-v39-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v39` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v40` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v40`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v39` answers with `indexRoles` for a model that `test-data-v40`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v39` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; spec/08 §4.1 and spec/03's blank-root gate already state this reading, which the field-kind capture measures for these kinds. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [field-kind capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the rules the table names, and lists the index declaration of `/P/R` as fixed by admission.

   | Model | Explanation members |
   |---|---|
   | `KKStrEqU`, `KKLenU`, `KKListU` | `J`, `PinV`, `C`, `ZOff` |
   | `KKStrNeU` | `J`, `PinX`, `C`, `ZOff` |
   | `KKStrQU` | `J`, `PinQ`, `PinV`, `C`, `ZOff` |
   | `KKEnEqU` | `J`, `PinE`, `C`, `ZOff` |
   | `KKEnNeU` | `J`, `PinA`, `C`, `ZOff` |
   | `KKBoEqU` | `J`, `PinB`, `C`, `ZOff` |
   | `KKDaLtU` | `J`, `PinD`, `C`, `ZOff` |
   | `KKDaEqWU` | `J`, `PinW`, `PinD`, `C`, `ZOff` |

   Each rule but `ZOff` ends `And FieldNotFilled(Z)`, and `ZOff` forbids `Z`. `C` asks the cell keyed `a` filled, and the pin holds it where `J` fires: `PinV` and `KKStrNeU`'s `PinX` hold `V` at `x`, `KKLenU`'s at `xy`, or away from `x`; `PinE` and `PinA` hold `E` at `A` or `B`; `PinB` forbids `false`; `PinD` holds `D` at `2024-01-01`; `PinQ` pins `Q` to `a` and `PinW` pins `W` to `2024-01-01`.

   Each single removal of a rule accepts a document, as the capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing the index declaration fails it, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 353 rows from this repository at the pinned revision: every request of the [field-kind capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/), each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a keyed read of these kinds still refused: killed by the ten controls.
   - Encoding: a String, Enumeration, Boolean or Date comparison over a keyed cell inverted or read by another cell: killed by that kind's controls.
   - Encoding: `Length` of a filled keyed cell read as `0`: killed by `KKLenU`.
   - Encoding: a keyed Date compared as text rather than by day: killed by `KKDaLtU`, whose cell `2024-01-01` precedes the constant `02.01.2024` only as a day.
   - Encoding: a field key read as selecting no row: killed by `KKStrQU`.
   - Explanation's constraint classification: the index declaration classified as removable: killed by the ten controls' explanations, each of which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a no-match read as firing a `!=` of these kinds, which only makes rules fire more often, since every control's `C` already forbids it;
   - every model the contract's `measured` leaves assumed, other key kinds, operators, Date formats and a fixed nominated group among them;
   - the refusals of the kinds and positions `refused` keeps, and of Q3 over a keyed read in a computation: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v40` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v39` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A keyed read of a Time, DateTime, date fragment, Date Range, Confirm or custom field; a keyed read of these kinds in any other position, a function over one, a temporal function over a Date one, a pattern or category test among them; keyed reads in other rule loci or placements; Q3 over a keyed read in a computation (FC1b `index`); a keyed read in a nested model (FC4b); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
