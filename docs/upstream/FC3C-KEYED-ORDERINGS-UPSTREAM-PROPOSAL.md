# FC3c keyed value orderings in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, a further keyed request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [fourth `joins` request](FC3C-JOINS-LISTS-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed Number value read under `<`, `<=`, `>` or `>=` wherever FC3c's accepted keyed requests admit it under `==` or `!=`. It does so under a new profile `test-data-v38`, defined by [FC3c keyed value orderings](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-orderings): `test-data-v37` with that refusal lifted for exactly a model that `test-data-v38`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every model holding a keyed read in a computation.

The work builds on the newest profile the requests before it land, at least the fourth `joins` request's `test-data-v37`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a keyed value read compares | [spec/08 §4.1](../../spec/08-paths-and-references.md#41-what-a-semantic-index-read-yields) and [spec/03](../../spec/03-empty-and-required.md)'s blank-root gate, unchanged | [`IndexKeyedKindLeafLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed value orderings](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-orderings) | gate 1 |
| Contradiction controls | the seven controls of the [orderings](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-orderings) checkpoint, with their single-removal models and their check-only index-removal models, which only the model check reads | [`IndexKeyedKindLeafLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafLocks.lean) for codes, acceptance and the index removals' classes; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- A keyed value read `[G/F For k]` of a direct Number field may stand as one whole side of `<`, `<=`, `>` and `>=` wherever FC3c's keyed requests admit it beside `==` and `!=`, with the same other side, nomination, rule and keys.
- A selected cell compares by its value. An empty cell, a key no row carries, an empty field key and an absent group read the fillable `0`, so `< 5`, `<= 5` and `>= 0` fire there. A compromised column reads UNKNOWN, and over a root holding nothing no comparison fires.
- Measured: only the orderings capture's models, String keys under each operator. For every other newly admitted model, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. A keyed value read beside arithmetic or as a function's operand keeps `indexRoles`, as does Q3 over a keyed read in a computation.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/08 §4.1 or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v38` replaces `test-data-v37`, which retires, and `test-data-v38-with-smt2` replaces `test-data-v37-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v37` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v38` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v38`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v37` answers with `indexRoles` for a model that `test-data-v38`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v37` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; spec/08 §4.1 and spec/03's blank-root gate already state this reading, which the orderings capture measures for these operators. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [orderings capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the rules the table names, and lists the index declaration of `/P/R` as fixed by admission.

   | Model | Explanation members |
   |---|---|
   | `KOGeU`, `KOLeU`, `KOGtU`, `KOLtU`, `KORevU` | `J`, `PinN`, `C`, `ZOff` |
   | `KOZeroU` | `J`, `NoR`, `NeedM`, `ZOff` |
   | `KOFldU` | `J`, `PinQ`, `PinM`, `PinN`, `ZOff` |

   Each rule but `ZOff` ends `And FieldNotFilled(Z)`, and `ZOff` forbids `Z`. `C` asks a filled `N` in the row keyed `a`, and `PinN` holds that cell at the boundary, `5` for `>= 5` and `<= 5`, `6` for `> 5` and `5 < …`, `4` for `< 5`, so `J` fires on the only rows left. `KOZeroU`'s `NeedM` asks a filled `M`, so the root holds content, and `NoR` forbids the row keyed `a`, so `J`'s `< 1` reads the no-match's `0` and fires. `KOFldU` pins `Q` to `a`, `M` to `5` and the cell to `6`, so `[/P/R/N For Q] > [M]` fires.

   Each single removal of a rule accepts a document, as the capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing the index declaration fails it, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 254 rows from this repository at the pinned revision: every request of the [orderings capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/), each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: an ordering comparison over a keyed value still refused: killed by the seven controls.
   - Encoding: `>=` or `<=` over a keyed value read strictly: killed by `KOGeU` and `KOLeU`.
   - Encoding: a reversed comparison read with its sides swapped back: killed by `KORevU`.
   - Encoding: a clean no-match read as UNKNOWN under an ordering: killed by `KOZeroU`.
   - Encoding: a field key read as selecting no row: killed by `KOFldU`.
   - Explanation's constraint classification: the index declaration classified as removable: killed by the seven controls' explanations, each of which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a strict operator read non-strictly, which only makes `J` fire more often and so keeps every control unsatisfiable;
   - every model the contract's `measured` leaves assumed, other key kinds and a fixed nominated group among them;
   - the refusals of a keyed value read beside arithmetic or as a function's operand, and of Q3 over a keyed read in a computation: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v38` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v37` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A keyed value read beside arithmetic or as the operand of a function, aggregate, list, filter, quantifier or category test; keyed reads in other rule loci or placements; Q3 over a keyed read in a computation (FC1b `index`); a keyed read in a nested model (FC4b); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
