# FC3c keyed operands of presence quantifiers in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, a further keyed request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [keyed temporal request](FC3C-KEYED-TEMPORAL-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations keyed fields as the operands of the four field quantifiers the contract names, a keyed group beside fixed groups as the operand of the five group quantifiers, and a keyed group alone under `AllFieldsFilled`, wherever the earlier keyed requests admit a keyed presence. It does so under a new profile `test-data-v42`, defined by [FC3c keyed operands of presence quantifiers](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-quantifiers): `test-data-v41` with that refusal lifted for exactly a model that `test-data-v42`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every model holding a keyed read in a computation.

The work builds on the newest profile the requests before it land, at least the keyed temporal request's `test-data-v41`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a quantifier reads a keyed operand | [spec/08 §4.1](../../spec/08-paths-and-references.md#41-what-a-semantic-index-read-yields) and [spec/03](../../spec/03-empty-and-required.md)'s gate classes, unchanged | [`IndexKeyedQuantifierLocks`](../../A12Kernel/Reference/Dm/IndexKeyedQuantifierLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed operands of presence quantifiers](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-quantifiers) | gate 1 |
| Contradiction controls | the eleven controls of the [quantifier](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-quantifiers) checkpoint, with their single-removal models and their check-only index-removal models, which only the model check reads | [`IndexKeyedQuantifierLocks`](../../A12Kernel/Reference/Dm/IndexKeyedQuantifierLocks.lean) for codes, acceptance and the index removals' classes; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- `NoFieldFilled`, `AtLeastOneFieldFilled`, `AllFieldsFilled` and `NotAllFieldsFilled` may read two or more keyed fields under one key; the five group quantifiers may read the keyed group beside fixed groups of the root; and `AllFieldsFilled` may read the keyed group alone; wherever a keyed presence is admitted.
- A selected row is a filled group, a row holding only its key included. A key no row carries, an empty field key and an absent group select an unfilled group of unfilled fields, so the negative quantifiers fire there, over a root holding nothing too. A compromised column leaves the keyed operand undecided, so only a quantifier its other operands decide fires.
- Measured: only the quantifier capture's models, String keys, two operands. For every other newly admitted model, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. Other quantifiers, a keyed operand beside an unkeyed field, another keyed or a repeatable group, and a starred keyed operand keep `indexRoles`, as does Q3 over a keyed read in a computation.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/08 §4.1 or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v42` replaces `test-data-v41`, which retires, and `test-data-v42-with-smt2` replaces `test-data-v41-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v41` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v42` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v42`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v41` answers with `indexRoles` for a model that `test-data-v42`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v41` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; spec/08 §4.1 and spec/03's gate classes already state this reading, which the quantifier capture measures for these operands. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [quantifier capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the rules the table names, and lists the index declaration of `/P/R` as fixed by admission.

   | Model | Explanation members |
   |---|---|
   | `KQNoFU` | `J`, `PinV`, `PinN`, `ZOff` |
   | `KQAtLeastU`, `KQGAtLeastU` | `J`, `C`, `ZOff` |
   | `KQAllU`, `KQAllGU` | `J`, `CV`, `CN`, `ZOff` |
   | `KQNotAllU`, `KQGNotAllU` | `J`, `Both`, `ZOff` |
   | `KQAtLeastQU` | `J`, `C`, `PinQ`, `ZOff` |
   | `KQGNoU` | `J`, `GR`, `GF`, `ZOff` |
   | `KQGAllU` | `J`, `CR`, `CF`, `ZOff` |
   | `KQGNotCollU` | `J`, `CR`, `NoF`, `ZOff` |

   Each rule but `ZOff` ends `And FieldNotFilled(Z)`, and `ZOff` forbids `Z`. A positive quantifier `J` is forced by `FieldNotFilled` or `GroupNotFilled` rules, `C`, `CV`, `CN`, `CR` and `CF`, asking the operands it needs filled; a negative one by `FieldFilled` or `GroupFilled` rules, `PinV`, `PinN`, `GR` and `GF`, or by `Both`, a conjunction of both operands' presence, forbidding what would silence it, so `NoFieldFilled`, `NotAllFieldsFilled`, `NoGroupFilled` and `NotAllGroupsFilled` fire over a root holding nothing. `KQGNotCollU` asks the keyed group filled and `F` empty, and `KQAtLeastQU` pins `Q` to `a`.

   Each single removal of a rule accepts a document, as the capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing the index declaration fails it, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 318 rows from this repository at the pinned revision: every request of the [quantifier capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/), each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a keyed quantifier operand still refused: killed by the eleven controls.
   - Encoding: a quantifier reading a no-match keyed operand as filled, where the presence leaves beside it read it unfilled: killed by `KQNoFU`, `KQNotAllU`, `KQGNoU` and `KQGNotAllU`, whose empty document would then pass.
   - Encoding: a quantifier reading a selected filled operand as unfilled: killed by `KQAtLeastU`, `KQAllU`, `KQGAtLeastU`, `KQGAllU`, `KQGNotCollU` and `KQAllGU`.
   - Encoding: a field key read as selecting no row: killed by `KQAtLeastQU`.
   - Explanation's constraint classification: the index declaration classified as removable: killed by the eleven controls' explanations, each of which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a duplicated key read as decided, which no control's witness holds;
   - `GroupsNotCollectivelyFilled` read as `NotAllGroupsFilled`, firing with both groups empty, since `KQGNotCollU`'s `CR` asks the keyed group filled; gate 3's `empty` and `onlyQ` rows separate it;
   - every model the contract's `measured` leaves assumed, more operands, other key kinds and a fixed nominated group among them;
   - the refusals `refused` keeps, and of Q3 over a keyed read in a computation: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v42` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v41` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

`NotExactlyOneFieldFilled`, `FieldsNotCollectivelyFilled` and any other quantifier over a keyed operand; a keyed operand beside an unkeyed field, a second keyed group, a repeatable group or one under another key; a starred keyed operand; keyed reads in other rule loci or placements; Q3 over a keyed read in a computation (FC1b `index`); a keyed read in a nested model (FC4b); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
