# FC4b nested compositions in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the last request of item FC4b `nested compositions` of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [fixed-siblings request](FC3C-FIXED-SIBLINGS-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations every construct the earlier nested profiles keep refused under `nestedRepetition`, or under `relativeRequiredness` in a nested model, when it reads in its frame as an admitted construct reads below a root. It does so under a new profile `test-data-v48`, defined by [FC4b nested compositions](../MODEL-ANALYSIS-CONTRACT.md#fc4b-compositions): `test-data-v47` with those refusals lifted for exactly a model that `test-data-v48`'s `new` admits. A partial call, a `--field` call with a relevant selection and Q3 keep their refusals.

The work builds on the newest profile the requests before it land, at least the fixed-siblings request's `test-data-v47`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a nested model binds the firing row, a key selecting below it | [spec/07 §4.1](../../spec/07-repetition-and-iteration.md#41-binding), [§2.1](../../spec/07-repetition-and-iteration.md#21-frames), [spec/08 §4](../../spec/08-paths-and-references.md#4-rows-are-addressed-by-semantic-key-never-by-position-) | [`NestedCompositionLocks`](../../A12Kernel/Reference/Dm/NestedCompositionLocks.lean) |
| What is admitted and what stays refused | [FC4b nested compositions](../MODEL-ANALYSIS-CONTRACT.md#fc4b-compositions) | gate 1 |
| Contradiction controls | `NCxKeyU` and `NCxJoinU` of the [compositions checkpoint](../sources/fc4b-nested-probes.md#src-fc4b-compositions), with their single removals | `NestedCompositionLocks` |
| Evaluation rows | the capture gate 3 names | as above |

In short, the contract deciding where this is shorter:
- Admitted: each rule, computation, nomination and parent-relative requiredness of a nested model that `test-data-v47` admits in its reduced model, or that an earlier FC4b request admits nested, beside whatever else those requests admit.
  - The reduced model is its frame's subtree made a root: the innermost repeatable group whose firing row the item binds and below which it reads.
- Each item reads as its frame's firing row reads it below a root. A key selects among the rows below that row, a key carried only elsewhere reads a clean no-match, and two nominated siblings join by key within each frame row.
- The model check refuses a keyed read crossing two nominations, and every index removal the controls name, so those index declarations are fixed by admission.
- Measured: one construct per model, as the contract's `measured` lists; every other new model is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from the spec clauses above or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v48` replaces `test-data-v47`, which retires, and `test-data-v48-with-smt2` replaces `test-data-v47-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v47` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v48` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v48`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v47` answers with `nestedRepetition` or `relativeRequiredness` for a model `test-data-v48`'s `new` admits, now an answer or the first refusal later in the order than the one it drew, and every fillability call over such a model the contract's `goals` answers; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v47` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none. The clauses above already state every reading the capture measures, and Lean agrees with every row without change.
- **This repository** owns the semantics in `spec/` and the contract in FC4b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run `NCxKeyU` and `NCxJoinU` of the [compositions capture](../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, `NCxKeyU` explained by exactly `A`, `Two` and `OneV` and listing `/P/O/I`'s index declaration as fixed by admission, `NCxJoinU` by exactly `NoJ`, `NeedV`, `Two` and `OneJ`, listing `/P/O/I`'s and `/P/O/J`'s.

   `P` is a non-repeatable root holding `Y` and an unindexed repeatable `O` of two slots, with `K` and `T`, holding a repeatable `I` of two nominating `IK` beside `V`, and in `NCxJoinU` a sibling `J` nominating `IK` beside `V`. In `NCxKeyU`, `A` is `FieldFilled(T) And FieldNotFilled(/P/O/I/V For "a")`, declared in `O`; in `P`, `Two` asks two rows of `O` holding `T` and `OneV` allows at most one `V` below all of `O`. In `NCxJoinU`, `NoJ` is `FieldFilled(V) And FieldNotFilled(/P/O/J/V)`, declared in `I`; `NeedV`, declared in `O`, asks a row of `I` holding `V` below each row of `O` holding `T`; `Two` is as before and `OneJ` allows at most one `V` below all of `J`. Each control is contradictory only because a key selects, and a join pairs, below the firing row of `O`. Each single removal accepts a document, as the capture's `-without-` models measure, every removal passing the model check, as its `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 89 rows from this repository at the pinned revision: every request of the [compositions capture](../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/), each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation. The rows include each keyed no-match below another row of `O`, `O`'s slot without a row, `NCxJoinK`'s keyed pairing that a positional pairing would miss, and the nominations' generated checks.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a keyed read or a join in a nested model still refused: killed by either control.
   - Encoding: a key selecting among every row of `I` in the document rather than below the firing row of `O`: killed by `NCxKeyU`, which that encoding satisfies with one `V`.
   - Encoding: a join pairing a key across rows of `O`: killed by `NCxJoinU`, which that encoding satisfies with one `J` `V`.
   - Explanation's constraint classification: an index declaration classified as removable: killed by the explanation, which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a join pairing positionally within one row of `O`, which both controls answer alike; gate 3's `NCxJoinK` rows separate it in the interpreter;
   - `O`'s slot without a row left unevaluated, which the controls' rules do not fire at;
   - every model the contract's `measured` leaves assumed, the reduced-model admission of each further construct among them;
   - the refusals `refused` keeps and the model check's: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v48` admits, or answers with a refusal later in the order than `nestedRepetition` or `relativeRequiredness`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- the controls' answers and explanations;
- the mutation kill table;
- per admission test of `profile`, `admitted` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v47` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A partial call over a new model and a `--field` call with a relevant selection (FC10b); Q3 over a nested model; an item neither `admitted` arm admits; a keyed read crossing two nominations, which the model check refuses; the retained corpus's closure (FC12) and certified UNSAT.
