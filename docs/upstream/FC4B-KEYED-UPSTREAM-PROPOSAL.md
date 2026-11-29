# FC4b nested index nominations and keyed reads in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed` request of item FC4b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, narrows the `nestedRepetition` refusal of Q1's and Q2's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` and `--group` options, and `model detect-dead-rules`, under a new profile `test-data-v29`, defined by [FC4b nested index nominations and keyed reads](../MODEL-ANALYSIS-CONTRACT.md#fc4b-keyed): `test-data-v28` admitting a nested model holding index nominations of FC3c `depth`'s form, their generated checks scoped per parent row, and keyed reads in the contract's two `reads` positions, `inner presence` and `outer count`, when the model is otherwise one `test-data-v28` admits. Q3 keeps refusing every nested model.

The work builds on [FC4b `topology`](FC4B-TOPOLOGY-UPSTREAM-PROPOSAL.md)'s `test-data-v26`, whose nested arrangements it reuses, and on the profile the revision it starts from implements: it starts from the revision that lands [FC2c](FC2C-UPSTREAM-PROPOSAL.md)'s `test-data-v28`, or from the revision that lands the newest profile, but at least `topology`'s `test-data-v26`, when this request is sent first; the `Profile and bytes` paragraph names the renumbering. Everything those requests leave unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| A nomination's generated checks in a nested model, per parent row | [FC4b `keyed` `checks`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-keyed), [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), [spec/08 §4.1](../../spec/08-paths-and-references.md#41-what-a-semantic-index-read-yields) | [`KeyedNestedSampleControlLocks`](../../A12Kernel/Reference/Dm/KeyedNestedSampleControlLocks.lean) |
| The two admitted keyed reads, their selection and binding | [FC4b `keyed` `reads`, `selection` and `binding`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-keyed), [FC3c keyed reads](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-reads), [FC4b nested topology](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology) | the same |
| What is new, what stays refused, wire and pointers | [FC4b `keyed` `new`, `nomination`, `refused`, `wire` and `pointers`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-keyed) | gate 1 and the handback's admission tests |
| Separating controls | the [keyed checkpoint](../sources/fc4b-nested-probes.md#src-fc4b-keyed-controls) and its [capture](../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20) | [`KeyedNestedSampleControlLocks`](../../A12Kernel/Reference/Dm/KeyedNestedSampleControlLocks.lean) |

In short, the pointers deciding where this is shorter:
- A repeatable nomination's key is required at each row holding content or created empty and unique across the rows below one parent row; rows below different parent rows may share a key.
- `FieldFilled(/P/R/I/F For k)` and `FieldNotFilled(/P/R/I/F For k)`, declared in `R` with `I` nominated, select among the rows of `I` below the firing row of `R` only.
- `NumberOfFilledFields(/P/R/I*/F For k)` compared by `<` or `>` with a Number literal, declared in `P` with `R` nominated, counts the rows of `I` below the row of `R` keyed `k` only.
- Measured: only the capture's models, Enumeration keys and literal keys, as the contract's `measured` states; every other new model is assumed alike, **unverified**; a fillability call over a new model keeps `nestedRepetition`.

## Responsibilities

- **a12-dmkits** encodes these nominations and reads so that the solver's model of a rule agrees with the interpreter's evaluation; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.**
  - `token`: The `nestedRepetition` token stays and narrows to the contract's `refused`; no token is added. A model is new exactly as the contract's `new` defines it, decided from its declarations, and then draws the first refusal later in the order it still draws.
  - `order`: A refusal earlier in the order answers a model first, and a new model draws the first refusal later in the order it still draws.
  - `goals`: a fillability call, one with any `--field` or `--group` goal, over a new model keeps `nestedRepetition` for the whole call, its original answer and every goal answer, as the contract's `refused` states; every usage error `test-data-v28` raises stays where and when it raises it, before that refusal.
- **Rows and samples** follow [FC4b nested topology](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology)' `rows`; a key is written as the field it is, and a sample's spelling is otherwise `test-data-v28`'s.
- **Constraints.** Each index declaration is one removable constraint, as [FC3](../MODEL-ANALYSIS-CONTRACT.md#fc3-index-fields)'s, but for the nomination a keyed read names, which is fixed by admission, as the contract's `constraints` state; no other member kind changes, and repeatabilities stay fixed.
- **Profile and bytes.** `test-data-v29` replaces `test-data-v28`, which retires, and `test-data-v29-with-smt2` replaces `test-data-v28-with-smt2`. Should another request take `test-data-v29` first, this request takes the next free number as the contract's `numbering` states: every `test-data-v28` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v29` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v29`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v28` answers with `nestedRepetition` for a new model, in a call the contract's `refused` does not keep under `nestedRepetition`, now an answer, the first refusal later in the order than `nestedRepetition`, or a usage error raised after that refusal's place;
    - a pointer of a message standing at an inner keyed no-match, as the contract's `pointers` state, which no earlier profile writes in a nested model.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v28` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; the semantics are spec/03 §B.4's and spec/08 §4.1's as the contract cites them, and the capture adds no ledger entry.
  - `fail-closed fixture`: should Q2's fail-closed gate-4 fixture for `nestedRepetition`, as `topology`'s handback replaces it, be new as the contract's `new` defines it, it is now admitted; it then moves to a nested model holding a computation, and the handback names the replacement.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** For the models of the [keyed capture](../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20) the table names, at the clock `2026-11-14T23:30:00.700Z`, the two operations of the table under both acceptance relations, with `--max-rows` at its default. A witness is any accepted document; the table names what a witness must hold where it is forced. `NKDup`'s explanation lists no constraint fixed by admission, and `NKRead`'s lists exactly its index declaration of `/P/O/I`.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `NKUniq` | `verifiedSat`, its witness `Z` empty and two `O` rows, each with `T` filled and exactly one `I` row, keyed `A` with `V` filled | no contradiction |
   | `NKDup` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/O/Have` and `/P/Two` and the index declaration of `/P/O/I` |
   | `NKRead` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/O/NeedA`, `/P/O/NoRows`, `/P/Two` and `/P/OneM` |
   | `NKOuter` | `verifiedSat`, its witness `Z`, `W` and `Y` empty and two `O` rows keyed `A` and `B`, the row keyed `A` holding at least two `I` rows with `V` filled and the row keyed `B` no `I` row with `V` filled | no contradiction |

   In `NKUniq` `Two` asks two filled `T` and an empty `Z`, and `Have` a filled `V` below each `O` row holding `T`; `K` has the one value `A`, so the per-parent checks allow one keyed `I` row below each `O` row and no second, created empty or not. In `NKDup` `Have` asks two filled `V` below each such `O` row, which the one-value key's uniqueness and mandatory checks forbid. In `NKRead` `NeedA` asks a filled `V` keyed `A` below each `O` row holding `T`, `Two` two such rows, `OneM` a filled `M` in some `O` row and an empty `W`, and `NoRows` no filled `I` row below an `O` row holding `M`. In `NKOuter` `BothKeys` asks both keys and an empty `Y`, `NeedTwoA` two filled `V` below the row keyed `A` and an empty `Z`, and `NoB` none below the row keyed `B` and an empty `W`.

   Each single removal of a member accepts a document, as the capture's single-removal models measure: `NKDup-noTwo` accepts `empty`, `NKDup-noHave` `perParent`, `NKDup-noIndex` `withinBoth`, `NKRead-noNeedA` `aFirstOnly` and `aSecondOnly`, `NKRead-noNoRows` `mWithRow`, `NKRead-noTwo` `mOnly` and `NKRead-noOneM` `bothA`; so each member is necessary, and each captured single-removal model answers `verifiedSat` under `model generate-test-data` under both relations; each explanation's irreducibility is verified on the generator's own reduced models. `NKDup`'s every removal passes the model check, as the capture's `model-check.json` records; `NKRead`'s index declaration is fixed by admission, as the contract's `constraints` state, and is no member.
2. **Witness agreement.** Every witness gate 1 returns, the single-removal models' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Interpreter agreement.** Read the keyed capture's 60 rows of its 11 models from this repository at the pinned revision. On each row the interpreter's messages equal the Kernel's in code, multiplicity, the message's `field` address and its referenced fields as a multiset of addresses, compared in the capture's notation, the `-5` of an unresolved level included; fill-to-fix lists are not compared.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's admission, encoding or explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a new model still refused: killed by every control.
   - Encoding: an inner nomination's uniqueness compared across every row of `I` in the document rather than per parent row: killed by `NKUniq`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: an inner nomination's uniqueness check left unarmed: killed by `NKDup`, two rows keyed `A` below one `O` row then satisfying `Have`.
   - Encoding: an inner nomination's mandatory check left unarmed: killed by `NKDup`, a second `I` row with `V` filled and no key then satisfying `Have`.
   - Encoding: `inner presence` selecting among the rows of `I` below every row of `R`: killed by `NKRead`, whose `O` row holding `M` then reads the other row's `A`.
   - Encoding: `inner presence` selecting among the rows of `I` below the first row of `R`: killed by `NKRead`, the first `O` row holding `A` and the second `M`.
   - Encoding: `outer count` counting the rows of `I` below every row of `R`, the key ignored: killed by `NKOuter`, whose `NoB` then counts the row keyed `A`.
   - Explanation's constraint classification: `NKDup`'s index declaration classified as fixed: killed by `NKDup`'s explanation, which names it.

   No gate-1 answer need separate these generator seams, and gate 2 catches a generator mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - `outer count` selecting a row of `R` by position rather than key, which a witness ordering the keys as the position expects satisfies;
   - a key kind or field kind other than the capture's, `FieldFilled` in `inner presence`, a count whose key matches no row, a nomination at another placement or depth, several nominations, and a new model of an arrangement FC4's `fragment` refuses;
   - `NKRead`'s index declaration classified as removable;
   - every shape the contract's `refused` keeps, the fillability call over a new model, the partial refusal a new model now draws, a later refusal now answering one, and Q3 over one.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows. It reports:
- per control: each answer and its witness or explanation;
- the mutation kill table, and the encoding and admission tests gate 4 names;
- the replacement fail-closed fixture, if it moved;
- each input whose answer an interpreter correction changes, with its correction, as `unchanged` requires;
- the admission tests, each with its test name:
  - for each shape the contract's `refused` keeps, one nested model holding an index nomination and that shape, drawing `nestedRepetition`, a rule touching two sibling repeatable groups in a model with a nomination among them;
  - one new model of an arrangement FC4's `fragment` refuses, a sibling repeatable group beside `I` or a third level, answered;
  - a `--field` call and a `--group` call over a new model, each drawing `nestedRepetition` for its original answer and every goal answer;
  - a partial call over a new model, drawing `partialOutsideFragment` where no earlier refusal precedes it;
  - Q3 over a new model, still refused;
- whether the 31.3.1 model check refuses the removal of `NKRead`'s and `NKOuter`'s index declarations with `MVK_NO_INDEX_FIELD`, as Lean's does;
- a public API change as an observation;
- any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything the contract's `refused` keeps: keyed reads outside its two positions, field keys, touching rules beside a nomination, and every construct FC4b's `computations` and `filters` own; fillability calls over a new model, which FC4b's `goals` owns; Q3 over a nested model; certified UNSAT.
