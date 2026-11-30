# FC4b nested computations in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `computations` request of item FC4b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, narrows the `nestedRepetition` refusal of Q1's and Q2's operations, `model generate-test-data`, `model detect-contradictions`, whose `--field` and `--group` options keep it over a new model, and `model detect-dead-rules`, under a new profile `test-data-v31`, defined by [FC4b nested computations](../MODEL-ANALYSIS-CONTRACT.md#fc4b-computations): `test-data-v30` admitting a nested model holding computations and no index nomination, each computation acting as the rule it generates as [FC1](../MODEL-ANALYSIS-CONTRACT.md#fc1-computations) states, when the contract's `new` holds: nothing but its computations makes `test-data-v30` refuse it under `nestedRepetition`, and it holds no shape the contract's `refused` lists. Q3 keeps refusing every nested model.

The work builds on [FC4b `keyed reads`](FC4B-KEYED-READS-UPSTREAM-PROPOSAL.md)' `test-data-v30` and the FC4b requests before it, whose nested arrangements it reuses, and on FC1's desugaring of a computation into its generated rule: it starts from the revision that lands the newest profile, and at least `keyed reads`' `test-data-v30`; should another request take either number first, it takes the next free number, as the `Profile and bytes` paragraph states. Everything those requests leave unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| A computation's generated rule in a nested model, its iteration and binding | [FC4b computations `semantics`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-computations), [FC1 `validation`](../MODEL-ANALYSIS-CONTRACT.md#fc1-computations), [FC4b nested topology `binding`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology), [spec/09 §6](../../spec/09-computations.md#6-the-implicit-validation-rule-precisely), [spec/07 §4.1](../../spec/07-repetition-and-iteration.md#41-binding) | [`NestedComputationSampleControlLocks`](../../A12Kernel/Reference/Dm/NestedComputationSampleControlLocks.lean) |
| What is new, what stays refused, wire and constraints | [FC4b computations `new`, `refused`, `wire`, `partial` and `constraints`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-computations) | gate 1 and the handback's admission tests |
| Separating controls | the [computation checkpoint](../sources/fc4b-nested-probes.md#src-fc4b-computation-controls) and its [capture](../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20), `NCBind`, `NCSum` and their single removals; the [bounds](../sources/fc4b-nested-probes.md#src-fc4b-computation-bounds) and [empty-key](../sources/fc4b-nested-probes.md#src-fc4b-computation-empty-key) checkpoints | [`NestedComputationSampleControlLocks`](../../A12Kernel/Reference/Dm/NestedComputationSampleControlLocks.lean) |

In short, the pointers deciding where this is shorter:
- A computation in a nested model acts as its generated rule, declared in its group and reporting on its computed field, binding the firing row at every unstarred repeatable level of its operands.
- An inner computation reading an outer field reads its own outer row's cell; an outer computation over a starred inner field reads its own outer row's inner rows.
- A computation beside an index nomination, a filter, correlation, `CurrentRepetition` or `@From`, and the shapes `topology` defers to `filters`, keep `nestedRepetition`.
- Measured: only `NCBind`, `NCSum` and their removals, `NCSum` alone contradictory, Number operations with one alternative without precondition, as the contract's `measured` states; every other new model is assumed alike, **unverified**; a fillability call over a new model keeps `nestedRepetition`.

## Responsibilities

- **a12-dmkits** encodes each computation as FC1's desugaring does, so that the solver's model of its generated rule agrees with the interpreter's evaluation; how it represents them is its choice. Where its interpreter's account differs from the capture, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.**
  - `token`: The `nestedRepetition` token stays and narrows to the contract's `refused`; no token is added. A model is new exactly as the contract's `new` defines it, decided from its declarations, each computation replaced by its generated rule, by the declaration stage `topology`'s admission uses.
  - `order`: A refusal earlier in the order answers a model first, and a new model draws the first refusal later in the order than `nestedRepetition` that it still draws, the operator, shape and interpreter-support checks over each generated rule among them.
  - `goals`: a fillability call, one with any `--field` or `--group` goal, over a new model keeps `nestedRepetition` for the whole call, its original answer and every goal answer, as the contract's `refused` states; every usage error `test-data-v30` raises stays where and when it raises it, as the contract's `goals` states, a usage error raised while a goal is built before that refusal.
- **Rows and samples** follow [FC4b nested topology](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology)' `rows`; a computed field is written as FC1 writes it, and a sample's spelling is otherwise `test-data-v30`'s.
- **Constraints.** Each computation is one removable constraint, as FC1's `constraints` state; no other member kind changes, and repeatabilities stay fixed. Q1 asks a new model's authored rules only.
- **Profile and bytes.** `test-data-v31` replaces `test-data-v30`, which retires, and `test-data-v31-with-smt2` replaces `test-data-v30-with-smt2`. Should another request take either number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v30` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v31` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v31`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v30` answers with `nestedRepetition` for a new model, in a call the contract's `refused` does not keep under `nestedRepetition`, now an answer, the first refusal later in the order than `nestedRepetition`, or a usage error `admission` raises after that refusal's place, such as a `--callbacks` pointer naming no field of the model.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v30` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; the semantics are spec/09 §6's and spec/07 §4.1's as the contract cites them, and the capture adds no ledger entry.
  - `fail-closed fixture`: should Q2's fail-closed gate-4 fixture for `nestedRepetition`, as the earlier FC4b handbacks leave it, be new as the contract's `new` defines it, it no longer draws `nestedRepetition`; it then moves to a nested model holding a filter, and the handback names the replacement.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** For the models of the [computation capture](../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20) the table names, at the clock `2026-11-14T23:30:00.700Z`, the two operations of the table under both acceptance relations, with `--max-rows` at its default. The explanation lists no constraint fixed by admission.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `NCSum` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the computation `/P/O/SComp` and the rules `/P/O/Eq3`, `/P/Two` and `/P/Total` |

   `Two` asks two `O` rows with `T` filled and an empty `Z`; `SComp` computes `S` in `O` as the sum of its own `O` row's `N`, each from 0 to 2; `Eq3` asks `S` 3 at each `O` row holding `T`, and `Total` a document sum of `N` of at most 5 and an empty `W`. Neither of `N`'s bounds is a member: each row's own sum is 3 whatever they are.

   Each single removal of a member accepts a document, as the capture's single-removal models measure: `NCSum-noSComp` accepts `split` and `sNoRows`, `NCSum-noEq3` `sUnfilled`, `NCSum-noTwo` `oneO` and `NCSum-noTotal` `each3`; so each member is necessary, and each of these models answers `verifiedSat` under `model generate-test-data` under both relations, at the same clock and `--max-rows`. The explanation's irreducibility is verified on the generator's own reduced models. Every removal in the capture passes the model check, as its `model-check.json` records, and so do `NCSum`'s two [`N` bound removals](../../evidence/kernel-31.3.1/captures/fc4b-computation-nsum-bounds-2026-11-30), as theirs records.

   `NCBind` answers no gate 1 question: it accepts a document whose second `O` row leaves the optional `K` empty, as the [empty-key checkpoint](../sources/fc4b-nested-probes.md#src-fc4b-computation-empty-key) measures, so its inner-row binding is judged by gate 3 alone.
2. **Witness agreement.** Every witness gate 1 returns, the single-removal models' included, under either relation, is accepted by the model it answers, a single-removal model's by that capture model and an explanation removal's by the generator's reduced model, which may lack `N`'s bounds, under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Interpreter agreement.** Read the computation capture's 67 rows of its 11 models, the [bounds capture](../../evidence/kernel-31.3.1/captures/fc4b-computation-bounds-2026-11-30)'s 9 rows of its 3 and the [empty-key capture](../../evidence/kernel-31.3.1/captures/fc4b-computation-empty-key-2026-11-30)'s 2 rows from this repository at the pinned revision. On each row the interpreter's messages equal the Kernel's in code, the generated rules' included, multiplicity, the message's `field` address and its referenced fields as a multiset of addresses, compared in the capture's notation; fill-to-fix lists are not compared.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's admission, encoding or explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a new model still refused: killed by `NCSum`.
   - Encoding: a computation's generated rule left unencoded: killed by `NCSum`, which then answers `replayRejected`, its witness, a document `NCSum-noSComp` accepts, firing `SComp` under the replay.
   - Encoding: an outer computation's starred inner operand summed over every `O` row's inner rows rather than its own: killed by `NCSum`, which then answers `replayRejected`, its witness holding `S` 3 in both rows over a document sum of 3 and firing `SComp` at each row whose own sum is not 3.
   - Explanation's constraint classification: a computation classified as fixed: killed by the explanation, which lists `/P/O/SComp` under `fixedByAdmission` and not among its members.

   No gate-1 answer need separate these generator seams, and gate 2 catches a generator mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - an inner computation's outer operand read at the first `O` row rather than its own, which gate 3's `NCBind` rows judge in the interpreter only;
   - another operation or value type, several alternatives or a precondition, a computation at another level, in a sibling or fixed group or of three levels, a computation aggregating a starred field of a sibling repeatable group, and a new model of an arrangement FC4's `fragment` refuses;
   - every shape the contract's `refused` keeps, the fillability call over a new model, the partial refusal a new model now draws, a later refusal now answering one, a generated rule's operator or shape refusal among them, and Q3 over one.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows. It reports:
- per gate 1 model, `NCSum` and its four single removals: each answer and its witness or explanation;
- the mutation kill table, and the encoding and admission tests gate 4 names;
- the replacement fail-closed fixture, if it moved;
- each input whose answer an interpreter correction changes, with its correction, as `unchanged` requires;
- the admission tests, each with its test name:
  - for each shape the contract's `refused` keeps, one nested model holding a computation and that shape, drawing `nestedRepetition`, a computation beside an index nomination and a filtered computation among them, each where the 31.3.1 model check admits such a model, the handback saying for each whether it found one;
  - one new model of an arrangement FC4's `fragment` refuses, a computation in a sibling repeatable group beside `I` or at a third level, answered;
  - a `--field` call and a `--group` call over a new model, each drawing `nestedRepetition` for its original answer and every goal answer;
  - a partial call over a new model, drawing `partialOutsideFragment` where no earlier refusal precedes it;
  - Q1 over a new model, asking its authored rules only;
  - Q3 over a new model, still refused;
- a public API change as an observation;
- any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything the contract's `refused` keeps: computations beside an index nomination, keyed reads in a computation, filters, correlation, `CurrentRepetition` and `@From`, which FC4b's `filters` owns; fillability calls over a new model, which FC4b's `goals` owns; Q3 over a nested model, which FC1b and FC7d leave refused; certified UNSAT.
