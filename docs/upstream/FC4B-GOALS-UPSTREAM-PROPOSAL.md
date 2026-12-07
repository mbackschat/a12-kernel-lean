# FC4b nested fillability goals in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `goals` request of item FC4b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q2's fillability calls, `model detect-contradictions` with any `--field` or `--group` goal, answer under a new profile `test-data-v33`, defined by [FC4b nested fillability goals](../MODEL-ANALYSIS-CONTRACT.md#fc4b-goals): a call without a relevant selection over a model an FC4b request newly admits, which each FC4b request keeps under `nestedRepetition`, or under `relativeRequiredness` as FC4b `filters` keeps it, and a `--group` goal naming a repeatable group whose parent is a repeatable group directly below a non-repeatable root, FC4's inner group among them, which `test-data-v32` rejects with a usage error, each answered as field fillability and FC11 answer a call. A `--field` call with a relevant selection over such a model keeps the refusal `test-data-v32` writes, `nestedRepetition` or `relativeRequiredness`, and a goal a relevant selection excludes keeps its usage error; Q3 keeps refusing every nested model.

The work builds on [FC4b `filters`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-filters)' `test-data-v32` and the FC4b requests before it, whose models it asks goals of: it starts from the revision that lands the newest profile, and at least `filters`' `test-data-v32`; should another request take either number first, it takes the next free number, as the `Profile and bytes` paragraph states. Everything those requests leave unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| A goal rule over a nested model, starred at every repeatable level | [FC4b goals `goals`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-goals), [field fillability](../MODEL-ANALYSIS-CONTRACT.md#q2-field-fillability), [FC11](../MODEL-ANALYSIS-CONTRACT.md#fc11-fillability-entities), [spec/07 §1.1](../../spec/07-repetition-and-iteration.md#11-iteration-scope) | [`NestedGoalSampleControlLocks`](../../A12Kernel/Reference/Dm/NestedGoalSampleControlLocks.lean) |
| Which calls are new, what stays refused, wire and constraints | [FC4b goals `new`, `refused`, `wire` and `constraints`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-goals) | gate 1 and the handback's admission tests |
| Separating controls | the [goal checkpoint](../sources/fc4b-nested-probes.md#src-fc4b-goal-controls) and its [capture](../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20) | [`NestedGoalSampleControlLocks`](../../A12Kernel/Reference/Dm/NestedGoalSampleControlLocks.lean) |

In short, the pointers deciding where this is shorter:
- A goal over an entity below repeatable levels counts it starred at every level, from the root holding it, so it is met by a document holding the entity below any outer row; a field goal is spelled relative and a group goal absolute, as the generator's field and FC11 group goals spell them.
- A group whose parent repeats directly below the root, FC4's inner group among them, is a `--group` goal like any other group.
- A `--field` call with a relevant selection over an FC4b model keeps its refusal, `nestedRepetition` or `relativeRequiredness`; every other usage error stays, a selection-excluded goal's among them.
- Measured: only the goal capture's two- and three-level models, as the contract's `measured` states; every other new call is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** builds each goal rule as the contract's `goals` spells it and answers the goal model as field fillability does; how it represents them is its choice. Where its interpreter's account differs from the capture, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.**
  - `token`: The `nestedRepetition` and `relativeRequiredness` tokens stay for a call the contract's `refused` keeps; no token is added. A call is new exactly as the contract's `new` defines it.
  - `usage`: the usage error rejecting FC4's inner group as a `--group` goal retires; every other usage error stays where and when it raises it.
- **Rows and samples** follow [FC4b nested topology](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology)' `rows`; a result's spelling is otherwise `test-data-v32`'s.
- **Constraints.** A goal rule is fixed in its explanation and never a member, as field fillability states; every other member kind is the call's model's.
- **Profile and bytes.** `test-data-v33` replaces `test-data-v32`, which retires, and `test-data-v33-with-smt2` replaces `test-data-v32-with-smt2`. Should another request take either number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v32` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v33` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v33`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - the `--group` option's description, which drops its clause excluding the inner two-level group;
    - every new call, which `test-data-v32` answers with `nestedRepetition` or `relativeRequiredness` or rejects with the inner-group usage error, now answered, answered by the first refusal later in the order, or rejected with a usage error the retired refusal or check preceded, as the contract's `new` states.

    Q1's and Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v32` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; the semantics are spec/07 §1.1's and field fillability's as the contract cites them, and the capture adds no ledger entry.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** For the calls the table names over the models of the [goal capture](../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20), at the clock `2026-11-14T23:30:00.700Z`, under both acceptance relations, with `--max-rows` at its default: `NGTwo` is the captured model, and `NGThree` the [derived model](../../evidence/kernel-31.3.1/captures/fc4b-goal-derived-2026-11-30/NGThree.json), the captured `NGThree-gE` without its goal rule `/P/GoalE`, its header unchanged, which the 31.3.1 model check admits. Each call's model answers `verifiedSat`. A witness is any accepted document; the table names what a witness must hold where it is forced.

   | Call | Goal model's answer |
   |---|---|
   | `NGTwo`, `--field /P/O/I/E` | `verifiedSat`, its witness two `O` rows, the first holding neither `T` nor an `I` row, the second holding `T` and an `I` row with `E` filled, and no `V` |
   | `NGTwo`, `--group /P/O/I` | `verifiedSat`, its witness two `O` rows, the first holding no `I` row and the second at least one |
   | `NGTwo`, `--field /P/O/I/V` | `solverReportedUnsatWithinBounds`, a verified explanation whose one member is the rule `/P/O/I/NoV`, the goal rule never a member nor among the admission-fixed constraints |
   | `NGThree`, `--field /P/O/I/J/E` | `verifiedSat`, its witness `E` filled below `O[2]/I[2]` and nowhere else |
   | `NGThree`, `--group /P/O/I` | `verifiedSat`, its witness holding an `I` row |
   | `NGTwo-gV-noNoV`, `model generate-test-data` | `verifiedSat`, the `V` goal model without `NoV` |

   In `NGTwo` `TSecond` forbids `T` and `ISecond` an `I` row in the first `O` row, `ENeedT` asks a filled `E`'s own `O` row to hold `T`, which rests on FC4's measured binding of the firing `O` row since no captured row fires `ENeedT`, and `NoV` forbids `V`. In `NGThree` `EDeep` forbids `E` below any but the second `I` row of the second `O` row. The `V` goal model without `NoV`, the captured `NGTwo-gV-noNoV`, accepts `vSecond`, so `NoV` is necessary, as the table's last row asks under both relations. The explanation's irreducibility is verified on the generator's own reduced models.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers: a call model's own witness by the call's model, a goal witness by the generator's goal model, which in an unmutated build holds the goal the contract's `goals` spells, an explanation removal's witness by the generator's reduced model it was found for, and `NGTwo-gV-noNoV`'s by that model, each under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Interpreter agreement.** Read the goal capture's 38 rows of its seven models from this repository at the pinned revision. On each row the interpreter's messages equal the Kernel's in code, multiplicity, the message's `field` address and its referenced fields as a multiset of addresses, compared in the capture's notation; fill-to-fix lists are not compared.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's admission, goal construction or explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, a usage error, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a new call still refused: killed by every fillability call.
   - Usage: a group whose parent repeats directly below the root still rejected as a `--group` goal: killed by `NGTwo`'s `--group /P/O/I` and `NGThree`'s `--group /P/O/I`.
   - Goal construction: the outer level left unstarred, so the goal iterates the `O` rows and asks the entity below each: killed by `NGTwo`'s `--field /P/O/I/E`, then `solverReportedUnsatWithinBounds`, or `verifiedSat` with a witness holding no `O` row, which the table's forced shape rejects, **unverified** which.
   - Goal construction: the inner level left unstarred, `O*/I/E`: killed by `NGTwo`'s `--field /P/O/I/E`, then the refusal `modelCheck` with `MVK_NO_WILDCARD`, since the unstarred levels of a count's path must form a prefix (spec/07 §4.1).
   - Goal construction: of three levels, the outer two left unstarred, `O/I/J*/E`: killed by `NGThree`'s `--field /P/O/I/J/E`, then `solverReportedUnsatWithinBounds`, or `verifiedSat` with a witness holding no `O` row, **unverified** which.
   - Explanation's constraint classification: the goal rule classified as removable, or `NoV` as fixed: killed by `NGTwo`'s `--field /P/O/I/V` explanation.

   No gate-1 answer need separate these, and gate 2 catches a mutant here only if it changes a witness; the handback names a goal-construction or admission test of each, with a refused and an admitted input where it is admission:
   - a goal below a repeatable root, in a sibling or fixed group, and over a model holding a nomination, keyed read, computation or filter;
   - every shape the contract's `refused` keeps, a call with a relevant selection over an FC4b model among them, a later refusal now answering a call, and Q3 over a nested model.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows; as the FC4b batch's last request, it carries the batch's full checkpoint. It reports:
- per call: each answer and its witness or explanation;
- the mutation kill table, and the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction, as `unchanged` requires;
- the admission tests, each with its test name:
  - one new call over a model of each earlier FC4b request, `topology`, `nominations`, `keyed reads`, `computations` and `filters`, answered;
  - a call with a relevant selection over an FC4b model, drawing its kept refusal;
  - a usage error raised while a goal is built, still raised before every refusal;
  - Q3 over a nested model, still refused;
- a public API change as an observation;
- any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything the contract's `refused` keeps: fillability calls with a relevant selection over an FC4b model, which FC10b owns; the other usage errors; Q3 over a nested model; certified UNSAT.
