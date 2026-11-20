# FC4b nested topology in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `topology` request of item FC4b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), held unsent by the programme's `cap` until at most four requests await a12-dmkits' handback, then sent under its `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, narrows the `nestedRepetition` refusal of Q1's and Q2's operations under a new profile `test-data-v26`, defined by [FC4b nested topology](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology): `test-data-v25` admitting, except as the contract's `refused` keeps, a model whose repeatable groups nest in any arrangement, further repeatable groups, fixed groups, three or more levels and a repeatable root among them, when the model otherwise meets [FC4](../MODEL-ANALYSIS-CONTRACT.md#fc4-nested-repetition)'s `fragment`. Q3 keeps refusing every nested model.

The work builds on FC4's handback, accepted at `test-data-v5`, and on the latest profile the revision it starts from implements; it starts from the revision that lands FC3c's coinciding-key request, `test-data-v25`, or a later one, or rebases on it if it starts earlier.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Binding, uniqueness scope, iteration domain and occupancy at any depth | [FC4b `semantics`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology), [spec/07 §1.3](../../spec/07-repetition-and-iteration.md#13-evaluation-domains), [§1.8](../../spec/07-repetition-and-iteration.md#18-the-negative-condition-guard), [§4.1](../../spec/07-repetition-and-iteration.md#41-binding), [§6.2](../../spec/07-repetition-and-iteration.md#62-the-duplicate-relation) | [`TopologySampleControlLocks`](../../A12Kernel/Reference/Dm/TopologySampleControlLocks.lean) |
| What is admitted, what stays refused, rows and samples | [FC4b `profile`, `refused` and `rows`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology) | gate 1 |
| Separating controls | the [topology checkpoint](../sources/kernel-31-calibration-probes.md#src-fc4b-topology-controls) and its [capture](../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20) | [`TopologySampleControlLocks`](../../A12Kernel/Reference/Dm/TopologySampleControlLocks.lean) |

In short, the pointers deciding where this is shorter:
- A row belongs to one row of the level above and reads that row's fields, at any depth.
- `RepetitionNotUnique` compares the rows below the group that declares it.
- A rule iterates every declared slot while the product of the declared capacities of the levels it iterates, a repeatable root's included, is at most five, and otherwise the first slot at each reset and occupied prefixes; a fixed group adds no axis and a sibling's capacity no factor.
- A prefix is occupied by any group's row at that coordinate prefix, a sibling group's included, so a sibling's rows open slots of a rule iterating another group.
- An instance of a repeatable root without content is not dispatched, while a rule that spec/07 §1.3 lets run without admitted content, a presence condition that can hold on empty, a count on a comparison's small side or a read of a second root, still runs under a non-repeatable root that holds none, as `TFixDense`'s `/P/QFill` and `TRootDense`'s `/S/Need` do.
- Measured: only the capture's models and rules, under full validation, as the contract's `measured` states; every other newly admitted model, and partial calls and dead-rule and reachability answers over one, are assumed alike, **unverified**; a fillability call over one keeps `nestedRepetition`.

## Responsibilities

- **a12-dmkits** encodes these arrangements so that the solver's model of a rule agrees with the interpreter's evaluation; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.**
  - `token`: The `nestedRepetition` token stays and narrows to the contract's `refused`, which keeps it for the constructs its `constructs` lists, for a nested model of a newly admitted arrangement holding a parent-relative requiredness or a [`root-iteration`](../MODEL-ANALYSIS-CONTRACT.md#refusals) rule, so no model moves to either refusal, and for a fillability call over a newly admitted model; `relativeRequiredness` keeps refusing a parent-relative requiredness in FC4's arrangement; no token is added.
  - `order`: A refusal earlier in the order answers a model first, and a model now admitted draws the first refusal later in the order it still draws.
  - `goals`: a fillability call, one with any `--field` or `--group` goal, over a newly admitted model keeps `nestedRepetition` for the whole call, its original answer and every goal answer, as the contract's `refused` states; every usage error `test-data-v25` raises stays where and when it raises it, before that refusal.
  - `controls`: No control holds a `root-iteration` rule, by [spec/03 §A.4](../../spec/03-empty-and-required.md#a4-the-row-gate--where-the-substitutions-stop)'s row gate: under the repeatable root `/R/O/Low` and `/R/Cap` both iterate `/R`, the first comparing a field read and the second a large-side count, neither a presence condition that can hold on empty, a small-side count nor a read of a second root, and `/S/Need` iterates no repeatable root. Should a12-dmkits' check classify one as `root-iteration`, the handback reports it as a finding, and the control stays answered as gate 1 requires.
- **Rows and samples** follow the contract's `rows`: an UNSAT result's `declaredCapacities` and `searchedRowBounds` give each repeatable group its per-parent-row values; a sample's spelling is otherwise `test-data-v25`'s.
- **Constraints.** No member kind changes; repeatabilities stay fixed.
- **Profile and bytes.** `test-data-v26` replaces `test-data-v25`, which retires, and `test-data-v26-with-smt2` replaces `test-data-v25-with-smt2`. Should another request take `test-data-v26` first, this request takes the next free number as the contract's `profile` states: every `test-data-v25` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v26` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v26`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v25` answers with `nestedRepetition` for a model `test-data-v26`'s `profile` admits, in a call its `refused` does not keep under `nestedRepetition`, now an answer, the first refusal later in the order than `nestedRepetition`, or a usage error `admission` raises after that refusal's place, such as a `--callbacks` pointer naming no field of the model.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v25` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; the semantics are spec/07's as FC4's request carried them, and the captures add no ledger entry.
  - `fail-closed fixture`: Q2's fail-closed gate-4 fixture for `nestedRepetition`, the `NESTED_REPETITION` entry of `ProfileGateFixtures.kt`, a group `Rows` of repeatability 3 below a repeatable root `Parcel`, is now admitted by the narrowed token; it moves to a nested model holding a construct `refused` keeps, such as a computation, and the handback names the replacement.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** For the models of the [topology capture](../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20) the table names, at the clock `2026-11-14T23:30:00.700Z`, the two operations of the table under both acceptance relations, with `--max-rows` at its default:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `TFixSparse`, `T3Occ`, `TRootSparse` | `verifiedSat`, its witness judged by gate 2 alone | no contradiction |
   | `T3Bind` | `verifiedSat`, its witness two `A` rows with distinct `K` and `T` filled, each holding at least one filled `X`, every filled `X` equal to its own `A` row's `K` | no contradiction |
   | `U3Outer1` | `verifiedSat`, its witness two `A` rows with `T` filled, each holding exactly one `K` | no contradiction |
   | `U3Middle` | `verifiedSat`, its witness two `A` rows with `T` filled, each holding two `K` in two different `B` rows | no contradiction |
   | `TOcc` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/O/I/Low`, `/P/Two` and `/P/Most` |
   | `TOuter` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/O/I/Low`, `/P/Two` and `/P/Most` |
   | `TFixDense` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/O/F/I/Low`, `/P/QFill` and `/P/Cap` |
   | `TSibDense` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/O/I/Low`, `/P/QFill` and `/P/Cap` |
   | `U3Root` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/Two`, `/P/A/Have` and `/P/Uniq` |
   | `U3Outer2` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/Two`, `/P/A/Have` and `/P/A/Uniq` |
   | `TRootDense` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/S/Need`, `/R/O/Low` and `/R/Cap` |

   And each captured single-removal model, a contradictory control without one of its rules, answers `verifiedSat` under `model generate-test-data` under both relations; each explanation's irreducibility is verified on the generator's own reduced models.
2. **Witness agreement.** Every witness gate 1 returns, the single-removal models' included, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's message codes, multiplicity included, equal the Kernel's on the topology capture's 176 rows, read from this repository at the pinned revision.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding, is killed by a control answer. A kill is any answer other than the expected one: a changed verdict, a different explanation, a witness value other than gate 1's constraint, or `replayRejected`.
   - Occupancy read per group at the inner depth, a sibling inner group's rows opening no slot: killed by `TOcc`.
   - Occupancy read per group at the outer depth: killed by `TOuter`.
   - A fixed group between two levels resetting the iteration, so a rule declared below it iterates only the inner level under the first outer row: killed by `TFixDense`.
   - A sibling's capacity counted in the product, or each depth's largest capacity taken: killed by `TSibDense`.
   - A repeatable root's capacity left out of the product, so `2` slots iterate densely: killed by `TRootSparse`.
   - An absent instance of a repeatable root dispatched: killed by `TRootDense-noNeed`, which the mutant answers UNSAT, since every instance it dispatches over the dense `2 × 2`, an absent one included, needs two `O` rows, which `Cap` forbids.
   - An innermost row's unstarred outermost read bound to the first outermost row: killed by `T3Bind`.
   - Root-declared uniqueness compared per `A` row: killed by `U3Root`.
   - `A`-declared uniqueness compared across `A` rows: killed by `U3Outer1`; compared per `B` row: by `U3Outer2`.
   - `B`-declared uniqueness compared per `A` row: killed by `U3Middle`.
   - Over three levels, a middle slot opened under every outer row once any outer row holds that many middle rows, or every slot iterated densely: killed by `T3Occ`.

   No control separates these, each assumed alike, **unverified**: an absent repeatable-root instance dispatched under a sparse product; a present but empty repeatable-root instance; a slot's first coordinate skipped at a reset, which only a witness gate 2 rejects would show; and every arrangement beyond the contract's `measured`.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it. It reports:
- per control: each answer and its witness or explanation;
- the mutation kill table;
- the replacement fail-closed fixture;
- each input whose answer an interpreter correction changes, with its correction, as `unchanged` requires;
- the admission tests, each with its test name:
  - for each construct the contract's `refused` keeps, a parent-relative requiredness included, one nested model of a newly admitted arrangement holding it and drawing `nestedRepetition`;
  - a `root-iteration` rule likewise, where the 31.3.1 model check admits a nested model holding one, the handback saying whether it found one;
  - one model of FC4's arrangement holding a parent-relative requiredness and drawing `relativeRequiredness`;
  - one newly admitted arrangement gate 1 does not hold, a fourth level or a sibling at each of two levels, answered;
  - a `--field` call and a `--group` call over a newly admitted model holding nothing else `refused` keeps, each drawing `nestedRepetition` for its original answer and every goal answer;
  - a `--group` goal on FC4's inner group, and one on a group `test-data-v25`'s nesting check flags in a newly admitted model, such as `TOcc`'s `/P/O/I`, each still drawing `test-data-v25`'s usage error;
  - a fillability call over a newly admitted model that a refusal earlier in the order answers, still drawing that refusal;
- a public API change as an observation;
- any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything the contract's `refused` keeps: filters, correlation, `CurrentRepetition`, `@From`, index nominations, semantic-index reads and computations in a nested model, and parent-relative requiredness and `root-iteration` rules in a newly admitted arrangement, which FC4b's later requests own; fillability calls over a newly admitted model, which FC4b's `goals` owns; Q3 over a nested model; certified UNSAT.
