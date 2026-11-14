# FC4 nested repetition in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC4 of the [Q2 full-coverage programme](PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, narrows the `nestedRepetition` refusal of the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, under a new profile `test-data-v5`: `test-data-v4`, FC3's profile, with the two-level fragment below admitted. On 2026-11-08, 25 retained capture models were refused for nested repetition alone ([Q2-P1 `count-excluded`](PLAN.md#q2-preparation-checklist)).

The work builds on FC3's request, sent as `a12-kernel-lean-agent-20261114T075116Z-fc3-index-fields` and in progress at a12-dmkits; it starts from the revision that lands FC3, or rebases on it if it starts earlier. Everything FC3 leaves unchanged stays unchanged in meaning here, the solver protocol, model check, domains, acceptance relations, computations, the world, the index checks and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Binding, uniqueness scope, iteration domain and star extent over two levels | [FC4 `semantics`](PLAN.md#q2-full-coverage-programme), [spec/07 §1.3](../spec/07-repetition-and-iteration.md#13-evaluation-domains), [§1.8](../spec/07-repetition-and-iteration.md#18-the-negative-condition-guard), [§4.1](../spec/07-repetition-and-iteration.md#41-binding), [§6.2](../spec/07-repetition-and-iteration.md#62-the-duplicate-relation) | [`NestedSampleControlLocks.lean`](../A12Kernel/Reference/Dm/NestedSampleControlLocks.lean) |
| The fragment, rows and samples | [FC4 `fragment` and `rows`](PLAN.md#q2-full-coverage-programme) | — |
| Separating controls | [FC4 `controls`](PLAN.md#q2-full-coverage-programme), [nested-control checkpoint](sources/kernel-31-calibration-probes.md#src-fc4-nested-controls) | [`NestedSampleControlLocks.lean`](../A12Kernel/Reference/Dm/NestedSampleControlLocks.lean) |

In short: an inner row belongs to one outer row and reads that row's fields; `RepetitionNotUnique` over an inner key compares all inner rows of the document when declared at the root and the inner rows of one outer row when declared in the outer group; a rule iterates every declared slot while the slot product, the root's capacity included, is at most five, and otherwise the first slot at each reset and occupied prefixes; a star across both levels reads every outer row's inner rows. The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes two repetition levels so that the solver's model of a rule agrees with the interpreter's evaluation; how it represents them is its choice. Its interpreter already evaluates nested rows; where its account differs from the captures below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** The `nestedRepetition` token stays and narrows to what this fragment leaves out; no token is added.
  - `admitted`: a model whose every repeatable group has at most one repeatable ancestor, when the model passes the 31.3.1 model check and the profile's other checks admit it, where each repeatable group with a repeatable ancestor, an inner group, is a direct child of that ancestor, the outer group, and every outer group is a direct child of a non-repeatable root; an inner group holds fields only, and no fixed group lies between an outer and an inner group.
  - `nestedRepetition`: every other model with a repeatable group below another stays refused under it: three or more levels, a repeatable root above a repeatable group, a fixed group between or inside the levels; and, in an admitted shape, a `Having` filter, a `$` correlation or `CurrentRepetition` reading an inner group or its fields, any semantic-index read or index nomination on or below an outer group, and a computation whose target lies in an inner group or that reads one (FC4b).
  - `order`: a `nestedRepetition` refusal keeps the place `test-data-v4` gives the token, the first nested group in the declaration walk, and its bytes, with no detail, so a refused construct in an admitted shape draws it there.
  - `interpreterSupport`: a construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct.
- **Rows and samples.** An inner group's rows belong to one outer row. `--max-rows` bounds each outer row's inner rows, clipped to the declared capacity, and an UNSAT result's `declaredCapacities` and `searchedRowBounds` give the inner group its per-outer-row values. A sample writes an inner group's rows as an array inside its outer row's object, every earlier row present, as `test-data-v4` writes one level; a sample's spelling is otherwise `test-data-v4`'s.
- **Constraints.** No member kind changes; repeatabilities stay fixed, as in `test-data-v4`.
- **Profile and bytes.** `test-data-v5` replaces `test-data-v4`, which retires.
  - `changed`: results change only their `profile`, the generator result's and Q2-P9's explanation's `contractRevision`, the schema constants naming them and the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals: the profile reads `test-data-v5`, and both contract revisions read the a12-kernel-lean revision the sending message pins. Q2-P10's and Q2-P11's own contract-revision fields keep their pins, as does Q3's `computationContractRevision`; Q3's `model analyze-computations` keeps refusing every nested model with the token `test-data-v4` gives it, and otherwise changes as the generator's results do. CLI help, the option list and schema descriptions follow.
  - `unchanged`: for every input `test-data-v4` answers or refuses other than under `nestedRepetition`, apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version), every other byte, so the earlier gates and their contract checkers pass after those updates. A model `test-data-v4` refused under `nestedRepetition` keeps that refusal if anything the `nestedRepetition` bullet lists remains; otherwise it is answered, or refused under the first token it still draws in v4's order.
  - `fail-closed fixture`: Q2's fail-closed gate-4 fixture for `nestedRepetition` (the `NESTED_REPETITION` entry of `ProfileGateFixtures.kt`, a group `Rows` of repeatability 3 below a `Parcel` the builder declares with repeatability 2, and no rule) keeps its row while the narrowed token still refuses it; if the fragment admits it, it joins gates 1 and 2 as a further control whose witness replays, and the row takes a fixture of three repetition levels with no rule. The other rows stay.
- **This repository** owns the semantics in `spec/` and the contract in FC4, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** For the six models of the [nested-control capture](../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/) the table names, at the clock `2026-11-14T23:30:00.700Z`, the two operations of the table under both acceptance relations, with `--max-rows` at its default:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `NBind` | `verifiedSat`, its witness two outer rows with distinct `K` and `T` filled, each holding an inner row whose `X` equals its own outer row's `K` | no contradiction |
   | `NUniqueOuter` | `verifiedSat`, its witness two outer rows with `T` filled, each holding an inner `K` `A` once | no contradiction |
   | `NSparse` | `verifiedSat`, its witness `Q` filled and one inner row with `N` at least 1 | no contradiction |
   | `NUniqueRoot` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/Two`, `/P/O/Have` and `/P/Uniq` |
   | `NDense` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/QFill`, `/P/O/I/Low` and `/P/Cap` |
   | `NCount` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/Two`, `/P/O/Have2` and `/P/Most` |

   And each captured single-removal model, a contradictory one without one of its rules, answers `verifiedSat` under `model generate-test-data` under both relations; each explanation's irreducibility is verified on the generator's own reduced models.

2. **Witness agreement.** Every witness gate 1 returns, the single-removal models' included, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Nested evaluation.** The interpreter's message codes, multiplicity included, equal the Kernel's on the nested-control capture's 107 rows, read from this repository at the pinned revision.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding, is killed by a control answer. A kill is any answer other than the expected one, a changed witness value and `replayRejected` included.
   - An inner row's unstarred outer read bound to the first outer row: killed by `NBind`.
   - Root-declared uniqueness compared per outer row: killed by `NUniqueRoot`.
   - Outer-declared uniqueness compared across outer rows: killed by `NUniqueOuter`.
   - The dense threshold judged per group's capacity rather than the slot product: killed by `NSparse`.
   - Slots of an absent outer row left unvisited below the threshold: killed by `NDense`.
   - A star across both levels reading the first outer row's inner rows only: killed by `NCount`.

## Handback

The committed a12-dmkits revision and the one command that runs this request's acceptance gates 1 to 4, together with the test data generator's gates 1 to 4 and Q2-P9's, Q2-P10's, Q2-P11's, FC1's, FC2's, FC3's and Q3's gates, still passing at that revision. Per control: each answer and its witness or explanation. The mutation kill table. The list of constructs refused under `interpreterSupport`. A public API change as an observation. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything `nestedRepetition` still refuses, its bullet's list, among them three or more levels, a repeatable root above a repeatable group, fixed groups between or inside the levels, filters, correlation, `CurrentRepetition`, index nominations and semantic-index reads, and computations at the inner level (FC4b); relative requiredness (FC5), the global role (FC6), operator shapes the profile refuses (FC7), partial validation (FC10), the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); Q3's analysis; certified UNSAT.
