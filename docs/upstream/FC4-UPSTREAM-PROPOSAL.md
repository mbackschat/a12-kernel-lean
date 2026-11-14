# FC4 nested repetition in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC4 of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, narrows the `nestedRepetition` refusal of the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, under a new profile `test-data-v5`: `test-data-v4`, FC3's profile, with the two-level fragment below admitted. On 2026-11-08, 25 retained capture models were refused for nested repetition alone ([Q2-P1 `count-excluded`](../PLAN.md#q2-preparation-checklist)).

The work builds on FC3's request, sent as `a12-kernel-lean-agent-20261114T075116Z-fc3-index-fields` and in progress at a12-dmkits; it starts from the revision that lands FC3, or rebases on it if it starts earlier. Everything FC3 leaves unchanged stays unchanged in meaning here, the solver protocol, model check, value domains, acceptance relations, computations, the world, the index checks and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Binding, uniqueness scope, iteration domain and star extent over two levels | [FC4 `semantics`](../PLAN.md#q2-full-coverage-programme), [spec/07 §1.3](../../spec/07-repetition-and-iteration.md#13-evaluation-domains), [§1.8](../../spec/07-repetition-and-iteration.md#18-the-negative-condition-guard), [§4.1](../../spec/07-repetition-and-iteration.md#41-binding), [§6.2](../../spec/07-repetition-and-iteration.md#62-the-duplicate-relation) | [`NestedSampleControlLocks.lean`](../../A12Kernel/Reference/Dm/NestedSampleControlLocks.lean) |
| The fragment, rows and samples | [FC4 `fragment` and `rows`](../PLAN.md#q2-full-coverage-programme) | — |
| Separating controls | [FC4 `controls`](../PLAN.md#q2-full-coverage-programme), [nested-control checkpoint](../sources/kernel-31-calibration-probes.md#src-fc4-nested-controls) | [`NestedSampleControlLocks.lean`](../../A12Kernel/Reference/Dm/NestedSampleControlLocks.lean) |

In short: an inner row belongs to one outer row and reads that row's fields; `RepetitionNotUnique` over an inner key compares all inner rows of the document when declared at the root and the inner rows of one outer row when declared in the outer group; a rule iterates every declared slot while the product of the declared capacities of the levels it iterates, the root's included, is at most five, and otherwise the first slot at each reset and occupied prefixes; occupancy is per coordinate prefix, so an outer row's own inner rows open its slots; a star across both levels reads every outer row's inner rows. The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes two repetition levels so that the solver's model of a rule agrees with the interpreter's evaluation; how it represents them is its choice. Its interpreter already evaluates nested rows; where its account differs from the captures below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** The `nestedRepetition` token stays and narrows to what this fragment leaves out; no token is added.
  - `admitted`: a model with exactly two repeatable groups, when the model passes the 31.3.1 model check and the profile's other checks admit it: an outer group, a direct child of a non-repeatable root, and an inner group, a direct child of the outer group, the outer group holding no other group and the inner group none; groups outside the outer group stay as `test-data-v4` admits them; and whose rules hold no `Having` filter, `$` correlation, `CurrentRepetition`, `RepetitionNotUnique` with `@From`, or semantic-index operand in a rule condition, and whose model declares no index nomination and no computation.
  - `nestedRepetition`: every other model with a repeatable group below another stays refused under it: three or more levels, a repeatable root above a repeatable group, a further repeatable group anywhere in the model, since rule occupancy is document-wide across groups, a fixed group anywhere between the root and the inner group's fields, one beside the inner group included; and, in the admitted shape, any of the constructs the `admitted` bullet excludes, wherever it occurs in the model (FC4b).
  - `order`: a `nestedRepetition` refusal keeps the place and bytes `test-data-v4` gives the token, with no detail: the declaration stage checks it after `unboundedRepetition` and before every per-group and per-field token, `indexRoles` included, so a refused construct in the admitted shape draws it there too.
  - `interpreterSupport`: a construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct.
- **Rows and samples.** An inner group's rows belong to one outer row. `--max-rows` bounds each outer row's inner rows, clipped to the declared capacity, and an UNSAT result's `declaredCapacities` and `searchedRowBounds` give the inner group its per-outer-row values. A sample writes an inner group's rows as an array inside its outer row's object, every earlier row present, as `test-data-v4` writes one level; a sample's spelling is otherwise `test-data-v4`'s.
- **Constraints.** No member kind changes; repeatabilities stay fixed, as in `test-data-v4`.
- **Profile and bytes.** `test-data-v5` replaces `test-data-v4`, which retires.
  - `changed`: results change only their `profile`, the generator result's and Q2-P9's explanation's `contractRevision`, the schema constants naming them and the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals: the profile reads `test-data-v5`, and both contract revisions read the a12-kernel-lean revision the sending message pins. Q2-P10's and Q2-P11's own contract-revision fields keep their pins, as does Q3's `computationContractRevision`; Q3's `model analyze-computations` keeps refusing every nested model with the token `test-data-v4` gives it, and otherwise changes as the generator's results do. CLI help, the option list and schema descriptions follow.
  - `unchanged`: for every input `test-data-v4` answers or refuses other than under `nestedRepetition`, apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version), every other byte, so the earlier gates and their contract checkers pass after those updates. A model `test-data-v4` refused under `nestedRepetition` keeps that refusal if anything the `nestedRepetition` bullet lists remains; otherwise it is answered, or refused under the first token it still draws in v4's order.
  - `spec-delta`: the spec changes between FC3's pin `193897a39b0e934986cec6bdcb6df8f8d3b707b0` and this pin are [SPEC-2026-11-14-07](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-07) to [-09](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-09), which FC1's computation-table request carries, and [SPEC-2026-11-14-10](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-10) and [-11](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-11), FC2's amendment; each is report-only here, and FC4 adds none.
  - `fail-closed fixture`: Q2's fail-closed gate-4 fixture for `nestedRepetition`, the `NESTED_REPETITION` entry of `ProfileGateFixtures.kt`, a group `Rows` of repeatability 3 below a repeatable root `Parcel`, is still refused by the narrowed token and keeps its row, as do the other rows.
- **This repository** owns the semantics in `spec/` and the contract in FC4, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** For the seven models of the [nested-control capture](../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14) the table names, at the clock `2026-11-14T23:30:00.700Z`, the two operations of the table under both acceptance relations, with `--max-rows` at its default:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `NBind` | `verifiedSat`, its witness two outer rows with distinct `K` and `T` filled, each holding an inner row whose `X` equals its own outer row's `K` | no contradiction |
   | `NUniqueOuter` | `verifiedSat`, its witness two outer rows with `T` filled, each holding an inner `K` `A` once | no contradiction |
   | `NSparse` | `verifiedSat`, its witness judged by gate 2 alone | no contradiction |
   | `NOcc` | `verifiedSat`, its witness judged by gate 2 alone | no contradiction |
   | `NUniqueRoot` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/Two`, `/P/O/Have` and `/P/Uniq` |
   | `NDense` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/QFill`, `/P/O/I/Low` and `/P/Cap` |
   | `NCount` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/Two`, `/P/O/Have2` and `/P/Most` |

   And each captured single-removal model, a control without one of its rules, `NBind`'s five included, answers `verifiedSat` under `model generate-test-data` under both relations; each explanation's irreducibility is verified on the generator's own reduced models.

2. **Witness agreement.** Every witness gate 1 returns, the single-removal models' included, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Nested evaluation.** The interpreter's message codes, multiplicity included, equal the Kernel's on the nested-control capture's 111 rows, read from this repository at the pinned revision.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding, is killed by a control answer. A kill is any answer other than the expected one, a changed witness value and `replayRejected` included.
   - An inner row's unstarred outer read bound to the first outer row: killed by `NBind`.
   - Root-declared uniqueness compared per outer row: killed by `NUniqueRoot`.
   - Outer-declared uniqueness compared across outer rows: killed by `NUniqueOuter`.
   - The dense threshold judged per group's capacity rather than the slot product: killed by `NSparse`.
   - Below the threshold, the slots of an absent outer row left unvisited, whether or not the first outer coordinate is kept: killed by `NDense`, whose cap of two inner rows the first outer row's two slots alone meet.
   - Above the threshold, an inner slot opened under every outer row once any outer row holds that many inner rows: killed by `NOcc`.
   - A star across both levels reading the first outer row's inner rows only: killed by `NCount`.

## Handback

The committed a12-dmkits revision and the one command that runs this request's acceptance gates 1 to 4, together with the test data generator's gates 1 to 4 and Q2-P9's, Q2-P10's, Q2-P11's, FC1's, FC2's, FC3's and Q3's gates, still passing at that revision. Per control: each answer and its witness or explanation. The mutation kill table. The list of constructs refused under `interpreterSupport`. A public API change as an observation. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything `nestedRepetition` still refuses, its bullet's list, among them three or more levels, a repeatable root above a repeatable group, further repeatable groups, fixed groups between the root and the inner group's fields, filters, correlation, `CurrentRepetition`, `@From`, index nominations, semantic-index operands and computations in a nested model (FC4b); relative requiredness (FC5), the global role (FC6), operator shapes the profile refuses (FC7), partial validation (FC10), the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); Q3's analysis; certified UNSAT.
