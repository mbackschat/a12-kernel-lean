# FC1 computations in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, first request of item FC1 of the [Q2 full-coverage programme](PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, removes the refusal of computations from the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, under a new profile `test-data-v2`: `test-data-v1` with computations admitted. On 2026-11-08, 80 retained capture models were refused for computations alone ([Q2-P1 `count-excluded`](PLAN.md#q2-preparation-checklist)).

The work reuses the generator as handed back for Q2-P11 at `d19a237ee`: `test-data-v1`'s other admission and refusals, kernel 31.3.1, DM 29.8.0, the encoder, solver protocol, model check, row bounds, Q2-P3 domains, the acceptance relations and the interpreter replay, unchanged in meaning. `model detect-dead-rules` admits models with computations and keeps asking authored rules only, a generated rule firing beside the asked one like any other rule. Q3's request, sent separately, also lifts the computations refusal for its own question; whichever lands second rebases on the first and moves Q3's results to `test-data-v2` as well. The work starts from `d19a237ee` or a successor.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What a computation is during validation | [FC1 `validation`](PLAN.md#q2-full-coverage-programme), [spec/09 §6](../spec/09-computations.md#6-the-implicit-validation-rule-precisely) | `sampleAcceptance` in [`SampleAcceptance.lean`](../A12Kernel/Reference/Dm/SampleAcceptance.lean), which runs each computation's generated rule beside the authored rules |
| The profile and its bytes | [FC1 `profile`](PLAN.md#q2-full-coverage-programme) | — |
| What is admitted | [FC1 `admitted`](PLAN.md#q2-full-coverage-programme) | — |
| Removable constraints | [FC1 `constraints`](PLAN.md#q2-full-coverage-programme) | `CUnsat`'s and `COverlap`'s removal models in [`ComputedSampleControlLocks.lean`](../A12Kernel/Reference/Dm/ComputedSampleControlLocks.lean) |
| Separating controls | [FC1 `controls`](PLAN.md#q2-full-coverage-programme), [controls checkpoint](sources/kernel-31-calibration-probes.md#src-fc1-computed-samples) | [`ComputedSampleControlLocks.lean`](../A12Kernel/Reference/Dm/ComputedSampleControlLocks.lean) |

In short: full validation runs no computation. Each computation acts there as the ERROR rule it generates: `FieldFilled(F) And (common) And` either the lone alternative's `(precondition) And [F] mismatch operation` or the disjunction of every alternative's guarded mismatch, `mismatch` being `!=` or the alternative's tolerance operator. So a sample treats a computed field as an ordinary cell, unfilled or holding a value that every alternative whose precondition holds accepts. Overlapping alternatives can make a filled value impossible where computation would select the first. The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes each computation as a rule semantically equal to the one spec/09 §6 generates: its condition, the code (the declared `errorCode`, else the computation's name), the ERROR severity and the computed field as error entity. Whether it builds that rule as text or as a syntax tree is its choice, and the warning-suppression preamble, which decides nothing at runtime, may be left out. It encodes the rule like any authored rule. Its interpreter already validates computations this way, so replay and its acceptance check stay unchanged.
- **Admission.** A computation is admitted when the model passes the 31.3.1 model check and the profile's operator, shape and interpreter-support checks admit its generated condition as they admit an authored rule's; the generated rule is not re-run through the model check as an authored rule. The `computations` refusal token retires. A generated condition refused by an operator, shape or interpreter-support check refuses the model, whole-model, with that check's existing token and a detail naming the computation; a computation for which the interpreter yields no generated rule, an unnamed one, is refused under `interpreterSupport` likewise. The interpreter-support audit may also refuse on the compute plan, which validation does not run; that over-refusal is permitted and reported. Refusal order between authored and generated conditions and the detail's layout are a12-dmkits'. Model-check and `temporal` refusals are unchanged, so a Date-valued computation stays refused until FC2.
- **Removable constraints.** Contradiction detection and field fillability count each computation as one removable constraint, its removal writing the model without that computation element. An explanation names it by its element path under a member kind of its own, recommended `computation`.
- **Repeatable groups.** A computed field in a repeatable group is checked per row by its generated rule. No gate's SAT/UNSAT answer turns on that, since `CRows` is satisfiable either way; its witness replay checks it.
- **Profile and bytes.** `test-data-v2` replaces `test-data-v1`, which retires.
  - `changed`: results of Q2's operations, Q2-P9's explanation, Q2-P10's fillability and Q2-P11's reachability change only their `profile`, two `contractRevision` fields and the schema constants naming them: the profile reads `test-data-v2`, and the generator result's `contractRevision` and Q2-P9's explanation's `contractRevision`, whose member kinds widen, read the a12-kernel-lean revision the sending message pins. Q2-P10's and Q2-P11's own contract-revision fields keep their pins. CLI profile identifiers, help and schema descriptions follow the rename, and the explanation's member-kind enumeration gains the computation kind.
  - `unchanged`: apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version), every other byte, so the earlier gates pass with only those values updated. No interpreter change is expected; if one is needed, every runner's interpreter pin moves to it and the handback names it.
  - `spec-delta`: the spec changes between the former Q2 pin `6ae7515f1e60837b365d1c601c8892276b08f8a7` and this pin are SPEC-2026-11-12-01, which a12-dmkits reconciled by IF469, SPEC-2026-11-13-01, which concerns computation runs only, the captured `Having` read of the 2026-11-11e handback, and a narrowing that leaves a native `null` field's cell state unmeasured; the handback confirms that no generated document writes a native `null`.
  - `gate 4`: Q2's gate 4 drops its `computations` row; its fixture (the `COMPUTATIONS` entry of `ProfileGateFixtures.kt`) is admitted and joins gates 1 and 2 as a further control whose witness replays. The other rows stay.
- **This repository** owns the semantics in `spec/` and the contract in FC1, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Public surface and result bytes

No new verb or option. A result over a model with computations keeps Q2's, Q2-P9's, Q2-P10's and Q2-P11's layouts under the profile name `test-data-v2`; an explanation member that is a computation carries its element path and its own member kind, the layout being a12-dmkits'.

## Acceptance gates

1. **Controls.** For the retained models of the [capture](../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/), under both acceptance relations:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `CUnsat` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/TComp, /P/TFilled, /P/ASmall, /P/TLarge}`, its irreducibility verified on the generator's own reduced models; the captured removal models show each member necessary |
   | `COverlap` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/UComp, /P/UFilled, /P/ALarge}`, verified likewise; the captured removal models show each member necessary |
   | `CBand`, `CFirst`, `CRows` | `verifiedSat` | no contradiction |
   | Q2's former gate-4 computations fixture, `Allowance` = `Weight` + 1 with no authored rule | `verifiedSat` | no contradiction |

   And `model detect-contradictions --field /P/Rows/Y` over `CRows` answers fillable, with a verified witness holding a filled `Y` in some row. The seven captured single-removal models, `CUnsat` without each of `TComp`, `TFilled`, `ASmall` and `TLarge` and `COverlap` without each of `UComp`, `UFilled` and `ALarge`, each answer `verifiedSat` under `model generate-test-data`. `model detect-dead-rules` over `CUnsat` answers `verifiedSat` for each of `/P/TFilled`, `/P/ASmall` and `/P/TLarge`, each firing on a captured document; the generated rule may fire beside it.

2. **Witness agreement.** Every gate-1 witness is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1, both strategies agreeing.
3. **Seeded mutations.** One mutant at each named seam is killed by a control answer. A kill is any answer other than the expected one, `replayRejected` included.
   - Computations ignored, as the refusal's removal alone would leave them: killed by `CUnsat`.
   - A computation encoded by computation's first-selected value instead of its generated rule: killed by `COverlap`.
   - A tolerance alternative encoded as the strict `!=`: killed by `CBand`.
   - Computations not removable in contradiction detection: killed by `CUnsat`'s explanation.

## Handback

The committed a12-dmkits revision and the one command that runs gates 1 to 3, together with the test data generator's gates 1 to 4 and Q2-P9's, Q2-P10's and Q2-P11's gates, and Q3's if it has landed, still passing at that revision. Per control: each answer and its witness or explanation. The mutation kill table. An interpreter anchoring that differs from the spec without changing acceptance, such as an implicit rule's `rulePath` taken from the target's group rather than the declaring one, is reported as an observation, not fixed here. A public API change, such as a new constraint subtype, as an observation. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Q3's analysis (its own request) and its extension to the targets and constructs Q2-P12 refuses (FC1's second request); Date-valued computations (FC2); computations a compute call runs, since validation runs none; rule reachability over generated rules; the retained corpus's closure, which FC12 measures; partial validation; certified UNSAT.
