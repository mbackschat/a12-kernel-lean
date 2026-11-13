# FC1 computations in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, first request of item FC1 of the [Q2 full-coverage programme](PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, removes `test-data-v1`'s refusal of computations from the test data generator's three Q2 operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option. On 2026-11-08, 80 retained capture models were refused for computations alone ([Q2-P1 `count-excluded`](PLAN.md#q2-preparation-checklist)).

The work reuses the generator as handed back for Q2-P11 at `d19a237ee`: profile `test-data-v1`, kernel 31.3.1, DM 29.8.0, the encoder, solver protocol, model check, row bounds, Q2-P3 domains, the acceptance relations and the interpreter replay, unchanged in meaning. `model detect-dead-rules` keeps its semantics; Q3's request, sent separately, is not part of this one. The work starts from `d19a237ee` or a successor.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What a computation is during validation | [FC1 `validation`](PLAN.md#q2-full-coverage-programme), [spec/09 §6](../spec/09-computations.md#6-the-implicit-validation-rule-precisely) | `sampleAcceptance` in [`SampleAcceptance.lean`](../A12Kernel/Reference/Dm/SampleAcceptance.lean), which runs each computation's generated rule beside the authored rules |
| What is admitted | [FC1 `admitted`](PLAN.md#q2-full-coverage-programme) | — |
| Removable constraints | [FC1 `constraints`](PLAN.md#q2-full-coverage-programme) | `CUnsat`'s removal models in [`ComputedSampleControlLocks.lean`](../A12Kernel/Reference/Dm/ComputedSampleControlLocks.lean) |
| Separating controls | [FC1 `controls`](PLAN.md#q2-full-coverage-programme), [controls checkpoint](sources/kernel-31-calibration-probes.md#src-fc1-computed-samples) | [`ComputedSampleControlLocks.lean`](../A12Kernel/Reference/Dm/ComputedSampleControlLocks.lean) |

In short: full validation runs no computation. Each computation acts there as the ERROR rule it generates: `FieldFilled(F) And (common) And` either the lone alternative's `(precondition) And [F] mismatch operation` or the disjunction of every alternative's guarded mismatch, `mismatch` being `!=` or the alternative's tolerance operator. So a sample treats a computed field as an ordinary cell, unfilled or holding a value that every alternative whose precondition holds accepts. Overlapping alternatives can make a filled value impossible where computation would select the first. The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** desugars each computation into its generated rule exactly as spec/09 §6 writes it, the preamble, the target's group-relative path, the code (the declared `errorCode`, else the computation's name), the ERROR severity and the anchor at the computed field included. It encodes that rule like any authored rule. Its interpreter already validates computations this way, so replay and its acceptance check stay unchanged.
- **Admission.** A computation is admitted when the profile admits its generated rule as an authored rule, under the model check, `test-data-v1`'s field and group admission and its refused shapes, all unchanged. A model with a computation outside that is refused, whole-model, naming it; a Date-valued computation stays refused until FC2.
- **Removable constraints.** Contradiction detection and field fillability count each computation as one removable constraint, its removal writing the model without that computation element. Explanations name it by its element path, like a rule.
- **Repeatable groups.** A computed field in a repeatable group is checked per row by its generated rule. No gate's SAT/UNSAT answer turns on that, since `CRows` is satisfiable either way; its witness replay checks it.
- **This repository** owns the semantics in `spec/` and the contract in FC1, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Public surface and result bytes

No new verb or option. A result over a model with computations keeps Q2's, Q2-P9's and Q2-P10's layouts; an explanation member that is a computation is named like a rule, by its element path, the layout being a12-dmkits'.

## Acceptance gates

1. **Controls.** For the retained models of the [capture](../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/), under both acceptance relations:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `CUnsat` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{TComp, TFilled, ASmall, TLarge}`, each member necessary as its captured removal model shows |
   | `COverlap` | `solverReportedUnsatWithinBounds` | a verified explanation containing `UComp` |
   | `CBand`, `CFirst`, `CRows` | `verifiedSat` | no contradiction |

2. **Witness agreement.** Every gate-1 witness is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1, both strategies agreeing.
3. **Seeded mutations.** One mutant at each named seam is killed by a control answer. A kill is any answer other than the expected one, `replayRejected` included.
   - Computations ignored, as the refusal's removal alone would leave them: killed by `CUnsat`.
   - A computation encoded by computation's first-selected value instead of its generated rule: killed by `COverlap`.
   - A tolerance alternative encoded as the strict `!=`: killed by `CBand`.
   - Computations not removable in contradiction detection: killed by `CUnsat`'s explanation.
4. **Coverage.** `model generate-test-data`, run over every distinct model file under the pinned checkout's `evidence/` that holds a computation, deduplicated by content with `modelVersion` ignored as Q2-P1's `count` does, refuses none of them for a computation FC1 `admitted` admits; the handback lists each model's answer or refusal, every refusal naming its construct.

## Handback

The committed a12-dmkits revision and the one command that runs gates 1 to 4, together with the test data generator's gates 1 to 4 and Q2-P9's, Q2-P10's and Q2-P11's gates still passing at that revision. Per control: each answer and its witness or explanation. The mutation kill table. Gate 4's per-model table. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Q3's analysis (its own request) and its extension to the targets and constructs Q2-P12 refuses (FC1's second request); Date-valued computations (FC2); computations a compute call runs, since validation runs none; rule reachability over generated rules; partial validation; certified UNSAT.
