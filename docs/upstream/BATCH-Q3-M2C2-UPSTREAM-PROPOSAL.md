# Batch Q3 M2c-2: `R28_DM`'s admissions in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal for the second batch of `M2c residue` of the [Q3 coverage programme](../PLAN.md#q3-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v67`, batch Q3 M2c-1's exit, and its exit profile is `test-data-v68`. It is sent once batch Q3 M2c-1 lands. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for one widening of `model analyze-computations`, [`test-data-v68`, Q3 residue admissions over a root or fixed index and a one-sided frame](../MODEL-ANALYSIS-CONTRACT.md#q3-residue-frames), implemented as one batch with one suite and one handback. It admits the shapes that keep `R28_DM`, the last residue model of batch Q3 M2b's landing, refused, for which the [Q3 M2c-2 capture](../sources/fc1b-computation-table-probes.md#src-q3-m2c2-capture) holds kernel controls:

| Member | Refused at `test-data-v67` as | Admitted at `test-data-v68` |
|---|---|---|
| `keyedRules` | the whole-model `indexRoles`, no detail | authored rules whose keyed reads select a root or fixed index's one instance |
| `frameRoots` | `computationConstruct`, detail `<target>: outside-row read <path>` | a root whose only nomination is non-repeatable, and a root holding a one-sided frame join, each judged alone |
| `computedLevels` | `computationConstruct`, detail `<target>: outside-row read <path>` through the computed operand | a two-level star over a Number field another admitted table computes |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which targets are new, how each member reads, what stays refused | the contract section's `new`, `members`, `reading` and `refused` | gates 1 and 2 |
| The expected answers of the control model | that section's `controls` table | gate 2 |
| An unmatched row's String, Date and Enumeration copies | its `reading`'s `frameRoots`, with [spec/07 §2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row) | gate 2's `SlT` and `SkT` answers and gate 3 |

## Responsibilities

- **a12-dmkits** answers each new target as the section states, and its interpreter's compute agrees with every row of the Q3 M2c-2 capture.
- **Profile and bytes.** `test-data-v68` replaces `test-data-v67`, which retires, and `test-data-v68-with-smt2` replaces `test-data-v67-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states. Every result's `profile`, `contractRevision` and `computationContractRevision`, the schema constants naming them, and every description and example naming the profile change as batch Q3 M2c-1's did, the revisions to the a12-kernel-lean revision the request is sent at; `reachabilityContractRevision` keeps its pin. No other field changes besides run identity, and no refusal of a target that is not new gains a feature, a detail or a place in the order: each kept refusal keeps its `test-data-v67` bytes.
- **New targets.** A new target may reach a later refusal, as the section's `new` states.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at. No call takes `--callbacks`.

1. **Admission.** At zero budget:
   - each target of `q3-m2c2-2026-12-09/QR28` answers no question `unsupported`; at `test-data-v67` each refuses under the whole-model `indexRoles`;
   - each target of `runtime-open-cells-2026-10-28/R28_DM` answers no question `unsupported`, each refused at `test-data-v67`;
   - batch Q3 M2c-1's byte-for-byte refusals keep their bytes, but for `R28_DM`'s.

   Over-admission is checked by this repository's Q3 rescreen of the corpus at the landing, as for batch Q3 M2c-1: a target whose answer changes outside the models above is reported back with the member admitting it, and one no member admits as a defect.
2. **Answers.** At default budgets each target the section's `controls` table lists answers as it states, a `true` as `verifiedSat`, its witness replayed on both Kernel strategies, and a `false` as `solverReportedUnsatWithinBounds`. Those answers hold over the captured rows; over the whole searched domain they are derived by hand, so a different answer is reported with its witness or bounds, not failed.
3. **Interpreter.** The interpreter's `compute` agrees with every row of the `q3-m2c2-2026-12-09` capture, its computed outcomes and formal-error channel.
4. **Suite.** One full suite at `test-data-v68`; a test that fails only because it asserts a `test-data-v67` refusal or profile string may be corrected in a test-only successor commit on the same main sources, named in the handback. Q1 and Q2 keep every answer.

Waived, and reported as waived, never as passed:

- default-budget runs over `R28_DM`, if its zero-budget admission holds;
- the probe targets of the control and `R28_DM`'s own computations, which the `controls` table does not list;
- physical mutation, native qualification and cumulative solver campaigns.

## Handback

One message naming:

- the landing revision;
- each gate's outcome with counts, waived runs listed apart;
- any default taken where the contract left a choice open, and any answer that differs from the `controls` table, with its witness or bounds.

## Excluded

- The section's `refused` list, among them a keyed read in a computation, a nominating frame group and a `nested` pair beside a further nomination in its root.
- The decided boundaries `storedYearless`, `unrunnable` and `nestedPowerBase`, which no batch schedules.
- Q1 and Q2, whose answers this batch leaves unchanged.
