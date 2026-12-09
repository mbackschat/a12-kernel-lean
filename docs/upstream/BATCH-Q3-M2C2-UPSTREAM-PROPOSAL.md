# Batch Q3 M2c-2: `R28_DM`'s admissions in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal for the second batch of `M2c residue` of the [Q3 coverage programme](../PLAN.md#q3-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v67`, batch Q3 M2c-1's exit, and its exit profile is `test-data-v68`. Three implementer dry runs reviewed it; the third found no blocker, and its wording fixes changed no gate. Batch Q3 M2c-1 [landed](../sources/inbound-test-data-generator.md#src-inbound-2026-12-09c) at `7baefc21bc2ad232647beecd6b7f9a10e37698b5`; there every refusal gate 1 names stands, and a copy of `QR28` without its keyed authored rules draws the refusals the table below names, as at `b627a4c1`. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for one widening of `model analyze-computations`, [`test-data-v68`, Q3 residue admissions over a root or fixed index and a one-sided frame](../MODEL-ANALYSIS-CONTRACT.md#q3-residue-frames), implemented as one batch with one suite and one handback. It admits the shapes that keep `R28_DM`, the last residue model of batch Q3 M2b's landing, refused, for which the [Q3 M2c-2 capture](../sources/fc1b-computation-table-probes.md#src-q3-m2c2-capture) holds kernel controls:

| Member | Next refusal once the members above it are admitted | Admitted at `test-data-v68` |
|---|---|---|
| `keyedRules` | the whole-model `indexRoles`, no detail, every target of `QR28` and `R28_DM` refusing so at `test-data-v67` | authored rules whose keyed reads select a root or fixed index's one instance |
| `frameRoots` | by the contract, first FC1b `joins`' `refused` `model`, the whole-model `indexRoles` with no detail, which a12-dmkits at `b627a4c1` and at `7baefc21` does not draw for `QR28`; then, as at both, `computationConstruct`, detail `<target>: outside-row read /Join/Refs/<field>` | a root whose only nomination is non-repeatable, and a root holding a one-sided frame join, each judged alone |
| `computedLevels` | `computationConstruct`, detail `<target>: outside-row read /Join/Lines/Slots/Total`, and then FC1b `joins`' `placement` refusal of a target outside the pair reading a joined computed operand | a two-level star over a Number field another admitted table computes, a joined one included |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which targets are new, how each member reads, what stays refused | the contract section's `new`, `members`, `reading` and `refused` | gates 1 and 2 |
| The expected answers of the control model | that section's `controls` table | gate 2 |
| An unmatched row's String, Date and Enumeration copies | its `reading`'s `frameRoots`, with [spec/07 §2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row) | gate 2's `SlT` and `SkT` answers and gate 3 |

## Responsibilities

- **a12-dmkits** answers each new target as the section states, and its interpreter's compute agrees with every row of the Q3 M2c-2 capture.
- **Profile and bytes.** `test-data-v68` replaces `test-data-v67`, which retires, and `test-data-v68-with-smt2` replaces `test-data-v67-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states. Every result's `profile`, `contractRevision` and `computationContractRevision`, the schema constants naming them, and every description and example naming the profile change as batch Q3 M2c-1's did, the revisions to the a12-kernel-lean revision the request is sent at; `reachabilityContractRevision` keeps its pin. No other field changes besides run identity, and no refusal of a target that is not new gains a feature, a detail or a place in the order: each kept refusal keeps its `test-data-v67` bytes.
- **New targets.** A new target of a model outside gate 1 may reach a later refusal, as the section's `new` states; every target of `QR28` and `R28_DM` answers.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at. No call takes `--callbacks`.

1. **Admission.** At zero budget:
   - each target of `q3-m2c2-2026-12-09/QR28` answers no question `unsupported`; at `test-data-v67` each refuses under the whole-model `indexRoles`;
   - each target of `runtime-open-cells-2026-10-28/R28_DM` answers no question `unsupported`, each refused at `test-data-v67`;
   - these keep each `test-data-v67` refusal byte for byte: `baseYear outside 1 to 9999` in `fc2-base-year-bounds-2026-11-14/` `BY_m1` and `BY_z`; `fc2b-base-year-carriers-2026-11-18/` `BB_Yld`, `BB_Yldout`, `BB_Ym1`, `BB_Ymax`, `BB_Ymin`, `BB_Ymsok`, `BB_Ymsout`, `BB_Yn5`, `BB_Ynld`, `BB_Ynldout`, `BB_Ynms`, `BB_Ynmsin`, `BB_Ynmsout` and `BB_Yz`; `fc2b-base-year-reads-2026-11-18/` `BM_Yfar`, `BM_Ym1`, `BM_Yn5`, `BS_Yfar`, `BS_Ym1` and `BS_Ymsok`; and `fc2c-stored-yearless-readers-2026-12-05/` `SY_big`, `SY_top` and `SY_z`, whose row-ranging star targets keep theirs too; and `nestedPowerBase` in `power-scale-range-2026-11-12/` `PowC` and `PowE` and `raise-placement-2026-11-13/SumRaise`.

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
