# Batch Q3 M2b: remaining completeness admissions in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal for the second batch of M2 of the [Q3 coverage programme](../PLAN.md#q3-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v65`, batch Q3 M2's exit, and its exit profile is `test-data-v66`. Two implementer dry runs reviewed it; the second found no blocker, and its wording fixes, which chose one reading of each ambiguity it found and changed no gate, are unreviewed until the handback. Sent on 2026-12-09 as `a12-kernel-lean-agent-20261209T015806Z-batch-q3-m2b`, pinned at `4cd46bb86ffe02b7c4a53bd198633ef4c5d3a517`. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for one widening of `model analyze-computations`, [`test-data-v66`, Q3 remaining completeness admissions](../MODEL-ANALYSIS-CONTRACT.md#q3-remaining), implemented as one batch with one suite and one handback. It admits the classes batch Q3 M2 left refused for which the [Q3 M2 remaining capture](../sources/fc1b-computation-table-probes.md#src-q3-m2b-capture) holds kernel controls, but for `nesting`, which no Q3 control measures, and `NumberOfDifferentValues` as an operation, measured by the FC2c stored-yearless readers' rows:

| Member | Refused at `test-data-v65` as | Admitted at `test-data-v66` |
|---|---|---|
| `baseYear` | `computationConstruct`, detail `<target>: baseYear outside 1 to 9999` | that temporal use in a model also declaring a Date, DateTime or DateRange field whose format has no year part, where neither `unrunnable` nor `storedYearless` reaches the model |
| `stars` | `computationConstruct`, detail `<target>: row-ranging star <path>` | six forms over a stored `MM` Date in a repeatable group, under a declared Base Year in 1 to 9999 |
| `levels` | `computationConstruct`, detail `<target>: outside-row read <path>` | four forms ranging over two repeatable levels from the root |
| `otherRoot` | `computationConstruct`, detail `<target>: outside-row read <path>` | `GroupFilled` and `AtLeastOneGroupFilled` of another root holding a repeatable group |
| `groupRead` | `computationConstruct`, detail naming the first read `self-group`'s `omitted` refuses | that read, where neither the analysed target nor the target of a table holding the read lies in a repeatable group, an omitted field the Kernel runs first being a producer, with a new replay |
| `nesting` | `nestedRepetition`, whole model | a model Q2's generator admits, no longer refused whole; no Q3 control measures it |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which targets are new, how each member reads, what stays refused | the contract section's `new`, `members`, `reading` and `refused` | gates 1 and 2 |
| The expected answers of the control models | that section's `controls` table | gate 2 |
| The group read's run-order reading, its producers and its replay | that section's `reading`'s `groupRead` and its `replay`, with [spec/09 §3.1](../../spec/09-computations.md#31-a-precondition-clear-cascades-as-empty) | gate 2's group-read answers and witness replays, and gate 3's `QGr*` models |
| A star over two levels | its `reading`'s `levels`, with [spec/07 §4.1](../../spec/07-repetition-and-iteration.md#41-binding) | gate 2's `QTwoLevel` answers and gate 3 |

## Responsibilities

- **a12-dmkits** answers each new target as the section states, and its interpreter's compute agrees with every row of the Q3 M2 remaining capture.
- **Profile and bytes.** `test-data-v66` replaces `test-data-v65`, which retires, and `test-data-v66-with-smt2` replaces `test-data-v65-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states. Every result's `profile`, `contractRevision` and `computationContractRevision`, the schema constants naming them, and every description and example naming the profile change as batch Q3 M2's did, the revisions to the a12-kernel-lean revision the request is sent at; `reachabilityContractRevision` keeps its pin. No other field changes besides run identity, and no refusal of a target that is not new gains a feature, a detail or a place in the order: each kept refusal keeps its `test-data-v65` bytes.
- **New targets and witnesses.** A new target may reach a later refusal, as the section's `new` states. In a model under a Base Year outside 1 to 9999 beside a yearless field, a kept target's witness may change, since no searched document fills a day-and-month field there.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at. No call takes `--callbacks`.

1. **Admission.** At zero budget:
   - each target of the fifteen models in `q3-m2b-2026-12-08/` answers no question `unsupported`; at `test-data-v65`, `QYlCtl` and six `QGr*` replay copies are admitted already, and the other eight refuse under `baseYear`, `stars`, `levels`, `otherRoot` or `groupRead`;
   - each target of these models answers no question `unsupported` under a member's refusal, a refusal later in the order that one of them then reaches being reported, not failed:
     - `baseYear`, ten models, each of which Q2's generator admits at `test-data-v64`, whose Q2 answers `test-data-v65` keeps: `fc2-base-year-bounds-2026-11-14/BY_big`; `fc2b-base-year-carriers-2026-11-18/` `BB_Y5` and `BB_Ybig`; and `fc2b-base-year-reads-2026-11-18/` `BM_Y5`, `BM_Ybig`, `BR_Ybig`, `BR_Yfar`, `BR_Ym1`, `BR_Ymsok` and `BS_Ybig`;
     - `stars`: `fc2c-stored-yearless-readers-2026-12-05/SY_ctl`;
     - `levels`: `evidence/kernel-31.1.1/captures/derived-rows-2026-11-04/B31_DM`, named from the repository root;
     - `otherRoot`: `fc1b-table-containing-2026-11-17/QContainW`;
     - `groupRead`, twelve models, none with a target in a repeatable group: `fc1b-table-containing-2026-11-17/QSplit` and `fc1b-table-self-group-2026-11-17/` `QOrderKahn`, `QOrderPass`, `QSelfAuxCY`, `QSelfAuxYC`, `QSelfBCY`, `QSelfBYC`, `QSelfCY`, `QSelfDeep`, `QSelfDeepRule`, `QSelfFlat` and `QSelfYC`;
   - `runtime-open-cells-2026-10-28/R28_DM`, under `nesting`, is reported target by target, each admitted or with the next refusal in the order; which targets answer is **unverified**, so a difference is reported, not failed;
   - these keep each `test-data-v65` refusal byte for byte:
     - `baseYear outside 1 to 9999` in the 25 models `unrunnable` or `storedYearless` reaches: `fc2-base-year-bounds-2026-11-14/` `BY_m1` and `BY_z`; `fc2b-base-year-carriers-2026-11-18/` `BB_Yld`, `BB_Yldout`, `BB_Ym1`, `BB_Ymax`, `BB_Ymin`, `BB_Ymsok`, `BB_Ymsout`, `BB_Yn5`, `BB_Ynld`, `BB_Ynldout`, `BB_Ynms`, `BB_Ynmsin`, `BB_Ynmsout` and `BB_Yz`; `fc2b-base-year-reads-2026-11-18/` `BM_Yfar`, `BM_Ym1`, `BM_Yn5`, `BS_Yfar`, `BS_Ym1` and `BS_Ymsok`; and `fc2c-stored-yearless-readers-2026-12-05/` `SY_big`, `SY_top` and `SY_z`, whose row-ranging star targets keep theirs too; `BS_Yfar`, `BS_Ym1` and `BS_Ymsok` are `storedYearless` through a date-fragment `MM` field;
     - `nestedPowerBase` in `power-scale-range-2026-11-12/` `PowC` and `PowE` and `raise-placement-2026-11-13/SumRaise`;
     - every refused target of `fc1b-table-star-lists-2026-11-17/QStarLists`, `fc7-group-list-composition-2026-11-16/model`, `fc7-group-list-empty-row-2026-11-16/model`, `k22-joined-computations-2026-10-24/K22j_DM` and `suppressed-enum-calculation-shapes-2026-11-07/SC8R_DM`, shapes no member names.

   Over-admission is checked by this repository's Q3 rescreen of the corpus at the landing, as for batch Q3 M2: a target whose answer changes outside the models above is reported back with the member admitting it, and one no member admits as a defect.
2. **Answers.** At default budgets each target the section's `controls` table lists answers as it states, a `true` as `verifiedSat`, its witness replayed on both Kernel strategies over the model the target's replay derives, for a target whose own table holds a `groupRead` read the `replay`'s model with its dropped declarations, and a `false` as `solverReportedUnsatWithinBounds`. Those answers are derived by hand over the whole searched domain, so a different answer is reported with its witness or bounds, not failed.
3. **Interpreter.** The interpreter's `compute` agrees with every row of the fifteen `q3-m2b-2026-12-08` captures, its computed outcomes and formal-error channel.
4. **Suite.** One full suite at `test-data-v66`; a test that fails only because it asserts a `test-data-v65` refusal or profile string may be corrected in a test-only successor commit on the same main sources, named in the handback, as batch Q3 M2's successor was. Q1 and Q2 keep every answer.

Waived, and reported as waived, never as passed:

- default-budget runs over the corpus models of gate 1, if their zero-budget admission holds;
- the probe targets of the controls, which the `controls` table does not list;
- physical mutation, native qualification and cumulative solver campaigns.

## Handback

One message naming:

- the landing revision;
- each gate's outcome with counts, waived runs listed apart;
- any default taken where the contract left a choice open, and any answer that differs from the `controls` table, with its witness or bounds;
- each reported model of gate 1 with its answer or refusal.

## Excluded

- The section's `refused` list: `nestedPowerBase`, parked by the owner with FC7c; a group read where the analysed target or the target of the table holding that occurrence of the read lies in a repeatable group; a model `unrunnable` or `storedYearless` reaches, the latter a boundary the owner decided on 2026-12-07; a day-month target of another format than `MM-dd`; a scale suppression under `Exact`, refused by owner decision; a star over a Date of another yearless format; a star spanning three repeatable levels; and a join from deeper than one level below the outer group. No batch schedules them.
- Q1 and Q2, whose answers this batch leaves unchanged.
