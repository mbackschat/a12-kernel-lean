# Batch Q3 M2: completeness admissions in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal for M2 of the [Q3 coverage programme](../PLAN.md#q3-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v64`, batch Q3 M1's exit, and its exit profile is `test-data-v65`. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for one widening of `model analyze-computations`, [`test-data-v65`, Q3 completeness admissions](../MODEL-ANALYSIS-CONTRACT.md#q3-completeness), implemented as one batch with one suite and one handback. It admits the classes the [Q3 corpus screen](../sources/fc1b-computation-table-probes.md#src-q3-corpus-screen) still finds refused at `test-data-v64` for which the [Q3 M2 capture](../sources/fc1b-computation-table-probes.md#src-q3-m2-capture) holds kernel controls:

| Member | Refused at `test-data-v64` as | Admitted at `test-data-v65` |
|---|---|---|
| `baseYear` | `computationConstruct`, detail `<target>: baseYear outside 1 to 9999` | a table's temporal use under every Base Year Q2 admits |
| `dayMonth` | `computationConstruct`, detail `<target>: year-bearing Date into a day-month target under a common Base Year at <path>` | that target; a document whose compute call fails as a whole is not searched, as at `test-data-v64` |
| `index` | `indexRoles`, whole model, or `computationConstruct` with the detail `<target>: indexRoles` | an untypeable or line-break default, a nomination holding a repeatable group, and keyed Time components |
| `joins` | `computationConstruct`, detail `<target>: outside-row read <path>` or `<target>: indexRoles` | a join and a keyed read beside further nominations, and a join from a nested row |
| `stars` | `computationConstruct`, detail `<target>: row-ranging star <path>`, `<target>: row-ranging star beside another field-list operand at <path>` or `<target>: filteredGroupQuantifier` | the seven measured star shapes |
| `scale` | `computationConstruct`, detail `<target>: suppressed scale with tolerance band at <path>` | that declaration |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which targets are new, how each member reads, what stays refused | the contract section's `new`, `members`, `reading` and `refused` | gates 1 and 2 |
| The expected answers of the fifteen control models | that section's `controls` table | gate 2 |
| The partner's free row, read clean where no partner matches | its `reading`'s `joins`, with [spec/09 §5.4](../../spec/09-computations.md#54-parallel-joins) | gate 2's `QJoinThree` answers and gate 3 |
| The compute call's staging below a nomination | its `reading`'s `index`, with [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) | gate 2's `QIdx*` witness replays, and gate 3 |

## Responsibilities

- **a12-dmkits** answers each new target as the section states, and its interpreter's compute agrees with every row of the Q3 M2 capture. A guard keyed by a partner field reads the key at a target row without a partner as naming no row: the keyed presence is false, and nothing poisons.
- **Profile and bytes.** `test-data-v65` replaces `test-data-v64`, which retires, and `test-data-v65-with-smt2` replaces `test-data-v64-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states. In Q1, Q2, Q3, the contradiction explanation and field fillability, top level and nested, every result's `profile` and `contractRevision`, and the schema constants naming them, change, the latter to the a12-kernel-lean revision the request is sent at, as batch Q3 M1's did; `computationContractRevision` changes to that revision too, since Q3's contract changes, and `reachabilityContractRevision` keeps its pin. No other field changes besides run identity.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the request's pin. No call takes `--callbacks`.

1. **Admission.** At zero budget:
   - each target of the fifteen controls in `q3-m2-2026-12-08/` answers no question `unsupported`;
   - each target of these models answers no question `unsupported` under a member's refusal, a refusal later in the order that one of them then reaches being reported, not failed:
     - `baseYear`: the 59 models `test-data-v64` refuses under `baseYear outside 1 to 9999`: `fc2-base-year-bounds-2026-11-14/` `BY_big`, `BY_m1` and `BY_z`, and those of `fc2b-base-year-bound-routes-2026-11-18/`, `fc2b-base-year-carriers-2026-11-18/`, `fc2b-base-year-date-readers-2026-11-18/`, `fc2b-base-year-reads-2026-11-18/`, `fc2c-base-year-completion-2026-11-25/`, `fc2c-base-year-controls-2026-11-25/`, `fc2c-base-year-daymonth-year-2026-11-25/`, `fc2c-base-year-separators-2026-11-25/`, `fc2c-stored-yearless-readers-2026-12-05/` (`SY_big`, `SY_top` and `SY_z`) and `fc2c-term-filter-2026-12-01/`;
     - `dayMonth`: `fc1b-yearless-shift-2026-11-19/Full.json`, `Leap.json`, `LeapTwo.json` and `Next.json`;
     - `index`: the nine models of `fc3d-untypeable-default-2026-12-04/`, the three of `fc3d-line-break-default-2026-12-07/` and the three of `fc3d-line-break-copies-2026-12-08/` that `test-data-v64` refuses under `indexRoles`, and `indexed-time-components-2026-10-06/IndexedTime_DM.json`;
   - these are reported, admitted or with their refusal: `k22-joined-computations-2026-10-24/K22j_DM.json`, `suppressed-enum-calculation-shapes-2026-11-07/SC8R_DM.json`, `fc1b-table-star-lists-2026-11-17/QStarLists.json`, `fc7-group-list-composition-2026-11-16/model.json`, `fc7-group-list-empty-row-2026-11-16/model.json`, `power-scale-range-2026-11-12/PowC.json` and `PowE.json`, and `raise-placement-2026-11-13/SumRaise.json`;
   - these keep their `test-data-v64` refusal: the twelve group-read models, `fc1b-table-containing-2026-11-17/QSplit.json` and the eleven of `fc1b-table-self-group-2026-11-17/` it refuses; `runtime-open-cells-2026-10-28/R28_DM.json` under `nestedRepetition`; `derived-rows-2026-11-04/B31_DM.json`'s star across two repeatable levels; and `fc2c-stored-yearless-readers-2026-12-05/SY_ctl.json`'s row-ranging star over a yearless Date.
2. **Answers.** At default budgets each target the section's `controls` table lists answers as it states, a `true` as `verifiedSat`, its witness replayed on both Kernel strategies, and a `false` as `solverReportedUnsatWithinBounds`. Those answers are derived by hand over the whole searched domain, so a different answer is reported with its witness or bounds, not failed. No witness of `QDayMonth` may be a document whose compute call fails as a whole; one that is fails this gate.
3. **Interpreter.** The interpreter's `compute` agrees with every row of the fifteen `q3-m2-2026-12-08` captures, its computed outcomes and formal-error channel, `QDayMonth`'s two failing rows each failing as a whole call, and `QJoinThree`'s `Jg` reading clean at every `Sup` row without a partner.
4. **Suite.** One full suite at `test-data-v65`, under the same-revision recovery rule; Q1 and Q2 keep every answer.

Waived, and reported as waived, never as passed:

- default-budget runs over the corpus models of gate 1, if their zero-budget admission holds;
- the probe targets of the fifteen controls, which the `controls` table does not list;
- physical mutation, native qualification and cumulative solver campaigns.

## Handback

One message naming:

- the landing revision;
- each gate's outcome with counts, waived runs listed apart;
- any default taken where the contract left a choice open, and any answer that differs from the `controls` table, with its witness or bounds;
- each reported model of gate 1 with its answer or refusal.

## Excluded

- The section's `refused` list: the group read omitting an unguarded field, `nestedRepetition`, `nestedPowerBase`, a star across two repeatable levels and a row-ranging star over a yearless Date, which a later batch takes.
- Q1 and Q2, whose answers this batch leaves unchanged.
