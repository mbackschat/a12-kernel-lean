# Batch Q3 M2c-1: residue admissions in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal for the first batch of `M2c residue` of the [Q3 coverage programme](../PLAN.md#q3-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v66`, batch Q3 M2b's exit, and its exit profile is `test-data-v67`. Two implementer dry runs reviewed it; the second found no blocker, and its wording fixes, which chose one reading of each ambiguity it found and changed no gate, are unreviewed until the handback. Sent on 2026-12-09 as `a12-kernel-lean-agent-20261209T113357Z-batch-q3-m2c1`, pinned at `1c4e62370a1c8f5ebbc62e4ed59dc560ffa78c45`. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for one widening of `model analyze-computations`, [`test-data-v67`, Q3 residue admissions](../MODEL-ANALYSIS-CONTRACT.md#q3-residue), implemented as one batch with one suite and one handback. It admits the shapes that keep five of the six residue models of batch Q3 M2b's landing refused, for which the [Q3 M2c-1 capture](../sources/fc1b-computation-table-probes.md#src-q3-m2c-capture) and the [star-list capture](../sources/fc1b-computation-table-probes.md#src-fc1b-table-star-lists) hold kernel controls:

| Member | Refused at `test-data-v66` as | Admitted at `test-data-v67` |
|---|---|---|
| `filteredMore` | `computationConstruct`, detail `<target>: row-ranging star beside another field-list operand at <path>` | `MoreThanOneFieldFilled` over one filtered star and one unstarred operand, in either order, without FC1b `lists`' `alone` condition |
| `groupLists` | `computationConstruct`, detail `<target>: filteredGroupQuantifier`, `<target>: row-ranging star <path>` or `<target>: row-ranging star beside another field-list operand at <path>` | eleven field and group quantifier forms over a fixed group or one or two group stars beside a filtered or plain field star |
| `enumCopies` | `computationConstruct`, detail `<target>: indexRoles` or `<target>: row-ranging star <path>` | a keyed String read and `FirstFilledValue` of a String star copied into a suppressed Enumeration target |
| `joins` | `computationConstruct`, detail `<target>: outside-row read <path>` or `<target>: indexRoles` | nominations on several roots judged root by root, a Number-keyed pair, and a group keyed by a non-key String field of the partner |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which targets are new, how each member reads, what stays refused | the contract section's `new`, `members`, `reading` and `refused` | gates 1 and 2 |
| The expected answers of the control models | that section's `controls` table | gate 2 |
| The group-list reading | its `reading`'s `groupLists`, with [spec/02 A.4.9](../../spec/02-logic-and-formal-errors.md#a49-static-admission-of-group-and-field-slot-operands) | gate 2's `QGrpList` answers and gate 3 |
| Number keys pairing by value | its `reading`'s `joins`, with [spec/09 §5.4](../../spec/09-computations.md#54-parallel-joins) | gate 2's `QJoinMix` answers and gate 3 |
| A table reading an errored Enumeration copy | its `reading`'s `enumCopies`, with [spec/09 §3.2](../../spec/09-computations.md#32-an-invalidity-clear-poisons) | gate 2's `EkTS` and `FgTS` answers |

## Responsibilities

- **a12-dmkits** answers each new target as the section states, and its interpreter's compute agrees with every row of the Q3 M2c-1 capture.
- **Profile and bytes.** `test-data-v67` replaces `test-data-v66`, which retires, and `test-data-v67-with-smt2` replaces `test-data-v66-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states. Every result's `profile`, `contractRevision` and `computationContractRevision`, the schema constants naming them, and every description and example naming the profile change as batch Q3 M2b's did, the revisions to the a12-kernel-lean revision the request is sent at; `reachabilityContractRevision` keeps its pin. No other field changes besides run identity, and no refusal of a target that is not new gains a feature, a detail or a place in the order: each kept refusal keeps its `test-data-v66` bytes.
- **New targets.** A new target may reach a later refusal, as the section's `new` states.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at. No call takes `--callbacks`.

1. **Admission.** At zero budget:
   - each target of the three models in `q3-m2c-2026-12-09/` answers no question `unsupported`; at `test-data-v66`, each target the `controls` table lists refuses with its member's refusal, `EkTS` and `FgTS` with the refusal of the copy they read, its detail prefixed with their own pointer, as `/Probe/EkTS: indexRoles`, and so does each probe holding or reading a refused form;
   - each target of these models answers no question `unsupported`, each refused at `test-data-v66`: the six `FiltMoreKeep…` targets of `fc1b-table-star-lists-2026-11-17/QStarLists` under `filteredMore`; the eleven of `fc7-group-list-composition-2026-11-16/model` and the three of `fc7-group-list-empty-row-2026-11-16/model` under `groupLists`; `/Form/OutE` and `/Form/OutG` of `suppressed-enum-calculation-shapes-2026-11-07/SC8R_DM` under `enumCopies`; and the ten of `k22-joined-computations-2026-10-24/K22j_DM` under `joins`;
   - these keep each `test-data-v66` refusal byte for byte:
     - `baseYear outside 1 to 9999` in the 25 models `unrunnable` or `storedYearless` reaches: `fc2-base-year-bounds-2026-11-14/` `BY_m1` and `BY_z`; `fc2b-base-year-carriers-2026-11-18/` `BB_Yld`, `BB_Yldout`, `BB_Ym1`, `BB_Ymax`, `BB_Ymin`, `BB_Ymsok`, `BB_Ymsout`, `BB_Yn5`, `BB_Ynld`, `BB_Ynldout`, `BB_Ynms`, `BB_Ynmsin`, `BB_Ynmsout` and `BB_Yz`; `fc2b-base-year-reads-2026-11-18/` `BM_Yfar`, `BM_Ym1`, `BM_Yn5`, `BS_Yfar`, `BS_Ym1` and `BS_Ymsok`; and `fc2c-stored-yearless-readers-2026-12-05/` `SY_big`, `SY_top` and `SY_z`, whose row-ranging star targets keep theirs too;
     - `nestedPowerBase` in `power-scale-range-2026-11-12/` `PowC` and `PowE` and `raise-placement-2026-11-13/SumRaise`;
     - every refused target of `runtime-open-cells-2026-10-28/R28_DM`, which batch M2c-2 takes.

   Over-admission is checked by this repository's Q3 rescreen of the corpus at the landing, as for batch Q3 M2b: a target whose answer changes outside the models above is reported back with the member admitting it, and one no member admits as a defect.
2. **Answers.** At default budgets each target the section's `controls` table lists answers as it states, a `true` as `verifiedSat`, its witness replayed on both Kernel strategies, and a `false` as `solverReportedUnsatWithinBounds`. Those answers hold over the captured rows; over the whole searched domain they are derived by hand, so a different answer is reported with its witness or bounds, not failed.
3. **Interpreter.** The interpreter's `compute` agrees with every row of the three `q3-m2c-2026-12-09` captures, its computed outcomes and formal-error channel.
4. **Suite.** One full suite at `test-data-v67`; a test that fails only because it asserts a `test-data-v66` refusal or profile string may be corrected in a test-only successor commit on the same main sources, named in the handback, as batch Q3 M2b's successor was. Q1 and Q2 keep every answer.

Waived, and reported as waived, never as passed:

- default-budget runs over the corpus models of gate 1, if their zero-budget admission holds;
- the probe targets of the controls, which the `controls` table does not list;
- physical mutation, native qualification and cumulative solver campaigns.

## Handback

One message naming:

- the landing revision;
- each gate's outcome with counts, waived runs listed apart;
- any default taken where the contract left a choice open, and any answer that differs from the `controls` table, with its witness or bounds.

## Excluded

- The section's `refused` list, among them a filtered group star, two filtered stars in one list, a group star after the field star, a Number key declaring `minFractionalDigits`, and a `fieldKey` read keyed by a field of another kind or depth.
- `R28_DM`'s authored keyed reads over a root and a fixed index and its joins from rows two levels below the outer group, which batch M2c-2 takes.
- The decided boundaries `storedYearless`, `unrunnable` and `nestedPowerBase`, which no batch schedules.
- Q1 and Q2, whose answers this batch leaves unchanged.
