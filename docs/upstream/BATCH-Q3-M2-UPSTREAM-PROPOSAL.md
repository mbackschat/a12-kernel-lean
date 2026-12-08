# Batch Q3 M2: completeness admissions in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal for M2 of the [Q3 coverage programme](../PLAN.md#q3-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v64`, batch Q3 M1's exit, and its exit profile is `test-data-v65`. Five implementer dry runs reviewed it; the wording fixes after the fifth, which chose one reading of each ambiguity it found and changed no gate, are unreviewed until the handback. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for one widening of `model analyze-computations`, [`test-data-v65`, Q3 completeness admissions](../MODEL-ANALYSIS-CONTRACT.md#q3-completeness), implemented as one batch with one suite and one handback. It admits the classes the [Q3 corpus screen](../sources/fc1b-computation-table-probes.md#src-q3-corpus-screen) still finds refused at `test-data-v64` for which the [Q3 M2 capture](../sources/fc1b-computation-table-probes.md#src-q3-m2-capture) holds kernel controls:

| Member | Refused at `test-data-v64` as | Admitted at `test-data-v65` |
|---|---|---|
| `baseYear` | `computationConstruct`, detail `<target>: baseYear outside 1 to 9999` | a table's temporal use under such a Base Year, where every Date, DateTime and DateRange field of the model has a format with a year part and the model is not `unrunnable` |
| `dayMonth` | `computationConstruct`, detail `<target>: year-bearing Date into a day-month target under a common Base Year at <path>` | that target, its format `MM-dd`; a document whose compute call fails as a whole is not searched, as at `test-data-v64` |
| `index` | `indexRoles`, whole model, or `computationConstruct` with the detail `<target>: indexRoles` | an untypeable or line-break default read by `==`, `FieldFilled` or a copy, a nomination holding a repeatable group, and keyed Time components |
| `joins` | `computationConstruct`, detail `<target>: outside-row read <path>` or `<target>: indexRoles` | a join and two keyed reads beside a third nominating sibling, and a join from a nested row |
| `stars` | `computationConstruct`, detail `<target>: row-ranging star <path>`, `<target>: row-ranging star beside another field-list operand at <path>` or `<target>: filteredGroupQuantifier` | six precondition forms and one operation form |
| `scale` | `computationConstruct`, detail `<target>: suppressed scale with tolerance band at <path>` | that declaration under `RoundDown` or `RoundUp`, every alternative banded |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which targets are new, how each member reads, what stays refused | the contract section's `new`, `members`, `reading` and `refused` | gates 1 and 2 |
| The expected answers of the fifteen control models | that section's `controls` table | gate 2 |
| The partner's free row, read clean where no partner matches | its `reading`'s `joins`, with [spec/07 §2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row) | gate 2's `QJoinThree` answers and gate 3 |
| The compute call's staging below a nomination | its `reading`'s `index`, with [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) | gate 2's `QIdx*` witness replays, and gate 3 |

## Responsibilities

- **a12-dmkits** answers each new target as the section states, and its interpreter's compute agrees with every row of the Q3 M2 capture. A guard keyed by a partner field reads the key at a target row without a partner as naming no row: the keyed presence is false, and nothing poisons.
- **Profile and bytes.** `test-data-v65` replaces `test-data-v64`, which retires, and `test-data-v65-with-smt2` replaces `test-data-v64-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states. In Q1, Q2, Q3, the contradiction explanation and field fillability, top level and nested, every result's `profile` and `contractRevision`, and the schema constants naming them, change, the latter to the a12-kernel-lean revision the request is sent at, as batch Q3 M1's did; `computationContractRevision` changes to that revision too, since Q3's contract changes, and `reachabilityContractRevision` keeps its pin. Every command description, schema description and example naming the profile changes with it, as batch Q3 M1's did. No other field changes besides run identity, and no refusal gains a feature, a detail or a place in the order: each kept refusal keeps its `test-data-v64` bytes.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at. No call takes `--callbacks`.

1. **Admission.** At zero budget:
   - each target of the fifteen controls in `q3-m2-2026-12-08/` answers no question `unsupported`;
   - each target of these models answers no question `unsupported` under a member's refusal, a refusal later in the order that one of them then reaches being reported, not failed:
     - `baseYear`, 24 models: `fc2b-base-year-bound-routes-2026-11-18/` `BN_Ybig`, `BN_Yfar` and `BN_Ym1`; `fc2b-base-year-date-readers-2026-11-18/` `BP_Ybig`, `BP_Yfar` and `BP_Ym1`; `fc2c-base-year-completion-2026-11-25/` `BA_Ybig`, `BA_Yfar`, `BA_Ym1`, `BB_Ybig`, `BB_Yfar` and `BB_Ym1`; `fc2c-base-year-controls-2026-11-25/` `CdNc` and `CdNc-noReqN`; `fc2c-base-year-daymonth-year-2026-11-25/CdDmY`; `fc2c-base-year-separators-2026-11-25/` `CdPre`, `CdPre-noReqN` and `CdYd`; and `fc2c-term-filter-2026-12-01/` `FilterFilled`, `FilterFirst`, `FilterSecond`, `FilterTerm`, `StarBefore` and `TermsBefore`;
     - `dayMonth`: `fc1b-yearless-shift-2026-11-19/` `Full`, `Leap`, `LeapTwo` and `Next`;
     - `index`, 16 models: `fc3d-untypeable-default-2026-12-04/` `RBlank`, `RNum`, `RNumB`, `RNumR`, `RNumT`, `RPadB`, `RPadL`, `RPadR` and `RTab`; `fc3d-line-break-default-2026-12-07/` `RBreakCR`, `RBreakLF` and `RBreakT`; `fc3d-line-break-copies-2026-12-08/` `RBreakCRLB`, `RBreakLFLB` and `RBreakTLB`; and `indexed-time-components-2026-10-06/IndexedTime_DM`;
   - these are reported target by target, each admitted or with its refusal, the expectation read from the model's shape and **unverified**, so a difference is reported, not failed:
     - `suppressed-enum-calculation-shapes-2026-11-07/SC8R_DM`: `SOut1` and `SOut2` admitted under `partner`, and `OutE`, the plain keyed copy `[Cats/Code For "k1"]` into an Enumeration, under `keyed` if FC1b keyed tables' `keyed` admits that copy; `OutG`, `FirstFilledValue` into an Enumeration, keeping `row-ranging star`;
     - `fc7-group-list-composition-2026-11-16/model` and `fc7-group-list-empty-row-2026-11-16/model`: `ResultG2A` and `ResultF1N` admitted under `stars`; every other refused target keeping its refusal;
     - `power-scale-range-2026-11-12/` `PowC` and `PowE`, and `raise-placement-2026-11-13/SumRaise`: each target refused under `scale` passing it and then reaching `nestedPowerBase`, each operation there nesting a power in a power's base or reading a target whose operation does; `SumRaise`'s other targets keeping `nestedPowerBase`;
     - `fc1b-table-star-lists-2026-11-17/QStarLists`, whose starred `L` is computed, and `k22-joined-computations-2026-10-24/K22j_DM`, whose second root nominates Number keys: every refused target keeping its refusal;
   - these keep each `test-data-v64` refusal byte for byte:
     - `baseYear outside 1 to 9999`, 35 models, each declaring a Date, DateTime or DateRange field whose format has no year part: `fc2-base-year-bounds-2026-11-14/` `BY_big`, `BY_m1` and `BY_z`; `fc2b-base-year-carriers-2026-11-18/` `BB_Y5`, `BB_Ybig`, `BB_Yld`, `BB_Yldout`, `BB_Ym1`, `BB_Ymax`, `BB_Ymin`, `BB_Ymsok`, `BB_Ymsout`, `BB_Yn5`, `BB_Ynld`, `BB_Ynldout`, `BB_Ynms`, `BB_Ynmsin`, `BB_Ynmsout` and `BB_Yz`; `fc2b-base-year-reads-2026-11-18/` `BM_Y5`, `BM_Ybig`, `BM_Yfar`, `BM_Ym1`, `BM_Yn5`, `BR_Ybig`, `BR_Yfar`, `BR_Ym1`, `BR_Ymsok`, `BS_Ybig`, `BS_Yfar`, `BS_Ym1` and `BS_Ymsok`; and `fc2c-stored-yearless-readers-2026-12-05/` `SY_big`, `SY_top` and `SY_z`;
     - the group read, twelve models: `fc1b-table-containing-2026-11-17/QSplit` and `fc1b-table-self-group-2026-11-17/` `QOrderKahn`, `QOrderPass`, `QSelfAuxCY`, `QSelfAuxYC`, `QSelfBCY`, `QSelfBYC`, `QSelfCY`, `QSelfDeep`, `QSelfDeepRule`, `QSelfFlat` and `QSelfYC`;
     - `runtime-open-cells-2026-10-28/R28_DM` under `nestedRepetition`; under `outside-row read`, `evidence/kernel-31.1.1/captures/derived-rows-2026-11-04/B31_DM`, named from the repository root, whose `SumOfTerms` spans two repeatable levels, and `fc1b-table-containing-2026-11-17/QContainW`, some of whose tables read another root's group holding a repeatable group; and `fc2c-stored-yearless-readers-2026-12-05/SY_ctl`'s row-ranging star over a yearless Date.

   Over-admission is checked by this repository's Q3 rescreen of the corpus at the landing, as for batch Q3 M1: a target whose answer changes outside the models above is reported back with the member admitting it, and one no member admits as a defect.
2. **Answers.** At default budgets each target the section's `controls` table lists answers as it states, a `true` as `verifiedSat`, its witness replayed on both Kernel strategies, and a `false` as `solverReportedUnsatWithinBounds`. Those answers are derived by hand over the whole searched domain, so a different answer is reported with its witness or bounds, not failed. No witness of `QDayMonth` may be a document whose compute call fails as a whole; one that is fails this gate.
3. **Interpreter.** The interpreter's `compute` agrees with every row of the fifteen `q3-m2-2026-12-08` captures, its computed outcomes and formal-error channel, `QDayMonth`'s two failing rows each failing as a whole call, and `QJoinThree`'s `JgT` reading clean at every `Sup` row without a partner.
4. **Suite.** One full suite at `test-data-v65`; a test that fails only because it asserts a `test-data-v64` refusal or profile string may be corrected in a test-only successor commit on the same main sources, named in the handback, as batch Q3 M1's successor was. Q1 and Q2 keep every answer.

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

- The section's `refused` list, among them the group read omitting an unguarded field, `nestedRepetition`, `nestedPowerBase`, a Base Year outside 1 to 9999 beside a yearless field, `Exact` beside a tolerance band, a star or `SumOfTerms` across two repeatable levels, a read from another root's table of a group holding a repeatable group and a row-ranging star over a yearless Date, which a later batch takes, and a day-month target of another format than `MM-dd` and a join from deeper than one level below the outer group, which no batch schedules yet.
- Q1 and Q2, whose answers this batch leaves unchanged.
