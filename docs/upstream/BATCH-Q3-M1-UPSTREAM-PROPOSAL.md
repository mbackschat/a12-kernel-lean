# Batch Q3 M1: real-model admissions in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal for M1 of the [Q3 coverage programme](../PLAN.md#q3-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v63`, batch H's exit, and its exit profile is `test-data-v64`. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for one widening of `model analyze-computations`, [`test-data-v64`, Q3 real-model admissions](../MODEL-ANALYSIS-CONTRACT.md#q3-real-models), implemented as one batch with one suite and one handback. It admits three of the classes the [Q3 corpus screen](../sources/fc1b-computation-table-probes.md#src-q3-corpus-screen) found refused at `test-data-v63` on 2026-12-08, and closes the interpreter correction [`SPEC-2026-12-08-01`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-08-01):

| Member | Refused at `test-data-v63` as | Admitted at `test-data-v64` |
|---|---|---|
| `custom` | `customValidators`, whole model, or `computationConstruct` with the detail `<target>: customValidators` | a custom field type the `--callbacks` registry declares, and `Valid` or `Invalid` naming any type |
| `shift` | `computationConstruct` with the detail `<target>: negative or nonconstant Date shift at <path>` | every such shift into a Date target; a document whose compute call fails as a whole is not searched |
| `index` | `indexRoles`, whole model | a typeable index default beside a computation, and a computation reading the key of the fixed nomination it lies in |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which targets are new, how each member reads, what stays refused | the contract section's `new`, `members`, `searched`, `reading` and `refused` | gates 1 and 2 |
| The expected answers of the ten control models | that section's `controls` table | gate 2 |
| The searched documents, less whole-call failures | its `searched` and `reading`'s `shift`, with [spec/05 §2.7](../../spec/05-dates-and-time.md#27-calendar-basis) | gate 2's `QShift*` answers and witness replay, and gate 3 |
| The compute call's staging of a default | its `reading`'s `index`, with [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) | gate 2's `QIdx*` witness replays, and gate 3 |

## Responsibilities

- **a12-dmkits** takes `--callbacks <file>` in `model analyze-computations` as `model generate-test-data` takes it, and answers each new target as the section states. Its interpreter's compute fails the whole call where the Kernel's does: a complete Date target whose attempted text names 29 February of a common year of era draws `datumFormatFalsch` beside `berechnungsWertFehler`, which today it does only for a day-month target re-completed in the Base Year.
- **Profile and bytes.** `test-data-v64` replaces `test-data-v63`, which retires, and `test-data-v64-with-smt2` replaces `test-data-v63-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states. In Q1, Q2, Q3, the contradiction explanation and field fillability, top level and nested, every result's `profile` and `contractRevision`, and the schema constants naming them, change, the latter to the a12-kernel-lean revision the request is sent at, as batch H's did; `computationContractRevision` changes to that revision too, since Q3's contract changes, and `reachabilityContractRevision` keeps its pin. Each element of Q3's result array, refused ones included, gains Q1's and Q2's `callbacks` object as its one new field. No other field changes besides run identity.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the request's pin. For a model whose capture directory holds a `request-<model>.json` with `customFieldTypes`, the call takes `--callbacks` with `{"customFieldTypes": …}` copied from it; every other call takes none.

1. **Admission.** At zero budget:
   - each target of the ten controls in `q3-m1-2026-12-08/` answers no question `unsupported`;
   - each target of these models answers no question `unsupported` under a member's refusal: the 25 `fc9b-custom-computations-2026-11-25/Cb*.json` models holding a computation; `fc2-boundary-2026-11-14/EraTB.json` and `EraTU.json`, `fc2c-base-year-completion-2026-11-25/BA_Yctl.json`, `fc7d-temporal-nested-shift-2026-11-30/NSArith.json`, `NSAxes.json`, `NSMixed.json` and `NSSum.json`, `fc7d-temporal-omitted-year-2026-11-30/OYCompose.json`, `fc7d-temporal-positions-2026-12-04/QTempPos.json` and `SAmtOp.json`; `fc1b-admission-invalid-operand-2026-11-18/GateDefault.json`, `fc1b-table-admission-2026-11-15/GateDefaultKey.json`, `fc3-index-default-2026-11-14/DComp.json`, `fc3b-index-default-reads-2026-11-19/DGoal.json`, `fc3c-beside-computations-2026-12-04/BSelf.json`, and `fc3c-beside-computation-controls-2026-12-04/BSelfU.json`, `BSelfU-without-NoEq.json` and `BSelfU-without-ReqEcho.json`. A refusal later in the order that one of them then reaches is reported, not failed;
   - these keep their `test-data-v63` refusal: `fc3d-untypeable-default-2026-12-04/RPadL.json` and `fc3d-line-break-default-2026-12-07/RBreakCR.json` under `indexRoles`, `indexed-time-components-2026-10-06/IndexedTime_DM.json` under `indexRoles`, `fc1b-table-containing-2026-11-17/QSplit.json` under `computationConstruct`, and `q3-m1-2026-12-08/QCust.json` called without `--callbacks` under `customValidators`.
2. **Answers.** At default budgets each target the section's `controls` table lists answers as it states, a `true` as `verifiedSat`, its witness replayed on both Kernel strategies, and a `false` as `solverReportedUnsatWithinBounds`. Those answers are derived by hand over the whole searched domain, so a different answer is reported with its witness or bounds, not failed. No witness of a `QShift*` target may be a document whose compute call fails as a whole; one that is fails this gate.
3. **Interpreter.** The interpreter's `compute` agrees with every row of the ten `q3-m1-2026-12-08` captures, its computed outcomes and formal-error channel, the twelve failing rows, four of `QShiftMonths`, six of `QShiftYears` and both era rows of `QShiftEra`, each failing as a whole call.
4. **Suite.** One full suite at `test-data-v64`, under the same-revision recovery rule; Q1 and Q2 keep every answer.

Waived, and reported as waived, never as passed:

- default-budget runs over the corpus models of gate 1, if their zero-budget admission holds;
- the probe targets of the ten controls, which the `controls` table does not list;
- physical mutation, native qualification and cumulative solver campaigns.

## Handback

One message naming:

- the landing revision;
- each gate's outcome with counts, waived runs listed apart;
- any default taken where the contract left a choice open, and any answer that differs from the `controls` table, with its witness or bounds;
- `SPEC-2026-12-08-01`'s disposition and the revision it was reviewed at.

## Excluded

- The section's `refused` list, among them the group read omitting an unguarded field, which M2 holds.
- Q1 and Q2, whose answers this batch leaves unchanged.
