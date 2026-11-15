# FC1b: tables across row scopes in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `rows` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to tables across row scopes, as [FC1b `rows`](../PLAN.md#q2-full-coverage-programme) bounds them:
- **placement:** a declaration whose group lies in another row scope than its target, refused today as `declaration row scope`, where the Kernel model check admits the placement;
- **stars:** a star ranging over the rows of a repeatable group, another group's or the table's own, refused today as `outside-row read` where the group lies in another row scope and as `row-ranging star` where it is the table's own; a group star expanding to its fields included.

"Another" row scope is judged against the target's row scope, as `RootDeclT`'s `[R/X]` requires. These stay refused as Q3 draws them today:
- an unstarred field, category or entity read of another repeatable scope, a group named without a star, and `CurrentRepetition` of another scope, their keyed forms following in FC1b's `joins` request;
- a star over a repeatable group's rows carrying a `Having` filter, another group's or the table's own, and `SumOfTerms` over such a star, whose leaves read each candidate row, following in FC1b's `filters` request;
- nested repetition, which Q3 refuses with every model holding computations, so a star spans one repeatable level.

Every other refusal stays as Q3 draws it.

The work builds on FC1b's `admission`, `index` and `temporal` requests, sent as `a12-kernel-lean-agent-20261115T072524Z-fc1b-admission`, `a12-kernel-lean-agent-20261115T080800Z-fc1b-index` and `a12-kernel-lean-agent-20261115T091053Z-fc1b-temporal`; it starts from the revision that lands them, or rebases on it if it starts earlier. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q2-P12](../PLAN.md#q2-preparation-checklist) and FC1 `tables`, as the earlier FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, and why it is sound | [FC1b `rows`](../PLAN.md#q2-full-coverage-programme) | — |
| Where a computation runs, and what a star reads | [spec/09 §5.1](../../spec/09-computations.md#51-operand-reach-scope-the-level-walk-and-placement), [§5.3](../../spec/09-computations.md#53-selection-across-alternatives-and-declarations), [spec/07](../../spec/07-repetition-and-iteration.md) | [`ComputationTableRowLocks`](../../A12Kernel/Reference/Dm/ComputationTableRowLocks.lean) |
| Controls | [row scopes](../sources/kernel-31-calibration-probes.md#src-fc1b-table-rows) | the same |

In short:
- A computation runs over its target's rows, a fixed target once, wherever its declaration lies; a combined table keeps the model's element walk order across declarations in different groups.
- A star spans every row of its group in row order, an absent cell reading as its kind's empty value, and a computed cell in any row counts as computed. Each operator keeps its own reach across those rows, `Sum` reading every cell and the stop-at-first and deciding-cell scans stopping as [spec/09 §3.2](../../spec/09-computations.md#32-an-invalidity-clear-poisons) states; a rejected or poisoned cell the operator reaches, in any row, aborts every scan reaching the star, in every row of a same-group star.
- The replay already declares each probe in its source declaration's group and needs no change. The capture's `RootDecl` and `FixedInRow` declarations show the Kernel model check admitting that placement for the guard and alternative probes; the capture declares its status probes beside their fields instead, so the replay's status-probe placement rests on spec/09 §5.1 unmeasured, and a refusal at gate 2 is reported as a finding.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. A placement the Kernel model check refuses keeps that refusal. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions across row scopes and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained model [`QRows.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-rows-2026-11-15/QRows.json), at the clock `2026-11-14T23:30:00.700Z`, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`. The generator answers once per target, a row target's witness naming a row; the lock judges each row of `R` apart, both answering alike. The lock judges the 125 captured documents, every one searched, which hold a witness for every "yes"; they cover `A` absent and at 0, 5 and 9, `R` absent and with one or two rows of `X` absent and at 0, 4, 5 and 9, and `R2` absent, with one row of `Y` absent, 3 or 6, or with two rows both 3 or both 6.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `RootAggT`, in the root | yes | yes, yes | no | no | yes |
   | `FixedInRowT`, in the root, declared in `R` | yes | yes, yes | no | no | no |
   | `RowStarT`, in `R` | yes | yes, yes | no | no | yes |
   | `RowOtherT`, in `R` | yes | yes, yes | no | no | no |
   | `CReadT`, in `R` | yes | yes, yes | no | no | yes |
   | `RootDeclT`, in `R`, declared in the root | yes | yes, yes | no | no | no |

   The model's other computed targets (`C`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too; their answers are not gated.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every row of the [capture](../../evidence/kernel-31.3.1/captures/fc1b-table-rows-2026-11-15), read from this repository at the pinned revision. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included.
   - A declaration in another row scope still refused: killed by `RootDeclT` and `FixedInRowT`.
   - A star over another group still refused: killed by `RowOtherT`; a star over a repeatable group's rows still refused, the table's own included: killed by `RootAggT` and `RowStarT`.
   - A star reading only the first row, or only the reading row: killed by `RootAggT`'s, `RowStarT`'s, `RowOtherT`'s or `FixedInRowT`'s `selected(1)`, which only two rows reach.
   - A rejected computed cell read through a star as empty: killed by `RootAggT`'s `aborts`.

   Three seams need not change any control's answer, and each stays unguarded; whatever answer one does change is reported:
   - A same-group star aborting only at the reading row's own rejected cell, since that row's `RowStarT` still aborts through its own cell. The handback states how the encoding reads a star over computed cells.
   - A declaration in another row scope encoded at one row only, since Q3's answer is existential over rows and both rows of `R` answer alike. Gate 3 holds the interpreter to the Kernel's per-row run of `RootDecl` and `FixedInRow`; the handback states how the encoding binds a declaration's rows.
   - Aggregates other than `Sum`, and group counts and presence over a star, which no control reads. The handback states how each counts a star's rows.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): keyed joins (`joins`), the group reads the replay disturbs (`containing`), Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
