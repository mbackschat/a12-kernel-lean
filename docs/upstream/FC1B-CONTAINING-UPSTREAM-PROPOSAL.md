# FC1b: group reads beside the replay, in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `containing` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261117T204649Z-fc1b-containing` at `48818cb52452b282152d26d33141ec77ad84855b`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the group operators that [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables)' `admitted-group-reads` refuses, as [FC1b `containing`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-containing) bounds them, in every table a target's analysis reads; `admitted-group-reads` retires.
- **self-group:** a read of a group holding its own table's target, in any table of the analysis, keeps its refusal, the Kernel's where it refuses and otherwise `computationConstruct`, its detail naming the analysed target and the first such read in the order the contract states; the refusal code is gated, the detail is compared by no gate. Where the analysis is refused under both **self-group** and **reads**, in one table or several, the detail names the **self-group** read. A later request takes these reads.
- **reads:** every other read with a group operator the contract lists, unfiltered, is admitted in any form the profile admits, an unfiltered star over a repeatable group included, which FC1b's `rows` and `seams` requests leave to this one. Presence over a starred field, an unstarred read of another repeatable group, and a starred group operand under `NumberOfFilledFields`, a field-fill quantifier or `Sum` over a group holding a computed field or a declaration stay refused, as FC1b's `star-operators`, `rows` and this request's contract state. An unstarred group inside the row scope of the table's target is admitted, as FC1 `tables` admitted it, subject to **self-group**. A group operator's operand written below a starred ancestor as `G*/H`, `G*` itself not being below one, or holding a repeatable group below it, is refused with `computationConstruct` until a control measures it, keeping the detail Q3 gives it today; no gate separates these refusals.
- **producers:** an admitted read retains every computed field in its group, as [spec/09 §1.1](../../spec/09-computations.md#11-group-derived-scheduling-dependencies) retains them, and each such field's table is part of the analysis as a computed operand's is.
- **replay:** every target keeps FC1 `tables`' replay.

A form the Kernel model check refuses keeps that refusal; every other refusal stays as Q3 draws it after FC1b's `lists` request.

The work builds on FC1b's `admission`, `index`, `temporal`, `rows`, `filters`, `star-operators` and `lists` requests:
- they were sent as `a12-kernel-lean-agent-20261115T072524Z-fc1b-admission`, `a12-kernel-lean-agent-20261115T080800Z-fc1b-index`, `a12-kernel-lean-agent-20261115T091053Z-fc1b-temporal`, `a12-kernel-lean-agent-20261115T094844Z-fc1b-rows`, `a12-kernel-lean-agent-20261115T104811Z-fc1b-filters`, `a12-kernel-lean-agent-20261116T062115Z-fc1b-star-operators` and `a12-kernel-lean-agent-20261117T150833Z-fc1b-lists`;
- `rows` and `filters` are amended by `a12-kernel-lean-agent-20261115T135837Z-fc1b-seams-amendment`;
- the work starts from the revision that lands them, or rebases on it if it starts earlier.

Q3's five questions, the scan account and the result layout stand.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the earlier FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, what a group read retains, and the replay | [FC1b `containing`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-containing) | [`ComputationTableContainingLocks`](../../A12Kernel/Reference/Dm/ComputationTableContainingLocks.lean) |
| Group-derived scheduling and its protected producers | [spec/09 §1.1](../../spec/09-computations.md#11-group-derived-scheduling-dependencies) | the same |
| Controls | the [containing capture](../sources/fc1b-computation-table-probes.md#src-fc1b-table-containing) | the same |

In short:
- Outside the conditional rule, a group read waits for every computed field in its group, so the analysis's dependencies alone order its tables, and no admitted read in an analysis reads a group holding the analysed target, which would be a cycle.
- The replay's probe fields lie beside the target and its probe computations in the declaration's group, which they leave without content, so no admitted read sees them.
- A producer's value is content of every group holding it, a producer with no value supplies none, and a group read never poisons. An instantiated row is content, and a group count includes an instantiated empty row.
- The contract's `limits` name forms admitted on the spec account alone, and the checkpoint's the measured scope.
- The reads the conditional rule governs leave the producers they do not retain unordered against them; the capture's other models measure a candidate replay for the later request.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these reads and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout; a witness replays, through the interpreter and the Kernel, on the derived model FC1 `tables`' replay builds for its target. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** Q3 runs over the retained models [`QContain.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContain.json), [`QElse.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElse.json), [`QElse2.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElse2.json) and [`QElse3.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElse3.json) at the clock `2026-11-14T23:30:00.700Z` and a row bound of at least 2, which each group's declared capacity clips. Each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   Every Number is of scale 0 and bounded 0 to 9, so each gated table's second alternative holds on every document and no gated table can show a gap or abort. The capture's documents hold a witness for every "yes".

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `F`, `F2`, `GAny`, `GNone`, `GAll`, `GNotAll`, `GNcf`, `GNot` | yes | yes, yes | yes | no | no |
   | `E` of `QElse` and of `QElse2` | yes | yes, no | yes | no | no |
   | `E3` of `QElse2` | yes | yes, yes | yes | no | no |

   Between them `F` to `GNot` read each group operator once over a group holding their declaration but not their target. `E` never selects its second alternative because its read of the other root `Src` retains `Src`'s unconditional producer `B`, which fills `Src` on every document, the root absent included; `QElse2` declares `E`'s root first, so model order cannot stand in for the retention. `E3`'s producer `B2` fills `Src2` only beside a stored `A2`.

   `T`, `W`, `U`, `U2`, `V`, `V2`, `P` and `K` of `QContain` and `C` and `E2` of `QElse2` are refused under **self-group**, `E2` through its operand `C`'s table. `N` of `QContain`, `B` of `QElse` and `QElse2`, and `B2` of `QElse2` are admitted and not gated; each **self-group** refusal is gated by its `computationConstruct` code alone.

   Q3 refuses every target of [`QElseCyc.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElseCyc.json) through its model-level check, as the Kernel model check refuses the model with `MVK_ERROR_CALC_CYCLE`. Over [`QElse3.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QElse3.json), which that check admits, `E4` reads `GroupFilled(/Src3)` and retains `B3`, which reads its own group `Src3`, so both are refused under **self-group**. The capture's `model-check.json` retains both checks' codes.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every row of `QContain`, `QElse`, `QElse2` and their replays `QContainF`, `QContainF2`, `QContainGAny`, `QContainGNone`, `QContainGAll`, `QContainGNotAll`, `QContainGNcf`, `QContainGNot`, `QElseE`, `QElse2E` and `QElse2E3` in the [containing capture](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17), read from this repository at the pinned revision; equality is required. The interpreter's static plan refuses `QElseCyc` as cyclic. These rows also hold the instantiated empty rows of `Rows2` that `F` counts, which no gate-1 answer separates. The replays here are script-authored; the derived models the generator builds are checked by gate 2 alone.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission, encoding or replay, the rest unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal, `replayRejected`, a thrown error and a timeout included. Each mutant changes only the rule it names.
   - The request's admission still refused, one mutant per operator: killed by the answers of the gated targets reading it.
   - **self-group** reads admitted under the replay as it stands: killed by `T`'s refusal.
   - A group read ignoring every computed field it retains: killed by `E`'s `selected(2)` in both models.
   - Every retained producer taken to fill its group: killed by `E3`'s `selected(2)`.
   - **self-group** checked in the target's own table only: killed by `E2`'s refusal, through its operand's table.
   - **self-group** checked in the target's and its operands' tables only: killed by `E4`'s refusal, through its retained producer's table.
   - Tables run in model order rather than dependency order: killed by `QElse2`'s `E`, `selected(2)`.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): keyed joins (`joins`), Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: the **self-group** reads; a filtered group operand; nested repetition; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
