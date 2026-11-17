# FC1b: group reads the replay disturbs, in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `containing` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule); not yet sent. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the group-presence operators and group counts that [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables)' `admitted-group-reads` refuses, as [FC1b `containing`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-containing) bounds them. They are admitted, as the profile and the Kernel model check admit them, in every table a target's analysis reads: its own, its computed operands' and the tables of the producers its group reads retain, transitively. `admitted-group-reads` retires, and a group holds what it contains at any depth. A group read adds to the analysis only the producers it retains, never the group's other members; whether it is a **target** or an **elsewhere** read is decided by the analysed target, and which cell it skips and which producers it retains by the target of the table holding it. The contract lists the group operators; `CurrentRepetition` is none of them.
- **target:** a read of a group holding the analysed target only as a positive leaf `GroupFilled(G)`, or `AtLeastOneGroupFilled(R)` with `R`, its sole operand, a fixed root group, under `And` and `Or` but not under `Not`. Any other read of such a group keeps its refusal, the Kernel's where it refuses and `computationConstruct` otherwise. Such a read is also refused with `computationConstruct` where a computed field in the group that it does not retain, other than the analysed target, has an alternative without a precondition, where a group from the analysed target's repeatable group to the read group nominates an index, or where a path in the analysed target's preconditions and operations is not absolute.
- **elsewhere:** a read of a group that does not hold the analysed target, in any form the profile admits, an unfiltered star over a repeatable group included, which FC1b's `rows` and `seams` requests leave to this one. Presence over a starred field, an unstarred read of another repeatable group, and a starred group operand under a field-fill quantifier or `Sum` over a group holding a computed field or a declaration stay refused, as FC1b's `star-operators`, `rows` and this request's contract state.
- **producers:** a group read retains producers by [spec/09 §1.1](../../spec/09-computations.md#11-group-derived-scheduling-dependencies)'s rule, and each retained producer's table is part of the analysis as a computed operand's is.
- **replay:** for a target whose analysis holds a **target** read, the derived model drops every declaration targeting it and declares the probes and a copy of the target standing in for it under the target-status probe, which reads the copy; the target stays a stored field its readers keep reading. The copy clones the target field, kind, type and bounds included, and each of its declarations with every slot. Probes and copy go in a new fixed root group of a fresh name for a nonrepeatable target, and directly in the target's innermost repeatable group otherwise, in the order the contract states. Every other element keeps its place, and every other target keeps the replay as it stands.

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
| What is admitted, how a presence read reads, and the replay | [FC1b `containing`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-containing) | [`ComputationTableContainingLocks`](../../A12Kernel/Reference/Dm/ComputationTableContainingLocks.lean) |
| Group-derived scheduling and its protected producers | [spec/09 §1.1](../../spec/09-computations.md#11-group-derived-scheduling-dependencies) | the same |
| Controls | the [containing capture](../sources/fc1b-computation-table-probes.md#src-fc1b-table-containing) | the same |

In short:
- A presence read of a group holding the target does not see the target's own cell. Every producer it retains is computed before it, and its table is part of the analysis as a computed operand's is.
- A producer it does not retain is protected by its preconditions or, when repeatable, by its implicit row guard. **target** admits the read only where every alternative of such a producer has a precondition, so the producer computes only where the group is already filled and its order is unobservable. Without that requirement the replay goes wrong: in `QSplit` a producer with an unconditional declaration fills the group before the replay's probes read it, but after the original target read it.
- Every table of an analysis computes before its target, so a read of a group holding the target either retains it, a cycle the Kernel refuses, or finds it not yet computed, which dropping it reproduces.
- An instantiated row is content, and a group count includes an instantiated empty row.
- The replay as it stands declares the probes beside the target. For a **target** read in a fixed group, the Kernel refuses that derived model with `MVK_ERROR_CALC_CYCLE`, through an unconditional status probe the read retains, so the placement above replaces it there.
- A declaration's group gains only computations from that replay, which are no content, so a target whose analysis holds only **elsewhere** reads keeps it.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these reads and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout; a witness replays, through the interpreter and the Kernel, on the derived model the **replay** rule builds for its target. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** Q3 runs over the retained model [`QContain.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContain.json) at the clock `2026-11-14T23:30:00.700Z` and a row bound of at least 2, which each group's declared capacity clips. Each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`; a row target's question holds where some document has its property at some row.

   The lock judges the capture's 18 documents, every one searched, which hold a witness for every "yes". Every Number is of scale 0 and bounded 0 to 9, so each second alternative, `[/Probe/X] >= 0`, holds on every document; no gated table can show a gap or abort.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `T`, `V`, `F`, `F2`, `GAny`, `GNone`, `GAll`, `GNotAll`, `GNcf`, `GNot` | yes | yes, yes | yes | no | no |
   | `W`, `U`, `U2`, `V2` | yes | yes, no | yes | no | no |

   `W` never selects its second alternative because the producers its read retains that always fill, `T` and the eight targets in `Out`, each with a second alternative that always holds, fill `Probe` on every document, the root absent included. `U`, `U2` and `V2` never do because an instantiated row is content. The model's other computed targets, `P`, `N` and `K`, are admitted targets too; their answers are not gated. `U2`'s analysis reads `W`'s table, a retained producer reading `Probe`, which holds `U2`, and `K`'s reads its computed operand `T`'s, reading `Box`, which holds `K`; both take the new replay.

   Over the retained model [`QSplit.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QSplit.json), `X` is refused with `computationConstruct`, its detail naming `Y`, whose unconditional declaration its read does not retain; `Y` is admitted.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every row of the [containing capture](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17), the derived models included, read from this repository at the pinned revision, and the interpreter's static plan refuses `QContainTcur` as cyclic, as the Kernel's `MVK_ERROR_CALC_CYCLE` in the capture's `model-check.json` does. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission, encoding or replay, the rest unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. Each mutant changes only the rule it names.
   - The request's admission still refused, one mutant per operator under **target** and under **elsewhere**, killed by the answers of the targets reading it.
   - The replay as it stands for a **target** read, probes beside the target and its table kept: killed by `T`'s answers, the Kernel refusing that derived model, retained as `QContainTcur`.
   - The new placement with the target's computations kept: killed by `T`'s `selected(2)`, since its probe then reads `Box` filled by `T`, as the retained `QContainTkept` shows.
   - A presence read ignoring every computed producer it retains: killed by `W`'s `selected(2)`.
   - **target**'s precondition requirement on producers the read does not retain ignored: killed by `QSplit`'s `X`, answered instead of refused.
   - An instantiated empty row not content for `GroupFilled`: killed by `U`'s `selected(2)`.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): keyed joins (`joins`), Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: a filtered group operand; nested repetition; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
