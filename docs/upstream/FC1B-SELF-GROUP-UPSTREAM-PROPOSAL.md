# FC1b: group reads of a table's own group, in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `self-group` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261118T015918Z-fc1b-self-group` at `874a591995d2f3c6781f6f29f78a8385f592e2b4`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the reads FC1b's `containing` request keeps refused under **self-group**, as [FC1b `self-group`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-self-group) bounds them, in every table a target's analysis reads.
- **forms:** the Kernel admits a read of a group holding its own table's target only as a positive `GroupFilled(G)`, or `AtLeastOneGroupFilled(R)` with `R` a fixed root. Such a read omits the target and every computed field in the group whose profile protects the group ([spec/09 §1.1](../../spec/09-computations.md#11-group-derived-scheduling-dependencies)), leaving them unordered against it. Every other form keeps the Kernel's refusal. `containing`'s `reads` refusal of an operand holding a repeatable group below it does not apply to such a read, in any table of the analysis; `W` and `U2` are its controls.
- **omitted:** such a read is admitted where every field it omits, other than the reading table's own target, has a precondition on every alternative, counting the declaration's common precondition, and for a field inside a repeatable group its implicit row guard, as a precondition of each alternative, so such a field always passes. Every other such read keeps `computationConstruct`, in any table of the analysis; its detail names the analysed target and the first such read this rule refuses, in the order `containing`'s `detail` states. The code is gated, the detail is compared by no gate.
- **producers:** an omitted field is no producer of the read and joins the analysis only as `containing` admits a computed operand.
- **replay:** where the analysed target's own table holds such a read, the replay drops every declaration of the target's computation and declares FC1 `tables`' probes and a copy of its table in a new root group for a nonrepeatable target and directly in the target's innermost repeatable group otherwise. The copy is a field declared as the target is, apart from its name and location, computed by the dropped declarations in model order, each unchanged apart from its target, location and paths, its common precondition, rounding, tolerance and suppression included; the target-status probe reads the copy in the target's place. Every field and group reference of the copy and the probes is the absolute path of what it resolves to from the original declaration. Every other target keeps FC1 `tables`' replay, as `containing` leaves it.
- **order:** the interpreter runs computed fields in the Kernel's order: among the fields whose required producers have run, the one with the least full name, `/` followed by its group path and name joined by `/`, in Java's `String` order (spec/09 §1.1, ledger entry `SPEC-2026-11-17-02`). No admitted analysis depends on it; gate 3's rows do.
- **supersedes:** `containing`'s gate 1 refuses under **self-group** `T`, `W`, `U`, `U2`, `V`, `V2`, `P` and `K` of `QContain`, `C` and `E2` of `QElse2`, and `E4` and `B3` of `QElse3`, and its gate 4 kills three mutants by `T`'s, `E2`'s and `E4`'s refusals.
  - **gates:** this request's gates replace those rows and mutants: `P` and `K` of `QContain`, `C` and `E2` of `QElse2`, and `E4` and `B3` of `QElse3` become admitted and are not gated.
  - **statements:** it replaces the sent request's statements that every target keeps FC1 `tables`' replay and that no admitted read reads a group holding the analysed target.
  - **tests:** it replaces a12-dmkits' tests expecting a self-group read refused or replayed as FC1 `tables` replays it, `WiderComputationSchedulingTest`'s `Fixed-*` cases of `contentReadsAreRefusedWhileCoordinatesRemainAdmitted` and `excludedGroupReadsExposeTheDerivedCycleWhileCoordinatesRemainKernelAdmitted` among them, and any interpreter test expecting another run order for fields the conditional rule leaves unordered.

Every other refusal stays as Q3 draws it after FC1b's `containing` request.

The work builds on FC1b's `admission`, `index`, `temporal`, `rows`, `filters`, `star-operators`, `lists` and `containing` requests:
- they were sent as `a12-kernel-lean-agent-20261115T072524Z-fc1b-admission`, `a12-kernel-lean-agent-20261115T080800Z-fc1b-index`, `a12-kernel-lean-agent-20261115T091053Z-fc1b-temporal`, `a12-kernel-lean-agent-20261115T094844Z-fc1b-rows`, `a12-kernel-lean-agent-20261115T104811Z-fc1b-filters`, `a12-kernel-lean-agent-20261116T062115Z-fc1b-star-operators`, `a12-kernel-lean-agent-20261117T150833Z-fc1b-lists` and `a12-kernel-lean-agent-20261117T204649Z-fc1b-containing`;
- `rows` and `filters` are amended by `a12-kernel-lean-agent-20261115T135837Z-fc1b-seams-amendment`;
- the work starts from the revision that lands them, or rebases on it if it starts earlier.

Q3's five questions, the scan account and the result layout stand.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables), [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables) and [FC1b `containing`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-containing) | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, what a read omits, and the replay | [FC1b `self-group`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-self-group) | [`ComputationTableContainingLocks`](../../A12Kernel/Reference/Dm/ComputationTableContainingLocks.lean), [`ComputationTableSelfGroupLocks`](../../A12Kernel/Reference/Dm/ComputationTableSelfGroupLocks.lean) |
| Protected producers and the run order | [spec/09 §1.1](../../spec/09-computations.md#11-group-derived-scheduling-dependencies) | the same |
| Controls | the [containing capture](../sources/fc1b-computation-table-probes.md#src-fc1b-table-containing) and the [self-group capture](../sources/fc1b-computation-table-probes.md#src-fc1b-table-self-group) | the same |

In short:
- An omitted field whose every alternative has a precondition selects only where a group inside the read's group already holds content, so it adds content only to a group holding some, and the read answers alike on either side of it. An unconditional declaration, possible only for a nonrepeatable field, lets it fill an empty group, and the answer can then follow the run order.
- In the new root a probe's read of the group is ordinary and retains every field in it. In the row a probe's read of the row or an ancestor omits the other probes, guarded by their row guard, and the target's omitted fields, guarded too. Either way the probe reads what the target read.
- The contract's `limits` name forms admitted on the spec account alone, and the checkpoints' the measured scope.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these reads and replays each witness, as for Q3. Where its interpreter's account differs from the captures below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout; a witness replays, through the interpreter and the Kernel, on the derived model the **replay** rule builds for its target. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** Q3 runs over the retained models [`QContain.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QContain.json), [`QSplit.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17/QSplit.json), [`QSelfOkCY.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17/QSelfOkCY.json) and `QSelfCY`, `QSelfYC`, `QSelfAuxCY`, `QSelfAuxYC`, `QSelfBCY` and `QSelfBYC` of the [self-group capture](../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17) at the clock `2026-11-14T23:30:00.700Z` and a row bound of at least 2, which each group's declared capacity clips. Each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   Every Number is of scale 0 and bounded 0 to 9. Each two-alternative table's second alternative holds on every document, so it can show no gap or abort; `C` has one alternative. The captures' documents hold a witness for every "yes".

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `T` and `V` of `QContain` | yes | yes, yes | yes | no | no |
   | `W`, `U`, `U2` and `V2` of `QContain` | yes | yes, no | yes | no | no |
   | `E` and `E5` of `QSelfOkCY` | yes | yes, yes | yes | no | no |
   | `C` of `QSelfOkCY` | yes | yes | — | yes | no |

   `T`'s read of `Box` omits `P` and `K`, each under `GroupFilled(/Probe/Box)`; `W`'s read of `Probe` and the row targets' reads omit fields guarded by explicit preconditions on every alternative. `E` reads `C` by name and `E5`'s read of `Sub` retains `C`, whose own read of `Aux` omits `Y`, guarded on both declarations.

   Refused under **omitted**, each gated by its `computationConstruct` code alone: `X` and `Y` of `QSplit`, whose `X` omits `Y` with an unconditional declaration, `Y` through its operand `X`'s table; `C`, `E` and `E5` of each of those six models, whose `C` omits `Y`, or `B`, with an unconditional declaration, `E` through its operand `C`'s table and `E5` through its retained producer `C`'s table. `Y` and `B` of the `QSelf` models are admitted and not gated, as are `P`, `K` and `N` of `QContain`; the capture's other models are not gated here.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every row of `QContain`, `QSplit` and the replays `QContainT`, `QContainW`, `QContainU`, `QContainU2`, `QContainV`, `QContainV2` and `QSplitX` in the [containing capture](../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17), and of every model of the [self-group capture](../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17), read from this repository at the pinned revision; equality is required. The replays here are script-authored; the derived models the generator builds are checked by gate 2 alone.

   The `QSelf` models differ only in declaration order, root order and the producer's name, and the Kernel's run order alone separates their rows; `QSelfDeep`, `QSelfDeepRule` and `QSelfFlat` separate the full name from the simple name and the computation's name and id, and `QOrderKahn` and `QOrderPass` the walk from a depth-first sort by name and from a sweep in name order running each field as soon as its producers have run, respectively.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or replay, the rest unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal, `replayRejected`, a thrown error and a timeout included. Each mutant changes only the rule it names.
   - The **self-group** reads still refused: killed by `T`'s answers.
   - Every Kernel-admitted self-group read admitted, its omitted fields unchecked: killed by `QSplit`'s `X` refusal.
   - **omitted** checked in the analysed target's own table only: killed by `E`'s refusal in `QSelfCY`, through its operand's table.
   - **omitted** checked in the analysed target's table and those of the computed fields it reads by name only: killed by `E5`'s refusal in `QSelfCY`, which reaches `C`'s table through its read of `Sub`.
   - The replay keeping the target's computation beside its probes: killed by `T`'s `selected(2)`, whose witness then replays with its first alternative known-true.
   - The replay declaring the probes beside the target, as FC1 `tables` does: killed by `T`'s answers, its derived model refused by the Kernel as a cycle.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, except what **supersedes** replaces, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the interpreter's run order and the revision that sets it, answering `SPEC-2026-11-17-02`;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): keyed joins (`joins`), Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: a self-group read whose omitted field has an alternative without a precondition, whose answer follows the run order; a filtered group operand; nested repetition; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
