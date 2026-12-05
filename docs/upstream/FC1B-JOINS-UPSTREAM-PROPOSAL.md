# FC1b: computation tables over a keyed join in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `joins` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to a table that reads the keyed partner of a `repeatable siblings` pair, as [FC1b `joins`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-joins) bounds it: in a model holding such a pair with two String or two Enumeration keys, a target directly in one sibling whose table, or a computed operand's table, transitively, reads unstarred a field directly in the sibling other than that table's own target's sibling, in a precondition or an operation, each such table's own target lying directly in a sibling, as the contract's `joins` states.

Q3 now refuses such a model as a whole under `indexRoles`, with no detail, as FC3c second index nominations' `refused` states; that refusal retires for a pair of two String or two Enumeration keys, as the contract's `pair` states, the model's authored rules constraining nothing and a keyed read keeping `indexRoles`.

Once the model is admitted, Q3 refuses each such target under `computationConstruct`; that refusal retires for the reads the contract's `joins` admits, and every other unstarred read of another repeatable scope keeps it, as the contract's `refused` lists, a `$`-marked partner read in a filter or term and a table mixing a partner-reading declaration with one reading none among them. This request pins the refusal class of a target that stays refused, not its detail: the detail is as Q3 writes it, and the handback lists it for each still-refused target its tests exercise. A computation beside the pair stays refused in Q1 and Q2 under `indexRoles`. A shape the Kernel model check refuses keeps that refusal. Every other refusal stays as Q3 draws it after the requests the starting revision lands.

The work starts from a revision that lands FC3c's `second` and first `joins` requests, as a12-dmkits `67a76aad05b6d7bf364b5cfaa24b104725f61594` does, and every Q3 request sent before this one. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, how it reads, and what is measured | [FC1b `joins`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-joins) | — |
| The keyed join of a computation | [spec/09 §5.4](../../spec/09-computations.md#54-parallel-joins) | [`ComputationTableJoinLocks`](../../A12Kernel/Reference/Dm/ComputationTableJoinLocks.lean) |
| Controls | the [join capture](../sources/fc1b-computation-table-probes.md#src-fc1b-table-joins) | the same |

In short:
- Each row of the target's sibling reads the partner row holding its own key, whatever its slot.
- A row without a partner reads empty partner cells: a Number as 0, `FieldNotFilled` true, a String comparison holding neither way, a computed partner field as a clean empty value.
- A matched partner's poisoned computed cell aborts that row's scan only.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps its refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these reads and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code. The capture changes no `spec/` clause, so no synchronization ledger entry rides on this request.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. The generator's own results and their `profile` do not change. Q3's results change only in these places:

- `admitted`: a newly admitted model's result has Q3's per-target layout, each target answered or refused as the contract states, where it was refused as a whole; a newly admitted target's witness names the row as FC1's `rows` states.
- `later refusal`: a model whose whole-model `indexRoles` refusal this request retires, and which a refusal later in Q3's order still refuses, now draws that refusal, its detail as Q3 writes it, as the contract's `pair` states; the handback lists the tests this moves.
- `unchanged`: for every other input Q3 answers at the revision this work starts from, every byte stays, apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version) and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.

## Acceptance gates

1. **Controls.** For the retained model [`QJoin.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-joins-2026-11-29/QJoin.json), at the clock `2026-11-29T12:00:00Z`, each target answers as the table states over every searched document, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`. `X` and `Y` range over the empty value and 0 to 9, `L` over every String the profile searches, each `R` row with or without a partner keyed alike.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `JGapT` | yes | yes, yes | no | yes | no |
   | `JEmptyT`, `JFillT` | yes | yes, yes | no | no | no |
   | `JPoisonT` | yes | no, yes | no | no | yes |
   | `JMixT`, `JStrT` | yes | yes, yes | no | yes | no |
   | `JGuardT` | yes | yes, no | yes | yes | no |
   | `JOwnT` | yes | yes, yes | no | yes | no |
   | `JOpT` | yes | yes, yes | yes | no | no |

   Each answer follows from the table's preconditions under the contract's `reading`: `JGapT`'s guard `[p/Y] > 0` fails without a partner and its alternatives leave `Y` 3 to 5 uncovered; `JEmptyT` covers every `Y`, an empty one read as 0; `JPoisonT`'s first alternative reads `Src`, which is 0, empty or, at a partner `Y` of 3, poisoned, so never above 100, and its scan aborts there; `JMixT` falls through at `X` equal to `Y`; `JStrT` at an unfilled `L`; `JGuardT`'s second alternative, `[X] > 5`, is shadowed by its first, `[X] > 0`, and its guard holds with `X` 0; `JOwnT` reads only `R`; `JOpT`'s alternatives cover every `X` above 0 and overlap at 4. [`ComputationTableJoinLocks`](../../A12Kernel/Reference/Dm/ComputationTableJoinLocks.lean) judges the tables over the 41 captured documents only, which hold a witness for every "yes" but `JOwnT`'s `selected(1)`, met at an `X` of 1 or 2, which no captured document holds and which reads no partner.

   The model's other computed targets (`Src`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too, and a refusal of one fails this gate; their answers are not gated, and gate 3 covers their rows. `QJoinE`'s targets answer as `QJoin`'s.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every row of the [join capture](../../evidence/kernel-31.3.1/captures/fc1b-table-joins-2026-11-29), `QJoin`'s 41 and `QJoinE`'s nine, read from this repository at the pinned revision. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. The list is closed: it is this gate's whole denominator.
   - The model-level admission still refused: killed by every gate 1 target, `JOwnT` included.
   - The per-target partner read still refused, the model admitted: killed by every gate 1 target that reads the partner, `JOwnT` excepted.
   - A row without a partner reading the partner's Number as unknown rather than 0: killed by `JEmptyT`'s `gap`, which then holds, both alternatives falling through.
   - A row without a partner reading `FieldFilled` and `FieldNotFilled` of a partner field as holding neither way: killed by `JFillT`'s `gap`, which then holds.
   - A reached poisoned partner cell read as empty: killed by `JPoisonT`'s `aborts`.
   - Enumeration keys never pairing: killed by `QJoinE`'s `JGapT` `guarded`, every row then lacking a partner whose `Y` exceeds 0.

   These may survive every gate 1 answer, each assumed alike, **unverified**; the handback names each by its encoding test, or reports it unkilled: a partner read selecting the partner row in the target row's slot rather than by key, since every answer holds on a matched pair in one slot; a row without a partner computing nothing, since every answer also holds on a matched row; and a poisoned partner aborting every row's scan in the document, since every answer also holds on a one-row document.

   Beyond the list, each assumed alike, **unverified**, as the contract's `measured` states: a table in `P` reading `R`, a partner read under another operator or of another field kind, more slots, and a computed operand in the partner reading the target's sibling.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. A gate or test expecting a refusal this request retires moves to a shape that keeps it, and the handback lists each: a whole-model `indexRoles` expectation over a String or Enumeration pair to a pair of Number keys or a model holding a keyed read, and a per-target expectation to an unstarred read of a repeatable group by a target outside the pair. It reports:
- per control target, each answer and its witness;
- the mutation kill table, and the encoding tests of the survivors;
- the list of constructs refused for want of interpreter support;
- per still-refused target its tests exercise, its refusal class and detail;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A computation beside the pair in Q1 and Q2; a pair of another key kind or another placement; starred and group reads of the partner beyond what `rows` and `containing` admit; nested repetition; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
