# FC1 computation tables past Q3's fragment in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the second request of item FC1 of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` past the fragment of [Q2-P12 `admitted`](../PLAN.md#q2-preparation-checklist) to the targets [FC1 `tables` `admitted`](../PLAN.md#q2-full-coverage-programme) admits, which owns the boundary. Newly admitted: String, Enumeration and Boolean targets, targets in a repeatable group, tables whose declarations lie in several groups of the target's row scope, a declared `roundingMode`, tolerance bands, and the constructs the generator's profile admits in an authored rule. a12-dmkits' Q3 admission refuses each today under `computationConstruct`. Suppressed error codes stay refused, as does a table reading, through a group-presence operator or a count of groups, a group the replay places a probe in or an ancestor of one, and FC1b takes every other target.

The work builds on Q3 as handed back at `f7369e8fb77d628ad76b3035ef0fd25ebcd87482` and on the generator as FC2's and FC3's requests leave it, both sent and in progress at a12-dmkits; it starts from the revision that lands the later of the two, or rebases on it if it starts earlier. Q3's model-level admission stays as those requests leave it, and so do the five questions, the searched documents, the scan account, the derived-model replay and the result's layout, unchanged in meaning except as below.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q2-P12](../PLAN.md#q2-preparation-checklist) `table`, `question`, `operands`, `result` | [`ComputationTableControlLocks.lean`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted | [FC1 `tables`](../PLAN.md#q2-full-coverage-programme) `admitted` | — |
| Whose truth, operands, rows, order | FC1 `tables` `level`, `operands`, `rows`, `order` | [`ComputationTableClassLocks.lean`](../../A12Kernel/Reference/Dm/ComputationTableClassLocks.lean) |
| Separating controls | FC1 `tables-controls`, [target-class checkpoint](../sources/kernel-31-calibration-probes.md#src-q3b-computation-table-classes) | the same file |

In short: a precondition's operator reads an empty operand and a poisoned one by its spec/14 cells and otherwise as in a rule, with no content gate; `==` and `!=` of a String, Enumeration or Boolean hold neither way on an unfilled operand, and such an operand on the left of `And` leaves the right operand unread, while on the left of `Or` it reads it. A computed operand's outcome follows its target's kind, rounding and band, a rejected attempt being poison. A repeatable target has one table per row. A target's declarations concatenate in the model's element walk, across groups. The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A target outside [FC1 `tables` `admitted`](../PLAN.md#q2-full-coverage-programme) keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. Q3's model-level admission applies the profile's operator and shape checks to authored rules only, so this target-level check applies them to each table's preconditions and operations, and to those of every computed operand it reads, as to an authored rule's condition. A construct the interpreter does not evaluate is refused the same way, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over the widened account and replays each witness, as for Q3. Where its interpreter's account differs from the captures below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Replay.** The recommended derived model of Q3 places each probe declaration in the group of the declaration it copies, immediately after it, and each status probe after the probe it reads, computing a probe field beside the target, so a repeatable target's probes run per row and a child group's declaration keeps its place in the walk, as `QTable2`'s `RowT` and `QTable3`'s `OT1` and `OT2` do. A probe so placed joins every group containing it, so a table reading such a group as a whole is refused at admission (FC1 `tables` `admitted`), not replayed. Q3's target probe serves every target kind.
- **Witness.** For a repeatable target the witness names, besides the document, the 1-based position of the first row at which the replay shows the claim.
- **This repository** owns the semantics in `spec/` and the contract in FC1, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision` reads the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout; a repeatable target's witness adds its row position, in a member whose name and placement are a12-dmkits' choice, reported as an API observation. Nothing else changes, the generator's own results and their `profile` included: FC1's `profile` rule versions the generator's own admission, while Q3's widening is marked by its own contract revision, as FC2's and FC3's requests leave Q3 under the shared profile.

## Acceptance gates

1. **Controls.** For the retained models [`QTable2.json`](../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/QTable2.json) and [`QTable3.json`](../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14/QTable3.json), each target answers as the lock states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`. The lock judges the captured documents, which hold a witness for every "yes" and cover each operand's values far enough that the searched documents answer alike: `A` and `X` are bounded and captured at every class the tables separate, and `S` is captured unfilled, at each table's compared text and at another text. Targets are named by field; each lies in the root `Probe` but `RowTT`, at `/Probe/R/RowTT`.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `StrReadT`, `EnReadT`, `BoReadT` | yes | yes, no | no | yes | no |
   | `ExactReadT`, `UpReadT`, `DownReadT`, `LenReadT`, `CountReadT` | yes | yes, yes | no | no | no |
   | `StrEqT`, `TolGapT` | yes | yes, yes | no | yes | no |
   | `RowTT`, in `R` | yes | yes, no | no | yes | no |
   | `CrossT` | yes | yes, yes | yes | no | no |
   | `OT1T` | yes | yes, no | yes | no | no |
   | `OT2T` | yes | yes, yes | yes | no | no |
   | `SpReadT` | yes | yes, yes | no | yes | yes |

   The models' probe targets (`XGuard`, `XAlt<i>`, their status probes `…S`, and the copies and helpers they read) are admitted targets too; their answers are not gated.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute`, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes and formal-error channel equal the Kernel's on every row of the [capture](../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14)'s four models, and its validation codes on `QValue`'s, each read from this repository at the pinned revision; equality is required, the ledger's per-row record of a differing account not sufficing here, and it is the acceptance of ledger entries [SPEC-2026-11-14-07](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-07), [-08](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-08) and [-09](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-09).
4. **Seeded mutations.** One mutant per kind and per order each seam below lists, planted in the generator's encoding with the replay unchanged, is killed by a control answer. A kill is any answer other than the expected one, `replayRejected` included.
   - An unfilled String, Enumeration or Boolean operand read as `""` or `false`: killed by `StrReadT`'s, `EnReadT`'s and `BoReadT`'s `selected(2)`.
   - `Length` of an unfilled String not holding: killed by `LenReadT`'s `selected(1)`.
   - A banded computed operand stored unrounded, its declared mode's rounding not applied: killed by `ExactReadT`'s `selected(2)`.
   - `RoundUp` rounding toward −∞: killed by `UpReadT`'s `gap`.
   - The combined table ordered by declaration name, or a child group's declarations before its parent group's: killed by `OT1T`'s `selected(2)`.
   - The combined table ordered with the target's group's declarations before those of a child group listed earlier: killed by `OT2T`'s `selected(2)`.
   - A rejected String attempt read as a clean no value: killed by `SpReadT`'s `aborts`.

## Handback

The committed a12-dmkits revision and the one command that runs gates 1 to 4, together with the test data generator's gates 1 to 4 and Q2-P9's, Q2-P10's, Q2-P11's, FC1's, Q3's, FC2's and FC3's gates still passing at that revision, Q3's re-pinned to this request's contract revision and the moved interpreter with its answers, witnesses and kills unchanged. Per control target: each answer and its witness. The mutation kill table. The list of constructs refused for want of interpreter support. Per SPEC entry of gate 3, the interpreter's agreement or correction. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The targets FC1 `tables` leaves to [FC1b](../PLAN.md#q2-full-coverage-programme): tables over dates and times, a declaration whose row scope differs from its target's, a read of a repeatable group's field from outside its row, suppressed error codes, constructs the profile refuses in an authored rule, a group-presence operator or group count over a group the replay places a probe in or an ancestor of one, and models with an index nomination; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; the value the table's own target computes beyond poison and no value; partial validation; certified UNSAT.
