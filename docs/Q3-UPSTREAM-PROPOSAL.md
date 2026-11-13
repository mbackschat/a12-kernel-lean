# Q3 computation-table analysis in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, item Q2-P12 of the [Q2 preparation checklist](PLAN.md#q2-preparation-checklist), sent to a12-dmkits under the programme's `send` rule in the [Q2 full-coverage programme](PLAN.md#q2-full-coverage-programme) and the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, adds **computation-table analysis** to the test data generator: for the table that computes one target of a model, whether its guard can hold, whether each alternative is ever selected, whether two alternatives overlap, whether it has a gap and whether its scan can abort, each with a witness document when it does. a12-dmkits' [feature gaps](../../a12-rulekit/docs/FEATURE-GAPS.md#4-deferred--out-of-scope--wont-build) record it as Q3, deferred behind a reopen trigger, and the generator spec excludes "Q3 computation-table partition"; the owner's consumer order of 2026-10-30 reopens it, and it takes a fresh gap ID there.

The question reuses the generator as handed back for Q2-P10 and extended for Q2-P11, rule reachability: profile `test-data-v1`, kernel 31.3.1, DM 29.8.0, the encoder, solver protocol, model check, row bounds and Q2-P3 domains, unchanged in meaning, and the interpreter replay, whose acceptance check Q3 replaces by the scan check below. `model generate-test-data`, `model detect-contradictions` and the Q2-P11 operation keep their semantics and result bytes. Work starts once the Q2-P11 implementation is committed, from it or a successor.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table | [Q2-P12 `table`](PLAN.md#q2-preparation-checklist) | `Split` in [`ComputationTableControlLocks.lean`](../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| The five questions | [Q2-P12 `question`](PLAN.md#q2-preparation-checklist) | `judged` in the same file, over the listed documents, which cover every cell class the search ranges over |
| Whose truth | [Q2-P12 `level`](PLAN.md#q2-preparation-checklist) | `EmptyZero`, `Unknown`, `PoisonRead`, `Short`, `Joined`, `PoisonDirect` |
| What is admitted | [Q2-P12 `admitted`](PLAN.md#q2-preparation-checklist) | — |
| What a result names | [Q2-P12 `result`](PLAN.md#q2-preparation-checklist) | — |
| Separating controls | [Q2-P12 `controls`](PLAN.md#q2-preparation-checklist), [controls checkpoint](sources/kernel-31-calibration-probes.md#src-q3-computation-table-controls) | [`ComputationTableControlLocks.lean`](../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |

In short: a target's table concatenates the alternatives of every computation for it in model order, each alternative's precondition joined onto its declaration's common precondition ([spec/09 §5.3](../spec/09-computations.md#53-selection-across-alternatives-and-declarations)). The scan runs top to bottom: a known-true precondition selects, a false or UNKNOWN one falls through, and a poisoned read aborts. Preconditions follow computation's account, not validation's: a Number comparison reads a clean empty field as 0, a Boolean one leaves it UNKNOWN, a reached division-by-zero comparison does not hold, `And` and `Or` short-circuit left to right, and a joined precondition reads the common precondition first ([spec/09 §2](../spec/09-computations.md#2-separate-operations-and-the-three-outcomes), [§3.2](../spec/09-computations.md#32-an-invalidity-clear-poisons)). The pointers decide where this summary is shorter.

## The questions

Per admitted target, over the searched documents, alternatives numbered 1, 2, … in table order:

| Answer | Holds when some searched document | The replay shows |
|---|---|---|
| `guarded` | has a scan of the declarations' common preconditions in table order, an absent one being true, that reaches a known-true one before any poisoned read | that guard scan selecting |
| `selected(i)` | has a scan that selects alternative `i`; it is shadowed when an earlier alternative is known-true wherever it is | alternatives before `i` falling through cleanly and `i` known-true |
| `overlap(i, j)`, every pair `i < j` | makes both joined preconditions known-true, each judged on its own | `i` and `j` known-true |
| `gap` | is guarded while every alternative falls through cleanly | the guard scan selecting, every alternative falling through, the target a clean no value |
| `aborts` | has a scan that reaches a poisoned read before selecting | the alternatives before it falling through, it poisoned, the target poisoned |

The target's outcome is known only as filled, a clean no value or poisoned; its value is not checked. A precondition's state is known-true, a clean fall-through or poisoned, judged on its own as the probes of `QTable` do, not only where the scan reaches it; `overlap(i, j)` needs `j`'s state where the scan stops at `i`.

Within the admitted constructs a poisoned read arises only from a computed operand, since a searched document holds no formally invalid value; `PoisonRead`'s `Src` divides by zero. So the encoding carries each computed operand's full outcome in dependency order: its value, a clean no value read as empty, or poison, which a domain failure or a rejected attempt at its own target also is ([spec/09 §3.1](../spec/09-computations.md#31-a-precondition-clear-cascades-as-empty), [§3.2](../spec/09-computations.md#32-an-invalidity-clear-poisons), [§4.3](../spec/09-computations.md#43-number-string-enumeration-and-custom-targets), [spec/04 §3](../spec/04-numbers-and-decimals.md#3-arithmetic-domain-failures-are-consumer-sensitive)).

## The searched documents

The searched documents are Q2-P11's, those the generator searches for rule reachability under `test-data-v1`'s sample form with the model's rules constraining nothing, with two changes. No computed field's cell is present: a compute call strips it and reads only the value computed in that call ([spec/09 §3.1](../spec/09-computations.md#31-a-precondition-clear-cascades-as-empty)), and an absent cell keeps the kernel's change projection from hiding a computed value equal to a stored one. No computed field is held to its required role, since its cell is never filled by the document. A witness holds no computed field. So `solverReportedUnsatWithinBounds` means that no searched document has the answer's property.

## Responsibilities

- **Admission.** The generator's model-level admission stays whole-model, as for Q2-P11, except that computations no longer refuse the model: a model the generator refuses for another reason answers every target with that refusal. Within an admitted model a target is admitted when [Q2-P12 `admitted`](PLAN.md#q2-preparation-checklist) admits it: a nonrepeatable Number target declared in one group whose table and computed operands, transitively, use only the listed constructs. Any other target is answered with a refusal naming a construct outside the list; a12-dmkits chooses and records which one, and the order in which the default asks every target. FC1, a later request, admits the rest, repeatable and non-Number targets among them, and Q2's own answers for models with computations.
- **a12-dmkits** encodes each question over the computation account above and replays each decoded witness: the witness is `verifiedSat` only when the replay shows what the table's third column states. The interpreter's and the kernel's `compute` report a poisoned and a cleanly unselected target alike and no precondition at all, so the recommended replay runs a derived model: the input model plus a guard probe, one declaration per declaration of the table, each with a sole unconditional alternative under that declaration's common precondition, computing 1; a probe per alternative computing 1 under its joined precondition alone; for each probe a status probe `[P] + 1` that computes 2, 1 or no value for known-true, a clean fall-through and poison, as `QTable` does.
- **Target probe.** For the target, whose value may be any Number, the derived model adds a status probe with the alternatives `FieldFilled(T)` → 2 and `FieldNotFilled(T)` → 1, which a poisoned `T` poisons ([spec/09 §3.2](../spec/09-computations.md#32-an-invalidity-clear-poisons)); `QTable` has no target probe, so that probe's kernel reading is first observed in gate 2.
- **Replay route.** That derived model needs no interpreter change; if a12-dmkits extends the interpreter instead, moving its pinned source is a12-dmkits' decision. A replay the interpreter does not support stays `replayRejected`.
- **This repository** owns the semantics in `spec/` and the contract in Q2-P12, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Public surface

Recommended, a12-dmkits deciding: a verb of its own, for example `model analyze-computations`, asking every computed target of the model by default and one target given by its element path, repeatable, answered in the order given with repeats kept, as Q2-P11's verb does. A path naming no computed target is a usage error, not a result.

## Versioned bytes of a result

Per target: its element path, each alternative by its declaration's element path and its 1-based position there, and per answer the generator's result under the generator's labels, or the target's refusal. On `verifiedSat` the result carries the witness document and the replay's precondition states and target outcome. On `solverReportedUnsatWithinBounds` it carries `declaredCapacities` and `searchedRowBounds`. The result names its own contract revision, the a12-kernel-lean revision the hand-off pins, in a field of its own. The byte layout is a12-dmkits'.

## Acceptance gates

1. **Controls.** For the retained control model [`QTable.json`](../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13/QTable.json), the ten tables `XT` answer as the `judged` lock states:

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `DisabledT` | no | no, no | no | no | no |
   | `GapT` | yes | yes, yes | no | yes | no |
   | `OverlapT` | yes | yes, no | yes | no | no |
   | `UnknownT` | yes | yes, yes | no | yes | no |
   | `SplitT` | yes | yes, yes | yes | no | no |
   | `PoisonReadT` | yes | no, yes | no | no | yes |
   | `ShortT` | yes | no, yes | no | yes | no |
   | `JoinedT` | yes | no, yes | no | no | no |
   | `EmptyZeroT` | yes | yes, yes | no | no | no |
   | `PoisonDirectT` | yes | no, yes | no | no | no |

   "yes" is `verifiedSat`, "no" `solverReportedUnsatWithinBounds`. The model's probe targets (`XGuard`, `XAlt<i>`, their status probes `…S` and `Src`) are admitted targets too; their answers are not gated.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute`, under kernel 31.3.1, both strategies agreeing, each side reading the states off the derived model's probes.
3. **Seeded mutations.** One mutant at each named seam is killed by a control answer. A kill is any answer other than the expected one, `replayRejected` included, so a runner requiring a settled answer to flip needs that rule relaxed here; most of these mutants are caught by the replay.
   - A common precondition ignored: killed by `DisabledT`'s `guarded`.
   - Alternatives judged unordered, so a known-true alternative counts as selected behind an earlier one: killed by `OverlapT`'s `selected(2)`.
   - One table per declaration instead of the target's combined table: killed by `SplitT`'s `gap`.
   - An empty Boolean read as `false`, so UNKNOWN selects a negative comparison: killed by `UnknownT`'s `gap`.
   - Validation's account for an empty Number in a precondition, UNKNOWN instead of 0: killed by `EmptyZeroT`'s `gap`.
   - A poisoned read treated as a fall-through: killed by `PoisonReadT`'s `aborts`.
   - `And` evaluated eagerly, so a right side behind a false left is read: killed by `ShortT`'s `aborts`.
   - A joined precondition reading its own precondition before the common one: killed by `JoinedT`'s `aborts`.
   - A division by zero inside a precondition treated as poison: killed by `PoisonDirectT`'s `aborts`.
   - A computed operand encoded by its poison alone, its value left free: killed by `PoisonReadT`'s `selected(1)`.

## Handback

The committed a12-dmkits revision and the one command that runs gates 1 to 3, together with the test data generator's gates 1 to 4 and Q2-P9's, Q2-P10's and Q2-P11's gates still passing at that revision. Per control target: each answer and its witness. The mutation kill table. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry; an interpreter disagreement with the kernel on `QTable` is such a finding.

## Excluded

Targets and constructs outside Q2-P12 `admitted` (FC1); Q2's own answers for models with computations (FC1); documents holding formally invalid values or leaving a required cell empty; a computed field's stored value, which a compute call strips; the value the table's own target computes beyond poison and no value; partial validation; certified UNSAT.
