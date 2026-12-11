# FC10b partial calls over computations writing below fixed groups and reading group presence and other roots in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `computed reach` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v80`, FC10b `computed scalar`'s exit, and its exit profile is `test-data-v81`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose computations write below fixed groups, read `GroupFilled` or read another non-repeatable root, under the profile `test-data-v81` that [FC10b partial calls over computations writing below fixed groups and reading group presence and other roots](../MODEL-ANALYSIS-CONTRACT.md#fc10b-computed-reach) defines; the contract section's `admitted` decides the model. `test-data-v80`'s partial profile admits single-cell computations whose target lies directly in the non-repeatable root `P` or directly in a repeatable group `R` of finite capacity directly below `P`, reading cells of `P` and its fixed groups or of the target's own row. This batch widens it by three:

- `targets`: a target in a group reached from `P`, or from a row of `R`, through fixed groups only;
- `roots`: single-cell reads of every other non-repeatable root and of the groups reached from one through fixed groups only;
- `groups`: `GroupFilled` and `GroupNotFilled` of a non-repeatable root, the computation's own included, or of a group reached from one through fixed groups only.

A model holding nested repetition, or a computation reading a repeatable group other than its target's own row, a star, a count, an aggregate or a group-list quantifier, stays refused. Each generated rule answers as an authored rule over its target and the cells and groups it reads, as `test-data-v80` already answers a computation in `P`; nothing about the partial account itself changes. Only a partial call `test-data-v80` refuses changes. A model also holding a computation `test-data-v80`'s partial profile refuses for another reason stays outside this batch. Every call `test-data-v80` answers, and every other model, keeps its `test-data-v80` answer or refusal, apart from `changed`'s places and listed interpreter corrections.

At `test-data-v80` the [FC10b corpus screen](../sources/inbound-test-data-generator.md#src-fc10b-corpus-screen)'s partial calls over these models refuse under `partialOutsideFragment` with `computation` and the first refused computation's path, while each model's full call reaches search, measured at zero budget on 2026-12-11 at the `test-data-v80` landing `647a90677f15a4e1cb8bf427bb5f31c30e106f13`. Four of them, models relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at, each screen call naming the field given:

| Capture | Model | Field | `test-data-v80` partial refusal | Reading at `test-data-v81` |
|---|---|---|---|---|
| `fc1b-table-self-group-2026-11-17` | `QSelfFlat` | `/Dst/Z` | `computation /Dst/EComp` | another root's field, `GroupFilled` of another root's fixed group and of the own root, a target written twice; answers |
| `fc1b-index-layouts-2026-11-15` | `LayCompRead` | `/Probe/A` | `computation /Probe/CComp` | a target in a fixed group below the root; answers |
| `fc3c-beside-computations-2026-12-04` | `BInner` | `/P/A` | `computation /P/F/N/cC` | a target two fixed levels below the root; answers |
| `fc1b-keyed-tables-2026-12-04` | `LDepthFix` | `/Q/U[*]/W` | `computation /Q/U/F/N/CComp` | a target two fixed levels below a row; answers |

The work builds on the newest profile the requests before it land, at least `test-data-v80`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which model is admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A computation's generated rule under a partial call | [spec/09 §1](../../spec/09-computations.md#1-the-ground-rules), [spec/10 §5.3](../../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set) and [§5.6](../../spec/10-validation-and-polarity.md#56-group-presence-and-group-counts) and the section's `reading`, [SPEC-2026-12-11-06](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-11-06) | [`PartialComputedReachLocks`](../../A12Kernel/Reference/Dm/PartialComputedReachLocks.lean) |
| Two computations of one target | [spec/09 §5.3](../../spec/09-computations.md#53-selection-across-alternatives-and-declarations), the same ledger entry | the same |
| Separating controls | the [computed reach checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-computed-reach) | the lock |

In short, where the pointers decide:
- A target below fixed groups is covered by its own path or by any group above it, and decides only beside every cell its holding alternatives read (`RFix` `badC-ca`, `badC-na`, `badE-fa`; silent under `badC-c` and `badC-fa`); in a row, per row, the row's fixed group covering it too (`RRowFix` `bad1-c1a1`, `bad1-h1a1`, silent under `bad1-c1a2`).
- `GroupFilled` is decided true once one covered field of the group is filled (`RGRoot` `eBad-ey`, `RGOwn` `t2Bad-t2`) and decides nothing while none of the group's fields is covered (`RGRoot` `e3Bad-e3`); with no holding alternative nothing is checked (`RGOwn` `xOff`).
- Another root's cells read as the computation's own root's do (`RGRoot` `e2Bad-e2y`, `e4Bad-e4w`).
- Two computations of one target keep one generated rule each, under their own code and in either order (`RTwice`, `RTwiceRev` `on-y`). `test-data-v80` already admits them under a partial call, so this item asks only that the interpreter and the encoder agree; a correction either needs is listed as `unchanged` states.
- Measured: only the controls' shapes, as the contract's `measured` states; `GroupNotFilled`, which no control reads, and deeper fixed levels are assumed alike, **unverified**; that an uncovered group is never decided false rests on spec/10 §5.6, the controls separating only that it is never decided true.

## Responsibilities

- **a12-dmkits** admits and encodes the models the contract's `admitted` describes, under spec/09 §1 and spec/10 §5.3 and §5.6; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call `test-data-v80` refuses over a model whose full call `test-data-v80` admits and that `admitted` describes is unblocked: it answers as `test-data-v80`'s admission check gives when run in its existing order with the model's admitted computations no longer refused: an answer, or the first refusal later in that order, feature and detail included, as the contract's `unblocked` states. Every other call keeps its `test-data-v80` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v81` replaces `test-data-v80`, which retires, and `test-data-v81-with-smt2` replaces `test-data-v80-with-smt2`. Should another request take either number first, this batch takes the next free numbers and every `test-data-v80` here reads the profile it builds on, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v81`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call `test-data-v80` refuses over a model `admitted` describes whose full call `test-data-v80` admits, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v80` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter or encoder correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, rescreens the corpus at the landing, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Controls are named relative to `evidence/kernel-31.3.1/captures/fc10b-computed-reach-2026-12-11/`; the checkpoint's `models` give each. Every message is of severity `ERROR`, and the forcing controls require every cell their computation reads, so a required cell's `mandatoryField` rejects a document leaving it empty under a set covering it:

| Model | Computation | Forbidding rules, each reporting on the target |
|---|---|---|
| `FFix` | `N/C := [A] + 1`, `C` in the fixed `N` below `P`, beside `RFix`'s `D` and `E` | `FieldFilled(N/C) And [N/C] == [A] + 1` |
| `FGrp` | `E3 := 1` when `GroupFilled(/Q/S)`, `S` fixed in a second root `Q` holding a required `W` | `FieldFilled(E3) And [E3] == 1` |
| `FTwice` | `Y := 3` when `[A] > 0` by `YGuarded`, then `Y := 2` by `YPlain` | `FieldFilled(Y) And [Y] == 2` |

Relevant sets, in `--relevant`'s spelling, every field written by its path: `FFix` `c` `/P/N/C`, `a` `/P/A`, `ca` both, `na` `/P/N` and `/P/A`; `FGrp` `e3` `/P/E3`, `w` `/Q/S/W`, `e3s` `/P/E3` and `/Q/S`, `e3w` `/P/E3` and `/Q/S/W`, `both` `/P` and `/Q`; `FTwice` `y` `/P/Y`, `a` `/P/A`, `ya` both; and for `FFix` and `FTwice` `root`, `/P`, for `FGrp` `root`, `/P` alone. The capture's requests name each set in the probe's spelling, an omitted `reps` wildcarding every part.

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z` and default bounds, `model generate-test-data` under both acceptance relations with each set, 30 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `FFix` | `c`, `a` | `ca`, `na`, `root` |
   | `FGrp` | `e3`, `w`, `root` | `e3s`, `e3w`, `both` |
   | `FTwice` | `a` | `y`, `ya`, `root` |

   Each `verifiedSat` answer follows from the capture's rows, some listed document accepted under that set. Each `solverReportedUnsatWithinBounds` answer is derived by hand over the whole searched domain from measured behaviour: under that set the target and every cell and group the deciding alternatives read are covered and required, so a document either leaves a required cell empty, matches its computed value and draws a forbidding rule, or mismatches and draws a generated rule; `FGrp`'s `e3w` and `FTwice`'s `y` reach this as follows. Under `FGrp`'s `e3w` the required `W` makes `GroupFilled(/Q/S)` true; under `FTwice`'s `y` `YPlain` decides `Y` over its target alone, so `Y` at `3` draws it whatever `A` holds and `Y` at `2` draws the forbidding rule; every listed document is rejected under each such set.

   An answer other than gate 1's is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set's request spelling, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`).
3. **Interpreter agreement.** The interpreter's `validateFull` and `validatePart` agree with the checkpoint's 295 rows, each row's messages with their pointers, the generated findings included; `test-data-v80`'s gate 3 still passes at the landing revision.
4. **Seeded mutations.** One mutant at each named seam, planted in the layer its bullet names and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: the newly admitted computations still refused: killed by every `FFix` and `FGrp` call.
   - Encoding: a target below a fixed group covered only by its own path: killed by `FFix` under `na`.
   - Encoding: `GroupFilled` decided only where the group itself or an enclosing group is covered: killed by `FGrp` under `e3w`.
   - Encoding: two computations of one target merged into one generated rule following the first-selected table: killed by `FTwice` under `y`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names a test of each in the layer given:
   - Encoding: `GroupFilled` decided from the document while none of the group's fields is covered, judged by gate 3's `RGRoot` `e3Bad-e3` and `RGOwn` `t1Bad-t1`, where the filled group would make the mutant fire;
   - Encoding: another root's cell read as covered by the computation's own root, judged by gate 3's `RGRoot` rows under `root`: `eBad-root`, `e2Bad-root` and `e4Bad-root`;
   - Encoding: a row target's fixed group read at another row, judged by gate 3's `RRowFix` rows under `c1a2`;
   - Admission: an admitted model the controls do not measure, each with the mutant refusing it: the four screen calls the request names;
   - Admission: models `admitted` does not describe, each keeping its `test-data-v80` refusal byte for byte, the handback naming the layer that writes it: a computation reading a repeatable group other than its target's row, one holding `AtLeastOneGroupFilled`, and a target below a second repeatable level.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter or encoder correction changes, with its correction;
- the four screen calls the request names, each with its `test-data-v81` answer or refusal;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Prediction

This repository's acceptance rescreens the FC10b corpus screen at the landing. Its scratch inventory of the `test-data-v80` refusals predicts that 38 calls, over 38 base models refused only by computations `admitted` describes, answer, none drawing a later refusal; a discrepancy is judged against the contract, not this prediction, which rests on a reference reader this repository does not retain. The 38 calls, by capture:

- `kernel-31.3.1/fc1b-index-inner-2026-11-15`: `LayDeclKey`, `LayDeclRead`, `LayNestCompKey`, `LayNestCompRead`, `LayNestDeclKey`, `LayNestDeclRead`
- `kernel-31.3.1/fc1b-index-layouts-2026-11-15`: `LayCompKey`, `LayCompRead`
- `kernel-31.3.1/fc1b-keyed-tables-2026-12-04`: `LDepthFix`
- `kernel-31.3.1/fc1b-table-admission-2026-11-15`: `GateGroup`
- `kernel-31.3.1/fc1b-table-containing-2026-11-17`: `QElse`, `QElse2`, `QElse2E`, `QElse2E3`, `QElse3`, `QElseE`, `QSplit`, `QSplitX`
- `kernel-31.3.1/fc1b-table-self-group-2026-11-17`: `QOrderKahn`, `QOrderPass`, `QSelfAuxCY`, `QSelfAuxYC`, `QSelfBCY`, `QSelfBYC`, `QSelfCY`, `QSelfDeep`, `QSelfDeepRule`, `QSelfFlat`, `QSelfOkC`, `QSelfOkCY`, `QSelfOkE`, `QSelfOkE5`, `QSelfOkYC`, `QSelfYC`
- `kernel-31.3.1/fc3c-beside-computations-2026-12-04`: `BDate`, `BDepth`, `BInner`, `BSpelled`

## Excluded

- The contract section's `refused` list.
- FC10b's later batches: `rows`, nested computations and `test-data-v62`'s Time components.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
