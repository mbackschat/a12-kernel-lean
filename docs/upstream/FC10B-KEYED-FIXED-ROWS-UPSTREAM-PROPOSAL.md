# FC10b partial keyed reads over fixed nominations with a repeatable ancestor in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed fixed rows` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), the second of the `keyed widenings` batches, drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v76`, FC10b `keyed nominations`' exit, and its exit profile is `test-data-v77`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose index nominations lie below one non-repeatable root `P` and include a fixed group with a repeatable ancestor, such as a nested pair's fixed group, a fixed-siblings pair or a fixed group nominating `./K` inside an unindexed repeatable group, under the profile `test-data-v77` that [FC10b partial keyed reads over fixed nominations with a repeatable ancestor](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed-fixed-rows) defines; the contract section's `admitted` decides the model.

Its keyed reads of a fixed nomination are the value and field presence reads [FC3c keyed reads of a fixed-siblings pair's groups](../MODEL-ANALYSIS-CONTRACT.md#fc3c-fixed-siblings) admits under the full call, keyed by a literal, from a rule in the pair's repeatable group; a group presence read of one stays refused. Every other model keeps its `test-data-v76` answer or refusal, apart from `changed`'s places and listed interpreter corrections.

At `test-data-v75` the partial calls of `NPair`, `NSib` and `NFixU` refuse under `partialOutsideFragment` with the detail `field <path>`, naming `/P/R/K`, `/P/U/F/FK` and `/P/U/N/K`, while each model's full call is admitted, measured at zero budget over every field of the model ([keyed-nomination checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing)'s `q2`); `test-data-v76` leaves these models unchanged. a12-dmkits' nomination check refuses a model's nominations together once one holds a repeatable ancestor, so the detail names the first nomination in declaration order, whichever it is.

The work builds on the newest profile the requests before it land, at least `test-data-v76`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which model is admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A keyed read of a fixed nomination and its generated check under a partial call | [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row), [spec/03 B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) and the section's `reading` | [`PartialKeyedNominationLocks`](../../A12Kernel/Reference/Dm/PartialKeyedNominationLocks.lean) |
| Separating controls | the [keyed-nomination checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing) | `PartialKeyedNominationLocks` |

In short, the pointers deciding where this is shorter:
- A read of `F` from a rule at row `u` of `U` is decided on a match once row `u`'s key and target are covered, and on a miss, an absent `F` included, under the same coverage with `F`'s segment wildcarded, row `u` concrete or not (`NSib`; `NSibC` for the concrete row); where the call reports `mandatoryField` at row `u`'s key, it stays silent.
- A fixed nomination's `mandatoryField` fires at an empty key in an instance only where that instance's key and a filled field of it are covered (`NFixU`, `NSib`, `NPair`); its separation across instances is **unverified**.
- Measured: only the four controls' shapes, as the contract's `measured` states; every other admitted read and nomination is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes the models the contract's `admitted` describes, under spec/10 §5.2 to §5.6, spec/07 §1.3 and spec/03 B.4; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call over a model whose full call `test-data-v76` admits and that `admitted` describes is unblocked: it answers as `test-data-v76`'s admission check gives when run in its existing order with the model's index nominations and its admitted keyed reads no longer refused: an answer, or the first refusal later in that order, feature and detail included, as the contract's `unblocked` states. Every other call keeps its `test-data-v76` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v77` replaces `test-data-v76`, which retires, and `test-data-v77-with-smt2` replaces `test-data-v76-with-smt2`. Should another request take either number first, this batch takes the next free numbers and every `test-data-v76` here reads the profile it builds on, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v77`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call over a model `admitted` describes whose full call `test-data-v76` admits, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v76` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/` and `evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/` at the a12-kernel-lean revision the request is sent at; the [checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing)'s `models` gives each. Every key is a String, every keyed read by the literal `"a"`, every repeatable group of capacity two, and every message of severity `ERROR`:

| Model | Shape | Rules |
|---|---|---|
| `NSib` | an unindexed repeatable `/P/U` holding `X` and the fixed siblings `F` (`FK`, a Number `FN`) and `B` (`BK`, `BW`) | `R` in `U` on `X`: `FieldFilled(X)` with a tautology over `F/FN For "a"`; `ReqY` on `/P/Y` |
| `NPair` | a repeatable `/P/R` keyed by `K` beside `N`, holding a fixed `F` nominating `FK` beside `FW` | `J` in `P` on `Z`: `FieldFilled(Z)` with a tautology over `/P/R/N For "a"`; `ReqZ` on `Z` |
| `NFixU` | an unindexed repeatable `/P/U` holding a fixed `N` nominating `./K` beside `W` | `ReqV` on `/P/V` only |

Relevant sets are written in `--relevant`'s spelling, `[0]` naming every repetition and `[1]` or `[2]` one row:

| Model | Name | Set |
|---|---|---|
| `NSib` | `y`, `x1`, `x`, `x1k1`, `x1k1n1`, `x2k2n2`, `xkn`, `x1f1`, `b1`, `g` | `/P/Y` alone; beside `/P/U[1]/X`; beside `/P/U[0]/X`; `x1` beside `/P/U[1]/F/FK`; that beside `/P/U[1]/F/FN`; `/P/Y` beside `/P/U[2]/X`, `/P/U[2]/F/FK`, `/P/U[2]/F/FN`; `x` beside `/P/U[0]/F/FK`, `/P/U[0]/F/FN`; `x1` beside `/P/U[1]/F`; `/P/Y` beside `/P/U[1]/B/BK`, `/P/U[1]/B/BW`; beside `/P/U[0]` |
| `NPair` | `z`, `f`, `fw`, `zkn`, `g` | `/P/Z` alone; beside `/P/R[0]/F/FK`; beside it and `/P/R[0]/F/FW`; beside `/P/R[0]/K`, `/P/R[0]/N`; beside `/P/R[0]` |
| `NFixU` | `g` | `/P/V` beside `/P/U[0]` |

The capture's requests name each set in the probe's spelling, a `reps` entry giving each segment, `0` every instance and `1` one. `--relevant` writes every non-repeatable segment as a wildcard, so where the capture names `P`, `F` or `B` concretely, as in `NSib`'s `x1`, `x1k1`, `x1k1n1`, `x1f1` and `b1`, the gate-1 set is the wider one. A match the capture decides stays decided under it, and an UNSAT set's wider form follows the derivation below gate 1's table. `x2k2n2` has no `NSib` row; its answer is derived from the `match` and `miss` bullets, `NSibC`'s `f0-u2f0` and `ac-u2f0` rows, a match and a miss at row 2 with `F` wildcarded as `--relevant` writes it, firing alike in a model the full call refuses. Gate 2 writes each gate-1 set in the probe's spelling with `0` at every segment `--relevant` wildcards; gate 3 copies the capture's entries verbatim.

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z` and default bounds, `model detect-dead-rules --rule <path> --relevant` with each set, `/P/U/R` for `NSib` and `/P/J` for `NPair`, 15 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `NSib` | `x1k1n1`, `x2k2n2`, `xkn`, `x1f1`, `g` | `y`, `x1`, `x`, `x1k1`, `b1` |
   | `NPair` | `zkn`, `g` | `z`, `f`, `fw` |

   Each `verifiedSat` answer but `x2k2n2`'s follows from the capture's rows, some listed document firing the rule under that set. Over the whole searched domain the `solverReportedUnsatWithinBounds` answers are derived by hand from measured behaviour: the rule fires only where its error field passes §5.2's gate and its keyed read is decided, and under each such set either the error cell is uncovered (`y`, `b1`), or the read is never decided: neither the key nor the target is covered (`z`, `f`, `fw`, `x1`, `x`), or the key without the target (`x1k1`).

   For each of the three models, one Q2 call, `model generate-test-data` under its default acceptance relation with `g`, reports its answer, with no expected answer; gate 2 checks each witness.

   An answer other than gate 1's is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every Q1 witness gate 1 returns fires its rule under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set written as the paragraph above the table states, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each Q2 witness is accepted by the model it answers under both.
3. **Interpreter agreement.** `test-data-v76`'s gate 3, the interpreter on both captures' 200 rows, still passes at the landing revision.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: the fixed nominations still refused: killed by each gate-1 call.
   - Encoding: a read of `F` decided from its key without its target covered: killed by `NSib` under `x1k1`, then `replayRejected`, since every witness is replayed through `validatePart`.
   - Encoding: `F`'s cells and their coverage read at `U`'s first row whichever row the rule runs at: killed by `NSib` under `x2k2n2`, then `solverReportedUnsatWithinBounds`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names a test of each in the layer given:
   - Encoding: a miss below a concrete row of `U` left undecided, or decided only with that row wildcarded, run below admission since `NSibC` is refused, with `NSibC`'s `f0-u1f0` and `ac-u2f0` rows deciding;
   - Encoding: a fixed nomination's `mandatoryField` fired under its key alone, with `NFixU`'s `ke-k` and `NPair`'s `aFE-f` rows, silent, deciding;
   - Admission: an admitted model the controls do not measure: a read of `NSib`'s `B`, a fixed nomination deeper below its repeatable ancestor, and another key kind;
   - Admission: models `admitted` does not describe, each keeping its `test-data-v76` refusal byte for byte, the handback naming the layer that writes it: `NSibC`, refused under `indexRoles` by both calls as measured; `NSib` with a rule in `P` reporting on `../Y` under `FieldFilled(Y) And (FieldFilled(/P/U/F/FN For "a") Or FieldNotFilled(/P/U/F/FN For "a"))`; `NFixU` with `P` also nominating its own `V`; `NSib` with a Number computation in `U` computed as `F/FN For "a"`; and `NSib` with `GroupFilled(F For "a") Or GroupNotFilled(F For "a")` in place of `R`'s tautology. The full call refuses the `P`-rule and computation variants, under `indexRoles` or an earlier model check, as FC3c keyed reads of a fixed-siblings pair's groups' `refused` states; that it admits the `NFixU` and group presence variants is **unverified**, and where it refuses one, the test checks that refusal kept.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list.
- FC10b's later batches: `keyed placements`, `keyed temporal`, `rows` and `computed`.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
