# FC10b partial keyed reads in rules declared or reporting outside the root in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed placements` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), the third of the `keyed widenings` batches, drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v77`, FC10b `keyed fixed rows`' exit, and its exit profile is `test-data-v78`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose keyed reads lie in a rule declared or reporting outside its root, under the profile `test-data-v78` that [FC10b partial keyed reads in rules declared or reporting outside the root](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed-placements) defines; the contract section's `admitted` decides the model. Three placements are new:

- `up`: a rule declared in a group of the root's region, the root and every non-repeatable group all of whose ancestors up to it are non-repeatable, or in a nominated group whose parent lies there, reporting on a field of the region;
- `selected`: a rule reporting on a field of a nominated group whose only reads are keyed reads of that field, firing at the selected instance, now over a fixed nominated group, over a repeatable nomination below a fixed group, or declared in a fixed group; declared in `P` over a repeatable group directly below `P` it is [FC10b keyed rows](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed-rows)' `once`, which `test-data-v77` already answers (`PSelR`);
- `group target`: a rule whose error entity is a group, which a partial call reports nothing for.

`KR1` and `KR3` refuse at `test-data-v77` from the remaining-validation layer's partial fallback, `partialOutsideFragment` without a detail, which admits their full calls' group-target reads; under `test-data-v78` a group target at `admitted`'s `group target` placement is admitted in that partial call, a model holding another keyed rule `test-data-v77` admits only through that layer staying outside `admitted`, as the contract states; each model's only keyed rule, `RGF` or `TGF`, is such a group target.

The nominations, positions and keys stay those `test-data-v77` admits in a rule declared in the root and reporting on a root field. Only a partial call `test-data-v77` refuses changes: every keyed read of an admitted model lies in a rule at these placements, a model also holding one elsewhere, such as a keyed rows rule declared in a repeatable group, or a root rule failing `up`, such as a keyed leaves rule reading an iterated row's field or a join keyed by a repeatable row's field, staying outside this batch, none of the 30 calls being such a mix. Every call `test-data-v77` answers, and every other model, keeps its `test-data-v77` answer or refusal, apart from `changed`'s places and listed interpreter corrections.

At `test-data-v77` 30 partial calls of FC10b's corpus screen refuse for these placements while each model's full call reaches search, measured at zero budget on 2026-12-11 at the `test-data-v77` landing `e6e8b3cc00ecc56a593481f5e46aa71ced1d25c3` and recorded in the [upward checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-placements-upward)'s `q2`; each `GU` model's `-without-J` variant, lacking the chain's rule, reaches search. Each screen call names one field of the model, given in the table; models are relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at:

| Capture | Models | Field | `test-data-v77` partial refusal |
|---|---|---|---|
| `fc3c-keyed-depth-2026-12-02` | the 18 models `KDDInC`, `KDDInG`, `KDDInGU`, `KDFInC`, `KDFInG`, `KDFInGU`, `KDRInC`, `KDRInG` and `KDRInGU`, each `GU` model with its three `-without-Cn`, `-without-PinN` and `-without-ZOff` variants | `/P/Z` | `indexRoles` |
| `fc3c-keyed-force-2026-11-19` | `KForce`, `KForceG`, `KForceGGoal`, `KForceGGoalNoZ`, `KForceGoal`, `KForceGoalNoZ` | `/P/Z` | `partialOutsideFragment`, `field /P/N/K` |
| `fc3c-keyed-loci-2026-11-19` | `KFF`; `KM` | `/P/Z`; `/P/Q` | `partialOutsideFragment`, `field /P/R/K`; `rule /P/M/MSel` |
| `fc3c-keyed-nonrep-2026-11-19` | `KR1`, `KR3`; `NKey`, `NKeyG` | `/P/Q` | `partialOutsideFragment` without a detail; with `field /P/N/K` |

The work builds on the newest profile the requests before it land, at least `test-data-v77`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which model is admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `region`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A keyed read in each placement under a partial call | [spec/10 §5.2 and §5.5](../../spec/10-validation-and-polarity.md#5-full-vs-partial-validation) and the section's `reading` | [`PartialKeyedPlacementLocks`](../../A12Kernel/Reference/Dm/PartialKeyedPlacementLocks.lean), [`PartialKeyedPlacementUpLocks`](../../A12Kernel/Reference/Dm/PartialKeyedPlacementUpLocks.lean) |
| A selected miss's pointer at a fixed group's unresolved instance | [spec/08 §4.3](../../spec/08-paths-and-references.md#43-selected-references-in-validation-messages), [SPEC-2026-12-11-02](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-11-02) | `PartialKeyedPlacementUpLocks` |
| A group-target rule reading a key: full firing, partial silence | [spec/07 §1.4](../../spec/07-repetition-and-iteration.md#14-the-reference-set), spec/10 §5.2 item 3, [SPEC-2026-12-11-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-11-01) | `PartialKeyedPlacementLocks` |
| Separating controls | the [first](../sources/fc10b-partial-probes.md#src-fc10b-keyed-placements-forcing) and [upward](../sources/fc10b-partial-probes.md#src-fc10b-keyed-placements-upward) keyed placements checkpoints | both locks |

In short, where the pointers decide:
- `up`: the rule runs once and reads its keys as a root rule does; a miss of a fixed nomination needs a wildcard at that group's own segment (`PUpF`, `PRootFix`).
- `selected`: the rule fires at the selected row, a match decided once that row's key and the error field there are covered (`PSelM` `kx2`, not `k1x2`), a miss only under wildcards, firing at the `-5` instance of a repeatable or fixed group (`PSelM`, `PSelN`).
- `group target`: silent under every set (`PRootFixG`).
- Measured: only the controls' shapes, as the contract's `measured` states; the corpus's field keys, comparisons, deeper chains and keyed group presences are assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes the models the contract's `admitted` describes, under spec/10 §5.2 to §5.6, spec/08 §4.3, spec/07 §1.4 and spec/03 B.4; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call `test-data-v77` refuses over a model whose full call `test-data-v77` admits and that `admitted` describes is unblocked: it answers as `test-data-v77`'s admission check gives when run in its existing order with the model's index nominations and its admitted keyed reads no longer refused: an answer, or the first refusal later in that order, feature and detail included, as the contract's `unblocked` states. Every other call keeps its `test-data-v77` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v78` replaces `test-data-v77`, which retires, and `test-data-v78-with-smt2` replaces `test-data-v77-with-smt2`. Should another request take either number first, this batch takes the next free numbers and every `test-data-v77` here reads the profile it builds on, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v78`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call `test-data-v77` refuses over a model `admitted` describes whose full call `test-data-v77` admits, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v77` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it, such as a message pointer on a miss of a field in a fixed nomination, among them FC10b keyed rows' `fixed` rule declared in the nominated group, should a12-dmkits' interpreter write it without `-5` today; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Controls are named relative to `evidence/kernel-31.3.1/captures/fc10b-keyed-placements-forcing-2026-12-11/` (`PChainA`, `PRootFix`) and `evidence/kernel-31.3.1/captures/fc10b-keyed-placements-upward-2026-12-11/` (`PUpR`, `PUpF`, `PSelM`, `PSelN`), with `KForceG` from `evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/`; the two checkpoints' `models` give each. Every key is a String, every keyed read by the literal `"a"`, every repeatable group of capacity two, and every message of severity `ERROR`:

| Model | Shape | Rule under test |
|---|---|---|
| `PUpR` | a chain `/P/C/R`, `C` fixed, `R` keyed by `K` holding a Number `N`; a root `Z` | `/P/C/R/J` in `R` on `../../../Z`: `FieldFilled(/P/Z)` with a tautology over `/P/C/R/N For "a"` |
| `PUpF` | the same with a fixed `F` keyed by `K` in place of `R` | `/P/C/F/J` in `F` on `Z`, over `/P/C/F/N For "a"` |
| `PSelM` | `/P/R` keyed by `K` holding a Number `X`, beside a fixed `/P/M` | `/P/M/J` in `M` on `../../R/X`: a tautology over `/P/R/X For "a"` alone |
| `PSelN` | the same with a fixed `/P/N` | `/P/J` in `P` on `../N/X`, over `/P/N/X For "a"` |
| `PRootFix` | a fixed `/P/N` keyed by `K` beside `W` and a Number `M` | `/P/R` in `P` on `../N/W`: `FieldFilled(/P/N/W)` with a tautology over `/P/N/M For "a"` |
| `PChainA` | a chain `/P/A/G`, `A` fixed holding `Y`, `G` keyed by `K` holding a Number `N` | `/P/A/R` in `A` on `../Y`, over `/P/A/G/N For "a"` |
| `KForceG` | a fixed `/P/N` keyed by `K` beside a Number `V`; a root `Z` | `/P/KSel` in `P` on the group `../N`: `GroupNotFilled(/P/N For "a")` |

Relevant sets are written in `--relevant`'s spelling, `[0]` naming every repetition and `[1]` or `[2]` one row; every set but `KForceG`'s holds `/P/V`, beside `ReqV`:

| Model | Name | Set beside `/P/V` |
|---|---|---|
| `PUpR` | `z`, `zk`, `zkn`, `zkn1`, `kn` | `/P/Z`; beside `/P/C/R[0]/K`; beside that and `/P/C/R[0]/N`; `/P/Z` beside `/P/C/R[1]/K`, `/P/C/R[1]/N`; `/P/C/R[0]/K`, `/P/C/R[0]/N` without `/P/Z` |
| `PUpF` | `zk`, `zn`, `zkn`, `kn` | `/P/Z` beside `/P/C/F/K`; beside `/P/C/F/N`; beside both; both without `/P/Z` |
| `PSelM` | `x`, `k`, `kx`, `kx2`, `k1x2` | `/P/R[0]/X`; `/P/R[0]/K`; both; `/P/R[2]/K`, `/P/R[2]/X`; `/P/R[1]/K`, `/P/R[2]/X` |
| `PSelN` | `x`, `k`, `kx` | `/P/N/X`; `/P/N/K`; both |
| `PRootFix` | `w`, `wk`, `wkm` | `/P/N/W`; beside `/P/N/K`; beside that and `/P/N/M` |
| `PChainA` | `y`, `yk`, `ykn` | `/P/A/Y`; beside `/P/A/G[0]/K`; beside that and `/P/A/G[0]/N` |
| `KForceG` | `all` | `/P/Z`, `/P/N/K`, `/P/N/V` |

The capture's requests name each set in the probe's spelling, a `reps` entry giving one coordinate per path part, `0` every instance and `n ≥ 1` one, an omitted `reps` wildcarding every part; `--relevant` writes every non-repeatable segment as a wildcard, so a gate-1 set naming a row covers that row under every fixed segment, where the capture's set names the root and fixed segments concretely. Gate 2 writes each gate-1 set in the probe's spelling with `0` at every segment `--relevant` wildcards; `KForceG` has no partial capture, and gate 2 replays its witnesses only if gate 1 returns one.

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z` and default bounds, `model detect-dead-rules --rule <path> --relevant` with each set, 24 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `PUpR` | `zkn`, `zkn1` | `z`, `zk`, `kn` |
   | `PUpF` | `zkn` | `zk`, `zn`, `kn` |
   | `PSelM` | `kx`, `kx2` | `x`, `k`, `k1x2` |
   | `PSelN` | `kx` | `x`, `k` |
   | `PRootFix` | `wkm` | `w`, `wk` |
   | `PChainA` | `ykn` | `y`, `yk` |
   | `KForceG` | — | `all` |

   Each `verifiedSat` answer follows from the captures' rows, some listed document firing the rule under that set or under its spelling with the root and fixed segments concrete, which covers less. Over the whole searched domain the `solverReportedUnsatWithinBounds` answers are derived by hand from measured behaviour: a rule fires only where its error gate passes and its keyed read is decided, and under each such set either the error field is uncovered and the condition reads it (`kn`), or the read is never decided: the target is uncovered (`z`, `zk`, `k`, `w`, `wk`, `y`, `yk`), the key is uncovered (`zn`, `x`), or the selected row's key and target are never both covered and no wildcard covers a miss (`k1x2`); a group-target rule reports nothing (`all`).

   For `PUpR` with `zkn`, and `PSelM` and `PSelN` each with `kx`, one Q2 call, `model generate-test-data` under its default acceptance relation, reports its answer, with no expected answer; gate 2 checks each witness.

   An answer other than gate 1's is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every Q1 witness gate 1 returns fires its rule under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set written as the paragraph above gate 1 states, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each Q2 witness is accepted by the model it answers under both.
3. **Interpreter agreement.** The interpreter's `validateFull` and `validatePart` agree with both checkpoints' 494 rows, each row's messages with their pointers, the generated findings included; `test-data-v77`'s gate 3 still passes at the landing revision.
4. **Seeded mutations.** One mutant at each named seam, planted in the layer its bullet names and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: the placements still refused: killed by each `verifiedSat` call.
   - Encoding: a keyed read decided from its key without its target covered: killed by `PUpR` and `PUpF` under `zk`.
   - Encoding: a `selected` rule gated at `R`'s first row rather than at any row, as spec/10 §5.2 item 4 states: killed by `PSelM` under `kx2`, then `solverReportedUnsatWithinBounds`.
   - Encoding: a `selected` match decided from one row's key beside another row's error field: killed by `PSelM` under `k1x2`.
   - Encoding: a group-target rule fired under a partial call: killed by `KForceG` under `all`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names a test of each in the layer given:
   - Encoding: an `up` rule's error gate dropped, over a variant of `PUpR` whose `J` is `FieldFilled(/P/Z) Or` the tautology, which passes `dmtool model check` and is expected silent under `kn` by the gate alone, **unverified**, as the contract's `gate` states, since every control reads its error field in its condition;
   - Encoding: a fixed nomination's miss decided under a concrete coordinate at its segment, run below admission since `--relevant` writes none, with `PUpF`'s and `PSelN`'s `zknc`, `zfc`, `kxc` and `gc` rows deciding;
   - Interpreter: a `selected` miss of a fixed group reported at the plain pointer rather than the `-5` instance, with `PSelN`'s `b-kx` row deciding;
   - Admission: an admitted model the controls do not measure, each with the mutant refusing it: `KM` refusing its field key, `KFF` its second nomination, and `KDDInG` its chain two fixed groups deep;
   - Admission: models `admitted` does not describe, or whose full call `test-data-v77` refuses, each keeping its `test-data-v77` refusal byte for byte, the handback naming the layer that writes it: `PChainG` and `PFixRep` as measured, `PRootFixG`, which `admitted` describes, under `indexRoles` from its full call, and `PSelN` with `FieldFilled(/P/N/X) And` prefixed to `J`'s condition, an unkeyed read of the selected field, which passes `dmtool model check` and whose full call reaches search while its partial call refuses with `field /P/N/K` at `test-data-v77`, as the upward checkpoint's `q2` records.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- the 30 screen calls the request names, each with its `test-data-v78` answer or refusal;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list.
- FC10b's later batches: `keyed temporal`, `rows` and `computed`.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
