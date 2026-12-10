# FC10b partial keyed reads in rules of a repeatable or fixed group in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed rows` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), the second of the `iterated` family, drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v74`, FC10b `keyed leaves`' exit, and its exit profile is `test-data-v75`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose keyed read stands in a rule declared in a repeatable group, in `P` reporting on such a group's field, or in a fixed group, under the profile `test-data-v75` that [FC10b partial keyed reads in rules of a repeatable or fixed group](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed-rows) defines. The full call admits these rules since [FC3c keyed reads](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-reads); this batch admits them under a partial call for the positions and calls a root rule already admits, not a rule placement, nomination or key a later keyed widening adds, nor a keyed read in a filter, which the full call refuses.

At `test-data-v70` each control's partial call refuses under `partialOutsideFragment` with the detail `rule <R's path>`, but `QLen`'s, under `indexRoles` with no detail, while its full call is admitted ([keyed-row forcing](../sources/fc10b-partial-probes.md#src-fc10b-keyed-rows-forcing)'s `q2`); the requests `test-data-v71` to `test-data-v74` leave every one in place, `QLen`'s `indexRoles` included, since `test-data-v74` admits its `Length` call only in a root rule.

The work builds on the newest profile the requests before it land, at least `test-data-v74`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, in which model, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| Which rows a rule runs at under a partial call | [spec/10 §5.2](../../spec/10-validation-and-polarity.md#52-which-rules-run-and-where) item 4 and the section's `reading` | [`PartialKeyedRowLocks`](../../A12Kernel/Reference/Dm/PartialKeyedRowLocks.lean) |
| A keyed read under a partial call | [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row), FC10b `keyed`, `kinds` and keyed leaves | [`PartialKeyedKindLocks`](../../A12Kernel/Reference/Dm/PartialKeyedKindLocks.lean), [`PartialKeyedLeafLocks`](../../A12Kernel/Reference/Dm/PartialKeyedLeafLocks.lean) |
| Separating controls | the [keyed-row forcing](../sources/fc10b-partial-probes.md#src-fc10b-keyed-rows-forcing) checkpoint | `PartialKeyedRowLocks` |

In short, the pointers deciding where this is shorter:
- A rule iterating a repeatable group runs at each row the error-field selector of spec/10 §5.2 item 4 admits, a single pattern naming one row's error field admitting that row alone, and is decided there where its row's reads and its keyed reads are (`QLit`, `QRoot`); declared in `P` and reporting on the group's field it runs alike (`QRoot`).
- A keyed read is decided at each row as in a root rule: a match once the selected row's key and target are covered, a miss only under wildcards of the key column and the target, or the group (`QLit`, `QLen`); a keyed group's presence on a match from the key column alone (`QGrp`).
- A key read from the iterated row is decided at that row only where its cell is covered (`QFld`).
- A rule in the keyed group reads the selected row as elsewhere, a covered row deciding a match it holds and never a miss (`QSelf`).
- A rule whose references are only keyed reads with literal or root-field keys and fields of `P` runs once under §5.2 item 4's gate, which it passes when its error field is relevant at any row, and with its error field a field of the keyed group reports at the selected row or, on a miss, at the unresolved row (`QOnce`); a rule in a fixed group runs once, gated by its error field (`QFix`).
- Measured: only the eight controls' shapes, as the contract's `measured` states; every other admitted read is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes each read the contract's `admitted` lists, in a rule `test-data-v74` would admit under a partial call but for its placement, under spec/10 §5.2 to §5.6; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call is newly admitted exactly when its model's full call is admitted, its keyed reads stand at the placements `admitted` lists or `test-data-v74` admits, each with a nomination, a key and at a rule placement `test-data-v39`'s full call admits for the same read and in a position or call `test-data-v74` admits in a root rule, a relatively spelled path read as its absolute spelling, and the rest is admitted by the profiles the contract's `profile` names. A partial call `test-data-v74` refuses only for such a read answers where no later check refuses it, and otherwise draws the first later refusal with its current detail; a refusal the admitting layer writes without a detail stays without one. Every other call keeps its `test-data-v74` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v75` replaces `test-data-v74`, which retires, and `test-data-v75-with-smt2` replaces `test-data-v74-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v75`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call newly admitted, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v74` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture. The capture changes no spec clause, so no ledger entry rides with it.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/fc10b-keyed-rows-forcing-2026-12-10/` at the a12-kernel-lean revision the request is sent at. Each has a root `P` holding a String `V`, `Rows` of capacity two keyed by a String `K` and holding a Number `N` and a String `S`, and `L` of capacity two, not indexed, holding a String `C` and a String `X` required (`absoluteOrRelativeToNextRepAncestor`); `QFix` also holds a fixed `Fx` with a String `Y`. `ReqV` asks `V` filled. One rule `R` conjoins a positive read of its error field, or of `V` in `QOnce`, with a tautology over one keyed read of `Rows`, as the [checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-rows-forcing)'s `models` lists, so `R` fires at a row wherever both are decided and the first holds:

| Model | `R` declared in, reporting on | Keyed read |
|---|---|---|
| `QLit`, `QGrp`, `QLen`, `QFld` | `/P/L/R`, `L`'s `X` | `/P/Rows/N For "a"`; `GroupFilled(/P/Rows For "a")`; `Length(/P/Rows/S For "a")`; `/P/Rows/N For C` |
| `QRoot` | `/P/R`, `L`'s `X` | `/P/Rows/N For "a"` |
| `QSelf`, `QOnce` | `/P/Rows/R`, `S`; `/P/Rows/R`, `N`, reading only `V` beside the keyed read | `/P/Rows/N For "a"` |
| `QFix` | `/P/Fx/R`, `Y` | `/P/Rows/N For "a"` |

Relevant sets are written in `--relevant`'s spelling, `[0]` naming every repetition and `[1]`, `[2]` one row. Each holds `/P/V` beside:

| Name | Set beside `/P/V` |
|---|---|
| `v`, `vkn`, `vn` | nothing; `/P/Rows[0]/K`, `/P/Rows[0]/N`; `/P/Rows[0]/N` |
| `x1`, `x` | `/P/L[1]/X`; `/P/L[0]/X` |
| `x1k`, `x1kn`, `xkn` | `x1` beside `/P/Rows[0]/K`; `x1` beside `vkn`'s two; `x` beside them |
| `x1c1kn`, `xckn` | `/P/L[1]/X`, `/P/L[1]/C` beside `vkn`'s two; `/P/L[0]/X`, `/P/L[0]/C` beside them |
| `x1ks`, `xks` | `x1` and `x`, each beside `/P/Rows[0]/K`, `/P/Rows[0]/S` |
| `s1`, `s`, `s1kn`, `skn` | `/P/Rows[1]/S`; `/P/Rows[0]/S`; each beside `vkn`'s two |
| `k1n1`, `k2n2` | `/P/Rows[1]/K`, `/P/Rows[1]/N`; `/P/Rows[2]/K`, `/P/Rows[2]/N` |
| `r1`, `r12` | `/P/Rows[1]`; `/P/Rows[1]`, `/P/Rows[2]` |
| `y`, `yk`, `ykn` | `/P/Fx/Y`; beside `/P/Rows[0]/K`; beside `vkn`'s two |
| `g` | `/P/L[0]` and `/P/Rows[0]`, `/P/Rows[0]` alone for `QSelf` and `QOnce`, `/P/Fx` and `/P/Rows[0]` for `QFix` |

The capture's requests name each model's sets in the probe's spelling, which reads an entry without `reps` as every repetition and names the root `1`; gate 2 copies them verbatim.

1. **Controls.** For each model, at the clock `2026-11-14T23:30:00.700Z` and default bounds, `model detect-dead-rules --rule <R's path> --relevant` with each of its sets, 70 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `QLit`, `QRoot` | `x1kn`, `xkn`, `x1c1kn`, `xckn`, `g` | `v`, `vkn`, `x1`, `x`, `x1k` |
   | `QFld` | `x1c1kn`, `xckn`, `g` | `v`, `vkn`, `x1`, `x`, `x1k`, `x1kn`, `xkn` |
   | `QGrp` | `x1k`, `x1kn`, `xkn`, `x1c1kn`, `xckn`, `g` | `v`, `vkn`, `x1`, `x` |
   | `QLen` | `x1ks`, `xks`, `g` | `v`, `vkn`, `x1`, `x`, `x1k` |
   | `QSelf` | `s1kn`, `skn`, `r1`, `r12`, `g` | `v`, `vkn`, `s1`, `s` |
   | `QOnce` | `vkn`, `k1n1`, `k2n2`, `r1`, `g` | `v`, `vn` |
   | `QFix` | `ykn`, `g` | `v`, `vkn`, `y`, `yk` |

   Each answer follows from the capture's rows: under each `verifiedSat` set some listed document fires `R`, and under each `solverReportedUnsatWithinBounds` set none does. Over the whole searched domain the second is derived by hand from measured behaviour: `R` fires at a row only where its error field passes §5.2's gate and its reads are decided, a read of an uncovered cell is UNKNOWN, and under each such set either the error cell is uncovered at every row, or the keyed read is never decided: neither the key column nor the target is covered (`v`, `x1`, `x`, `s1`, `s`, `y`), the key column is covered without the target or the group (`x1k`, `yk`), the target without the key column (`vn`), or the key read from the row is never covered (`QFld` under `x1kn`, `xkn`); the searched documents' covered keys are filled and unique under the generated checks, so a covered empty or duplicated key never arises.

   For each model, one Q2 call, `model generate-test-data` under its default acceptance relation with `g`, answers `verifiedSat` for `QLit`, `QGrp`, `QLen`, `QFld`, `QRoot` and `QFix`, a document without `L`, or for `QFix` with `Y` empty or `Fx` absent, derived and not captured, leaving `R` silent; and `solverReportedUnsatWithinBounds` for `QSelf` and `QOnce`, derived by hand: under `g` the call overrides the content gate at both `Rows` slots, so `QSelf`'s `R` fires at each whatever `Rows` holds, its covered keys filled and unique, as the capture's `none-g` row shows, and `QOnce`'s fires wherever `V` is filled, `ReqV` firing where it is empty. Beyond that Q2 separates nothing here, which is why gate 1 rests on Q1.

   An answer other than gate 1's is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every Q1 witness gate 1 returns fires `R` under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the capture request's `relevant` entries verbatim, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each of the six Q2 witnesses is accepted by the model it answers under both.
3. **Interpreter agreement.** On the capture's 478 rows, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes, error fields and multiplicity, the generated `mandatoryField` findings of `aLE` included.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: a newly admitted rule still refused: killed by each gate-1 call it refuses.
   - Encoding: a key read from the iterated row decided without its cell covered: killed by `QFld` under `xkn`, then `verifiedSat` or `replayRejected`.
   - Encoding: a keyed read in a rule iterating a repeatable group decided from the key column without its target covered: killed by `QLit` under `x1k`, then `verifiedSat` or `replayRejected`.
   - Encoding: a keyed group's presence on a match in such a rule decided only with its fields covered: killed by `QGrp` under `x1k`, then `solverReportedUnsatWithinBounds`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - a rule iterating a repeatable group fired, under one pattern naming one row's error field, at another row;
   - a rule in the keyed group reading its current row instead of the selected one, and `QOnce`'s rule run per row instead of once;
   - each admitted read the controls do not measure, including a root-field key in a rule declared in `P`, in a fixed group or in the keyed group, the other positions and calls of a root rule, a fixed keyed group, an empty field key and a relatively spelled path, which this batch reaches only from a rule declared in `P` reporting on a repeatable group's field;
   - each shape the contract's first two `refused` bullets name, with its `test-data-v74` refusal.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list: a keyed read in a rule of a group below a repeatable group or not directly below `P`, in a filter, or through a semantic index; a placement, nomination or key `test-data-v39`'s full call does not admit for the same rule, among them those later keyed widenings add; every construct FC10b `keyed leaves`' `refused` lists that `admitted` does not list.
- The later keyed widenings, FC10b's `keyed widenings` batch; multi-cell operands in repeatable-group rules, its `rows` batch; computations and nested repetition, its `computed` batch.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
