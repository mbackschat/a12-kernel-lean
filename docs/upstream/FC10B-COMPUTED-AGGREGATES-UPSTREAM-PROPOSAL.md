# FC10b partial calls over computations aggregating a repeatable group or filtering one in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `computed aggregates` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v81`, FC10b `computed reach`'s exit, and its exit profile is `test-data-v82`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose computations aggregate a repeatable group or filter one, under the profile `test-data-v82` that [FC10b partial calls over computations aggregating a repeatable group or filtering one](../MODEL-ANALYSIS-CONTRACT.md#fc10b-computed-aggregates) defines; the contract section's `admitted` decides the model. `test-data-v81`'s partial profile admits computations reading single cells; authored rules in a non-repeatable root already read a leaf repeatable group directly below it under a partial call, and a filtered authored rule is already admitted and skipped. This batch gives computations the same two:

- `aggregates`: a computation declared in a non-repeatable root, its target a Number field directly in that root, reading one repeatable group of finite capacity directly below that root and holding no group through unfiltered `Sum`, `NumberOfFilledFields`, `FirstFilledValue`, `SumOfProducts` or `NumberOfFilledGroups` over Number fields, the operators an authored rule there already reads under a partial call; an unfiltered `SumOfTerms`, which authored rules do not yet read, stays refused;
- `filtered`: a computation holding `Having` in its operation or a precondition, the common precondition included, its target where `test-data-v81` admits one, whatever else it reads.

A model holding nested repetition, or a computation the contract's `refused` names, stays refused. An `aggregates` computation's generated rule reads each extent as an authored rule's operator reads it, through the same extent predicates; a `filtered` computation's generated rule is a filtered rule, skipped under every partial call while full validation checks it. Only a partial call `test-data-v81` refuses changes. Every call `test-data-v81` answers, and every other model, keeps its `test-data-v81` answer or refusal, apart from `changed`'s places and listed interpreter corrections.

At `test-data-v80` the [FC10b corpus screen](../sources/inbound-test-data-generator.md#src-fc10b-corpus-screen)'s partial calls over these models refuse under `partialOutsideFragment` with `computation` and the first refused computation's path, while each model's full call reaches search, measured at zero budget on 2026-12-11 at the `test-data-v80` landing `647a90677f15a4e1cb8bf427bb5f31c30e106f13`; `test-data-v81` is expected to keep these refusals, **unverified** until it lands. Five of them, models relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at, each screen call naming the field given:

| Capture | Model | Field | `test-data-v80` partial refusal | Predicted at `test-data-v82`, **unverified** |
|---|---|---|---|---|
| `fc7-operator-controls-2026-11-14` | `C_SOP` | `/P/T` | `computation /P/SopComp` | `SumOfProducts` over one group; answers |
| `self-validation-sum-shrink-2026-11-14` | `SvSum` | `/S/Rows[*]/V` | `computation /S/MixUComp` | `NumberOfFilledGroups` beside `Sum` over one group; answers |
| `fc2c-term-filter-2026-12-01` | `StarModern` | `/Shipment/Total` | `computation /Shipment/LoadedCount` | a filtered `Sum`; answers |
| `fc7-operator-controls-2026-11-14` | `C_GQ` | `/P/T` | `computation /P/GqComp` | filtered group-list quantifiers; answers |
| `first-filled-extrema-2026-11-20` | `FirstExtrema` | `/Round/Reference` | `computation /Round/HighComp` | a filtered `FirstFilledValue`; draws `rule /Round/MaxCheck` |

The work builds on the newest profile the requests before it land, at least `test-data-v81`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which model is admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| An aggregating computation's generated rule under a partial call | [spec/09 §1](../../spec/09-computations.md#1-the-ground-rules), [the operator reference](../../spec/14-operator-reference.md#partial-extent), [spec/10 §5.4](../../spec/10-validation-and-polarity.md#54-the-extent-of-a-multi-cell-operand) and [§5.6](../../spec/10-validation-and-polarity.md#56-group-presence-and-group-counts) and the section's `reading`, [SPEC-2026-12-11-07](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-11-07) | [`PartialComputedAggregateLocks`](../../A12Kernel/Reference/Dm/PartialComputedAggregateLocks.lean) |
| A filtered computation's generated rule | [spec/10 §5.2](../../spec/10-validation-and-polarity.md#52-which-rules-run-and-where), spec/09 §1, the same ledger entry | the same |
| Separating controls | the [computed aggregates checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-computed-aggregates) | the lock |

In short, where the pointers decide:
- `SumOfProducts` decides once every declared slot of both operands is covered, rows named concretely included, and not under one operand's wildcard (`AProd` `bad-t12`; silent under `bad-ta`); `NumberOfFilledGroups` once every field of the group is covered at every declared row, or the group is (`AGroups` `bad-t12`, `bad-tab`; silent under `bad-ta`).
- `NumberOfFilledFields` decides only under the field's or the group's wildcard (`ACount` `bad-ta`; silent under `bad-t12`).
- `FirstFilledValue` decides once every slot up to the first filled one is covered, covered empty slots scanned past (`AFirst` `bad-t1`, `aE-t12`), and not while an uncovered slot, an absent row included, is reached first (`aE-t1`, `FFirst` `none5-t1`).
- A computation holding `Having` is checked by full validation and never under a partial call (`AHave`, `ATermsH` `bad-root`, `FHave` `neg`).
- Measured: only the controls' shapes, as the contract's `measured` states; the rest of `admitted` is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes the models the contract's `admitted` describes, under spec/09 §1 and spec/10 §5.2, §5.4 and §5.6; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call `test-data-v81` refuses over a model whose full call `test-data-v81` admits and that `admitted` describes is unblocked: it answers as `test-data-v81`'s admission check gives when run in its existing order with the model's admitted computations no longer refused: an answer, or the first refusal later in that order, feature and detail included, as the contract's `unblocked` states. Every other call keeps its `test-data-v81` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v82` replaces `test-data-v81`, which retires, and `test-data-v82-with-smt2` replaces `test-data-v81-with-smt2`. Should another request take either number first, this batch takes the next free numbers and every `test-data-v81` here reads the profile it builds on, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v82`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call `test-data-v81` refuses over a model `admitted` describes whose full call `test-data-v81` admits, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v81` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter or encoder correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, rescreens the corpus at the landing, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Controls are named relative to `evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/`; the checkpoint's `models` give each. Every message is of severity `ERROR`. Each forcing control is a non-repeatable root `P` holding a required Number `T`, an optional Number `Z` and a repeatable `R` of capacity two holding required Numbers `A` and `B`, its computation `cT` writing `T`:

| Model | Computation | Forbidding rules |
|---|---|---|
| `FProd` | `T := SumOfProducts(R*/A, R*/B)` | `FieldFilled(T) And [T] == SumOfProducts(R*/A, R*/B)` on `T` |
| `FFirst` | `T := FirstFilledValue(R*/A)` | `FieldFilled(T) And [T] == FirstFilledValue(R*/A)` on `T` |
| `FCount` | `T := NumberOfFilledFields(R*/A)` | `FieldFilled(T) And [T] == NumberOfFilledFields(R*/A)` on `T` |
| `FHave` | `T := Sum(R*/A Having [R/B] > 5)` | `FieldFilled(T) And [T] >= 0` on `T`; `FieldFilled(A) And [A] < 0` on `A` |

Relevant sets, in `--relevant`'s spelling: `t1` `/P/T` and `/P/R[1]`; `t12` `/P/T`, `/P/R[1]` and `/P/R[2]`; `ta` `/P/T` and `/P/R[*]/A`; `tab` `/P/T`, `/P/R[*]/A` and `/P/R[*]/B`; `root` `/P`. The capture's requests name each set in the probe's spelling, an omitted `reps` wildcarding every part and a named row carrying the root's coordinate `1`; that the root's wildcard the CLI parses answers alike is **unverified**, and gate 2 measures it.

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z` and default bounds, `model generate-test-data` under both acceptance relations with each set, 40 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `FProd` | `t1`, `ta` | `t12`, `tab`, `root` |
   | `FFirst` | `t1` | `t12`, `ta`, `tab`, `root` |
   | `FCount` | `t1`, `t12` | `ta`, `tab`, `root` |
   | `FHave` | `t1`, `t12`, `ta`, `tab`, `root` | none |

   Each `verifiedSat` answer follows from the capture's rows, some listed document accepted under that set. Each `solverReportedUnsatWithinBounds` answer is derived by hand over the whole searched domain from measured behaviour: under that set `T` and every cell the operator's predicate needs are covered and required, so a document either leaves a required cell empty, matches the computed value and draws the forbidding rule, or mismatches and draws the generated rule, a document with no row included (`none0`, `none5`). `FHave` is satisfiable everywhere because its generated rule is filtered and skipped: a negative `T` beside non-negative `A`s draws no other rule.

   An answer other than gate 1's is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set spelled as the CLI parses it, a non-repeatable root's coordinate a wildcard, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`).
3. **Interpreter agreement.** The interpreter's `validateFull` and `validatePart` agree with the checkpoint's 575 rows, each row's messages with their pointers, the generated findings included; `test-data-v81`'s gate 3 still passes at the landing revision.
4. **Seeded mutations.** One mutant at each named seam, planted in the layer its bullet names and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: the newly admitted computations still refused: killed by every call.
   - Encoding: a filtered generated rule decided under a partial call: killed by `FHave` under `root`.
   - Encoding: `SumOfProducts` read under the all-rows predicate: killed by `FProd` under `t12`.
   - Encoding: `FirstFilledValue` read under the all-rows predicate: killed by `FFirst` under `t12`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names a test of each in the layer given:
   - Encoding: `SumOfProducts` decided once its first operand's slots are covered, judged by gate 3's `AProd` `bad-ta`, silent in the capture; each forcing rule reads its computation's extent, so a mutant in the generated rule alone leaves gate 1 unchanged;
   - Encoding: `NumberOfFilledFields` read under the declared-slot predicate, judged by gate 3's `ACount` `bad-t12`, silent in the capture;
   - Encoding: `NumberOfFilledGroups` read under the all-rows predicate, judged by gate 3's `AGroups` rows under `t12`;
   - Encoding: `FirstFilledValue` read at an uncovered slot, judged by gate 3's `AFirst` `aE-t1` and `FFirst` `none5-t1`;
   - Encoding: an aggregate in a precondition read over the target alone, judged by gate 3's `APre` `firstBad-t`, silent in the capture where the mutant fires;
   - Admission: an admitted model the controls do not measure, each with the mutant refusing it: the five screen calls the request names;
   - Admission: models `admitted` does not describe, each keeping its `test-data-v81` refusal byte for byte, the handback naming the layer that writes it: `C_FIRST` in `fc7-operator-controls-2026-11-14` over `/P/T`, a category projection under `FirstFilledValue`; `QRows` in `fc1b-table-rows-2026-11-15`, a row target reading another group's extent; and `NSSum` in `fc7d-temporal-nested-shift-2026-11-30`, an unfiltered `SumOfTerms`.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter or encoder correction changes, with its correction;
- the five screen calls the request names, each with its `test-data-v82` answer or refusal;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Prediction

This repository's acceptance rescreens the FC10b corpus screen at the landing. Its scratch inventory of the `test-data-v80` refusals, read against `test-data-v81`'s predicted admission, predicts that 33 calls, over 33 base models refused only by computations `admitted` describes or `test-data-v81` admits, change: 32 answer and `FirstExtrema`'s draws `rule /Round/MaxCheck`, every `SumOfTerms` among them filtered; a discrepancy is judged against the contract, not this prediction, which rests on a reference reader this repository does not retain. The 33 calls, by capture relative to `evidence/`:

- `kernel-31.3.1/fc1b-filters-observations-2026-11-20`: `Extent0`, `Extent1`, `FirstDate-false-false`, `FirstDate-false-true`, `FirstDate-true-false`, `FirstDate-true-true`
- `kernel-31.3.1/fc2b-base-year-bound-routes-2026-11-18`: `BN_Ybig`, `BN_Yctl`, `BN_Yfar`, `BN_Ym1`
- `kernel-31.3.1/fc2b-base-year-reads-2026-11-18`: `BR_Ybig`, `BR_Yctl`, `BR_Yfar`, `BR_Ym1`, `BR_Ymsok`
- `kernel-31.3.1/fc2c-base-year-completion-2026-11-25`: `BB_Ybig`, `BB_Yctl`, `BB_Yfar`, `BB_Ym1`
- `kernel-31.3.1/fc2c-term-filter-2026-12-01`: `FilterFilled`, `FilterFirst`, `FilterSecond`, `StarBefore`, `StarModern`, `TermsBefore`, `TermsModern`
- `kernel-31.3.1/fc7-operator-controls-2026-11-14`: `C_GQ`, `C_SOP`, `C_SOT`
- `kernel-31.3.1/fc7d-remaining-census-2026-12-01`: `CsSpPlain`
- `kernel-31.3.1/fc7d-table-aggregates-2026-11-24`: `AggRowsF`
- `kernel-31.3.1/first-filled-extrema-2026-11-20`: `FirstExtrema`
- `kernel-31.3.1/self-validation-sum-shrink-2026-11-14`: `SvSum`

## Excluded

- The contract section's `refused` list.
- FC10b's later batches: the other `rows` candidates, nested computations and `test-data-v62`'s Time components.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
