# FC10b partial calls over single-cell computations of every scalar target kind in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `computed scalar` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v79`, FC10b `keyed temporal`'s exit, and its exit profile is `test-data-v80`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose computations read single cells, under the profile `test-data-v80` that [FC10b partial calls over single-cell computations of every scalar target kind](../MODEL-ANALYSIS-CONTRACT.md#fc10b-computed-scalar) defines; the contract section's `admitted` decides the model. `test-data-v79`'s partial profile admits a Number computation of `+`, numeric literal guards and `Sum` only. This batch widens it to:

- `targets`: Date, String, Enumeration and Date Range targets beside Number ones, directly in the non-repeatable root `P` or directly in a repeatable group `R` of finite capacity directly below `P`;
- `operations`: operations and preconditions built from what `test-data-v79`'s partial profile admits in an authored rule's condition, whose every read is a single cell of `P` or of a group reached from it through fixed groups only, or for a target in `R` of its own row or of a group reached from that row through fixed groups only: the date, extractor, conversion and Date Range construction and endpoint functions, arithmetic, comparisons, pattern predicates, `FieldFilled`, constants, `Today`, `Now` and `BaseYear` among them, `Min` and `Max` over listed single cells, but no overlap, value list, `FirstFilledValue`, `CurrentRepetition` or `CustomCondition`, as the contract's `operations` states;
- `alternatives`: one or two alternatives, overlapping or not, with or without a common precondition.

A model holding nested repetition, or a computation reading several cells at once, `Sum` included outside a computation `test-data-v79` already admits, stays refused. Each generated rule answers as an authored rule over its target and the cells it reads, as `test-data-v79` already answers a Number computation; nothing about the partial account itself changes. Only a partial call `test-data-v79` refuses changes. A model also holding a computation `test-data-v79`'s partial profile refuses for another reason stays outside this batch. Every call `test-data-v79` answers, and every other model, keeps its `test-data-v79` answer or refusal, apart from `changed`'s places and listed interpreter corrections.

At `test-data-v79` the [FC10b corpus screen](../sources/inbound-test-data-generator.md#src-fc10b-corpus-screen)'s partial calls over these models refuse under `partialOutsideFragment` with `computation` and the first refused computation's path, while each model's full call reaches search, measured at zero budget on 2026-12-11 at the `test-data-v79` landing `9c7a4f39f0e495c0eddbf9f15289ce832ca39d42`. Four of them, models relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at, each screen call naming the field given:

| Capture | Model | Field | `test-data-v79` partial refusal | Reading at `test-data-v80` |
|---|---|---|---|---|
| `fc1-computed-samples-2026-11-13` | `COverlap` | `/P/A` | `computation /P/UComp` | overlapping alternatives; answers |
| `fc1b-first-representable-day-2026-11-19` | `Today` | `/Visit/Filed` | `computation /Visit/FiledAfterCutoff` | a precondition reading `Today`; answers |
| `fc13-null-fields-2026-11-25` | `NlDate` | `/P/D` | `computation /P/CD` | a Date copy; answers |
| `fc2b-base-year-carriers-2026-11-18` | `BB_Y5` | `/P/Month` | `computation /P/CNyM` | yearless extractors and `BaseYear`; draws `rule /P/Rovl`, an overlap the contract keeps refused |

The work builds on the newest profile the requests before it land, at least `test-data-v79`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which model is admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A computation's generated rule under a partial call | [spec/09 §1](../../spec/09-computations.md#1-the-ground-rules), [spec/10 §5.3](../../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set) and the section's `reading`, [SPEC-2026-12-11-04](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-11-04) | [`PartialComputedScalarLocks`](../../A12Kernel/Reference/Dm/PartialComputedScalarLocks.lean) |
| A Date Range comparison under a partial call | spec/10 §5.3's Date Range clause | the same |
| Separating controls | the [computed scalar checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-computed-scalar) | the lock |

In short, where the pointers decide:
- A mismatch fires exactly where the target and every cell its holding alternatives and the common precondition read are covered (`SDate` `bad-dt`, silent under `bad-t` and `bad-d`); a computation reading no cell is decided by its target alone (`SConst`).
- Each holding alternative is decided over its own cells, so with overlapping alternatives the later one may fire while the earlier one's cells are uncovered (`SAltOver` `first-nb`).
- A row target is decided per row over that row's cells, a fixed group in the row included (`SRowFix` `bad1-t1x1`, silent under `bad1-t1x2`).
- A Date Range copy, an endpoint against a literal and an endpoint pair are decided where every range they read is covered (`SRangeRead`).
- Measured: only the controls' shapes, as the contract's `measured` states; the other functions, tolerances and rounding modes are assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes the models the contract's `admitted` describes, under spec/09 §1 and spec/10 §5.3; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call `test-data-v79` refuses over a model whose full call `test-data-v79` admits and that `admitted` describes is unblocked: it answers as `test-data-v79`'s admission check gives when run in its existing order with the model's admitted computations no longer refused: an answer, or the first refusal later in that order, feature and detail included, as the contract's `unblocked` states. Every other call keeps its `test-data-v79` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v80` replaces `test-data-v79`, which retires, and `test-data-v80-with-smt2` replaces `test-data-v79-with-smt2`. Should another request take either number first, this batch takes the next free numbers and every `test-data-v79` here reads the profile it builds on, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v80`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call `test-data-v79` refuses over a model `admitted` describes whose full call `test-data-v79` admits, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v79` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, rescreens the corpus at the landing, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Controls are named relative to `evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/`; the checkpoint's `models` give each. Every model has a non-repeatable root `P`, every message is of severity `ERROR`, and the four forcing controls require every cell their computation reads, so a required cell's `mandatoryField` rejects a document leaving it empty under a set covering it:

| Model | Computation | Forbidding rules, each reporting on the target |
|---|---|---|
| `FDate` | `T := AddDays(D, 1)`, Dates `D`, `T` | `FieldFilled(T) And [T] == AddDays(D, 1)` |
| `FAlt` | `N := 1` when `[A] > 5`, `2` when `[B] >= 0`, Numbers `A`, `B`, `N` | `FieldFilled(N) And [B] < 0`; `[N] == 2` |
| `FCommon` | `N := [A]` when `[A] > 5`, `0` when `[A] <= 5`, both under the common precondition `FieldFilled(B)` | `[A] > 5 And [N] == [A]`; `[A] <= 5 And [N] == 0` |
| `FRange` | `Rg2 := [Rg]`, Date Ranges `Rg`, `Rg2` | `[Rg2] == [Rg]` |

Relevant sets, in `--relevant`'s spelling, every field of `P` written by its path: `FDate` `t` `/P/T`, `d` `/P/D`, `dt` both; `FAlt` and `FCommon` `n` `/P/N`, `na` `/P/N` and `/P/A`, `nb` `/P/N` and `/P/B`, `nab` all three; `FRange` `r2` `/P/Rg2`, `r` `/P/Rg`, `rr2` both; and for each model `root`, `/P`. The capture's requests name each set in the probe's spelling, an omitted `reps` wildcarding every part.

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z` and default bounds, `model generate-test-data` under both acceptance relations with each set, 36 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `FDate` | `t`, `d` | `dt`, `root` |
   | `FAlt` | `n`, `na` | `nb`, `nab`, `root` |
   | `FCommon` | `n`, `na`, `nb` | `nab`, `root` |
   | `FRange` | `r2`, `r` | `rr2`, `root` |

   Each `verifiedSat` answer follows from the capture's rows, some listed document accepted under that set. Each `solverReportedUnsatWithinBounds` answer is derived by hand over the whole searched domain from measured behaviour: under that set the target and every cell the deciding alternatives read are covered and required, so a document either leaves a required cell empty, matches its computed value and draws a forbidding rule, or mismatches and draws the generated rule. Under `FAlt`'s `nb` the second alternative is decided over `B` and `N` whatever `A` holds, the first staying UNKNOWN; every listed document is rejected under each such set.

   An answer other than gate 1's is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set's request spelling, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`).
3. **Interpreter agreement.** The interpreter's `validateFull` and `validatePart` agree with the checkpoint's 306 rows, each row's messages with their pointers, the generated findings included; `test-data-v79`'s gate 3 still passes at the landing revision.
4. **Seeded mutations.** One mutant at each named seam, planted in the layer its bullet names and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: the newly admitted computations still refused: killed by every call.
   - Encoding: a generated rule of a non-Number target not run under a partial call: killed by `FDate` under `dt` and `FRange` under `rr2`.
   - Encoding: a computation's alternatives decided only once every alternative's cells are covered: killed by `FAlt` under `nb`.
   - Encoding: a common precondition dropped from the generated rule: killed by `FCommon` under `na`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names a test of each in the layer given:
   - Encoding: a generated rule decided with an operand uncovered, judged by gate 3's `SDate`, `SArith` and `SRange` rows under the target beside some operands;
   - Encoding: a Date Range comparison decided with an operand uncovered, judged by gate 3's `SRangeRead` rows under `r2`, `n` and `m`;
   - Encoding: a row target's fixed-group operand read at another row, judged by gate 3's `SRowFix` rows under `t1x2`;
   - Encoding: a constant computation decided only with some cell covered, judged by gate 3's `SConst` rows;
   - Admission: an admitted model the controls do not measure, each with the mutant refusing it: the four screen calls the request names;
   - Admission: models `admitted` does not describe, each keeping its `test-data-v79` refusal byte for byte, the handback naming the layer that writes it: a Time, DateTime or Boolean target, a target below a fixed group, and an operand of another repeatable group.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- the four screen calls the request names, each with its `test-data-v80` answer or refusal;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Prediction

This repository's acceptance rescreens the FC10b corpus screen at the landing. Its scratch inventory of the `test-data-v79` refusals predicts that 114 calls, over 99 base models refused only by computations, answer and that six `fc2b-base-year` calls draw a later rule refusal, an overlap; a discrepancy is judged against the contract, not this prediction, which rests on a reference resolver this repository does not retain. The 114 calls, by capture:

- `kernel-31.3.1/fc1-computed-samples-2026-11-13`: `COverlap-noALarge`, `COverlap-noUFilled`, `COverlap`, `CRows`
- `kernel-31.3.1/fc13-null-fields-2026-11-25`: `NlDate`
- `kernel-31.3.1/fc1b-first-representable-day-2026-11-19`: `Now`, `Today`
- `kernel-31.3.1/fc1b-index-layouts-2026-11-15`: `LayNestKey`, `LayNestOther`, `LayRowsKey`
- `kernel-31.3.1/fc1b-index-row-target-2026-11-18`: `target-only-false`
- `kernel-31.3.1/fc1b-table-admission-2026-11-15`: `GateEmpty`, `GateKey`, `GateNoDefault`, `GateOther`, `GatePre`, `GateRoot`, `GateSame`, `GateStatic`, `GateSub`, `QIdxKind`, `QIndex`
- `kernel-31.3.1/fc1b-table-temporal-2026-11-15`: `QTemporalBy`
- `kernel-31.3.1/fc1b-yearless-shift-2026-11-19`: `Copy`, `Full`, `LeapTwo`, `Leap`, `Next`
- `kernel-31.3.1/fc2-base-year-bounds-2026-11-14`: `BY_big`, `BY_one`, `BY_top`, `BY_y1500`
- `kernel-31.3.1/fc2-boundary-2026-11-14`: `EraB`, `EraTB`, `EraTU`, `EraU`, `shift--2024`, `shift--2025`, `shift--300000000`, `shift-0`, `shift-2147483647`, `shift-300000000`
- `kernel-31.3.1/fc2-date-computation-2026-11-14`: `TDateComp`
- `kernel-31.3.1/fc2b-base-year-date-readers-2026-11-18`: `BP_Ybig`, `BP_Yctl`, `BP_Yfar`, `BP_Ym1`
- `kernel-31.3.1/fc2b-base-year-reads-2026-11-18`: `BM_Y5`, `BM_Ybig`, `BM_Yctl`
- `kernel-31.3.1/fc2c-base-year-completion-2026-11-25`: `BA_Ybig`, `BA_Yctl`, `BA_Yfar`, `BA_Ym1`
- `kernel-31.3.1/fc2c-base-year-controls-2026-11-25`: `CdNc-noReqN`, `CdNc`
- `kernel-31.3.1/fc2c-base-year-daymonth-year-2026-11-25`: `CdDmY`
- `kernel-31.3.1/fc2c-base-year-separators-2026-11-25`: `CdPre-noReqN`, `CdPre`, `CdYd`
- `kernel-31.3.1/fc3c-beside-computation-controls-2026-12-04`: `BDateU-without-Index`, `BDateU-without-NoEq`, `BDateU-without-ReqEcho`, `BDateU-without-ReqV`, `BDateU`, `BInnerU-without-Index`, `BInnerU-without-NoEq`, `BInnerU-without-ReqEcho`, `BInnerU-without-ReqV`, `BInnerU`, `BSelfU-without-Index`, `BSelfU-without-NoEq`, `BSelfU-without-ReqEcho`, `BSelfU`, `BSpelledU-without-Index`, `BSpelledU-without-NoEq`, `BSpelledU-without-ReqEcho`, `BSpelledU-without-ReqV`, `BSpelledU`
- `kernel-31.3.1/fc3c-beside-computations-2026-12-04`: `BSelf`
- `kernel-31.3.1/fc7-operator-controls-2026-11-14`: `C_DR`, `C_FVN`, `C_VAD`
- `kernel-31.3.1/fc7d-remaining-census-2026-12-01`: `CsPatCtl`
- `kernel-31.3.1/fc7d-table-scalar-2026-11-20`: `QScalar`
- `kernel-31.3.1/fc7d-table-temporal-2026-11-24`: `TfDrRow`, `TfVadRow`
- `kernel-31.3.1/fc7d-temporal-nested-shift-2026-11-30`: `NSArith`, `NSAxes`, `NSMixed`
- `kernel-31.3.1/fc7d-temporal-omitted-year-2026-11-30`: `OYCompose`, `OYFallback`
- `kernel-31.3.1/fc7d-temporal-positions-2026-12-04`: `SAmOp`, `SAmPre`, `SAmtOp`, `SAyOp`, `SAyPre`, `SAyPyOp`, `SCEqCtor`, `SCtorEqC`, `SCtorNeC`, `SDmOp`, `SDmPre`, `SDtLt`, `SDtPre`, `SDyOp`, `SDyPre`
- `kernel-31.3.1/fc8-pattern-compositions-2026-11-15`: `PatCompV`
- `kernel-31.3.1/fc8-pattern-controls-2026-11-14`: `PatComp`
- `kernel-31.3.1/peer-adapter-diagnostics-2026-10-03`: `model.dm`
- `kernel-31.3.1/q3-controls-2026-11-13`: `QTable`
- `kernel-31.3.1/q3b-controls-2026-11-14`: `QAnd`, `QTable3`, `QValue`

## Excluded

- The contract section's `refused` list.
- FC10b's later batches: `rows`, nested computations and `test-data-v62`'s Time components.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
