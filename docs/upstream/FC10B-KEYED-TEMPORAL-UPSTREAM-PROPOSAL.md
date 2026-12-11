# FC10b partial keyed reads through temporal key fields and under the temporal extractors in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed temporal` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v78`, FC10b `keyed placements`' exit, and its exit profile is `test-data-v79`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose root rules read a keyed group through a temporal key field of another type or format than the index, or under `DateFromDateTime` or `StartOfDateRange`, under the profile `test-data-v79` that [FC10b partial keyed reads through temporal key fields and under the temporal extractors](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed-temporal) defines; the contract section's `admitted` decides the model. Two reads are new:

- `keys`: a key field of the root of a Date, Time or DateTime type whose type or format differs from the index field's, over a Date, Time or DateTime index, in a read `test-data-v78`'s partial profile admits with a key field of the index's own type and format; it selects by the stored text, as FC3c `test-data-v55`'s `kinds` reading already states for the full call;
- `extractors`: `DateFromDateTime` of a keyed DateTime and `StartOfDateRange` of a keyed Date Range, as FC3c `test-data-v55`'s `extractors` admits them in the full call.

Every keyed read stays in a rule declared in a non-repeatable root and reporting on a root field, over nominations directly below it; two temporal nominations side by side with keys of their own types already answer at `test-data-v78`. Only a partial call `test-data-v78` refuses changes. A model also holding a keyed read `test-data-v78`'s partial profile refuses for another reason stays outside this batch. Every call `test-data-v78` answers, and every other model, keeps its `test-data-v78` answer or refusal, apart from `changed`'s places and listed interpreter corrections.

At `test-data-v78` three partial calls of FC10b's corpus screen refuse for these reads while each model's full call reaches search, measured at zero budget on 2026-12-11 at the `test-data-v78` landing `c652eeaf849053e64b0e50add9d021b9a5ad1368` and recorded in the [keyed temporal checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-temporal)'s `trigger`; `KR` without its rules `dtR` and `sodrR` reaches search. Each screen call names one field of the model, given in the table; models are relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at:

| Capture | Model | Field | `test-data-v78` partial refusal |
|---|---|---|---|
| `fc3-index-keys-2026-11-14` | `TK` | `/P/QI` | `partialOutsideFragment`, `field /P/R/D` |
| `fc3c-keyed-kind-leaves-2026-11-20` | `KLCoKind` | `/P/Z` | `partialOutsideFragment`, `field /P/R/K` |
| `fc3-keyed-runtime-2026-11-14` | `KR` | `/P/Q` | `indexRoles` without a detail |

The work builds on the newest profile the requests before it land, at least `test-data-v78`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which model is admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A temporal key's selection by stored text | [spec/08 §4](../../spec/08-paths-and-references.md#key-identity-at-lookup), FC3c `test-data-v55`'s `kinds` reading | [`PartialKeyedTemporalLocks`](../../A12Kernel/Reference/Dm/PartialKeyedTemporalLocks.lean) |
| A temporal key, two nominations and the extractors under a partial call | [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row) and the section's `reading`, [SPEC-2026-12-11-03](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-11-03) | `PartialKeyedTemporalLocks` |
| Separating controls | the [keyed temporal checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-temporal) | the lock |

In short, where the pointers decide:
- A key whose text an index cell can store decides a match at that row once its index cell, target and key field are covered (`TKHC` `m-qkn1`); a key whose text none can store is a miss on every document, decided only under the group's wildcard or the group (`TKHS`, `TKDT`, silent under `qkn1`).
- Two nominations are each decided at their own segment (`TK2` `m-r1h1`).
- An extractor is decided where its keyed read is, the comparison where both sides are (`XDT` `a-dkt1`, silent under `dt` and `kt`).
- Measured: only the controls' shapes, as the contract's `measured` states; the corpus's `yyyyMMdd` key, its comparisons, group presences and other positions are assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes the models the contract's `admitted` describes, under spec/10 §5.3 to §5.5 and spec/08 §4; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call `test-data-v78` refuses over a model whose full call `test-data-v78` admits and that `admitted` describes is unblocked: it answers as `test-data-v78`'s admission check gives when run in its existing order with the model's admitted keyed reads no longer refused: an answer, or the first refusal later in that order, feature and detail included, as the contract's `unblocked` states. Every other call keeps its `test-data-v78` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v79` replaces `test-data-v78`, which retires, and `test-data-v79-with-smt2` replaces `test-data-v78-with-smt2`. Should another request take either number first, this batch takes the next free numbers and every `test-data-v78` here reads the profile it builds on, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v79`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call `test-data-v78` refuses over a model `admitted` describes whose full call `test-data-v78` admits, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v78` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Controls are named relative to `evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/`; the checkpoint's `models` give each. Every group is directly below the root `P` with capacity two, every rule is declared in `P` reporting on `V` beside `ReqV`, and every message is of severity `ERROR`:

| Model | Shape | Rule under test |
|---|---|---|
| `TKHH` | `/P/Rows` keyed by an `HH:mm:ss` Time `K` holding a Number `N`; a format-less Time `Q` | `/P/J`: `FieldFilled(V)` with a tautology over `/P/Rows/N For /P/Q` |
| `TKHC` | the same with `Q` a Date of format `HH:mm:ss` | `/P/J`, as `TKHH`'s |
| `TKHS` | the same with `Q` a `yyyy-MM-dd'T'HH:mm:ss` DateTime | `/P/J`, as `TKHH`'s |
| `TKDT` | `/P/Rows` keyed by a `dd.MM.yyyy` Date `K` holding a Number `N`; `Q` that DateTime | `/P/J`, as `TKHH`'s |
| `TK2` | `/P/Rows` as `TKDT`'s, read by the DateTime `QS`; `/P/Hours` keyed by an `HH:mm:ss` Time `T` holding a Number `N`, read by the `HH:mm:ss` Date `QC` | `/P/J1` over `/P/Rows/N For /P/QS`; `/P/J2` over `/P/Hours/N For /P/QC` |
| `XDT` | `/P/Rows` keyed by a String `K` holding a DateTime `DT`; a `yyyy-MM-dd` Date `D2` | `/P/J`: `FieldFilled(V) And DateFromDateTime(/P/Rows/DT For "a") == [/P/D2]` |
| `XRgq` | `/P/Rows` keyed by a String `K` holding a `yyyy-MM-dd` Date Range `Rg`; `D2`; a String `Q` | `/P/J`: `FieldFilled(V) And StartOfDateRange(/P/Rows/Rg For /P/Q) == [/P/D2]` |

Relevant sets are written in `--relevant`'s spelling, `[0]` naming every repetition and `[1]` one row; every set holds `/P/V`:

| Model | Name | Set beside `/P/V` |
|---|---|---|
| `TKHH`, `TKHC`, `TKHS`, `TKDT` | `qkn`, `qkn1`, `qk`, `kn` | `/P/Q`, `/P/Rows[0]/K`, `/P/Rows[0]/N`; `/P/Q`, `/P/Rows[1]/K`, `/P/Rows[1]/N`; `/P/Q`, `/P/Rows[0]/K`; `/P/Rows[0]/K`, `/P/Rows[0]/N` |
| `TK2` | `r`, `h`, `r1h1` | `/P/QS`, `/P/QC`, `/P/Rows[0]/K`, `/P/Rows[0]/N`; `/P/QS`, `/P/QC`, `/P/Hours[0]/T`, `/P/Hours[0]/N`; `/P/QS`, `/P/QC`, `/P/Rows[1]/K`, `/P/Rows[1]/N`, `/P/Hours[1]/T`, `/P/Hours[1]/N` |
| `XDT` | `dkt`, `dkt1`, `dt`, `kt` | `/P/D2`, `/P/Rows[0]/K`, `/P/Rows[0]/DT`; `/P/D2`, `/P/Rows[1]/K`, `/P/Rows[1]/DT`; `/P/D2`, `/P/Rows[0]/DT`; `/P/Rows[0]/K`, `/P/Rows[0]/DT` |
| `XRgq` | `dkt`, `nq` | `/P/Q`, `/P/D2`, `/P/Rows[0]/K`, `/P/Rows[0]/Rg`; the same without `/P/Q` |

The capture's requests name each set in the probe's spelling, a `reps` entry giving one coordinate per path part, `0` every instance and `n ≥ 1` one, an omitted `reps` wildcarding every part; `--relevant` writes every non-repeatable segment as a wildcard, so a gate-1 set naming a row covers that row under every fixed segment, where the capture's set names the root concretely. Gate 2 writes each gate-1 set in the probe's spelling with `0` at every segment `--relevant` wildcards.

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z` and default bounds, `model detect-dead-rules --rule <path> --relevant` with each set, 22 calls:

   | Model | Rule | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|---|
   | `TKHH` | `/P/J` | `qkn`, `qkn1` | `qk`, `kn` |
   | `TKHC` | `/P/J` | `qkn`, `qkn1` | — |
   | `TKHS` | `/P/J` | `qkn` | `qkn1` |
   | `TKDT` | `/P/J` | `qkn` | `qkn1` |
   | `TK2` | `/P/J1` | `r` | `h`, `r1h1` |
   | `TK2` | `/P/J2` | `h`, `r1h1` | `r` |
   | `XDT` | `/P/J` | `dkt`, `dkt1` | `dt`, `kt` |
   | `XRgq` | `/P/J` | `dkt` | `nq` |

   Each `verifiedSat` answer follows from the captures' rows, some listed document firing the rule under that set or under its spelling with the root concrete, which covers less. Over the whole searched domain the `solverReportedUnsatWithinBounds` answers are derived by hand from measured behaviour: a rule fires only where its keyed read is decided and every other operand it compares with is covered, and under each such set the target, the index column or the key field is uncovered (`qk`, `dt`, `h` for `J1`, `r` for `J2`; the key field in `kn` and `nq`), the root operand is uncovered (`kt`), or the key's text is one no index cell of that type and format can store, so the read is a miss on every document and no wildcard covers it (`qkn1` of `TKHS` and `TKDT`, `r1h1` of `J1`).

   For `TKHC` with `qkn1` and `XDT` with `dkt1`, one Q2 call each, sets under which only a matching row decides the read, `model generate-test-data` under its default acceptance relation, reports its answer, with no expected answer; gate 2 checks each witness.

   An answer other than gate 1's is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every Q1 witness gate 1 returns fires its rule under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set written as the paragraph above gate 1 states, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each Q2 witness is accepted by the model it answers under both.
3. **Interpreter agreement.** The interpreter's `validateFull` and `validatePart` agree with the checkpoint's 481 rows, each row's messages with their pointers, the generated findings included; `test-data-v78`'s gate 3 still passes at the landing revision.
4. **Seeded mutations.** One mutant at each named seam, planted in the layer its bullet names and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: the temporal keys and extractors still refused: killed by each `verifiedSat` call.
   - Encoding: a temporal key matched by the day or time of day it names rather than its text: killed by `TKHS` and `TKDT` under `qkn1`.
   - Encoding: a key field of another type than the index never matching: killed by `TKHC` under `qkn1`.
   - Encoding: a nomination's read decided under another nomination's wildcard: killed by `TK2`'s `J1` under `h`.
   - Encoding: an extractor decided without its index column covered: killed by `XDT` under `dt`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names a test of each in the layer given:
   - Encoding: a Date key of another format never matching whatever its spelling, with a variant of `TKHC` whose key is a `ddMM` Date over an `MMdd` Date index, both stored `0102`, deciding a match, as spec/08 §4 measures in validation;
   - Encoding: an empty key field decided as a match or under the row's coordinates, with the rows `qe-qkn1` silent and `qe-qkn` firing in each key control deciding;
   - Admission: an admitted model the controls do not measure, each with the mutant refusing it: `TK`'s `yyyyMMdd` key in `RN`, `KLCoKind`'s group presences and `KR`'s `dtR` beside its other keyed calls;
   - Admission: models `admitted` does not describe, each keeping its `test-data-v78` refusal byte for byte, the handback naming the layer that writes it: `fc3c-beside-computations-2026-12-04/BDate.json` over `/P/Z`, refused under `partialOutsideFragment` with `computation /P/N/cC`, and `fc4b-compositions-2026-12-04/NCxDate.json`, refused under `nestedRepetition`, as the `v78` rescreen records.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- the three screen calls the request names, each with its `test-data-v79` answer or refusal;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list.
- FC10b's later batches: `rows` and `computed`, and `test-data-v62`'s Time components after `computed`.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
