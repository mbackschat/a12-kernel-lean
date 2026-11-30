# FC10b partial extents in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `extents` request of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q2's operations answer a partial call over a rule holding a multi-cell operand, under a new profile `test-data-v34` defined by [FC10b partial extents](../MODEL-ANALYSIS-CONTRACT.md#fc10b-extents): in a model FC10's `fragment` otherwise admits, a rule declared in a non-repeatable root, reporting on a field of that root, whose multi-cell operands are among those the contract's `operands` lists, over one repeatable group directly below the root or a fixed group there. Each operand is judged by the extent predicate spec/14 assigns it over the call's relevant set; an undecided extent reads UNKNOWN. Every other construct FC10 refuses keeps `partialOutsideFragment`, as the contract's `refused` lists.

The work builds on the newest profile the requests before it land, at least [FC4b `goals`](FC4B-GOALS-UPSTREAM-PROPOSAL.md)' `test-data-v33`, and on [FC10](../MODEL-ANALYSIS-CONTRACT.md#fc10-partial-validation)'s partial call; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states. Everything those requests leave unchanged stays unchanged in meaning here, the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which operands are admitted, what stays refused, wire and constraints | [FC10b partial extents](../MODEL-ANALYSIS-CONTRACT.md#fc10b-extents) | gate 1 and the handback's admission tests |
| Each operator's extent predicate and how it is judged | [spec/14 partial extent](../../spec/14-operator-reference.md#partial-extent), [spec/10 §5.4 and §5.6](../../spec/10-validation-and-polarity.md#54-the-extent-of-a-multi-cell-operand) | [`PartialExtentControlLocks`](../../A12Kernel/Reference/Dm/PartialExtentControlLocks.lean) |
| The partial call, its sets and its replay | [FC10](../MODEL-ANALYSIS-CONTRACT.md#fc10-partial-validation) | [`PartialSampleControlLocks`](../../A12Kernel/Reference/Dm/PartialSampleControlLocks.lean) |
| Separating controls | the [extent](../sources/fc10b-partial-probes.md#src-fc10b-partial-extents) and [forcing](../sources/fc10b-partial-probes.md#src-fc10b-extent-forcing) checkpoints and their captures | [`PartialExtentControlLocks`](../../A12Kernel/Reference/Dm/PartialExtentControlLocks.lean) |

In short, the pointers deciding where this is shorter:
- `all-rows` (`Sum`, `NumberOfFilledFields`, `NumberOfDifferentValues`): decided only when every retained pattern wildcards the row level; naming every row concretely leaves it UNKNOWN.
- `declared slots` (`NumberOfValueInFields`, the two value-list quantifiers): decided when the set covers every declared slot, concretely or by wildcard, absent rows included.
- `per slot` (`AtLeastOneFieldFilled`, `NoFieldFilled`, `AllFieldsFilled`): each slot asked alone; a covered filled cell decides the positive quantifier, an uncovered slot is no witness either way.
- `ordered prefix` (`FirstFilledValue`): UNKNOWN when an uncovered slot precedes the first filled one.
- `none` (`FieldValuesNotUnique`): an uncovered cell is skipped.
- `complete cross-product` (`SumOfProducts`): each operand's declared slots covered.
- `group-count walk` (`NumberOfFilledGroups`) and `group relevance` (`NoGroupFilled`, `GroupFilled`, `GroupNotFilled`): spec/10 §5.6; one column's wildcard does not make a group fully relevant.
- Measured: only the two captures' shapes, as the contract's `measured` states; every other admitted rule is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** encodes each admitted operand's extent over the call's set and its cells under FC10's account; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** `partialOutsideFragment` stays for every construct the contract's `refused` keeps, its detail as the contract's `refused` states; no token is added. A rule is newly admitted exactly when it is declared in a non-repeatable root, reports on a direct field of that root, each of its multi-cell operands is one the contract's `operands` lists over a group it names, and the rest of the rule is in FC10's `fragment`.
- **Profile and bytes.** `test-data-v34` replaces `test-data-v33`, which retires, and `test-data-v34-with-smt2` replaces `test-data-v33-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v33` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v34` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v34`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every partial call whose `test-data-v33` refusal is `partialOutsideFragment` naming a newly admitted rule, now answered, or answered by the first refusal later in the order.

    Q3's results, and Q1's other than those the last bullet changes, change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v33` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; the semantics are spec/10's and spec/14's as the contract cites them, and the captures add no ledger entry.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

Relevant sets are written in `--relevant`'s spelling, as [FC10](../MODEL-ANALYSIS-CONTRACT.md#fc10-partial-validation)'s gates write them: a capture entry without `reps` is its path with `[0]` at each repeatable segment, one with `reps` names those rows. The table abbreviates them, each also holding `/P/V`:

| Name | Set beside `/P/V` |
|---|---|
| `c1`, `r2` | `/P/Rows[1]/Qty`; `/P/Rows[2]/Qty` |
| `c2` | `/P/Rows[1]/Qty`, `/P/Rows[2]/Qty` |
| `w`, `g` | `/P/Rows[0]/Qty`; `/P/Rows[0]` |
| `wqp`, `wall` | `/P/Rows[0]/Qty`, `/P/Rows[0]/Price`; the same and `/P/Rows[0]/Tag` |
| `c4` | `/P/Rows[1]/Qty`, `/P/Rows[2]/Qty`, `/P/Rows[1]/Price`, `/P/Rows[2]/Price` |
| `x`, `xy`, `box` | `/P/Box/X`; `/P/Box/X`, `/P/Box/Y`; `/P/Box` |

1. **Controls.** For the models of the [forcing capture](../../evidence/kernel-31.3.1/captures/fc10b-extent-forcing-2026-11-30), at the clock `2026-11-14T23:30:00.700Z`, `model generate-test-data` under both acceptance relations with each listed set, with `--max-rows` at its default. Each model holds `ReqV`, which asks `V` filled, and one rule `FieldFilled(V) And` a condition true wherever its operand is decided, so a set deciding the extent leaves no accepted document and one that does not leaves some. A witness is any accepted document; the table names what a witness must hold where it is forced, and every witness holds `V`. The eight models share one header id, `XSum_DM`, so a run keys each by its file name.

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `FSum`, `FFilled` | `c2` | `w`, `g` |
   | `FValCount` | `c1` | `c2`, `w` |
   | `FAtLeast` | `c1`, its witness holding no filled `Qty` in row 1 | `c2`, `w` |
   | `FFirst` | `r2`; `c1`, its witness holding no filled `Qty` in row 1 | `c2` |
   | `FProd` | `w` | `wqp`, `c4` |
   | `FGroups` | `w` | `wall`, `g` |
   | `FBox` | `x`, its witness holding no filled `X` | `xy`, `box` |

   Each answer follows from the predicate and the capture's rows: every document the capture lists is accepted under each `verifiedSat` set, those its witness constraint allows where one is named, and rejected under each `solverReportedUnsatWithinBounds` set, absent rows and an all-empty scan included.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set's request spelling, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Interpreter agreement.** Read the [extent capture](../../evidence/kernel-31.3.1/captures/fc10b-partial-extents-2026-11-25)'s 45 rows of its 15 models and the forcing capture's 117 rows of its 8 from this repository at the pinned revision. On each row, under the request's declared registry, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes and multiplicity.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a newly admitted rule still refused: killed by every row.
   - Encoding: an uncovered cell read as its value, the call's set ignored: killed by every `verifiedSat` row, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: `all-rows` decided by every row named concretely: killed by `FSum` and `FFilled` under `c2`.
   - Encoding: `declared slots` decided only under a wildcard: killed by `FValCount` under `c2`, which then answers `verifiedSat`.
   - Encoding: `per slot` reading an uncovered slot as empty: killed by `FAtLeast` under `c1`.
   - Encoding: `ordered prefix` skipping an uncovered slot before the first filled one: killed by `FFirst` under `r2`.
   - Encoding: `complete cross-product` decided by one operand's wildcard: killed by `FProd` under `w`.
   - Encoding: `group-count walk` decided by one column's wildcard: killed by `FGroups` under `w`.
   - Encoding: `group relevance` taking a covered empty field as proof of absence: killed by `FBox` under `x`.

   No gate-1 answer need separate these, and gate 2 catches a mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - `declared slots` decided by covering the rows a document holds, leaving a declared slot beyond them uncovered;
   - the `none` predicate of `FieldValuesNotUnique`, the side-specific extent of the two value-list quantifiers, `NumberOfDifferentValues`, `AllFieldsFilled` and `NoGroupFilled`, each judged by gate 3's extent rows only;
   - another capacity, field kind or root field, three or more admitted operands in one rule, and operands over two groups;
   - every shape the contract's `refused` keeps, each with the detail it states, and a later refusal now answering one.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, FC10's among them, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows. A gate or test expecting `partialOutsideFragment` for a newly admitted rule moves to a shape the contract's `refused` keeps, and the handback lists each. It reports:
- per gate 1 row: its answer and witness;
- the mutation kill table, and the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction, as `unchanged` requires;
- a public API change as an observation;
- any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything the contract's `refused` keeps, the other FC10b units among them (keyed reads and the index default, parallel rules, computations, root-target rules, parent-relative requiredness, `CurrentRepetition`, `CustomCondition` and custom field types under a partial call); nested repetition under a partial call; certified UNSAT.
