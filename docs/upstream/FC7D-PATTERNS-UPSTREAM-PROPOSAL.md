# FC7d: pattern conditions, patterned declarations and `FieldValueAsNumber` over a String in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `patterns` request of item FC7d of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261129T153036Z-fc7d-patterns` at `4e5ce74a8`. The wording fixes after the second, blocker-free dry run, the out-of-fragment refusal's detail and place, the masked `fieldValueAsNumber` refusal, the field-read and case-insensitive survivors, are unreviewed until the handback. The survivors' test route, corrected after a later request's dry run showed gate 3 cannot see a mutant planted in the encoding, is unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the pattern constructs FC8 admitted into the generator's rules while Q3 kept refusing them, as [FC7d `patterns`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-patterns) bounds them: `PatternMatched` and `PatternViolated` in a table's preconditions, directly or in the `Having` filter of a starred read Q3 admits there, and in a computed operand's table, transitively; a model declaring a String pattern on a stored or computed field; and `FieldValueAsNumber` over a String field. Q3 now refuses a model declaring a String pattern for every target with the feature `patterns` and no detail, a table holding a pattern condition with the feature `computationConstruct` and the detail `<target>: patterns`, and a table reading `FieldValueAsNumber` over a String with whatever refusal `scalar` leaves it, a whole-model `patterns` refusal masking it today; all three retire for patterns in FC8's `fragment`.

A declared String pattern outside FC8's `fragment` refuses the model for every target under `patternOutsideFragment`, its detail the first such field's path; a pattern condition outside it, at a place this request admits one, refuses its table with the detail `<target>: patternOutsideFragment`, carried through a computed operand like any refusal; an authored rule's pattern, which constrains no table, refuses nothing. A shape the Kernel model check refuses keeps that refusal. A starred, filtered, keyed or semantic-index operand of a condition, and an operand in a model with one repeatable group below another, keep their refusals. Every other refusal stays as Q3 draws it after the requests the starting revision lands.

The work starts from the revision that lands FC7d's `scalar` request, whose places for `FieldValueAsNumber` it reuses, or from a later revision that lands another FC7d request. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, how it reads, and what is measured | [FC7d `patterns`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-patterns) | — |
| Whole-value matching, the unfilled operand, the empty pattern, a rejected computed value and the number a digit string spells | [spec/06](../../spec/06-strings-and-enumerations.md#pattern-admission-and-execution), [spec/09 §4](../../spec/09-computations.md#4-the-stored-form--a-computed-value-lands-as-a-string-in-the-targets-shape), [spec/04 §4.5](../../spec/04-numbers-and-decimals.md#45-number-valued-sources) | [`ComputationTablePatternLocks`](../../A12Kernel/Reference/Dm/ComputationTablePatternLocks.lean) |
| Controls | the [pattern capture](../sources/fc1b-computation-table-probes.md#src-fc7d-table-patterns) | the same |

In short:
- A pattern condition matches the whole normalized value. Over an unfilled operand, or a computed one without a value, a nonempty pattern is not evaluated, so the condition is UNKNOWN and the scan falls through.
- The empty pattern aborts the scan wherever it is reached, whatever its operand holds; a poisoned operand aborts it too.
- A stored value violating its declared pattern is formally invalid, so no searched document holds one. A computed value violating its target's pattern is a rejected attempt whose readers abort.
- `FieldValueAsNumber` over a String reads the integer its digits spell, an unfilled source reading 0; as an operation an unfilled source computes a filled 0.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps its refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these reads and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC7d, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code. The capture changes no `spec/` clause, so no synchronization ledger entry rides on this request.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained model [`QPatterns.json`](../../evidence/kernel-31.3.1/captures/fc7d-table-patterns-2026-11-25/QPatterns.json), at the clock `2026-11-14T23:30:00.700Z`, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   The lock judges the captured documents, every one searched, which hold a witness for every "yes". They are a document without the root group and an empty root, then these, each written as its filled cells:
   - plain Strings: `T` `ab`, `x` or `a`;
   - patterned Strings: `S` `12`, `007` or `3`;
   - computed operands: `A` 3, 7 or 1;
   - rows: `R` holding `RT` `a` and `RN` 2, then `RT` `b` and `RN` 3; `R`'s second row holding `RT` `a`, then its first.

   `RowPmT` is in `R`'s rows, answering over every row of every searched document; every other target is in the root.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `PmTT`, `PvTT`, `PmAnchT`, `PmST`, `PmCEvT`, `FvnTT`, `FvnZT`, `FvnET`, `RdFvT`, `RdFvET`, `PmHavT`, `RowPmT` | yes | yes, yes | yes | no | no |
   | `PmEmptyT`, `PvST`, `PmCET` | yes | no, yes | no | no | no |
   | `PmEpT` | yes | no, no | no | no | yes |
   | `PvEpT`, `RdCTNoT` | yes | no, yes | no | no | yes |
   | `PmCPT` | yes | yes, no | yes | no | yes |
   | `RdCTT` | yes | yes, yes | yes | no | yes |

   A question asks whether some document has its property, so a control separates an account only where its first alternative holds on no document under that account. `PmAnchT`'s first alternative holds only for a value violating `[a-c]` while matching `[a-c]+`, so only under whole-value matching. `PmEmptyT`'s and `PmCET`'s never hold, a nonempty pattern never evaluated without a value; `PvST`'s never, a searched `S` matching its declared `[0-9]+`; `RdCTNoT`'s never, `CT` holding `T` or a rejected attempt wherever `T` is filled. `PmEpT`'s aborts wherever reached, so no alternative is ever selected; `PvEpT`'s reaches the empty pattern only where `T` is unfilled. `PmCPT`'s holds wherever `CP` is not poisoned, so its second alternative is never selected. `RowPmT`'s holds only at `R`'s second row, by its `CurrentRepetition` conjunct, and only over that row's own filled `RT`.

   The model's other computed targets (`CN`, `CP`, `CE`, `CT`, `Fv`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too, and a refusal of one fails this gate; their answers are not gated, and gate 3 covers their rows.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every one of the 14 rows of the [pattern capture](../../evidence/kernel-31.3.1/captures/fc7d-table-patterns-2026-11-25), read from this repository at the pinned revision. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. The list is closed: it is this gate's whole denominator. Every entry was checked against the expected answers by enumerating the documents whose `T` takes every value of at most three characters over `a`, `b`, `x` and `1`, whose `S` takes every digit string of at most three characters over `0`, `1`, `2` and `7`, every String when the declared pattern is ignored, whose `A` is unfilled or takes every value in its bounds, and whose `R` holds up to two rows with `RT` unfilled, `a` or `b` and `RN` unfilled, 2 or 3; the patterns' classes decide every condition, so these values stand for every String.
   - The request's admission still refused: killed by every gate 1 target.
   - A pattern matched against a part of the value, in the one matcher the conditions and the declared patterns share: killed by `PmAnchT`'s `selected(1)`.
   - `PatternMatched` and `PatternViolated` swapped: killed by the `selected(1)` of `PmAnchT`, `PvST`, `PmCPT` and `PmCEvT`.
   - An unfilled operand, stored or computed, read as the empty String, or read as violating every pattern: killed by the `selected(1)` of `PmEmptyT`, `PmCET` and `PvST`.
   - The empty pattern read as an ordinary pattern: killed by `PmEpT`'s `selected(2)` and `aborts` and `PvEpT`'s `aborts`; aborting only over a filled operand: by `PvEpT`'s `aborts`, and by `PmEpT`'s `selected(1)` or `selected(2)`.
   - The declared pattern left out of the searched values: killed by `PvST`'s `selected(1)`.
   - A computed operand's poison read as no value: killed by `PmCPT`'s `selected(2)` and `aborts`; its value read as UNKNOWN: by `PmCEvT`'s `selected(1)`.
   - A computed value violating its target's pattern stored as nothing: killed by `RdCTT`'s `aborts` and `RdCTNoT`'s `selected(1)`; stored as computed: by `RdCTT`'s and `RdCTNoT`'s `aborts`.
   - `FieldValueAsNumber` over an unfilled String read as UNKNOWN: killed by `FvnET`'s `selected(1)`; over a digit string with a leading zero read as UNKNOWN: by `FvnZT`'s.
   - The operation over an unfilled String computing nothing: killed by `RdFvET`'s `selected(1)`.
   - A `Having` filter's pattern condition ignored: killed by `PmHavT`'s `selected(1)`.
   - From a row's table, the pattern condition's operand alone reading the first row: killed by `RowPmT`'s `selected(1)`.

   These survive every gate 1 answer, each assumed alike, **unverified**; the handback names each by its admission or encoding test, or reports it unkilled: a partial match at a computed target's declared pattern alone, every unmarked field read in a row's table reading the first row, and a pattern matched ignoring case, which changes no answer since every witness is lowercase and no "no" answer turns on case, though an uppercase value would then match.

   Beyond the list, each assumed alike, **unverified**, as the contract's `measured` states: every pattern form but classes, literals, `+` and `*` over ASCII letters and digits and the empty pattern; `FieldValueAsNumber` under other comparisons and inside arithmetic; and every placement but the root's tables and operations, one `Having` filter there over `R`'s rows and one precondition in `R`'s rows.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. A gate or test expecting a refusal this request retires moves to a construct that stays refused, such as `ValueAsDate` over a Date field with an optional day, month or year as `DateTime`'s Date argument, which the model check admits by [spec/05 §6.3](../../spec/05-dates-and-time.md#63-valueasdate) and Q3 refuses per target under `valueAsDate`, not by a refusal of the whole model, so a check that a refusal carries through a computed operand survives, and the handback lists each. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of FC7d: the group-list pair over a starred field and the starred category (`starred`). Also excluded: patterns outside FC8's `fragment` (FC8b); nested repetition; keyed and semantic-index operands; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
