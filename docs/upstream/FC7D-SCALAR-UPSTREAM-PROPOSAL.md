# FC7d: field forms and `FieldValueAsNumber` in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `scalar` request of item FC7d of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261129T153032Z-fc7d-scalar` at `4e5ce74a8`. The handback's refused example, replaced after its dry runs because the earlier one drew a whole-model refusal, is unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the field forms and `FieldValueAsNumber`, which FC7 admitted into the generator's operations while Q3 kept refusing them, as [FC7d `scalar`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-scalar) bounds them: in a table's preconditions and operations, and in a computed operand's table, transitively, `AbsValue(F)`, `RoundDownValue(F[, n])`, `RoundUpValue(F[, n])` and `RoundAccountingValue(F[, n])` over a Number field, and `FieldValueAsNumber(F)` and `FieldValueAsNumber(F -> C)` over an Enumeration field, where `F` is a plain read of a field by absolute or relative path, with no star, key, `$` mark or category read, that the table may read as `[F]` at that place under Q3's admission. A form inside a `Having` filter or a `SumOfTerms` term, or over any other read, keeps its refusal. Q3 now refuses such a table with a detail naming `fieldValueForms` or `fieldValueAsNumber`; that refusal retires for these shapes.

A form the Kernel model check refuses, a starred operand included, keeps that refusal. `FieldValueAsNumber` over a String field stays refused, for FC7d's `patterns` request. Every other refusal stays as Q3 draws it after the FC1b requests the starting revision lands.

The work starts from the revision that lands FC1b's `containing` and `self-group` requests, sent as `a12-kernel-lean-agent-20261117T204649Z-fc1b-containing` and `a12-kernel-lean-agent-20261118T015918Z-fc1b-self-group`, or rebases on it if it starts earlier. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, how each form reads, and what is measured | [FC7d `scalar`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-scalar) | — |
| The arithmetic and the empty and poisoned reads | [spec/04](../../spec/04-numbers-and-decimals.md)'s rounding modes, [spec/14](../../spec/14-operator-reference.md#the-table)'s rows of the field forms and `FieldValueAsNumber`, [spec/09 §4.3](../../spec/09-computations.md#43-number-string-enumeration-and-custom-targets) | [`ComputationTableScalarLocks`](../../A12Kernel/Reference/Dm/ComputationTableScalarLocks.lean) |
| Controls | the [scalar capture](../sources/fc1b-computation-table-probes.md#src-fc7d-table-scalar) | the same |

In short:
- A field form is its operation form over `[F]`: `RoundDownValue` rounds toward −∞, `RoundUpValue` toward +∞, `RoundAccountingValue` to the nearest with a tie away from zero, each to `n` places, 0 when omitted; `AbsValue` is `Abs([F])`.
- `FieldValueAsNumber(F)` reads the stored token as the number it spells, `FieldValueAsNumber(F -> C)` the token's value in category `C`.
- An absent `F` reads 0 under each; a computed `F`'s clean no value reads as empty, and its poison, a rejected attempt included, aborts the scan.
- As an operation, the value is fitted to the target as any Number operation's, so an absent source computes a filled 0 and a value past the target's bound is a rejected attempt.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps its refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these forms and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC7d, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained model [`QScalar.json`](../../evidence/kernel-31.3.1/captures/fc7d-table-scalar-2026-11-20/QScalar.json), at the clock `2026-11-14T23:30:00.700Z`, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   The lock judges the captured documents, every one searched, which hold a witness for every "yes": a document without the root group, an empty root, and a root holding only `A` 3, 5 or 7, `X` 1.5, 2.2, 2.5 or 9, `G` −2.5, −2.2 or −9, `Y` 2.55 or 2.6, `NE` `1`, `12` or `30`, `NC` `a` or `b`, or `S` `12` or `x`. Every target is in the root.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `AbsET`, `AbsNT`, `AbsPosT`, `DownNT`, `UpNegT`, `UpXT`, `AccTieT`, `AccTieUpT`, `DownDigT`, `DownOmitT`, `DownET`, `UpET`, `AccET`, `FvnET`, `FvnNT`, `FvnCT`, `FvnCET`, `FvnEvT`, `FvnEvET`, `RdUpET`, `RdDownET`, `RdAccET`, `RdAbsET`, `RdFvnET`, `RdFvnCT`, `RdFvnCET` | yes | yes, yes | yes | no | no |
   | `DownNoT`, `UpNoT`, `AccNoT`, `DownDigNoT` | yes | no, yes | no | no | no |
   | `AbsPoiT`, `AccPoiT`, `FvnPoiT` | yes | no, yes | no | no | yes |
   | `AbsNoneT` | yes | yes, no | yes | no | no |
   | `RdUpT` | yes | yes, yes | yes | no | yes |

   A question asks whether some document has its property, so a rounding that holds on more documents than the account changes no "yes"; the second row's first alternatives, which the account never selects, separate those.

   The model's other computed targets (`Src`, `Nv`, `EV`, `EnP`, `OpUp`, `OpUpE`, `OpDownE`, `OpAccE`, `OpAbsE`, `OpFvn`, `OpFvnC`, `OpFvnCE`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too, and a refusal of one fails this gate; their answers are not gated, and gate 3 covers their rows.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every one of the 21 rows of the [scalar capture](../../evidence/kernel-31.3.1/captures/fc7d-table-scalar-2026-11-20), read from this repository at the pinned revision. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included.
   - The request's admission still refused, one mutant per form, `AbsValue`, `RoundDownValue`, `RoundUpValue`, `RoundAccountingValue`, `FieldValueAsNumber` and its category form: killed by `AbsNT`, `DownNT`, `UpXT`, `AccTieT`, `FvnNT` and `FvnCT`.
   - An absent source read as UNKNOWN: killed by the `selected(1)` of `AbsET`, `DownET`, `UpET`, `AccET`, `FvnET` and `FvnCET`.
   - Each of the six other Java rounding modes, `UNNECESSARY` aside, per form: for `RoundDownValue`, truncation by `DownNT`'s and `DownNoT`'s `selected(1)`, away from zero by `DownOmitT`'s, ceiling and the three half modes by `DownNoT`'s; for `RoundUpValue`, away from zero by `UpNegT`'s, truncation, floor and the three half modes by `UpXT`'s and `UpNoT`'s.
   - For `RoundAccountingValue`: floor by `AccNoT`'s and `AccTieUpT`'s `selected(1)`, ceiling by `AccTieT`'s, away from zero by `AccNoT`'s, truncation and the half-down and half-even ties by `AccTieT`'s and `AccTieUpT`'s.
   - The places ignored: killed by `DownDigT`'s `selected(1)`; the value rounded to the nearest at the places: by `DownDigNoT`'s; omitted places read as anything but 0: by `DownOmitT`'s.
   - `AbsValue` reading the signed value: killed by `AbsNT`'s `selected(1)`; reading its negation: by `AbsPosT`'s.
   - The category form reading the stored token, which spells no number: killed by `FvnCT`'s `selected(1)` and `RdFvnCT`'s, whether the failed read falls through or aborts.
   - A poisoned source read as absent: killed by the `aborts` of `AbsPoiT`, `AccPoiT` and `FvnPoiT`.
   - A computed operand's clean no value read as poison: killed by the `aborts` of `AbsNoneT` and `FvnEvET`.
   - An absent source computing no value as an operation: killed by the `selected(1)` of `RdUpET`, `RdDownET`, `RdAccET`, `RdAbsET`, `RdFvnET` and `RdFvnCET`.
   - A field form's operation result not fitted to its target: killed by `RdUpT`'s `aborts`.

   No control separates these, which the handback names by their admission tests or leaves to gate 3, each assumed alike, **unverified**, as the contract's `measured` states: places other than 0 on `RoundUpValue` and `RoundAccountingValue`, and in any operation, omitted places on those two forms being `QValue`'s; a computed source under `RoundDownValue`, `RoundUpValue` and the category form, poisoned, holding no value or a value, under `RoundAccountingValue` holding no value or a value, and under `AbsValue` holding a value; a result past its target's bound under any form but `RoundUpValue`; a present-empty Enumeration under `FieldValueAsNumber`; a signed or decimal token; and every form in a row's table.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. A gate or test expecting the refusal this request retires, such as `ComputationTablesTest`'s and `ComputationAnalysisTest`'s `fieldValueForms` assertions, moves to a construct that stays refused, such as `ValueAsDate` over a Date field with an optional day, month or year as `DateTime`'s Date argument, which the model check admits by [spec/05 §6.3](../../spec/05-dates-and-time.md#63-valueasdate) and Q3 refuses per target under `valueAsDate`, not by a refusal of the whole model, so its check that a refusal carries through a computed operand survives, and the handback lists each. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of FC7d: `SumOfProducts` and the filtered `SumOfTerms` (`aggregates`), `DateRange(…)` and `ValueAsDate(…)` (`temporal`), pattern conditions, patterned declarations and `FieldValueAsNumber` over a String (`patterns`), and the group-list pair over a starred field and the starred category (`starred`). Also excluded: nested repetition; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
