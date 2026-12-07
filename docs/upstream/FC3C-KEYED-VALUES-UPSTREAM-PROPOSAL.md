# FC3c keyed value reads in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, a further keyed request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [fourth `joins` request](FC3C-JOINS-LISTS-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed cell in the further value positions the contract's `leaves` names, wherever FC3c's accepted keyed requests admit a keyed Number value comparison: a Number cell under `<`, `<=`, `>` and `>=` and inside the list functions, `AbsValue`, the hour of `Time(…)` and operand-list `Min` and `Max`; String, Enumeration, Boolean, Date, Time and Date Range cells under comparisons, `Length`, a value list, the temporal extractors, shifts and overlaps and `ValueAsDate`; and a Number cell as a component of `Date(…)` inside `Valid` or `Invalid`. It does so under a new profile `test-data-v38`, defined by [FC3c keyed value reads](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-values): `test-data-v37` with that refusal lifted for exactly a model that `test-data-v38`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every model holding a keyed read in a computation.

The work builds on the newest profile the requests before it land, at least the fourth `joins` request's `test-data-v37`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a keyed cell reads in these positions | [spec/08 §4.1](../../spec/08-paths-and-references.md#41-what-a-semantic-index-read-yields), [spec/03 A.2](../../spec/03-empty-and-required.md#operand-list-minmax-against-the-aggregates) and [A.3](../../spec/03-empty-and-required.md#a3-what-an-all-empty-selection-folds-to-the-aggregate-identities), [spec/05 §3.6](../../spec/05-dates-and-time.md#36-valid-and-invalid-over-date) and [spec/03](../../spec/03-empty-and-required.md)'s gate classes, unchanged | [`IndexKeyedKindLeafLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafLocks.lean) and [`IndexKeyedTemporalLocks`](../../A12Kernel/Reference/Dm/IndexKeyedTemporalLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed value reads](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-values) | gate 1 |
| Contradiction controls | the 37 controls of the [orderings](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-orderings), [list-operand](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-list-operands), [field-kind](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-field-kinds), [temporal](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-temporal), [scalar](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-scalars) checkpoints, with their single-removal models and their check-only index-removal models, which only the model check reads | the two lock modules above for codes, acceptance and the index removals' classes; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- One keyed cell `[G/F For k]` may stand in each position the contract's `leaves` lists, with the same nomination, rule and keys a keyed Number value comparison is admitted with.
- A selected filled cell reads by its value. An empty cell, a key no row carries, an empty field key and an absent group read as the kind's empty value: a Number as the fillable `0`, so `< 5` fires there, and inside `AbsValue` and operand-list `Min` and `Max`; an absent operand of the list functions, which `FirstFilledValue` falls through and `NumberOfFilledFields` does not count; and of the other kinds not given, so no comparison, shift or overlap over them fires, while `Length` and the extractors read `0` and `Invalid(Date(…))` fires on a missing component. A compromised column reads UNKNOWN, and over a root holding nothing no comparison fires.
- Measured: only the five captures' models, String keys. For every other newly admitted model, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. A keyed read beside arithmetic or in a position `leaves` does not name, two keyed operands in one call and a keyed DateTime, date fragment, Confirm or custom read keep `indexRoles`, as does Q3 over a keyed read in a computation.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/08 §4.1 or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v38` replaces `test-data-v37`, which retires, and `test-data-v38-with-smt2` replaces `test-data-v37-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v37` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v38` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v38`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v37` answers with `indexRoles` for a model that `test-data-v38`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v37` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; spec/08 §4.1, spec/03 A.2 and A.3, spec/05 §3.6 and spec/03's gate classes already state these readings, which the five captures measure. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [orderings](../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/), [list-operand](../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/), [field-kind](../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/), [temporal](../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/), [scalar](../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/) captures at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the rules the table names, and lists the index declaration of `/P/R` as fixed by admission.

   | Capture | Model | Explanation members |
   |---|---|---|
   | orderings | `KOGeU`, `KOLeU`, `KOGtU`, `KOLtU`, `KORevU` | `J`, `PinN`, `C`, `ZOff` |
   | orderings | `KOZeroU` | `J`, `NoR`, `NeedM`, `ZOff` |
   | orderings | `KOFldU` | `J`, `PinQ`, `PinM`, `PinN`, `ZOff` |
   | list-operand | `KFSumU` | `J`, `PinN`, `PinM`, `ZOff` |
   | list-operand | `KFFfvU` | `J`, `NoR`, `PinM`, `ZOff` |
   | list-operand | `KFCntU` | `J`, `NoR`, `NeedM`, `ZOff` |
   | list-operand | `KFMinU`, `KFMaxU` | `J`, `PinN`, `C`, `ZOff` |
   | list-operand | `KFSumFldU` | `J`, `PinQ`, `PinM`, `PinN`, `ZOff` |
   | field-kind | `KKStrEqU`, `KKLenU`, `KKListU` | `J`, `PinV`, `C`, `ZOff` |
   | field-kind | `KKStrNeU` | `J`, `PinX`, `C`, `ZOff` |
   | field-kind | `KKStrQU` | `J`, `PinQ`, `PinV`, `C`, `ZOff` |
   | field-kind | `KKEnEqU` | `J`, `PinE`, `C`, `ZOff` |
   | field-kind | `KKEnNeU` | `J`, `PinA`, `C`, `ZOff` |
   | field-kind | `KKBoEqU` | `J`, `PinB`, `C`, `ZOff` |
   | field-kind | `KKDaLtU` | `J`, `PinD`, `C`, `ZOff` |
   | field-kind | `KKDaEqWU` | `J`, `PinW`, `PinD`, `C`, `ZOff` |
   | temporal | `KTDayU`, `KTYearU` | `J`, `PinD`, `C`, `ZOff` |
   | temporal | `KTAddU` | `J`, `PinW`, `PinD`, `C`, `ZOff` |
   | temporal | `KTTimeEqU`, `KTTimeLtU`, `KTHoursU` | `J`, `PinT`, `C`, `ZOff` |
   | temporal | `KTOverlapU` | `J`, `PinDR`, `C`, `NeedA`, `ZOff` |
   | temporal | `KTVadU` | `J`, `PinL`, `C`, `ZOff` |
   | temporal | `KTInvalidU` | `J`, `PinMo`, `ZOff` |
   | scalar | `KXAbsU`, `KXMaxU` | `J`, `PinN`, `C`, `ZOff` |
   | scalar | `KXTimeU` | `J`, `PinH`, `C`, `ZOff` |
   | scalar | `KXMinU` | `J`, `PinD`, `C`, `ZOff` |
   | scalar | `KXOverlapsU` | `J`, `PinDR`, `C`, `NeedA`, `ZOff` |

   In every capture each rule but `ZOff` ends `And FieldNotFilled(Z)`, and `ZOff` forbids `Z`; `C` asks a filled cell in the row keyed `a`, and a pin holds it where `J` fires.
   - `orderings`: `PinN` holds the cell at the boundary, `5` for `>= 5` and `<= 5`, `6` for `> 5` and `5 < …`, `4` for `< 5`, so `J` fires on the only rows left. `KOZeroU`'s `NeedM` asks a filled `M`, so the root holds content, and `NoR` forbids the row keyed `a`, so `J`'s `< 1` reads the no-match's `0` and fires. `KOFldU` pins `Q` to `a`, `M` to `5` and the cell to `6`, so `[/P/R/N For Q] > [M]` fires.
   - `list-operand`: `KFSumU` pins the cell keyed `a` and `M` to `3`, so `Sum(…, M) > 5` fires. `KFFfvU`'s `NoR` forbids the row keyed `a` and `PinM` pins `M` to `5`, so `FirstFilledValue` falls through to `M` and `== 5` fires; `KFCntU`'s `NoR` and `NeedM`, asking a filled `M`, leave `NumberOfFilledFields(…, M) == 1` true. `KFMinU` and `KFMaxU` pin the cell to `2` and `7`, so `MinValue(…, M) < 3` and `MaxValue(…, M) > 6` fire whatever `M` holds. `KFSumFldU` pins `Q` to `a`, `M` and the cell to `3`.
   - `field-kind`: `PinV` and `KKStrNeU`'s `PinX` hold `V` at `x`, `KKLenU`'s at `xy`, or away from `x`; `PinE` and `PinA` hold `E` at `A` or `B`; `PinB` forbids `false`; `PinD` holds `D` at `2024-01-01`; `PinQ` pins `Q` to `a` and `PinW` pins `W` to `2024-01-01`.
   - `temporal`: `PinD` holds `D` at `2024-01-01` and `PinW` holds `W` at `2024-01-02`; `PinT` holds `T` at `10:00:00`; `PinDR` holds `DR` equal to `A`, which `NeedA` asks; `PinL` asks `ValueAsDate(PD, LastDay)` to be `29.02.2024`, which leaves February 2024 with its day omitted, whose `FirstDay` is `01.02.2024` so that `J` fires, and the complete `2024-02-29`, whose `FirstDay` is itself, so that `KTVadU` is the one exception to this gate's answer: it answers `verifiedSat` under both operations and relations, its witness's row keyed `a` holding the complete `2024-02-29`, as a12-dmkits measured on kernel 31.3.1 on 2026-12-07. `KTInvalidU`'s `PinMo` holds `Mo` at `0` where it is filled, and `J` fires on `0` and on an empty `Mo` alike.
   - `scalar`: the pin holds the cell at `-7` under `AbsValue(N) > 5`, the hour `3` under `Time(H) == "03:00:00"`, `01.02.2024` under `Min([D], "01.03.2024") == "01.02.2024"`, and `7` under `Max([N], [M]) > 5`. `KXOverlapsU` asks a filled `A` with `NeedA` and pins `DR` to `A`, so `AtLeastOneDateRangeOverlaps(DR In A, B)` fires.

   Each single removal of a rule accepts a document, as each capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing the index declaration fails it, as each capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 1,297 rows from this repository at the pinned revision: every request of the five captures, 254 of the orderings; 219 of the list-operand; 353 of the field-kind; 307 of the temporal; 164 of the scalar, each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: one capture's positions still refused: killed by that capture's controls.
   - Encoding: `>=` or `<=` over a keyed value read strictly: killed by `KOGeU` and `KOLeU`.
   - Encoding: a reversed comparison read with its sides swapped back: killed by `KORevU`.
   - Encoding: a clean no-match read as UNKNOWN under an ordering or inside a list function: killed by `KOZeroU`, `KFFfvU` and `KFCntU`.
   - Encoding: a no-match read as a filled `0` that `FirstFilledValue` selects, or counted as filled by `NumberOfFilledFields`: killed by `KFFfvU` and `KFCntU`.
   - Encoding: `MinValue` or `MaxValue` dropping a filled keyed operand: killed by `KFMinU` and `KFMaxU`.
   - Encoding: a field key read as selecting no row: killed by `KOFldU`, `KFSumFldU` and `KKStrQU`.
   - Encoding: a String, Enumeration, Boolean or Date comparison over a keyed cell inverted or read by another cell: killed by that kind's field-kind controls.
   - Encoding: `Length` of a filled keyed cell read as `0`: killed by `KKLenU`.
   - Encoding: a keyed Date compared as text rather than by day: killed by `KKDaLtU`, whose cell `2024-01-01` precedes the constant `02.01.2024` only as a day.
   - Encoding: `DayFromDate` or `YearFromDate` over a filled keyed Date read as `0`, or the day read from the year: killed by `KTDayU` and `KTYearU`.
   - Encoding: `AddDays` over a keyed Date not shifting it: killed by `KTAddU`.
   - Encoding: a keyed Time read as not given under `<`, or `HoursFromTime` reading its minute or second: killed by `KTTimeLtU` and `KTHoursU`.
   - Encoding: a keyed Date Range read as not overlapping an equal range, or as no range in `AtLeastOneDateRangeOverlaps`: killed by `KTOverlapU` and `KXOverlapsU`.
   - Encoding, unseparated: a day-omitted keyed Date read as its first day only, so that `LastDay` equals `FirstDay`, leaves `KTVadU`'s only witness the complete `2024-02-29` as the correct encoding does; no gate-1 control kills it, and gate 3's `forJ` row, which fires `J` alone, checks the interpreter's `LastDay`.
   - Encoding: `Invalid(Date(…))` read as not firing on a missing keyed component: killed by `KTInvalidU`, whose witnesses could otherwise leave `Mo` empty.
   - Encoding: `AbsValue` of a keyed cell read as the cell itself: killed by `KXAbsU`, whose `-7` would then not exceed `5`.
   - Encoding: a keyed hour read as a non-hour component of `Time(…)`: killed by `KXTimeU`.
   - Encoding: a keyed operand of operand-list `Min` or `Max` dropped from the fold: killed by `KXMinU` and `KXMaxU`, whose `M` may stay empty.
   - Explanation's constraint classification: the index declaration classified as removable: killed by the 37 controls' explanations, each of which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a strict operator read non-strictly, a no-match folded into `MinValue` as `0`, and a no-match read as firing a comparison of another kind, each of which only makes `J` fire more often and so keeps every control unsatisfiable;
   - an empty Number operand of operand-list `Max` skipped rather than read as `0`, which no control's witness separates; gate 3's `rootEmpty` row of `KXMax` does;
   - a duplicated key read as decided, which no control's witness holds;
   - every model the contract's `measured` leaves assumed, other key kinds, operators, formats, extractors and shifts, `Valid`, Number `Min`, Date `Max`, a keyed operand second and a fixed nominated group among them;
   - the refusals `refused` keeps, and of Q3 over a keyed read in a computation: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v38` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v37` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A keyed read beside arithmetic or in a position the contract's `leaves` does not name, two keyed operands in one call, a keyed DateTime, date fragment, Confirm or custom read, and keyed operands of the presence quantifiers (the [keyed quantifier request](FC3C-KEYED-QUANTIFIERS-UPSTREAM-PROPOSAL.md)); keyed reads in other rule loci or placements; Q3 over a keyed read in a computation (FC1b `index`); a keyed read in a nested model (FC4b); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
