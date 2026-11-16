# FC7: the refused operator shapes in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC7 of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, retires eleven operator-shape refusals of the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, under a new profile `test-data-v7`: `test-data-v6`, FC5's and FC6's profile, with these shapes admitted. The tokens are `starredGroupPresence`, `filteredGroupQuantifier`, `fieldValueForms`, `fieldValueAsNumber`, `sumOfProducts`, `filteredSumOfTerms`, `starredLength`, `starredFieldValueAsString`, `starredCategory`, `dateRangeConstructor` and `valueAsDate`. Q2-P1 refused them because their deciding cells in spec/14 were `not stated`; those cells are now decided, and `nestedPowerBase` stays refused (FC7c).

The work builds on FC5's and FC6's request, sent as `a12-kernel-lean-agent-20261114T161742Z-fc5-fc6-requiredness-global`; it starts from the revision that lands it, or rebases on it if it starts earlier. Everything that request leaves unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world, the index checks and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| The starred refusals: group predicates, a filter on a starred group, the trio below a star, `Length`, `FieldValueAsString`, `FieldValueAsNumber`, the field forms, the bracketed category read and the scalar value-list forms | [spec/02 §1 A.4.9](../../spec/02-logic-and-formal-errors.md#a49-static-admission-of-group-and-field-slot-operands), [spec/08 §3.2 and §3.3](../../spec/08-paths-and-references.md#33-a-field-named-as-an-operators-parameter), [spec/06 §8 B.4](../../spec/06-strings-and-enumerations.md#b4-scalar-membership-is-a-singleton-specialization-not-boolean-negation-) | [`OperatorShapeLocks`](../../A12Kernel/Reference/Dm/OperatorShapeLocks.lean), [`OperatorControlLocks`](../../A12Kernel/Reference/Dm/OperatorControlLocks.lean) |
| The group-list pair over a starred field | spec/02 A.4.9's pair paragraph | both lock modules |
| The filtered `SumOfTerms` and `SumOfProducts` | [spec/07 §3.10](../../spec/07-repetition-and-iteration.md#310-sumofterms), the `SumOfProducts` row of [spec/14](../../spec/14-operator-reference.md#having-filter-effect) | both lock modules |
| The starred category under the value-list quantifiers and `FirstFilledValue` | [spec/06 §8](../../spec/06-strings-and-enumerations.md), the K column of spec/14 | both lock modules |
| The four `…Value` field forms and `FieldValueAsNumber` | [spec/04 §2](../../spec/04-numbers-and-decimals.md#2-rounding), [§4.5](../../spec/04-numbers-and-decimals.md#45-number-valued-sources), the N column of spec/14 | `OperatorControlLocks`, [`ComputationTableClassLocks`](../../A12Kernel/Reference/Dm/ComputationTableClassLocks.lean) |
| The `DateRange` constructor and `ValueAsDate` | [spec/05 §6.3](../../spec/05-dates-and-time.md#63-valueasdate), [§8.4](../../spec/05-dates-and-time.md#84-construction-and-equality) | both lock modules |
| Separating controls | [operator-shape](../sources/kernel-31-calibration-probes.md#src-fc7-operator-shapes) and [operator-control](../sources/kernel-31-calibration-probes.md#src-fc7-operator-controls) checkpoints | the two lock modules |

In short:
- `NoGroupFilled` and `AtLeastOneGroupFilled` whose list holds a starred field, filtered or not, read its field and fixed-group operands as `NoFieldFilled` and `AtLeastOneFieldFilled` do, so a row the filter rejects or reads as unknown counts as unfilled, while a starred group keeps its group-list reading, so an empty created row of it counts as filled ([empty-row counterexample](../sources/kernel-31-calibration-probes.md#src-fc7-group-list-empty-row)). Every starred form of the other group predicates, and a filter on a starred group anywhere, is refused by the model check.
- A filtered `SumOfTerms` adds its term over the instantiated rows the filter keeps, never over unoccupied declared slots, below and above a reopened product of 100, an empty read counting 0. `SumOfProducts` adds the rows' products, an absent factor reading 0, so an unoccupied slot adds nothing whichever range it walks.
- The starred category read under the value-list quantifiers and `FirstFilledValue` reads each row's category, an empty row unfilled.
- The field forms round or take the absolute value of the field's value, an empty field reading 0. `FieldValueAsNumber` reads an Enumeration's stored or category token as a Number, an empty field reading 0.
- An empty `DateRange` endpoint or `ValueAsDate` source leaves a comparison unevaluated. `ValueAsDate` resolves an omitted day to the month's first or last day.
- The content gate ([spec/14's B column](../../spec/14-operator-reference.md#content-gate)) applies unchanged. `SumOfProducts`, `SumOfTerms` without a count in its term, the field forms, `FieldValueAsNumber`, `DateRange` and `ValueAsDate` lift nothing, so their rules stay silent on an empty root, while `NoGroupFilled` and `NoFieldValueIncludedInValueList` fire on it. Each control requires root content through `ReqK` for this reason.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes each admitted shape so that the solver's model agrees with the interpreter's evaluation; how it represents them is its choice. Where its interpreter's account differs from the captures below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.**
  - The eleven tokens retire. A model one of them refused is admitted when it passes the 31.3.1 model check and the profile's other checks admit it. The model check runs before the profile's operator checks, so a shape the Kernel refuses keeps the Kernel's refusal.
  - A `FieldValueAsNumber` over a String source needs the pattern `[0-9]+`, so such a model stays refused under `patterns` (FC8).
  - `nestedPowerBase` keeps its refusal, place and bytes.
  - `interpreterSupport`: a construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct.
- **Carriers.** The shapes are admitted in authored rules and in the validation the generator generates from a computation, as `test-data-v2` admits every other admitted construct there. A computed `ValueAsDate` or `DateRange` target that FC2's sample-safety check does not cover may answer `unknown`, as FC2's sample-safety answer permits; the handback lists each such carrier. Q3's `model analyze-computations` keeps refusing them with the tokens `test-data-v6` gives them (FC7d).
- **Reach.** The captures measure one root, capacities two, three and 150, Number fields of at most two fraction digits, one categorized Enumeration, `yyyy-MM-dd` Dates and ranges and the zone `Europe/Berlin`. Other compositions the admission reaches rest on the pointers' general clauses.
- **Profile and bytes.** `test-data-v7` replaces `test-data-v6`, which retires.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v7`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, which read the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals;
    - the token table of a12-dmkits' model-analysis specification, which loses the eleven tokens for the generator.

    Q2-P10's and Q2-P11's own contract-revision fields keep their pins, as does Q3's `computationContractRevision`. CLI help, the option list and schema descriptions follow.
  - `unchanged`: for every input `test-data-v6` answers or refuses other than under the eleven tokens, every byte stays, apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version) and apart from an input whose answer changes because an interpreter correction this request requires reaches it, such as the unfiltered pair over a starred field beside another operand, which `test-data-v6` already admits; the handback lists each such input with its correction. So the earlier gates and their contract checkers pass after those updates. A model `test-data-v6` refused under one of the eleven tokens is answered, or refused under the first token it still draws in v6's order.
  - `spec-delta`: [SPEC-2026-11-14-14](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-14), [SPEC-2026-11-14-15](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-15) and [SPEC-2026-11-14-16](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-16) are this request's semantic basis. Gate 3 requires the interpreter's agreement on the rows of SPEC-2026-11-14-15 and SPEC-2026-11-14-16; SPEC-2026-11-14-14 has no rows here and is checked as a statement of a12-dmkits' specification. The handback states per entry whether the interpreter agreed or was corrected.
  - `fail-closed fixture`: Q2's fail-closed gate-4 fixtures for the eleven tokens in `ProfileGateOperatorFixtures.kt` and `TemporalRefusalFixtures.kt` are removed with their tokens, `TemporalAdmissionTest`'s refusal assertion and the gate-4 name mapping of the model-analysis specification with them.
    - A fixture the 31.3.1 model check admits joins gate 2 as a further control: the `…Value` form, `FieldValueAsNumber`, `SumOfProducts` and filtered `SumOfTerms` ones, which a12-dmkits' [KF692](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf692) records as admitted, and the two temporal ones, which `TemporalAdmissionTest` records as admitted. It is answered under both relations, and a `verifiedSat` witness replays.
    - A fixture the model check refuses, the starred group presence, filtered group and starred-read ones, which KF692 records as refused, leaves the gate: its model keeps the `modelCheck` refusal it already draws, and KF692 keeps the record.
    - The other rows stay.
- **This repository** owns the semantics in `spec/` and the contract in FC7, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run the models of the [operator-control capture](../../evidence/kernel-31.3.1/captures/fc7-operator-controls-2026-11-14) the table names, at the clock `2026-11-14T23:30:00.700Z`, through the table's two operations under both acceptance relations:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `GqAlo`, `SotF`, `CatSat`, `CatFirst`, `DrSat`, `DrEmpty`, `VadSat`, `VadEmpty`, `FvRound`, `FvAbs`, `FvnSat`, `FvnCat` | `verifiedSat`, its witness judged by gate 2 | no contradiction |
   | `GqNo` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/NeedX` and `/P/ForbidY` |
   | `SopU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqK`, `/P/SopNe` and `/P/ForbidQty` |
   | `CatU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/NeedHigh`, `/P/ForbidA` and `/P/ForbidB` |
   | `FvEmpty` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqK`, `/P/Zero` and `/P/ForbidAmt` |
   | `FvnEmpty` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqK`, `/P/Zero` and `/P/ForbidNE` |

   Each captured single-removal model answers `verifiedSat` under `model generate-test-data` under both relations, except `GqNo-noReqK` and `CatU-noReqK`. Those two stay `solverReportedUnsatWithinBounds`, since `ReqK` is no member of their explanations. Each explanation's irreducibility is verified on the generator's own reduced models.

2. **Witness agreement.** Every witness gate 1 returns is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1 at the same clock, both strategies agreeing. This includes the single-removal models' witnesses and those of the admitted fail-closed fixtures.
3. **Evaluation.** Read the captures from this repository at the pinned revision. On every row of the [operator-shape capture](../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14) (47) and the operator-control capture (381), the interpreter's message codes and multiplicity equal the Kernel's. On the control capture's eight `C_` models, its computed outcomes equal the Kernel's too.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding, is killed by a control answer. A kill is any answer other than the expected one, a changed witness value and `replayRejected` included.
   - The pair's filter on a starred field ignored: killed by `GqNo`.
   - A row whose filter is false counted as kept: killed by `GqAlo`, whose filter `[Rows/Y] > 0` reads its banned `Y` as 0 ([spec/07 §3.3](../../spec/07-repetition-and-iteration.md#33-selection-what-a-filter-keeps)).
   - A row whose filter verdict is unknown counted as kept: killed by the generator's own control `FilteredEncodingTest.unknownAndFalseFiltersDropTheCandidateWhileTrueKeepsIt` at an absent `Approved`, its filter `CurrentRepetition(Rows) == 2` conjoined with `Approved` true. Its expected answers are fixed by the Kernel through `TdgFilteredSelectionDiffTest.onlyTrueFiltersKeepAMissingDeclaredSlot`, an absent or false `Approved` selecting the missing slot and a true one keeping it, on both strategies. Both run at the handback's revision, the control under both relations.
   - A filtered `SumOfTerms` summed over every declared slot, an absent slot kept by the filter: killed by `SotF`.
   - An absent `SumOfProducts` factor read as 1: killed by `SopU`.
   - The starred category read as the stored value: killed by `CatSat`.
   - `FirstFilledValue(…) == "High"` read as holding when any filled row's category is `High`: killed by `CatFirst`.
   - An empty `DateRange` endpoint read as an unbounded range: killed by `DrEmpty`.
   - `ValueAsDate`'s `FirstDay` and `LastDay` exchanged: killed by `VadSat`.
   - An empty `ValueAsDate` source read as firing a comparison: killed by `VadEmpty`.
   - `RoundUpValue` and `RoundDownValue` exchanged: killed by `FvRound`.
   - `AbsValue` read as the value itself: killed by `FvAbs`.
   - An empty field form left unevaluated instead of 0: killed by `FvEmpty`.
   - An empty `FieldValueAsNumber` source left unevaluated instead of 0: killed by `FvnEmpty`.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's acceptance gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1, FC2, FC3, FC4, FC5, FC6 and Q3. It reports:
- per control, each answer and its witness or explanation;
- the mutation kill table;
- the list of constructs refused under `interpreterSupport`;
- the inputs an interpreter correction changed from their `test-data-v6` answer, and the computed temporal carriers answering `unknown`;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The nested power base (FC7c), Q3's analysis of these shapes (FC7d), a `FieldValueAsNumber` over a patterned String (FC8), every other refusal `test-data-v6` keeps, partial validation (FC10), the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); certified UNSAT.
