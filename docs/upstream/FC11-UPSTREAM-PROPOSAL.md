# FC11: group and repeatable-root fillability in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC11 of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets `model detect-contradictions`' fillability question, Q2-P10's `--field` option, reach the two entities Q2-P10 excluded: a field in a repeatable root group, and every group. It does so under a new profile `test-data-v11`: `test-data-v10`, FC10's profile, with `--field` admitting a field in a repeatable root and a new repeatable option `--group <element-path>`.

The work builds on FC10's request, sent as `a12-kernel-lean-agent-20261115T045314Z-fc10-partial`; it starts from the revision that lands it, or rebases on it if it starts earlier. Everything that request leaves unchanged stays unchanged in meaning here, Q2-P10's reading, explanation and result among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The question

- `content`: Q2-P10 asks whether an accepted document fills a field. FC11 asks the same of an entity's content.
  - A field holds content when it is filled in some row, as Q2-P10 reads it.
  - A group holds content when some instance of it does, as `GroupFilled` reads it ([spec/07 §5.1](../../spec/07-repetition-and-iteration.md#51-group-presence)). An instantiated repeatable row is content even when every cell of it is empty. An instantiated non-repeatable group is content only through a formally admitted filled field or an instantiated repeatable row below it.
- `goal model`: the question is asked of the goal model, as Q2-P10 asks it: the model plus one ERROR goal rule that fires when the entity holds no content. The goal rule's name, code and texts are a12-dmkits', as in Q2-P10.
- `goal shapes`: the goal rule follows this table, every repeatable level on the entity's path starred and a repeatable root written absolutely. A relative starred root such as `P*` names no entity, and `FieldNotFilled` over a repeatable root's field iterates the root and is refused `MVK_NEG_CONDITION_IN_ITERATION`. Each shape this request reaches is admitted by the 31.3.1 model check in the capture below.

  | Entity | Declared in | Reports on | Condition |
  |---|---|---|---|
  | a field `E` below a repeatable root `R`, through further repeatable levels or none | `R` | `E` | `NumberOfFilledFields(/R*/…/E) == 0` |
  | a non-root group `G` with no repeatable level at or above it | the root holding `G` | `G` | `GroupNotFilled(G)` |
  | a non-root group `G` with a repeatable level at or above it | the root holding `G` | `G` | `NumberOfFilledGroups(<G's path>) == 0`, absolute when the root repeats |
  | a root `R` holding a subgroup | `R`'s first subgroup in element order | `../..` | `GroupNotFilled(/R)` when `R` does not repeat; `NumberOfFilledGroups(/R*) == 0` when it does |
  | a root `R` holding no subgroup | `R` | `R`'s first field | `NoFieldFilled(F1, …, Fn)` over `R`'s fields, one field included, when `R` does not repeat; `NumberOfFilledGroups(/R*) == 0 And NumberOfFilledFields(/R*/F1) == 0` when it does |

  A path may be written in any spelling that names the same entity, except a starred repeatable root, which is absolute. A field outside every repeatable root keeps Q2-P10's goal. A repeatable root above a repeatable group stays refused `nestedRepetition` (FC4b), so no shape is reached through a repeatable root and a further repeatable level. In FC4's two-level fragment under a fixed root, the root and the outer group take rows 4 and 3 in their one-level forms; the inner group would take a two-level count no control measures, so naming it is a usage error (FC4b).
- `semantic basis`: [SPEC-2026-11-15-03](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-15-03). A group target is referenced by a group-list quantifier's or a filled-group count's operand naming it or a group containing it. A lone starred repeatable root under `NumberOfFilledGroups` is admitted in a rule and counts the root's rows, and a repeatable root is a rule target through its own star. One fixed field is admitted by `NoFieldFilled` and `AtLeastOneFieldFilled`. The goal shapes and several controls rely on each of these.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Group content and the empty row | [spec/07 §5.1](../../spec/07-repetition-and-iteration.md#51-group-presence), [spec/01 §2](../../spec/01-data-model.md#2-document--an-instance-of-the-tree)'s placement paragraph | [`EntityFillabilityControlLocks`](../../A12Kernel/Reference/Dm/EntityFillabilityControlLocks.lean) |
| A group target's references and the root as a target | [spec/07 §1.4](../../spec/07-repetition-and-iteration.md#14-the-reference-set), [§1.7](../../spec/07-repetition-and-iteration.md#17-a-group-as-error-entity) | the same |
| The count's lone starred root and the field-fill quantifiers' arity | [spec/02 A.4.9](../../spec/02-logic-and-formal-errors.md#a49-static-admission-of-group-and-field-slot-operands) | the same |
| Q2-P10's reading, explanation and result | [Q2-P10](../PLAN.md#q2-preparation-checklist) | [`FillabilityControlLocks`](../../A12Kernel/Reference/Dm/FillabilityControlLocks.lean) |
| Controls | [FC11 checkpoint](../sources/kernel-31-calibration-probes.md#src-fc11-fillability-entities) | [`EntityFillabilityControlLocks`](../../A12Kernel/Reference/Dm/EntityFillabilityControlLocks.lean) |

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** builds each goal rule by the table, encodes the goal model exactly, and answers it through Q2-P10's operation unchanged. Where its interpreter's account differs from SPEC-2026-11-15-03 or the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Options.**
  - `--field` admits a field in a repeatable root.
  - `--group <element-path>`, repeatable and combinable with `--field`, asks the question of a group, a root included.
  - A `--group` path naming a field, a `--field` path naming a group, a `--group` path whose subtree holds no field, and a `--group` path naming the inner group of FC4's two-level fragment are usage errors. So is either option naming an entity FC11 adds beside `--relevant`: a partial call skips a rule reporting on a group, and the goals' starred operands lie outside FC10's fragment (FC10b).
  - Results follow the selected entities in the order `--field` entries first, then `--group` entries, each in command-line order.
- **Result.** A group's result is Q2-P10's result with the member `field` replaced by `group`, its element path in the expanded model. A field's result keeps Q2-P10's members.
- **Admission.** The goal model is admitted as Q2-P10 admits it, and a goal admission failure remains a result, as it does there. Every other refusal and `interpreterSupport` stay as `test-data-v10` draws them.
- **Reach.** The capture measures groups of capacity two at most, one repeatable level on a goal's path, fixed and repeatable roots, the default charset and the zone `Europe/Berlin`. Other compositions the options reach, FC4's two-level models among them, rest on the pointers' general clauses.
- **Profile and bytes.** `test-data-v11` replaces `test-data-v10`, which retires.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v11`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them, and the group result's schema;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals;
    - the CLI specification's option list and `model detect-contradictions`' help, which gain `--group` and lose the exclusion wording.

    Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every input `test-data-v10` answers, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: SPEC-2026-11-15-03 is this request's semantic basis. Gate 3 requires the interpreter's agreement on its rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC11, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run the base models of the [FC11 capture](../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15) at the clock `2026-11-14T23:30:00.700Z` through `model detect-contradictions` with the table's option, under both acceptance relations. Each listed base model's own answer is `verifiedSat`. The table lists each goal answer. An explanation names its member rules by their element paths, all of them removable rules of the base model:

   | Model | Option | Goal answer |
   |---|---|---|
   | `GBox` | `--group /P/Box` | `solverReportedUnsatWithinBounds`, explained by `/P/FX` and `/P/FY` |
   | `GBox` | `--group /P` | `solverReportedUnsatWithinBounds`, explained by `/P/FX` and `/P/FY` |
   | `GRows` | `--group /P/Rows` | `solverReportedUnsatWithinBounds`, explained by `/P/Rows/RF` and `/P/RAll` |
   | `GRows` | `--field /P/Rows/X` | `solverReportedUnsatWithinBounds`, explained by `/P/Rows/RF` |
   | `GRows` | `--group /P` | `solverReportedUnsatWithinBounds`, explained by `/P/Rows/RF` and `/P/RAll` |
   | `GSub` | `--group /P/Rows/Sub` | `solverReportedUnsatWithinBounds`, explained by `/P/Rows/FX` |
   | `RRoot` | `--field /P/E` | `verifiedSat`, the witness holding two rows of `P` and `E` in at least one of them |
   | `RRoot` | `--field /P/F` | `solverReportedUnsatWithinBounds`, explained by `/P/ForbidF` |
   | `RRoot` | `--group /P/Sub` | `solverReportedUnsatWithinBounds`, explained by `/P/ForbidX` |
   | `RRoot` | `--group /P` | `verifiedSat`, the witness holding a row of `P` |
   | `FRoot` | `--group /P` | `solverReportedUnsatWithinBounds`, explained by `/P/FE` and `/P/FF` |
   | `RFlat` | `--group /P` | `solverReportedUnsatWithinBounds`, explained by `/P/ForbidE` and `/P/AllE` |

   The capture's `RNone`, a repeatable root above a repeatable group, is not a gate-1 control: `test-data-v10` refuses it `nestedRepetition` (FC4b), and gate 3 alone reads its rows.

   Each explanation's irreducibility is verified on the generator's own reduced goal models, as Q2-P9 verifies it. The capture holds, for each row, the measured goal model and its single removals under the names `<Model>-<Goal>` and `<Model>-<Goal>-without-rule-<Rule>`. Their goal rules are named `Goal…`; a12-dmkits' goal rule differs from them only in its name, code, texts and path spelling.
2. **Witness agreement.** Every witness gate 1 returns is accepted by the interpreter's replay of its goal model and, through the existing `:adapter:kernelProbe` route observing `validateFull`, by kernel 31.3.1 at the same clock, both strategies agreeing. This includes the witnesses of the reduced goal models.
3. **Evaluation.** Read the capture from this repository at the pinned revision. On each of its 579 rows the interpreter's messages equal the Kernel's in codes and multiplicity. The ten models without an artifact record the Kernel model check's refusals, which the [checkpoint](../sources/kernel-31-calibration-probes.md#src-fc11-fillability-entities) states; no gate asks the interpreter to reproduce them.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding or goal construction, is killed by a gate-1 answer. A kill is any answer other than the expected one, a changed witness shape and a goal admission failure included.
   - An instantiated but empty non-repeatable group read as content: killed by `GBox` under `--group /P/Box`, and by `GSub`.
   - An empty repeatable row read as no content: killed by `GRows`' explanation of `/P/Rows`, which then shrinks to `/P/Rows/RF`.
   - A repeatable root encoded with one row: killed by `RRoot` under `--field /P/E`.
   - A root goal built as an unstarred count, such as `NumberOfFilledGroups(/P) == 0`: killed by `GBox` under `--group /P`, since the model check refuses it.
   - A repeatable root's star written relatively: killed by `RRoot` under `--field /P/E`, since the model check refuses it.

   Two seams change no control's answer: a goal that reads only the first row of a repeatable root, and one that reads a group's instances only in the first row of a repeatable ancestor. The controls' rules treat every row alike, so a witness can always be permuted into the first row. Gate 3 judges the interpreter on rows that place content only in the second row. For the encoder the two seams stay unguarded by these controls, and the handback states how the encoding reads every row.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's acceptance gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC10 and Q3. It reports:
- per control and option, each answer and its witness or explanation;
- the mutation kill table;
- the list of constructs refused under `interpreterSupport`;
- the inputs an interpreter correction changed from their `test-data-v10` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

FC11's entities under `--relevant` (FC10b); the inner group of FC4's two-level fragment (FC4b); a field or group named by a semantic-index or keyed path; every refusal `test-data-v10` keeps; Q3's analysis; the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); certified UNSAT.
