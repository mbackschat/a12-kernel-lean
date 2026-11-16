# Conformance closure and consumer transition

This is the cross-session resumption packet: the active programme, its open items with their next steps, blockers and awaited handbacks, and the owner decisions still in force. The model-analysis consumer contract is [`MODEL-ANALYSIS-CONTRACT.md`](MODEL-ANALYSIS-CONTRACT.md); captures and handbacks are in their [source records](SOURCES.md). Closed sections keep only their anchors in [Historical navigation](#historical-navigation).

<a id="active-unit"></a>
## Next action and accepted baseline

- `active`: the [Q2 full-coverage programme](#q2-full-coverage-programme), directed by the owner on 2026-11-13.
- `priority`: by owner direction of 2026-11-15, the [performance and scalability programme](#performance-and-scalability) comes before every other item.
- `in-flight`: the [performance and scalability programme](#performance-and-scalability); FC1b `star-operators` is sent; `lists`, `joins` (blocked on FC3c) and `containing` follow, as FC1b below states.
- `awaiting`: a12-dmkits' handback of each sent request:
  - FC1b `admission`: [proposal](upstream/FC1B-ADMISSION-UPSTREAM-PROPOSAL.md).
  - FC1b `index`: [proposal](upstream/FC1B-INDEX-UPSTREAM-PROPOSAL.md).
  - FC1b `temporal`: [proposal](upstream/FC1B-TEMPORAL-UPSTREAM-PROPOSAL.md).
  - FC1b `rows`: [proposal](upstream/FC1B-ROWS-UPSTREAM-PROPOSAL.md), with its `seams` amendment.
  - FC1b `filters`: [proposal](upstream/FC1B-FILTERS-UPSTREAM-PROPOSAL.md), with its `seams` amendment.
  - FC8: [proposal](upstream/FC8-UPSTREAM-PROPOSAL.md).
  - FC9: [proposal](upstream/FC9-UPSTREAM-PROPOSAL.md).
  - FC10: [proposal](upstream/FC10-UPSTREAM-PROPOSAL.md).
  - FC11: [proposal](upstream/FC11-UPSTREAM-PROPOSAL.md).
- `owner-blocked`: [IV-P8b and IV-P8c](#interpreter-verification-checklist) wait for the owner's hand-off of their [proposal](upstream/INTERPRETER-COMPUTATION-LAWS-PROPOSAL.md).
- `baseline`: the committed Lean state passes the integrated build, `lake test` and the trust audit of the [tier gates](TESTING.md#tier-gates); the population replay follows its [cadence](TESTING.md#population-replay-cadence).
- `stop`: stop the programme at its `finish` rule. A genuine blocker keeps its item unchecked. Do not append an automatic conformance-tail programme.

<a id="performance-and-scalability"></a>
## Performance and scalability programme

Owner direction of 2026-11-15: performance and scalability are the top priority; sweeps and reviews find and fix existing issues, and guardrails keep them from returning. The trigger: `QStarOps`, a 407-field, 395-computation capture model, costs over a minute per document in the native reference and does not finish its lock in an hour, while the 119-field `QSeams` costs about 2.5 seconds per document. A native profile names the cause: the mixed computation plan recomputes, for every document, which fields each step reads, through two full field scans per field and step.

- [x] `P1 scaling guard`: [`check-scaling.sh`](../scripts/check-scaling.sh) runs [`checkScaling`](../A12Kernel/ScalingMain.lean), which lowers, plans and runs synthetic models of doubling size and fails when a phase grows more than 2.5 times per doubling; red, as intended, until P3 and P4 close.
- [x] `P2 per-document plan work`: the plan is certified, and its operand selections and filter levels made, once per model (`PreparedMixedComputationPlan`, `planned?`), with the moved forms proved equal; rules are checked once per model (`prepareAcceptance`, and `PreparedCodes` for the locks comparing capture rows, which the first build budget run caught at 127 seconds in `ComputationTableTemporalLocks`, 8.7 after); the per-document `leanOutcomes` was removed.
- [x] `P3 per-model checks`: elaborators read the model check from a [`FlatModel.Validity`](../A12Kernel/Elaboration/Flat/Validity.lean) instance, installed once per model by `planned?`, `prepareAcceptance` and `prepareCodes` and passed along the lowering and rule-checking chains the profile named; at size 32 planning fell from 1.9 seconds to 57 milliseconds and rule checking from 3.1 seconds to 61 (2026-11-16), and `validate` left the profile. A gate off those chains still runs the check per call, slower but never different; `validate` stays kernel-reducible ([LF228](LEAN-FINDINGS.md), [LF229](LEAN-FINDINGS.md)), its witnesses locked in [`ModelValidation`](../A12Kernel/Conformance/Elaboration/ModelValidation.lean).
- [ ] `P4 sweep`: the phases still superlinear and the per-document classes the profile names, then a static sweep and a cold review.
  - `lookups`: lookups by field id and by path read tables the model caches (`FlatModel.lookup`, [LF230](LEAN-FINDINGS.md)); group lookups by level, group-prefix presence and declaration ownership read them too; at size 128 rule checking fell from 495 to 150 ms and planning from 447 to 262 (2026-11-16). Reading resolves computation targets and sibling names through tables built once per model (`PathIndex`, `NameSet` in [`ModelConversion`](../A12Kernel/Reference/Dm/ModelConversion.lean)); at size 1024 it fell from 4442 to 412 ms and grows 1.5 times from 512 (2026-11-16).
  - `group lookups`: a repeatable group by path (`repeatableGroupAtPath?`) and by index field (`groupsWithIndexField`, `isIndexField`) reads the tables too, for every elaborator that places a star's refusal, a message coordinate or an operand's level; lowering, which grew about 2.3 times per doubling, now grows 2.0 times, and at size 2048 takes 9.2 instead of 13.0 billion instructions net of reading (2026-11-16). Whether a path names a repeatable group (`isRepeatableGroupPath`) reads the same table.
  - `key sets`: the key sets a plan holds are sized by their key count, not their largest key (`KeySet`), as are the tables a document's overlay files its hidden fields and placements in (`overlayKeptIndexed`), built once per document for the index preliminary and the required findings. Row environments are tested against a topology, a capacity or a domain through a hash-filed set (`SlotSet`) built once per call, where `SumOfTerms`, correlation, first-filled and row-environment selection had tested each by list membership (2026-11-16).
  - `plan`: Number steps list their reads and required producers (`fieldIds?`, `producerIds?`, each proved to agree with `referencesField` or `requiresProducer`), so operand selection files them once and ordering tests a producer by one slot read (`MixedProducerMemo`). Ordering counts pending targets, the forward check runs only over the steps the order could not run when targets are distinct (`firstForwardComputationDependency?_order`), and subtrees, deduplication, duplicate targets and new-target grouping read slot tables. At size 512 planning fell from 1153 to 325 ms; it grows 1.7 times from 512 to 1024 (2026-11-16). Other families still use their per-field and per-pending-step tests, and a same-target merge rescans the grouped steps.
  - `rule checking`: Rule checking grows about 1.9 times from size 128 to 256: `validate`'s duplicate and prefix scans file their elements once by key ([`RepeatedKeys`](../A12Kernel/Elaboration/Flat/RepeatedKeys.lean)), a flat rule's scope reads the fields it names from the tables with their positions (`FlatModel.fieldsAmong`), and `firstStarOnNamedNonrepeatable?` reads the tables; at size 256 it fell from 340 to 177 ms (2026-11-16).
  - `full validation`: it stages its index preliminary and the document its rules read once per document (`FullValidationInput`), computes the occupancy once (`FullValidationOccupancy`) and files a document's cells and rows by address (`CheckedCellIndex`), which took it from 4.8 seconds per document at size 64 to 42 milliseconds. A rule's content gate and an addressed flat leaf read the fields a condition lists (`ValidationCondition.fieldIds?`, proved to agree with `referencesField`) from the model's tables, and the document reader finds each member's declaration there. Checking a document counts repeated rows and cells in slot tables and tests row membership through a row table (`checkDocumentFast`); at size 1024 validation fell from 1121 to 119 ms per document and grows 2.5 times from 512 (2026-11-16). Leaf families listing no fields, date differences, group counts and predicates, indexed and token sources among them, still test every field per rule and document.
  - `gated domains`: a rule that cannot fire on empty rows reads its row domain from the document's occupancy as the ungated reads do (`fullValidationRowEnvironmentsCached`), where it had filtered the document's rows and tested every occupied coordinate per rule; full validation per document, counted in instructions net of rule checking, had grown 2.3 then 2.5 times per doubling from size 1024 and grows 2.0 from 2048 to 4096 (2026-11-16).
  - `per-document classes`: the per-step overlay hides the targets through a key set the plan holds (`documentForFast`), which cut `QStarOps` from 15 to 4.7 ms per document natively, and now reads its completions through placement tables layered over the input's cell index (`CellReader`), building its cell list only when walked; the state records completions newest first, and the formal-input findings and the index prepass read key sets and the model's tables. A document files its rows by level and by address once (`Document.rowTable`), which star addressing, a filtered read's ancestor test and a row step's target rows read, and a checked view carries filter depth maxima built once over its filter rows (`Document.filterDepths`, read by `filterTraversalIn`). At size 1024 computation fell from 2536 to 117 ms per document and grows 2.1 times from 512 (2026-11-16).
  - `remaining row scans`: group presence and group counts, the index defaults and candidates, an index column's rows and a keyed extent's ancestors read the row table too, and a document's written group instances are checked through a first-position table (`firstIncoherentGroupOccurrence?`) instead of against every earlier instance (2026-11-16); for the static sweep, a sparse traversal over more than 100 candidates lists its occupied rows per call, and a run application's destination checks filter the rows once per application.
  - `keyed reads`: a rule placing its error through an index key rebuilt its message cache per fired row, and each keyed read derived its index preliminary over the whole document, whose overlay, parents and rows were scanned per cell, parent and read; the guard's `selected` phase measures it. The inputs are now derived once per document (`FullValidationInput.references`, `SelectedIndexPreliminaries`), a read tests its row against its domain as a set (`fullValidationRowsContain`), an index column reads one parent's rows (`rowsUnder`), and a key's message-cache lookup reads its population's envelope, occupancy and associations prepared once (`PreparedMessagePopulation`, proved equal to `MessageIndexContext.lookup`): at 400 rows the phase fell from 889 to 8.2 billion instructions, and it grows 1.9 times per doubling at 12,800 rows (2026-11-16).
  - `keyed read cost`: the population replay, of small documents, retires 6% more instructions for the hashing (527 to 558 billion, 2026-11-16).
  - `preliminary lookups`: a preliminary's staged defaults and findings, and its placements' cells, are filed by address once, so each lookup reads one slot, and the `selected` phase, whose parents carry empty keys, doubles linearly; filing the defaults alone took it over 6400 rows from 93 to 59 billion instructions, and the population replay, whose documents mostly stage neither, costs 1% more (558 to 563 billion, 2026-11-16).
  - `other keyed reads`: open; a keyed read reached outside an ordinary rule's addressed context still derives its index preliminary per read: field-fill lists, FirstFilled comparisons, date-range overlap, a keyed extent's column reader (`resolveSemanticIndexColumnWith`) and the parallel steps.
  - `replay`: the population replay checks its rules (`checkedReplayRules`) and lowers, plans and attributes its computations once per request, with the model's check installed once, and per document builds full validation's input once for every rule and files the Kernel's messages and outcomes by attribution; a field's internal message name (`messageFieldNames`) is assigned in near-linear time. Over the 620 retained requests its output is unchanged and it retires 597 instead of 2,241 billion instructions, and `QStarOps` replays in 17 seconds (2026-11-16). Still per document: the message-cache inputs a selected operand's rows read are derived per rule (`fullMessageReferenceInputs`), as a parallel rule's reference projection derives its preliminary, and the internal names are assigned per document rather than per model.
  - `locks`: `PowerScaleRangeLocks` and `ComputationTableStarOperatorLocks` build for about 70 seconds alone (2026-11-16); `NestedGroupCountLocks` spent 81 of its 101 profiled seconds visiting every position of a 40³ declared domain per parent, linear in the domain, and now covers 12³; a static sweep for the same classes starts with the lock modules that check rules or prepare a string context inside a loop over rows.
  - `review`: a cold review of the programme's changes.
- [x] `P5 guardrails`: closed 2026-11-16; [LF228](LEAN-FINDINGS.md) and the CLAUDE.md rule state the classes, and [`check-build-budget.sh`](../scripts/check-build-budget.sh) and [`check-scaling.sh`](../scripts/check-scaling.sh) run in every [Tier 1 gate](TESTING.md#tier-gates).

<a id="q2-full-coverage-programme"></a>
## Q2 full-coverage programme

Owner direction of 2026-11-13: Q2's three operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, cover the whole language kernel 31.3.1 admits, not only `test-data-v1`'s fragment. The [refusal list](MODEL-ANALYSIS-CONTRACT.md#refusals) is the programme's denominator; each item removes one refusal, and its contract is a section of [`MODEL-ANALYSIS-CONTRACT.md`](MODEL-ANALYSIS-CONTRACT.md).

- `finish`: no Q2 operation answers `unsupported` for a model that builds on kernel 31.3.1, measured by running all three over every retained capture model, and every former refusal is admitted with kernel-captured controls and Lean locks. Answer strength is not coverage: an UNSAT answer stays a solver report within the searched row bounds, which may be set to a group's declared capacity, and contradiction detection keeps returning one explanation.
- `send`: by the owner's standing authorization of 2026-11-13, for this programme and, under the owner's full-control direction of the same day, for Q2-P11 and Q3, each upstream request is posted to a12-dmkits once its implementer dry run passes without blockers; the proposal's Status line records its draft, sent message and pin. A push still needs an explicit request.
- `loop`: per item, (a) the contract in [MODEL-ANALYSIS-CONTRACT.md](MODEL-ANALYSIS-CONTRACT.md), with controls measured on kernel 31.3.1 and locked in Lean, verdict cells or domains closed in spec/ where a cell is `not stated`; (b) a temporary upstream proposal, dry-run until clean, then sent; (c) the handback verified independently and accepted. Items whose contracts share a mechanism may share one request.
- `fix-here`: by owner direction of 2026-11-13, every gap or defect an item exposes in this repository, in spec/, Lean, evidence or docs, is fixed here red/green within that item, not deferred; a12-dmkits' code stays a12-dmkits' and is changed only by request.
- `order`: by excluded models and dependency; a later item does not start its contract before the earlier item's request is sent.
  - `count`: measured at `580f2facd` over the 682 distinct retained capture models: 155 inside `test-data-v1` and two that build no model; among the rest the sole excluding feature is a computation for 80, a date for 56, an index for 26, nested repetition for 25, relative requiredness for 5, a custom condition for 2, a refused rule for 1 and a pattern for 1.
- [ ] `FC0 gap triage`: every open gap-shard bullet (124 on 2026-11-13), every `not stated` cell of spec/14 (363 over 93 operators) and every `external evidence pending` item is assigned to the FC item whose constructs it touches, or to FC13 when no Q2 answer reads it, and closed there by measurement and Lean red/green, or kept only as a host boundary with its reason; the [residual routing table](#remaining-gap-routing) records each family's FC owner. The spec/14 cells go by column: D to FC2, K to FC3, T to FC4 and FC7, W and R to FC7, X to FC10, F and O to FC13, since message typing and fill-to-fix decide no Q2 answer, and the rest to the item of the operator's family. Each item triages its own bullets and cells when it starts. Order within an item follows risk and the likelihood that a measurement finds something new.
  - `unassigned`: the root-iteration and reader-difference refusals have no FC owner yet ([refusals](MODEL-ANALYSIS-CONTRACT.md#refusals)).
- [x] `FC1 computations` (80): closed 2026-11-15; accepted by the [first](sources/inbound-test-data-generator.md#src-inbound-2026-11-14) and [tables](sources/inbound-test-data-generator.md#src-inbound-2026-11-15a) handback reviews; contract [FC1](MODEL-ANALYSIS-CONTRACT.md#fc1-computations) and [FC1 `tables`](MODEL-ANALYSIS-CONTRACT.md#fc1-tables).
- [ ] `FC1b remaining computation tables`: Q3's analysis for the targets FC1's `tables` request leaves refused, split by mechanism into requests; contract [FC1b](MODEL-ANALYSIS-CONTRACT.md#fc1b).
  - `decomposition`: decided 2026-11-15, in this order: `admission`, `index`, `temporal`, `rows`, `filters`, `joins` (spec/09 §5.4's keyed parallel joins) and `containing` (the group reads the replay disturbs). Custom targets follow FC9, and constructs the profile refuses follow their items, beside FC7d.
  - `order`: `filters` went ahead of `joins` on 2026-11-15, since a keyed join needs a second indexed repeatable group, which Q2 admits only once FC3c lands.
  - `sent`: `admission`, `index`, `temporal`, `rows` and `filters`, each awaiting a12-dmkits' handback ([`awaiting`](#active-unit)).
  - `seams`: closed 2026-11-15: the owner asked that the sent `rows` and `filters` requests leave no seam unguarded; both proposals now carry the [`seams`](MODEL-ANALYSIS-CONTRACT.md#fc1b-seams) controls and operator restriction and await the handback.
  - `star-operators`: the [operators over a star](MODEL-ANALYSIS-CONTRACT.md#fc1b-star-operators) the `rows` and `filters` requests leave refused, with controls captured, their answers judged and locked; its [proposal](upstream/FC1B-STAR-OPERATORS-UPSTREAM-PROPOSAL.md), narrowed to single-star field lists, is sent and awaits a handback.
  - `lists`: an operand list mixing a star with other operands, split from `star-operators` on 2026-11-16 ([`lists`](MODEL-ANALYSIS-CONTRACT.md#fc1b-lists)); the star-operator capture's `Mix…` tables read its order through eight operators, and it needs controls for `FirstFilledValue` over an unfiltered star and for a list holding a filtered star before its request.
  - `joins`: blocked on FC3c.
  - `containing`: a group-presence operator or group count over a group the replay places a probe in or an ancestor of one; it needs a replay that leaves every original group's content and the original schedule unchanged, measured first.
- [x] `FC2 dates and times` (56): closed 2026-11-14; accepted by the [FC2 handback review](sources/inbound-test-data-generator.md#src-inbound-2026-11-14b); contract [FC2](MODEL-ANALYSIS-CONTRACT.md#fc2-dates-and-times).
- [ ] `FC2b Base Year bounds`: a model declaring a Base Year outside 1 to 9999, admitted out of FC2's `baseYear` refusal.
  - `report`: FC2's handback replayed the Base Year bounds capture's 24 rows report-only at a12-dmkits `853d6eca7`: 17 agree and seven differ, `BY_big`'s `dayMonth` and the `seeded`, `unseeded` and `monthOnly` rows under `BY_m1` and `BY_z`; the interpreter's corrections for them are FC2b's.
  - `semantics`: Lean represents the documents the Kernel admits below 1 and the year-completing read's fault in validation and computation, and the computation reading a stored day and month that is formally invalid under 10000, as [SG6](gaps/numeric-and-temporal.md#gap-sg6)'s Base Year bullet states; other yearless carriers, constants and comparisons, and years beyond those measured, are measured first.
  - `next`: an FC2b request lifts the refusal once the semantics agree with a capture of those carriers.
- [x] `FC3 index fields` (26): closed 2026-11-15; accepted by the [FC3 handback review](sources/inbound-test-data-generator.md#src-inbound-2026-11-15); contract [FC3](MODEL-ANALYSIS-CONTRACT.md#fc3-index-fields).
- [ ] `FC3b index defaults`: an Enumeration index declaring a non-empty `sValue`, admitted out of FC3's narrowed `indexRoles`.
  - `semantics`: the [index-default checkpoint](sources/kernel-31-calibration-probes.md#src-fc3-index-default) and [spec/03 §B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique): staged as written for a repeatable group's lone row and wherever a non-repeatable nomination's mandatory check would fire, which it replaces; a compute call reads a non-repeatable default only where its referenced fields give the group content ([table admission](sources/kernel-31-calibration-probes.md#src-fc1b-table-admission)); a padded or blank `sValue` stages a filled text no value carries and no document can type.
  - `report`: FC3's handback replayed the index-default capture's 34 rows report-only at a12-dmkits `09a5d5d61`: 31 agree and three differ, `DComp`'s `empty` in its computation outcome and `DNest`'s and `DRoot`'s `emptyN` in validation; the interpreter's corrections for them are FC3b's.
  - `controls`: `IPad` and `IPadRep` of that capture, each satisfiable only by its index left to its padded default.
  - `open`: whether a computation's generated validation rule reads a non-repeatable default, and how field fillability's goal reads a staged default, `FieldNotFilled` and a starred count alike; each measured before the request.
- [ ] `FC3c index compositions`: an indexed repeatable root, every nomination placement FC3's request does not admit, Date, Time, Boolean, Confirm, DateTime, date-fragment and DateRange indexes, a Number index or key allowing leading zeros, a custom-typed index, a nomination spelled as a path, a second nomination on or below a repeatable group with the keyed joins it may open, and every semantic-index operand, admitted out of FC3's narrowed `indexRoles`.
  - `static`: FC3's handback ran a12-dmkits' portable checker over the keyed-read gate's 20 and the sweep's 198 rows: 61 matching refusals, 156 inconclusive and one other refusal class on `dday-cat`, the Kernel's category refusal against the checker's constants-only one, which a12-dmkits' DG188 carries.
  - `semantics`: [spec/07 §2](../spec/07-repetition-and-iteration.md#2-parallel-iteration--joining-two-repeatable-groups-by-key)'s keyed outer join, its frames, kind pairs and per-token visits, and [spec/08](../spec/08-paths-and-references.md#the-key-and-the-index-group)'s key over a root or fixed group's index.
  - `keyed reads`: the [key checkpoint](sources/kernel-31-calibration-probes.md#src-fc3-index-keys)'s `LK`, `LC`, `KIn` and `NK` measure the reading loci and literal spellings; the request names a keyed no-match's message pointer in its result bytes and qualifies the sibling locus by [spec/07 §1.3](../spec/07-repetition-and-iteration.md#13-evaluation-domains)'s capacity rule, measuring a sibling group above five slots and a keyed level's share of the declared product.
  - `open`: whether a keyed read over a non-repeatable group's index reads a clean no-match or UNKNOWN when that group is absent or holds nothing; whether an indexed repeatable root's key is required per instance and unique across instances; whether retained leading-zero Number keys such as `007` and `7` collide in the uniqueness check; uniqueness and keyed-read identity over the excluded kinds, a Boolean index with custom stored values and temporal keys whose spellings coincide across formats or kinds (`MMdd` beside `ddMM`) among them; a present root group nominating its own index while holding nothing; each measured before the request, with controls and mutants for the join.
- [x] `FC4 nested repetition` (25): closed 2026-11-15; accepted by the [FC4 handback review](sources/inbound-test-data-generator.md#src-inbound-2026-11-15b); contract [FC4](MODEL-ANALYSIS-CONTRACT.md#fc4-nested-repetition).
- [ ] `FC4b nested compositions`: parent-relative requiredness in a nested model, three or more repetition levels, a repeatable root above a repeatable group, further repeatable groups beside the two levels, fixed groups between the root and the inner group's fields, the inner group's fillability goal, and filters, `@From`, `$` correlation, `CurrentRepetition`, index nominations, semantic-index reads and computations over an inner level, admitted out of FC4's narrowed `nestedRepetition` once each is measured as a Q2 control.
  - `triage`: the gap bullets on deeper key and count topology ([SG9](gaps/paths-and-groups.md#gap-sg9), [SG13](gaps/paths-and-groups.md#gap-sg13), [SG19](gaps/paths-and-groups.md#gap-sg19)), a row the selected group lacks below a key, keyed group-reference profiles and selectors below a key.
- [x] `FC5 relative requiredness` (5): closed 2026-11-16; accepted with FC6 by the [FC5/FC6 handback review](sources/inbound-test-data-generator.md#src-inbound-2026-11-16), `test-data-v6`; contract [FC5](MODEL-ANALYSIS-CONTRACT.md#fc5-relative-requiredness). The request file was then deleted, its last text being at `687ffff64`.
- [x] `FC6 global role`: no retained model uses it (measured 2026-11-13); closed 2026-11-16; accepted with FC5 by the [FC5/FC6 handback review](sources/inbound-test-data-generator.md#src-inbound-2026-11-16); contract [FC6](MODEL-ANALYSIS-CONTRACT.md#fc6-global-role).
- [x] `FC7 refused operator shapes`: closed 2026-11-16; accepted by the [FC7 handback review](sources/inbound-test-data-generator.md#src-inbound-2026-11-16b), `test-data-v7`; contract [FC7](MODEL-ANALYSIS-CONTRACT.md#fc7-operator-shapes). The request file was then deleted, its last text being at `f568e0e4a`. The spec/14 T cells still `not stated` on refused operator shapes are FC7's.
- [ ] `FC7c nested power base`: `nestedPowerBase` stays refused until [SG5](gaps/numeric-and-temporal.md#gap-sg5)'s nested power base has a Lean representation and a decided runtime account.
- [ ] `FC7d computation-table shapes`: Q3's `model analyze-computations` admits FC7's shapes and FC8's pattern conditions once each lands, with Q3 controls built on the operator-control capture's computation models and `PatComp`.
- [ ] `FC8 patterns` (1): sent, awaiting a12-dmkits' handback; [proposal](upstream/FC8-UPSTREAM-PROPOSAL.md), contract [FC8](MODEL-ANALYSIS-CONTRACT.md#fc8-patterns).
- [ ] `FC8b patterns outside the fragment`: lookaround, backreferences, boundaries, inline flags, Unicode properties, `\R`, `\h`, `\v` and class intersections, each measured on kernel 31.3.1 and given a Lean meaning before `patternOutsideFragment` retires; a backreference is not regular, so its exact account needs its own representation.
- [ ] `FC9 custom conditions and validators` (2): the callback registry decided by the owner on 2026-11-15; sent, awaiting a12-dmkits' handback; [proposal](upstream/FC9-UPSTREAM-PROPOSAL.md), contract [FC9](MODEL-ANALYSIS-CONTRACT.md#fc9-callbacks).
- [ ] `FC9b callbacks in computations`: a computation reading or writing a Custom field or holding `Valid` or `Invalid`, measured on kernel 31.3.1 through compute and the generated rule before `customFieldInComputation` retires.
- [ ] `FC10 partial validation`: the relevant-set question decided by the owner on 2026-11-15; sent, awaiting a12-dmkits' handback; [proposal](upstream/FC10-UPSTREAM-PROPOSAL.md), contract [FC10](MODEL-ANALYSIS-CONTRACT.md#fc10-partial-validation).
- [ ] `FC10b partial extents`: multi-cell operators' extent predicates and group operands (spec/10 §5.4–§5.7), keyed reads and the index default, parallel rules, computations, root-target rules, parent-relative requiredness, `CurrentRepetition`, `CustomCondition` and custom field types under a partial call, each measured on kernel 31.3.1 before its partial refusal retires.
  - `triage`: the partial-call halves of the keyed group-reference profiles.
- [ ] `FC11 fillability entities`: field fillability's excluded groups and fields in a repeatable root group, the entity question decided by the owner on 2026-11-15; sent, awaiting a12-dmkits' handback; [proposal](upstream/FC11-UPSTREAM-PROPOSAL.md), contract [FC11](MODEL-ANALYSIS-CONTRACT.md#fc11-fillability-entities).
- [ ] `FC12 corpus closure`: the `finish` measurement.
- [ ] `FC13 gaps no Q2 answer reads`: the families the triage found outside every Q2 answer, which judges only message presence and severity: message construction and its parameter grammar (SG10, SG25), mandatory information (SG14), retained correspondence (SG12) and SG16's application and result-partition bullets; each closed here by measurement and Lean, or kept as a host boundary with its reason.
  - `triage`: also the index static diagnostic classes and orders, the dangling index-name gate, the two-keyed overlap's missing class and SG29's transport and message-cache boundaries, since the model check refuses either way or the output carries no acceptance, and SG17's and SG20's transformation and diagnostic-transport bullets.

<a id="interpreter-verification-checklist"></a>
## Interpreter verification checklist

Chosen by the owner on 2026-11-12: a12-dmkits' interpreter is compared with kernel 31.3.1 over this repository's retained corpus, and every disagreement is classified and disposed; the code and the fixes are a12-dmkits'.

- [x] `IV-P1`–`IV-P3` relation, corpus and power control: closed 2026-11-12 with IV-P4 ([corpus sample](sources/cross-layer-routes.md#src-interpreter-corpus-sample)).
- [x] `IV-P4 baseline request`: closed 2026-11-12 ([baseline](sources/cross-layer-routes.md#src-interpreter-baseline)).
- [x] `IV-P5 power range in Lean`: closed 2026-11-12 ([checkpoint](sources/kernel-31-calibration-probes.md#src-power-scale-range)).
- [x] `IV-P6 classification` and `IV-P7 fix request`: closed 2026-11-13 ([fixes](sources/cross-layer-routes.md#src-interpreter-fixes)).
- [x] `IV-P8 law properties`: closed 2026-11-13 ([law properties](sources/cross-layer-routes.md#src-interpreter-law-properties)).
  - `deferred`: validity following ERROR severity alone, which `DmInterpreter` exposes no verdict for; negation exclusivity and exhaustiveness, whose complement lives outside the multiplatform pack.
- [ ] `IV-P8b computation law property`: the stored-value law as a [temporary proposal](upstream/INTERPRETER-COMPUTATION-LAWS-PROPOSAL.md), settled on 2026-11-14 without a new measurement: it observes the target after applying `compute`'s outcomes, with a producer computing a clean no value beside a filled stored cell read by a group-presence consumer, where only a skipped strip shows ([spec/09 §3.1](../spec/09-computations.md#31-a-precondition-clear-cascades-as-empty)). Its second dry run found no blocker.
  - `blocked-on`: the owner's hand-off, since the programme's `send` rule does not cover the interpreter checklist.
- [ ] `IV-P8c self-validation typing property`: the computed Number target's self-validation law, rejoined to the [IV-P8b proposal](upstream/INTERPRETER-COMPUTATION-LAWS-PROPOSAL.md) as C1 after the growth model gained the `Sum`'s fall ([shrink checkpoint](sources/kernel-31-calibration-probes.md#src-self-validation-sum-shrink)). Its slice froze at the second cold dry run: a fixed group below a starred level, a nested, filtered or multi-operand `Sum` and scales other than 0 are its non-goals.
  - `blocked-on`: the owner hands IV-P8b and IV-P8c off together.

<a id="remaining-gap-routing"></a>
## Residual routing

Each SG family's full-coverage owner in the programme. The former K and consumer columns and the D01–D24 exclusion table are at the [revision that last held them](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#remaining-gap-routing).

| Gap family | Full-coverage owner |
|---|---|
| SG4, SG18, SG16 | FC1; SG16's application and result-partition bullets FC13 |
| SG5, SG27 | FC1, FC7 |
| SG6, SG21, SG23 | FC2 |
| SG7, SG8 | FC7, FC8, FC9 |
| SG25, SG10 | FC13 |
| SG11 | FC9 |
| SG9, SG29, SG19 | FC3, FC4b, FC7 |
| SG13, SG17, SG20 | FC4b, FC7, FC13 |
| SG15 | FC1 |
| SG14 | FC13 |
| SG28 | none: no open SG28 bullet, measured 2026-11-13 |
| SG12 | FC12, FC13 |

<a id="build-audit-deferrals"></a>
## Deferred build work

These wait on their named triggers and do not interrupt the programme. B01–B03 come from the owner-approved build audit of 2026-10-22.

- [ ] **B01 — single CI evidence replay.** With the next change that touches [the CI workflow](../.github/workflows/lean_action_ci.yml), delete its explicit `lake test` step: lean-action's auto-configuration already runs `lake test`.
- [ ] **B02 — vocabulary distinctness cost.** When `KernelStaticDiagnostic` passes about 350 classes or [its laws module](../A12Kernel/Proofs/StaticDiagnostic.lean) peaks above about 2.5 GiB, move the distinctness check to the conformance lane as a `native_decide` lock. Nothing consumes it as a theorem. That module's comment records why the cheaper kernel routes measured slower.
- [ ] **B03 — line budget and comments.** If WHY-comments are cut to keep a module under the 800-line review target, count only code lines for that target and keep the 1,200-line ceiling on all nonblank lines.
- [ ] **B04 — presence-polarity owner.** The presence-polarity classification is written twice, in `omissionLeafPointers` and `ParallelFieldReference.reads`, which agreed when last compared; extract one owner as its own change when either changes.
- [ ] **B05 — custom-condition name admission.** Custom-condition name admission is written in four lowerings; extract one owner as its own change when a fifth carrier needs it.

## Historical navigation

Each anchor below names a closed section. Its full text is at revision `e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6`, read with `git show e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6:docs/PLAN.md` or through the linked permalink.

<a id="single-track-breadth-queue"></a>
- The [K-era priority and closure rules](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#single-track-breadth-queue) and the context groups beside them; the live order is the programme's `order` rule above.

<a id="remaining-conformance-checklist"></a>
<a id="k17--model-declarations-and-static-denominator"></a>
<a id="k18--customcondition-callback-contract-and-calibration"></a>
- [K01–K22](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#remaining-conformance-checklist), the conformance checklist, closed on 2026-10-25 by K22; the open remainder of each family is in its [gap shard](SEMANTICS-GAPS.md).

<a id="consumer-development"></a>
- [After K22 — consumer development](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#consumer-development): U01 closed after M4 ([close](consumer-probes/EXECUTE.md#run-u01-close)), U02 closed on 2026-10-30 ([close](consumer-probes/EXECUTE.md#run-u02-close)) and U03 closed on 2026-10-30 ([close](consumer-probes/EXECUTE.md#run-u03-close)).

<a id="measured-divergence-milestone"></a>
- The [measured-divergence milestone](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#measured-divergence-milestone), closed on 2026-10-31; its unmeasured extensions are bullets in [SG9](gaps/paths-and-groups.md#gap-sg9) and [SG7](gaps/strings-and-messages.md#gap-sg7).

<a id="kernel-31-migration"></a>
- The [kernel 31.1.1 migration](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#kernel-31-migration), decided on 2026-11-02, its batches landed by 2026-11-04, the worked example of the [upgrade playbook](KERNEL-UPGRADE-PLAYBOOK.md); the 30.8.1 account is frozen at tag `kernel-30.8.1-final`.

<a id="kernel-313-migration"></a>
- The [kernel 31.3.1 migration](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#kernel-313-migration), decided and closed on 2026-11-07: the theory asserts the single floor kernel 31.3.1, the 31.1.1 account is frozen at tag `kernel-31.1.1-final`, and [`SOURCES.md`](SOURCES.md) owns the kernel pin.

<a id="next-consumer-decision"></a>
- [Next consumers](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#next-consumer-decision): the owner's order of 2026-10-30, Q2 first, then Q1 and Q3, is complete; the consumer and its trust anchor are in the [contract](MODEL-ANALYSIS-CONTRACT.md#consumer).

<a id="q2-preparation-checklist"></a>
- The [Q2 preparation checklist](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#q2-preparation-checklist), Q2-P1 to Q2-P12, closed on 2026-11-14 with Q2-P12. Its contract is in [`MODEL-ANALYSIS-CONTRACT.md`](MODEL-ANALYSIS-CONTRACT.md): Q2-P1 to Q2-P6 as [Q2](MODEL-ANALYSIS-CONTRACT.md#q2-generate-test-data) and its [refusals](MODEL-ANALYSIS-CONTRACT.md#refusals), Q2-P9 as [contradiction explanations](MODEL-ANALYSIS-CONTRACT.md#q2-contradictions), Q2-P10 as [field fillability](MODEL-ANALYSIS-CONTRACT.md#q2-field-fillability), Q2-P11 as [Q1](MODEL-ANALYSIS-CONTRACT.md#q1-rule-reachability) and Q2-P12 as [Q3](MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables).
- Its acceptance records: Q2-P7 [Q2](sources/inbound-test-data-generator.md#src-inbound-2026-11-11e), Q2-P9 [contradictions](sources/inbound-test-data-generator.md#src-inbound-2026-11-12), Q2-P10 [fillability](sources/inbound-test-data-generator.md#src-inbound-2026-11-12a), Q2-P11 [reachability](sources/inbound-test-data-generator.md#src-inbound-2026-11-13) and Q2-P12 [computation tables](sources/inbound-test-data-generator.md#src-inbound-2026-11-14a).

<a id="u01-plan"></a>
<a id="u02-plan"></a>
<a id="spec-rewrite-plan"></a>
- The [U01 plan](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#u01-plan), the [U02 plan](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#u02-plan) and the [spec rewrite plan](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#spec-rewrite-plan), all closed; that revision alone holds the evaluator packets' versions and `MANIFEST.sha256` digests, and [`../reviews/`](../reviews/) holds the rewrite's audit, chapter notes and closure tables.

<a id="reconciliation-checklist"></a>
<a id="ordered-checklist"></a>
<a id="deferred-work"></a>
- The completed R/C records and detailed C exclusions are retained in the [frozen prior plan](https://github.com/mbackschat/a12-kernel-lean/blob/126404f220f7c78fb7eff68c1356340120105ab7/docs/PLAN.md).
