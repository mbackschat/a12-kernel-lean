# Inbound handback provenance

[Source registry](../SOURCES.md) owns authority and drill routing. The retained handbacks and historical Git stubs below preserve their original receipts and claim limits. Handbacks on a12-dmkits' test data generator (Q2) from 2026-11-11 on are in [their own shard](inbound-test-data-generator.md), since this one reached its size bound.

<a id="inbound-2026-10-09-reconciliation"></a>
## 2026-10-09 ledger reconciliation

- `source`: Owner-delivered `a12-kernel-lean-spec-corrections-2026-10-09.md`, SHA-256 `523c6de0964ca3b76fc358bfd4f6f5fa45a4da7f3b638a3b4f3f86b235cdec52`; peer baseline last read by its author was local `f0e75563`. The handback covers 23 entries through SPEC-2026-10-09-08, not the later SPEC-2026-10-09-09.
- `route`: Kernel 30.8.1 through peer static `RuleValidator`/checkConsistency and runtime differentials. Dynamic Groovy is the runtime anchor; static Java and the peer interpreter are co-evidence. Exact committed findings and test assertions were inspected locally; no peer test or Kernel process was run here.
- `disposition`: The [ledger at `e2bc04e5`](https://github.com/mbackschat/a12-kernel-lean/blob/e2bc04e5cefbcce7b380a1c8f0687b5c2cd4a730/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md) retains 21 accepted receipts and two answered receipts from this handback. These receipts do not claim complete interpreter parity or a new Lean population replay.
- `limit`: Client-SPI extensible-String constructor conversion and host bounds remain source-derived. Custom-condition factory shadowing and first-match fallback have no peer harness counterpart; interpreter preparation refusal remains declared policy.

| Entry suffix (`SPEC-2026-`) | Reviewed peer revision | Finding / executable lock |
|---|---|---|
| 10-05-01 | `f641cc24f` | KF526; KF515; `ConstructionArgumentPhaseDiffTest` |
| 10-06-01 | `f641cc24f` | KF52; `CustomConditionRegistrationReachLawsTest` |
| 10-06-02 | `f641cc24f` | KF209; `PartialBooleanValueCountDiffTest` |
| 10-06-03 | `f641cc24f` | KF527; `PartialProductCapacityDiffTest`, `PartialFillWalkRelevanceDiffTest` |
| 10-06-04 | `a1b2f45cb` | KF523; `DateComponentRelevanceDiffTest` |
| 10-06-05 | `a1b2f45cb` | KF402; KF523; `CheckerSelectedDateValidityAgreementTest`, `DateComponentRelevanceDiffTest` |
| 10-07-01 | `dce1d1bc6` | KF20; `ParentScopedIndexColumnDiffTest` |
| 10-07-02 | `dce1d1bc6` | KF522; IF376; `SelectedMessageReferenceDiffTest` |
| 10-07-03 | `dce1d1bc6` | KF64; `SelectedIterationGuardLawsTest` |
| 10-07-04 | `a1b2f45cb` | KF525; `FilterTemporalLiteralFailureDiffTest` |
| 10-07-05 | `323f53439` | KF325; `CheckerOverlapIdentityAgreementTest`, `CapturedGroupListDuplicateTest` |
| 10-08-01 | `a1b2f45cb` | KF261; `BaseYearExtractorAdmissionDiffTest`, `TemporalExtractorBaseYearGateLawsTest` |
| 10-08-02 | `a1b2f45cb` | KF524; `DifferenceOperandFailureOrderDiffTest` |
| 10-08-03 | `323f53439` | KF388; `CheckerOverlapIdentityAgreementTest` |
| 10-08-04 | `62a2b930a` | KF396; `CheckerEnumerationAdditionAgreementTest` |
| 10-09-01 | `62a2b930a` | KF390; KF401; `CheckerListAdmissionOrderAgreementTest`, `ValueListGateOrderTest` |
| 10-09-02 | `323f53439` | KF407; `CheckerComparisonOperandShapeAgreementTest` |
| 10-09-03 | `b455738d8` | KF375; KF353; `CheckerPostParseOrderAgreementTest` |
| 10-09-04 | `d81792669` | KF51; `UnregisteredPredefinedTypeAbortDiffTest` |
| 10-09-05 | `d132307f7` | KF533; `IterationBindingLawsTest`, `CheckerIterationBindingAgreementTest` |
| 10-09-06 | `d132307f7` | KF417; KF348; `CheckerIterationBindingAgreementTest`, `IterationBindingLawsTest` |
| 10-09-07 | `31d74336c` | KF535; `FirstFilledIndexNoMatchPolarityDiffTest` |
| 10-09-08 | `31d74336c` | KF536; `DeeperErrorFieldIterationDiffTest` |

- `drill`: Revisions resolve in the read-only [peer checkout](../../../a12-rulekit). Findings are in [KERNEL-FINDINGS](../../../a12-rulekit/docs/KERNEL-FINDINGS.md); test class names above locate the committed adapter, rulekit or DSL owners with `git ls-tree` at the named revision. The receipt's revision is authoritative if a current file changes.

<a id="inbound-2026-10-09-extensions"></a>
## 2026-10-09 additional observation boundaries

| Family | Reviewed peer revisions and locks | Adopted result and limit |
|---|---|---|
| Enumeration concatenation, KF530/KF396 | `797f0855b`, `8701f31d5`, `cd1de7570`, `29b665a47`; `EnumConcatenationDiffTest`, `KeyedEnumerationConcatenationLawsTest` | Stored values, not labels, contribute to admitted direct/keyed/first-filled concatenations; empty contributes no text, wholly empty clears. Categories contribute their projected values. |
| Temporal extraction, KF529/KF261 | `6ccb833b8`, `82943e3e8`, `a1b2f45cb`; `CheckerTemporalExtractorAgreementTest`, `BaseYearExtractorAdmissionDiffTest` | Partial precision precedes numeric component-format admission; projections have their separate format gate. Clock fields share the 1970 anchor. Yearless range interpretation FROM permits Year extraction without Base Year; TO was not measured. |
| Filter traversal, KF528 | `40a510808`; `FilterMissingSlotDiffTest` | Small finite-capacity filters can evaluate unstored coordinates; extent follows per-depth maxima across stored parents/groups, with a minimum of one. The original read-only scope interpretation is superseded by the [programme/target-subtree observations](#src-inbound-2026-10-09a); [H10-R6](../gaps/paths-and-groups.md#gap-sg17-closure-matrix) owns reconciliation. |
| Partial field/group traversal, KF527 | `f641cc24f`; `PartialProductCapacityDiffTest`, `PartialFillWalkRelevanceDiffTest` | Declared missing slots retain coverage obligations. First-filled, fill quantifiers, wildcard-only aggregates and products keep distinct gates. No Having traversal claim follows from this matrix. |
| Keyed temporal fields, KF531 | `daf2b8d4c`, `a57343dc7`; `KeyedTemporalOperandDiffTest`, `KeyedTemporalOperandLawsTest` | Selected partial-Date interpretation and text constructor components preserve selection, empty, poison and phase rules; Number keys and partial validation were not measured. |
| Captured operand slots, KF534 | `d00e02415`, `3e8f5a366`, `24157369b`; `CorrelatedFieldOperandDiffTest`, `CorrelatedTypedRefSlotDiffTest` | Captures retain the rule row through coercions, range operations, presence, memberships, patterns, concatenation, arithmetic, groups and constructor components. Named Valid is admission-only; keyed filter reads remain forbidden. |
| Constructor grammar, KF532/KF423 | `6979aa829`, `907c082b9`; `CheckerConstructorComponentAgreementTest`, `TemporalComponentGrammarTest` | Entity/quoted-constant/extractor grammar, parse-before-slot precedence, both conflicting orders and split-year widths/bounds are corroborated. No claim that an arbitrary numeric expression is a component. |
| Peer model readback | `d00e02415`, `9b771e466`, `3e8f5a366`, `29b665a47`, `b8954e248`, `006172739`; aggregate-pair, comparison-left and selected-Boolean read tests | Previously Opaque author/readback shapes now convert upstream. Historical captures remain unchanged; no Kernel verdict or Lean conformance gain is implied. |

- `filter-cache-source`: CalculationCommand (`a12-kernel` `cb66e51:kernel-rt/kernel-core-runtime/src/main/java/com/mgmtp/a12/kernel/core/rt/_30_8/internal/core/CalculationCommand.java`), `getEntityFullNamesNotRemovedFromData` / `getFieldFullNamesRelevantForCalculation`, retains ancestor groups of all expanded operand and target fields before evaluation. GroupFillCache (`a12-kernel` `cb66e51:kernel-rt/kernel-core-runtime/src/main/java/com/mgmtp/a12/kernel/core/rt/_30_8/internal/core/GroupFillCache.java`), `propagateEntityFilled` / `updateHighestRepetition`, supplies shared maxima by full group depth, defaulting to one.
- `filter-iterator-source`: RuntimeController (`a12-kernel` `cb66e51:kernel-rt/kernel-core-runtime/src/main/java/com/mgmtp/a12/kernel/core/rt/_30_8/internal/core/RuntimeController.java`), `setzeEndIndicesAufMaxGesetzt` / `combineFeldListe`, chooses bounds and consumer policy. EbenenIterator (`a12-kernel` `cb66e51:kernel-rt/kernel-core-runtime/src/main/java/com/mgmtp/a12/kernel/core/rt/_30_8/internal/util/EbenenIterator.java`) owns the threshold of 100, one-kept-successor prefetch and sparse reset behavior; a physical-row list is not an implementation of that sparse iterator.
- `filter-calibration-limit`: These loci use the [pinned Kernel revision](../SOURCES.md). KF528 establishes the original small-profile outcomes; the [follow-up](#src-inbound-2026-10-09a) calibrates target-only, unreached-operand and fixed-depth extensions and adds target-subtree influence. Large sparse traversal and partial relevance remain separate from that empirical matrix.

- `implementation-boundary`: These are reviewed upstream observations, not newly retained Lean replay rows. Existing implementation owners keep their finite carriers. [Temporal residuals](../gaps/numeric-and-temporal.md#gap-sg6) and [Having residuals](../gaps/paths-and-groups.md#gap-sg17-closure-matrix) retain the newly actionable checks; outbound receipts do not close them implicitly.

### Reviewed inbound batches through 2026-09-08

Deleted from this hub; the records' full text is `docs/archived/SOURCES-REVIEWED-BATCHES-THROUGH-2026-09-08.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing citation resolving.

<a id="reviewed-numeric-scale-continuity"></a>
- Reviewed numeric-scale continuity
<a id="reviewed-pointer-and-operator-domain-batch"></a>
- Reviewed pointer and operator-domain batch
<a id="inbound-2026-09-06-ladder-handback-detail"></a>
<a id="reviewed-group-count-multiplicity-batch"></a>
- Reviewed group-count multiplicity batch
<a id="reviewed-group-operand-extent-and-coverage-batch"></a>
- Reviewed group-operand extent and coverage batch
<a id="reviewed-compute-result-granularity-and-cascade-clear-kinds--the-axis-the-computation-rows-were-queuing-measurements-for"></a>
- Reviewed compute result-granularity and cascade clear-kinds — the axis the computation rows were queuing measurements for
<a id="inbound-2026-09-07-extremum-and-orderability-handback"></a>
<a id="reviewed-2026-09-07-handback--the-extremum-leader-set-and-the-powers-derived-scale"></a>
- Reviewed 2026-09-07 handback — the extremum leader set and the power's derived scale
<a id="reviewed-per-carrier-group-operand-admission--the-extrema-row-this-project-had-queued-was-already-held"></a>
- Reviewed per-carrier group-operand admission — the extrema row this project had queued was already held
<a id="reviewed-custom-field-type-leaf-observability-and-filtered-carrier-batch"></a>
- Reviewed custom-field-type, leaf-observability, and filtered-carrier batch

### Inbound 2026-09-05 and 2026-09-06 handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-THROUGH-2026-09-06.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-05b"></a>
- Inbound 2026 09 05b
<a id="inbound-2026-09-05c"></a>
- Inbound 2026 09 05c
<a id="inbound-2026-09-05d"></a>
- Inbound 2026 09 05d
<a id="inbound-2026-09-05e"></a>
- Inbound 2026 09 05e
<a id="inbound-2026-09-05f"></a>
- Inbound 2026 09 05f
<a id="inbound-2026-09-06b"></a>
- Inbound 2026 09 06b
<a id="inbound-2026-09-06a"></a>
- Inbound 2026 09 06a

<a id="inbound-2026-10-03"></a>
#### Reviewed 2026-10-03 peer handback

- `revision`: a12-dmkits `35ad604468360640f9f5bd9fcdc2cc6922b0b685`, verified as the clean peer HEAD on 2026-10-03. The received letter has SHA-256 `e0f175e2c9d1e43baae3c7aa56e1cd52bde5961b407585ab2af30bdbe2bc6ecc`.
- `verification`: inspected the pinned implementations, differential tests and fixtures against this project’s retained grids. Peer suites were not rerun here; executed gates are the letter’s report.
- `numeric`: KF510 / `FilterNumberComparisonAgreementTest` cover the 59 scale/direction rows; KF509 / `NumericComputationGuardDiffTest` cover 128 producer/dependent results. These reconcile SPEC-08 and SPEC-01.
- `dependencies`: KF511’s dependency implementations and tests pin 21 static cases and 14 root observations in [the fixture](../../../a12-rulekit/adapter/src/test/resources/checker-near-miss/containing-group-profiles.json). SPEC-02 acceptance covers singular GroupFilled, not ordinary lists.
- `filtered-fill`: KF512’s fill implementations and differential/replay tests check [the eighteen document/arm rows](../../../a12-rulekit/adapter/src/test/resources/filtered-fill-decisions.json), 441 full plus 441 whole-root partial signatures. These reconcile SPEC-03.
- `limits`: finite single-level Number fields and fixed-root runtime scheduling; no new CLI or protocol. Wider scopes/kinds remain outside. SPEC-04 was excluded and remains pending.

### Inbound 2026-10-02c handback

<a id="inbound-2026-10-02c"></a>
#### Reviewed pending-queue dispositions

- `revision`: a12-dmkits `5ca76014c9bdcf8b9445b84e7343ea510ae91de8`; the cited count tests and common-read correction resolve and are ancestors of this tip.
- `receipt`: the received `2026-10-02c` letter has SHA-256 `8e0773c3b83ba1657ab3dbb2bf701a33383d7ebfe64800320af6d23dac228611`. Reconciliation uses the committed tests and replay, not the letter's prose.
- `count-route`: [count-side checkpoint](../sources/group-list-and-capacity-probes.md#src-rule-bucket-empty-gate) and [connective checkpoint](../sources/group-list-and-capacity-probes.md#src-empty-gate-count-beneath-and); SPEC-06 is accepted for firing on the fixed full-validation carrier, without transferring polarity or attachment claims.
- `self-read-route`: [alternative-walk checkpoint](../sources/computation-scheduling-probes.md#src-self-read-alternative-walk); SPEC-07 is accepted for ordered report placement and multiplicity on the three measured Number target topologies. This supersedes the earlier letter's common-first reading, not its rows.
- `scope`: SPEC-08 has no disposition in this handback. The peer's wider qualification summary is not a new local conformance claim.

### Inbound 2026-10-02a handback

<a id="inbound-2026-10-02a-provenance"></a>
#### Reviewed 2026-10-02a supplement — from two alternatives on an unguarded alternative's target reads go unjudged whatever its neighbours, each judged read reports its class in walk order, the projected class answers alone, and four division-walk controls pass or refuse as the walk predicts

The letter is the peer's `-2026-10-02a`, delivered by its session and frozen at SHA-256 `b4f98c0f12a3f470243aa75449d86a00b68e12ab03e7973fdfe41854cc680397`; it supplements the `-2026-10-02` letter. Its rows are `checkConsistency` verdicts at a12-dmkits `fb9f2720ed8d7ccd769c6566d7a8bcb4d07c3c82`, locked in adapter tests at three commits, each read here and holding the test file it names: `d56e5725afb8482de26a9dbcb737b6aa43143f6e` (`UnguardedAlternativeSelfReadAgreementTest`), `9c6e84d654062047d7b706921012b3d67acbfc90` (`SelfReadMultiplicityAgreementTest`) and `97cfb199a9d0844aa488e2ec7628b927b8750a8a` (`DivisionWalkAgreementTest`). Its carriers are root nonrepeatable targets only.

<a id="inbound-2026-10-02a-alternative-walk"></a>
**Claim.** Its §1 has two unconditional alternatives draw `MVK_ERROR_EMPTY_PRECONDITION` alone with no preconditioned neighbour, either one reading the target or both, while a sole unconditional alternative draws the target-read class; the projected class is reported in every arrangement, with no empty class beside it. Its §2 reports the plain target-read class once per judged read, a precondition's reads included, and the empty class once, at the first unconditional alternative. Its §3 has `[Amount] / [Rate] + [Rate] / [Amount]`, the same with `-`, and `[Amount] / {[Rate] / [Amount]}` reach the scale class and `{[Amount] / [Rate] / [Amount]}` draw `MVK_TOO_MANY_DIV_FOR_CALC`. Its §4 is a source reading of the division walk and a single-walk reading of §1 and §2, both offered as hypotheses.

**Classification.** Inbound from committed revisions; [`spec/09`](../../spec/09-computations.md)'s stages bullet drops its "beside a preconditioned alternative" condition and places the projected class. The letter's reading that the common precondition is judged first does not hold: this project's [alternative-walk grid](../sources/computation-scheduling-probes.md#src-self-read-alternative-walk) places it at the first judged alternative, now reconciled by the [2026-10-02c disposition](#inbound-2026-10-02c). §4 is not adopted: the spec's division-walk clause already states the cut the reading describes, and no row here separates the reading from it.

**Lean.** The Number table already left an unguarded alternative's own reads unjudged from two alternatives on, without needing a guarded neighbour. The String table now projects the empty class, and §3's four rows are locked in [`OperationNodeGates`](../../A12Kernel/Conformance/NumericComputation/OperationNodeGates.lean). The projected class against the empty class has no Lean carrier, and a String operation reading its target is refused before the table can leave it unjudged ([SG29](../gaps/paths-and-groups.md#gap-sg29), [SG7](../gaps/strings-and-messages.md#gap-sg7)).

### Inbound 2026-10-02 handback

<a id="inbound-2026-10-02-provenance"></a>
#### Reviewed 2026-10-02 handback — every pending entry from `SPEC-2026-10-01-02` to `SPEC-2026-10-02-05` holds on the peer's own carriers, a day landing's re-fit is judged against the expected date, a partially known Date is selected as its earliest day, and two more rule shapes are evaluated without content

The letter is the peer's `-2026-10-02`, delivered by its session and frozen at SHA-256 `01501b22aa9b3783e42298cfb64a344dd45712289074470da742c8e736322594`; it replaces the `-2026-10-01a` letter. Its rows are the peer's adapter tests at six a12-dmkits commits, each read here and holding the test file it names: `cd37d3ccb6df7e7094cdc1b7d77f970f50199de9` (message parameters), `d3cb6f74f66a18c7be36e5c2e1dbdc87e89006b4` (static operand gates), `b88dc54ff62cc38c72e0d04d7de213fe1a93ca25` (runtime), `3bab32bccfb30681d7c86f44c4e40b4d82a6765a` (rule buckets), `a7ed04ad35925cd2fe459965db7e9c0fafce5100` (partial-Date selection) and `ed58c5139655fe34e3d4a3305ed34a3180f10829` (day-step rows). Static rows are the Kernel's consistency check; runtime rows are dynamic Groovy, static Java and the peer's interpreter agreeing on one document. Its §12 states mechanisms its rows do not separate and is recorded as no claim.

<a id="inbound-2026-10-02-dispositions"></a>
**Claim.** Its §1 to §11 confirm the delta rows of all eleven pending entries, each on the commit its ledger entry names, and the entries are accepted on them. Beyond those rows, their additions are recorded on the entries themselves.

<a id="inbound-2026-10-02-day-landing"></a>
**Claim.** Its §7 (`ComputedDateTimeJoinDiffTest` at `b88dc54f`, `DayStepLandingDiffTest` at `ed58c513`) separates two readings of the day landing's re-fit. `AddDays(2024-10-27T00:30, 1)` gives `2024-10-28T00:30` and the peer's own `AddDays(2024-03-30T23:30, 1)` gives `2024-03-31T23:30` on both strategies, where keeping a re-fit only when it preserves the raw landing's own date gives `2024-10-27T23:30` and `2024-04-01T00:30`. `DifferenceInDays(2024-10-26T00:30, 2024-10-28T00:00)` is `1` and `(2024-03-29T23:30, 2024-03-31T23:45)` is `2`, against `2` and `1` on that reading; the peer reports the JDK's `GregorianCalendar` agreeing.

**Classification.** Inbound from committed, reviewed revisions; [`spec/05`](../../spec/05-dates-and-time.md) §5's landing bullet now names the expected date and these rows.

**Lean.** Already this account: the re-fit is compared with the expected date, and the four values are locked in [`CalendarArithmetic`](../../A12Kernel/Conformance/CalendarArithmetic.lean) and [`DateTimeDayDifference`](../../A12Kernel/Conformance/DateTimeDayDifference.lean). Its Date-source rows are not locked.

<a id="inbound-2026-10-02-partial-date-readers"></a>
**Claim.** Its §10 (`FirstFilledValuePartialDateDiffTest` at `a7ed04ad`) has `FirstFilledValue` select a partially known Date as its earliest day, `2024-06-00` as `2024-06-01` and `2024-00-00` as `2024-01-01`, directly, starred, over a group and keyed, while `0000-00-00` and a malformed value leave the selection unknown and end the walk. A copy of the selection into a full Date takes the first day, and a malformed or unknown-year value clears it. `PartialDatePresenceDiffTest` at `ed58c513` adds stored-text uniqueness at `MONTH_OPTIONAL` and `YEAR_OPTIONAL` and down a starred column.

**Classification.** Inbound; [`spec/05`](../../spec/05-dates-and-time.md)'s partial-Date paragraph takes the selection.

**Lean.** Direct-list and one-star validation/computation now re-derive the earliest-day and stopping distinctions; [the capability record](../implementation/strings-and-enumerations.md#cap-partial-date-first-filled) owns the exact matrix and remaining evidence boundary. No new kernel capture.

<a id="inbound-2026-10-02-rule-buckets"></a>
**Claim.** Its §11 (`RuleBucketGateDiffTest` at `3bab32bc`) narrows which comparisons are evaluated on an instance without content: `2 > NumberOfFilledGroups(…)`, `Abs(NumberOfFilledGroups(…)) < 2`, `NumberOfFilledFields(…) < 1` and `NumberOfDifferentValues(…) < 1` fire over the three blank documents, while `NumberOfFilledGroups(…) > 5 Or [W] < 5` stays silent. A rule naming a second root fires there too, and a rule on a repeatable root whose error field it does not iterate fires once, at the root's first row.

**Classification.** Inbound and narrowing: [`spec/03`](../../spec/03-empty-and-required.md) §2's "anywhere in either operation" no longer holds. This project's [rule-bucket grid](../sources/group-list-and-capacity-probes.md#src-rule-bucket-empty-gate) measures the remaining arms before the clause is restated.

**Lean.** Diverged on the large-side row and did not count `NumberOfDifferentValues`, and its once plan gated a repeatable-root rule on the root's content; all three are corrected with that grid. The [ordinary execution owner](../implementation/validation-messages-and-custom.md#cap-ordinary-once-repeatable-execution) now records fixed cross-root numeric admission and its static content-gate projection. The same-root qualification in `spec/03` A.4 reconciles its field-only sentence with this already accepted second-root clause.

### Inbound 2026-10-01a handback

Deleted from this hub; the records' full text is `docs/SOURCES.md` at `cdb479d937968be6e4a839191fe6cd9dd7c86fbd`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-10-01a-provenance"></a>
- Inbound 2026 10 01a provenance
<a id="inbound-2026-10-01a-event-order"></a>
- Inbound 2026 10 01a event order — [`SPEC-2026-10-01-01`](https://github.com/mbackschat/a12-kernel-lean/blob/e2bc04e5cefbcce7b380a1c8f0687b5c2cd4a730/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-10-01-01)
<a id="inbound-2026-10-01a-parent-walk-and-dotted-names"></a>
- Inbound 2026 10 01a parent walk and dotted names

### Inbound 2026-10-01 handback

Deleted from this hub; the records' full text is `docs/SOURCES.md` at `cdb479d937968be6e4a839191fe6cd9dd7c86fbd`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-10-01-provenance"></a>
- Inbound 2026 10 01 provenance
<a id="inbound-2026-10-01-group-arguments"></a>
- Inbound 2026 10 01 group arguments — [`SPEC-2026-09-30-01`](https://github.com/mbackschat/a12-kernel-lean/blob/e2bc04e5cefbcce7b380a1c8f0687b5c2cd4a730/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-09-30-01)
<a id="inbound-2026-10-01-mixed-absent-product"></a>
- Inbound 2026 10 01 mixed absent product

### Inbound 2026-09-30a handback

Deleted from this hub; the records' full text is `docs/SOURCES.md` at `a5aac437de724678adf5e96bb9681892abdb0a9d`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-30a-provenance"></a>
- Inbound 2026 09 30a provenance
<a id="inbound-2026-09-30a-message-reference-admission"></a>
- Inbound 2026 09 30a message reference admission
<a id="inbound-2026-09-30a-relative-render"></a>
- Inbound 2026 09 30a relative render
<a id="inbound-2026-09-30a-keyed-products"></a>
- Inbound 2026 09 30a keyed products
<a id="inbound-2026-09-30a-regex-operands"></a>
- Inbound 2026 09 30a regex operands

### Inbound 2026-09-28 parse-event account

Deleted from this hub; the records' full text is `docs/SOURCES.md` at `a5aac437de724678adf5e96bb9681892abdb0a9d`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-28-parse-events"></a>
- Inbound 2026 09 28 parse events

### Inbound 2026-09-27a handback

Deleted from this hub; the records' full text is `docs/SOURCES.md` at `a5aac437de724678adf5e96bb9681892abdb0a9d`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-27a-provenance"></a>
- Inbound 2026 09 27a provenance
<a id="inbound-2026-09-27a-variant-filter-stages"></a>
- Inbound 2026 09 27a variant filter stages
<a id="inbound-2026-09-27a-index-and-sort-lookup"></a>
- Inbound 2026 09 27a index and sort lookup
<a id="inbound-2026-09-27a-token-demand"></a>
- Inbound 2026 09 27a token demand
<a id="inbound-2026-09-27a-number-literal-whitespace"></a>
- Inbound 2026 09 27a number literal whitespace
<a id="inbound-2026-09-27a-field-message-render"></a>
- Inbound 2026 09 27a field message render
<a id="inbound-2026-09-27a-element-paths"></a>
- Inbound 2026 09 27a element paths
<a id="inbound-2026-09-27a-current-repetition"></a>
- Inbound 2026 09 27a current repetition
<a id="inbound-2026-09-27a-keyed-lower-lists"></a>
- Inbound 2026 09 27a keyed lower lists
<a id="inbound-2026-09-27a-index-key-dialect"></a>
- Inbound 2026 09 27a index key dialect
<a id="inbound-2026-09-27a-keyed-parent-stars"></a>
- Inbound 2026 09 27a keyed parent stars
<a id="inbound-2026-09-27a-consistent"></a>
- Inbound 2026 09 27a consistent

### Inbound 2026-09-26o through 2026-09-27 handbacks

Deleted from this hub; the records' full text is `docs/SOURCES.md` at `73595edc0671fd49e6fac7ba192c5b22d0010f7f`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-27-completed-steps"></a>
- Inbound 2026 09 27 completed steps
<a id="inbound-2026-09-27-comment-placement"></a>
- Inbound 2026 09 27 comment placement
<a id="inbound-2026-09-27-count-and-list"></a>
- Inbound 2026 09 27 count and list
<a id="inbound-2026-09-26p-walked-path"></a>
- Inbound 2026 09 26p walked path
<a id="inbound-2026-09-26o-production-close"></a>
- Inbound 2026 09 26o production close

### Inbound 2026-09-26m and 2026-09-26n handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-26m-THROUGH-2026-09-26n.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-26n-field-message-gates"></a>
- Inbound 2026 09 26n field message gates
<a id="inbound-2026-09-26m-message-characters"></a>
- Inbound 2026 09 26m message characters
<a id="inbound-2026-09-26m-model-texts"></a>
- Inbound 2026 09 26m model texts
<a id="inbound-2026-09-26m-error-target-paths"></a>
- Inbound 2026 09 26m error target paths
<a id="inbound-2026-09-26m-index-key-pattern"></a>
- Inbound 2026 09 26m index key pattern
<a id="inbound-2026-09-26m-marked-keyed-read"></a>
- Inbound 2026 09 26m marked keyed read

### Inbound 2026-09-26i through 2026-09-26l handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-26i-THROUGH-2026-09-26l.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-26l-repeatable-root"></a>
- Inbound 2026 09 26l repeatable root
<a id="inbound-2026-09-26k-paired-gates"></a>
- Inbound 2026 09 26k paired gates
<a id="inbound-2026-09-26k-empty-star"></a>
- Inbound 2026 09 26k empty star
<a id="inbound-2026-09-26j-count-star"></a>
- Inbound 2026 09 26j count star
<a id="inbound-2026-09-26i-expansion-order"></a>
- Inbound 2026 09 26i expansion order

### Inbound 2026-09-26f through 2026-09-26h handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-26f-THROUGH-2026-09-26h.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-26h-empty-scope"></a>
- Inbound 2026 09 26h empty scope
<a id="inbound-2026-09-26h-list-reads"></a>
- Inbound 2026 09 26h list reads
<a id="inbound-2026-09-26g-type-match"></a>
- Inbound 2026 09 26g type match
<a id="inbound-2026-09-26f-gate-order"></a>
- Inbound 2026 09 26f gate order

### Inbound 2026-09-26d and 2026-09-26e handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-26d-THROUGH-2026-09-26e.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-26e-labelled-target"></a>
- Inbound 2026 09 26e labelled target
<a id="inbound-2026-09-26d-constant-typing"></a>
- Inbound 2026 09 26d constant typing
<a id="inbound-2026-09-26d-filter-walk"></a>
- Inbound 2026 09 26d filter walk
<a id="inbound-2026-09-26d-marked-read"></a>
- Inbound 2026 09 26d marked read
<a id="inbound-2026-09-26d-reference-set"></a>
- Inbound 2026 09 26d reference set

### Inbound 2026-09-26b and 2026-09-26c handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-26b-THROUGH-2026-09-26c.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-26c-joined-comparison"></a>
- Inbound 2026 09 26c joined comparison
<a id="inbound-2026-09-26c-target-read"></a>
- Inbound 2026 09 26c target read
<a id="inbound-2026-09-26c-star-above-index"></a>
- Inbound 2026 09 26c star above index
<a id="inbound-2026-09-26b-dispositions"></a>
- Inbound 2026 09 26b dispositions
<a id="inbound-2026-09-26b-entity-list-category"></a>
- Inbound 2026 09 26b entity list category

### Inbound 2026-09-25i and 2026-09-26 handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-25i-THROUGH-2026-09-26.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-25i-key-addressing"></a>
- Inbound 2026 09 25i key addressing
<a id="inbound-2026-09-25i-literal-key"></a>
- Inbound 2026 09 25i literal key
<a id="inbound-2026-09-25i-rule-iteration"></a>
- Inbound 2026 09 25i rule iteration
<a id="inbound-2026-09-25i-keyed-duplicate"></a>
- Inbound 2026 09 25i keyed duplicate
<a id="inbound-2026-09-25i-enum-source"></a>
- Inbound 2026 09 25i enum source
<a id="inbound-2026-09-26-climbing-read"></a>
- Inbound 2026 09 26 climbing read
<a id="inbound-2026-09-26-index-key-shape"></a>
- Inbound 2026 09 26 index key shape

### Inbound 2026-09-25g and 2026-09-25h handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-25g-THROUGH-2026-09-25h.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-25g-value-list-order"></a>
- Inbound 2026 09 25g value list order
<a id="inbound-2026-09-25g-date-class"></a>
- Inbound 2026 09 25g date class
<a id="inbound-2026-09-25g-field-value-read"></a>
- Inbound 2026 09 25g field value read
<a id="inbound-2026-09-25g-rounding-mode"></a>
- Inbound 2026 09 25g rounding mode
<a id="inbound-2026-09-25g-banded-rounding"></a>
- Inbound 2026 09 25g banded rounding
<a id="inbound-2026-09-25g-keyed-group"></a>
- Inbound 2026 09 25g keyed group
<a id="inbound-2026-09-25h-category-index-relevance"></a>
- Inbound 2026 09 25h category index relevance

### Inbound 2026-09-25e and 2026-09-25f handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-25e-THROUGH-2026-09-25f.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-25f-value-list-base-type"></a>
- Inbound 2026 09 25f value list base type
<a id="inbound-2026-09-25f-field-value-read"></a>
- Inbound 2026 09 25f field value read
<a id="inbound-2026-09-25f-generated-text"></a>
- Inbound 2026 09 25f generated text
<a id="inbound-2026-09-25f-bare-entity"></a>
- Inbound 2026 09 25f bare entity
<a id="inbound-2026-09-25e-below-star-placement"></a>
- Inbound 2026 09 25e below star placement
<a id="inbound-2026-09-25e-sum-of-products-reach"></a>
- Inbound 2026 09 25e sum of products reach
<a id="inbound-2026-09-25e-value-list-base-type"></a>
- Inbound 2026 09 25e value list base type
<a id="inbound-2026-09-25e-comparison-arm-order"></a>
- Inbound 2026 09 25e comparison arm order

### Inbound 2026-09-25b and 2026-09-25c handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-25b-THROUGH-2026-09-25c.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-25b-index-type-table"></a>
- Inbound 2026 09 25b index type table
<a id="inbound-2026-09-25b-condition-class-order"></a>
- Inbound 2026 09 25b condition class order
<a id="inbound-2026-09-25b-condition-positions"></a>
- Inbound 2026 09 25b condition positions
<a id="inbound-2026-09-25b-computation-texts"></a>
- Inbound 2026 09 25b computation texts
<a id="inbound-2026-09-25b-message"></a>
- Inbound 2026 09 25b message
<a id="inbound-2026-09-25b-joint-level-slots"></a>
- Inbound 2026 09 25b joint level slots
<a id="inbound-2026-09-25c-gate-raise-points"></a>
- Inbound 2026 09 25c gate raise points
<a id="inbound-2026-09-25c-form-keyword"></a>
- Inbound 2026 09 25c form keyword
<a id="inbound-2026-09-25c-key-filter"></a>
- Inbound 2026 09 25c key filter
<a id="inbound-2026-09-25c-filter-body"></a>
- Inbound 2026 09 25c filter body
<a id="inbound-2026-09-25c-calculation-stages"></a>
- Inbound 2026 09 25c calculation stages

### Inbound 2026-09-24c through 2026-09-25 handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-24c-THROUGH-2026-09-25.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-25-fixed-group-star"></a>
- Inbound 2026 09 25 fixed group star
<a id="inbound-2026-09-25-message-withheld"></a>
- Inbound 2026 09 25 message withheld
<a id="inbound-2026-09-25-keyed-group-walk"></a>
- Inbound 2026 09 25 keyed group walk
<a id="inbound-2026-09-25-bare-group-placement"></a>
- Inbound 2026 09 25 bare group placement
<a id="inbound-2026-09-25-comment-terminators"></a>
- Inbound 2026 09 25 comment terminators
<a id="inbound-2026-09-25-operator-gates-wait"></a>
- Inbound 2026 09 25 operator gates wait
<a id="inbound-2026-09-25-parallel-index-gates"></a>
- Inbound 2026 09 25 parallel index gates
<a id="inbound-2026-09-24e-misplaced-star"></a>
- Inbound 2026 09 24e misplaced star
<a id="inbound-2026-09-24e-nested-partial-star"></a>
- Inbound 2026 09 24e nested partial star
<a id="inbound-2026-09-24e-message-withheld"></a>
- Inbound 2026 09 24e message withheld
<a id="inbound-2026-09-24e-filter-leaf"></a>
- Inbound 2026 09 24e filter leaf
<a id="inbound-2026-09-24d-star-containment"></a>
- Inbound 2026 09 24d star containment
<a id="inbound-2026-09-24d-mixed-group-count"></a>
- Inbound 2026 09 24d mixed group count
<a id="inbound-2026-09-24c-path-walk"></a>
- Inbound 2026 09 24c path walk
<a id="inbound-2026-09-24c-field-slot"></a>
- Inbound 2026 09 24c field slot
<a id="inbound-2026-09-24c-group-operand-walk"></a>
- Inbound 2026 09 24c group operand walk

### Inbound 2026-09-24 and 2026-09-24b handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-24-THROUGH-2026-09-24b.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-24b-keyed-partial-read"></a>
- Inbound 2026 09 24b keyed partial read
<a id="inbound-2026-09-24b-lexer-and-blank-text"></a>
- Inbound 2026 09 24b lexer and blank text
<a id="inbound-2026-09-24b-category-read-poison"></a>
- Inbound 2026 09 24b category read poison
<a id="inbound-2026-09-24b-kf463-validation"></a>
- Inbound 2026 09 24b kf463 validation
<a id="inbound-2026-09-24b-kf464-partial-group-extent"></a>
- Inbound 2026 09 24b kf464 partial group extent
<a id="inbound-2026-09-24b-kf464-partial-group-count"></a>
- Inbound 2026 09 24b kf464 partial group count
<a id="inbound-2026-09-24b-dispositions"></a>
- Inbound 2026 09 24b dispositions
<a id="inbound-2026-09-24-ancestor-starred-group-count"></a>
- Inbound 2026 09 24 ancestor starred group count

### Inbound 2026-09-23 handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-23.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-23d-grandparent-fill-and-malformed-key"></a>
- Inbound 2026 09 23d grandparent fill and malformed key
<a id="inbound-2026-09-23c-computation-cascade-reads"></a>
- Inbound 2026 09 23c computation cascade reads
<a id="inbound-2026-09-23b-entity-list-operand-reads"></a>
- Inbound 2026 09 23b entity list operand reads
<a id="inbound-2026-09-23-first-filled-gate-positions"></a>
- Inbound 2026 09 23 first filled gate positions
<a id="inbound-2026-09-23-entity-list-root-group-gate"></a>
- Inbound 2026 09 23 entity list root group gate
<a id="inbound-2026-09-22e-first-filled-gate-order"></a>
- Inbound 2026 09 22e first filled gate order

### Inbound 2026-09-22 handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-22.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-22d-first-filled-cross-kind"></a>
- Inbound 2026 09 22d first filled cross kind
<a id="inbound-2026-09-22-temporal-category"></a>
- Inbound 2026 09 22 temporal category
<a id="inbound-2026-09-22-dispositions"></a>
- Inbound 2026 09 22 dispositions

### Inbound 2026-09-21 handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-21.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-21b-corrections"></a>
- Inbound 2026 09 21b corrections
<a id="inbound-2026-09-21-corrections"></a>
- Inbound 2026 09 21 corrections

### Inbound 2026-09-07 and 2026-09-08 handbacks

Deleted from this hub; the records' full text is `docs/archived/SOURCES-INBOUND-HANDBACKS-2026-09-07-THROUGH-2026-09-08.md` at `3831425df05ba9afecdf5805e80be4fad164ec6c`. The anchors below keep every existing `SOURCES.md#inbound-…` citation resolving.

<a id="inbound-2026-09-08-corrections"></a>
- Inbound 2026 09 08 corrections
<a id="inbound-2026-09-08-instrument"></a>
- Inbound 2026 09 08 instrument
<a id="inbound-2026-09-08"></a>
- Inbound 2026 09 08
<a id="inbound-2026-09-07-dispositions"></a>
- Inbound 2026 09 07 dispositions

- `stored-gap`: Reviewed a12-dmkits `a56a825941c1ce393ae2deaf8b604f5023f39f44`: a stored `2024-03-31T02:30:00` on Europe/Berlin suppresses its referencing rule rather than normalizing forward. `DstTimeZoneDiffTest.gapWallTimeIsAFormalError` and KF6 supply the retained corroboration.
- `limit`: The differential's code assertion is on the peer interpreter; the every-era generalization rests on a `SimpleDateFormat` parser probe, not a Kernel differential. [Terminal disposition](https://github.com/mbackschat/a12-kernel-lean/blob/e2bc04e5cefbcce7b380a1c8f0687b5c2cd4a730/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-09-07-08).

<a id="src-inbound-2026-10-09a"></a>
## October 9 follow-up: guards, programme scope and stored reads

- `source`: Owner-delivered `a12-kernel-lean-spec-corrections-2026-10-09a.md`, SHA-256 `09abbc5db52f605770f39a8d4392253a8e2677e6cecaa29ef81e351ae9130398`. Exact reviewed peer revision: `59b94e1e5f0801af264ce8df8afbb76aae91250a`; local baseline `11493f71`.
- `route`: Kernel 30.8.1; committed static and runtime test assertions inspected, not rerun here. Runtime tests compare dynamic Groovy, static Java and the peer interpreter. No new local capture, replay or implementation closure follows from this receipt.
- `guards`: KF537 and corrected KF435: `ParallelGuardConnectiveLawsTest`, `IterationGuardNestedCompositionLawsTest` and `ParallelGuardConnectiveDiffTest` corroborate recursive And/Or guards on parallel and ordinary levels. Every disjunct must guard the level; off-level positives do not. The unfiltered Sum control separates filter-combination precedence.
- `messages`: KF539: `ParallelGuardConnectiveDiffTest` compares reference and fill-to-fix pointers through `DocumentDifferential`. A joined group's referenced payload brings its index field into the corresponding list; the single-group control does not. [SG10](../gaps/strings-and-messages.md#gap-sg10) owns executable reconciliation.
- `extent`: KF528: `FilterCacheScopeDiffTest` corroborates target-only and unreached static reads, full path depth including fixed groups, and whole-programme scope for a subplan. Its capacity-150 control does not establish arbitrary sparse traversal or partial validation.
- `target-subtree`: KF538: `ComputeTargetSubgroupScopeDiffTest` distinguishes a target's innermost repeatable group's descendants from only its ancestors. Nested repeatable groups contribute to filter extents even when no computation names them. Declaring the target's computation in its parent does not change the selected subtree.
- `formal`: KF538: `ComputeFormalScopeDiffTest` and the subgroup test include uncomputed descendants in formal and over-limit findings. An inner target excludes an invalid field in its outer repeatable parent; root-only targets add no subtree. The internal Kernel mechanism responsible for target-derived inclusion remains unidentified.
- `decimal`: KF1: `A12JsonIngressKernelTest` pins native/quoted Number and String inputs, signed zero, scientific thresholds and a native `1e999999999` String value. Numeric document-id conversion is source-read only; assertions prevented measurement. [Wire provenance](cross-layer-routes.md#src-number-wire-ingestion) owns the probe revision boundary.
- `ranges`: KF540: `DateRangeSharedRuntimeDiffTest` and `DateRangeSharedFormatOrderDiffTest` corroborate all eight source profiles, both interpretations, default/configured year and the additional-check partition. Measured first profiles remain dotted and month-only, in UTC on direct nonrepeatable sources, without pre-1900 values.
- `readback`: `ComputedDateStoredReadDiffTest` pins yearless Date rollover back to Base Year on dependent read. The range matrix compares dependent reads of cross-interpretation targets. Readback consumes target storage rather than preserving discarded expression components; [SG6](../gaps/numeric-and-temporal.md#gap-sg6) owns the executable audit.
- `earlier-receipts`: No new executable receipt is issued for KF184 fill-to-fix scope, KF410 root spellings, KF522 fill-to-fix, KF416, KF109, KF527 or KF529. The earlier letter's acceptance of outbound entries does not establish these distinct obligations; keep the peer's reopened rows open pending exact guards.
- `sync`: The [ledger at `e2bc04e5`](https://github.com/mbackschat/a12-kernel-lean/blob/e2bc04e5cefbcce7b380a1c8f0687b5c2cd4a730/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md) retains dispositions for SPEC-2026-10-09-09 through -12. These inbound additions create no outbound request. Canonical corrections are in [iteration](../../spec/07-repetition-and-iteration.md) and [computation](../../spec/09-computations.md).

<a id="src-inbound-2026-10-12"></a>
## Reviewed October 12 consolidated peer response

- `source`: Owner-delivered `a12-kernel-lean-spec-corrections-2026-10-11a.md`, SHA-256 `df4973bc98f3032b6e914bdd7e71405d0b08ab60387541a531a94748837578b0`; the consolidated letter is dated 2026-10-12 and answers the 24 ledger entries below.
- `revision`: Reviewed a12-dmkits `c0a564ad30ab0baf41c4b4cac33e5452b39993a4`; every principal checkpoint below resolves and is its ancestor. Committed files were read with `git show` at this revision rather than from the sibling working tree.
- `review`: Source-reading review inspected named peer clean-room test assertions and findings against each existing acceptance condition. No peer suites, Kernel calls or local replay were run for this receipt.
- `receipt`: [The reconciliation ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue) owns current dispositions, including the subsequent [profile clarification](custom-field-probes.md#src-custom-legacy-profile). Acceptance does not certify universal peer compatibility or widen the original finite profiles.
- `if376`: [The peer policy](../../../a12-rulekit/docs/INTERPRETER-FINDINGS.md#if376) retains first-admitted duplicate selected/parallel pointers. Reviewed tests pin Kernel winners separately or project only a coherent concrete duplicate association; this is a compatibility difference, not contrary Kernel evidence.
- `comparator`: `DocumentDifferential.MessageSignature` retains full error/reference/fill pointer coordinates, including group terminals. It does not compare severity or localized text; separate `assertMessageTexts` controls compare exact text and address. Reported retained replay totals were not independently checked here.
- `reserved-limit`: [The legacy profile checkpoint](custom-field-probes.md#src-custom-legacy-profile) owns the unmeasured true-arm continuation limit and reopening trigger. The modern observations remain evidence for K01, not proof of local implementation.
- `canonical-limit`: [KF541](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf541) retains its canonical fold as pending. [The peer API contract](../../../a12-rulekit/docs/INTERPRETER-API-SPEC.md) carries raw callback input, one-pass evaluated normalization and the exact reserved result; the canonical kernel-truth prose has not explicitly folded `testIDNummer`.
- `follow-on`: Enclosing-row Having and fixed-suffix relevance are reviewed candidate evidence routes for [path/group obligations](../gaps/paths-and-groups.md). Their local coverage remains to be checked under K03/K06; the receipt does not establish local conformance.
- `computation-assembly`: [The duplicate-diagnostic checkpoint](#src-computation-diagnostic-assembly) owns the committed controls and source mechanism, outside the 24 receipt decisions.
- `qualification`: Integration, JVM/Node, performance and mutant outcomes remain peer-reported. They were not rerun or certified by this source-reading review.

| SPEC-2026 suffix | Checkpoint | Committed test class | Status |
|---|---|---|---|
| 10-10-01 | `282bb9c52` | `ComputeAuthoredGuardScopeDiffTest` | accepted |
| 10-10-02 | `28749bce0` | `SparseFilteredAggregateDiffTest` | accepted |
| 10-10-03 | `8299a1760` | `SelectedAuthoredScopeDiffTest` | accepted |
| 10-10-04 | `d90ef09a8` | `NumericIndexKeyDiffTest` | accepted |
| 10-10-05 | `1dc5d5dca` | `ParallelValidationDispatchDiffTest` | answered |
| 10-10-06 | `1dc5d5dca` | `SelectedMessageReferenceDiffTest` | answered |
| 10-10-07 | `38cdc9839` | `A12JsonIngressDiffTest` | accepted |
| 10-10-08 | `1dc5d5dca` | `SelectedMessageReferenceDiffTest` | answered |
| 10-10-09 | `1dc5d5dca` | `SelectedMessageReferenceDiffTest` | answered |
| 10-10-10 | `1dc5d5dca` | `ParallelValidationDispatchDiffTest` | answered |
| 10-10-11 | `0047d5e0c` | `CustomTestRangeLawsTest` | accepted |
| 10-10-12 | `0047d5e0c` | `CustomTestRangeLawsTest` | [answered](custom-field-probes.md#src-custom-legacy-profile) |
| 10-10-13 | `a4c920ca4` | `EmptyAuthoredPatternDiffTest` | accepted |
| 10-10-14 | `67c7f0957` | `FirstFilledNestedPrefixDiffTest` | accepted |
| 10-10-15 | `9da38987d` | `PartialDeclaredListExtentDiffTest` | accepted |
| 10-10-16 | `717568297` | `SelectedGroupValueListDiffTest` | accepted |
| 10-10-17 | `e72f3145a` | `MultiLevelStarredGroupCountDiffTest` | accepted |
| 10-10-18 | `7511f051a` | `OverRepetitionOccurrenceDiffTest` | accepted |
| 10-10-19 | `e72f3145a` | `PartialGroupCountRelevanceDiffTest` | accepted |
| 10-10-20 | `28135b68b` | `PartialStarredGroupCoverageDiffTest` | accepted |
| 10-10-21 | `28135b68b` | `PartialStarredGroupCoverageDiffTest` | accepted |
| 10-10-22 | `a33993cce` | `PartialParentGroupCoverageDiffTest` | accepted |
| 10-11-01 | `5d6900c42` | `SelectedMessageReferenceDiffTest` | accepted |
| 10-11-02 | `2242a6141` | `InvalidModelLoadDiagnosticTest` | accepted |

- `drill`: Runtime classes above are under `adapter/src/test/kotlin/io/github/mbackschat/a12/dm/adapter/laws/` in the read-only [peer checkout](../../../a12-rulekit). `InvalidModelLoadDiagnosticTest` is under `cli/src/test/java/io/github/mbackschat/a12/dm/cli/`. The reviewed revision is authoritative when current files change.
- `additional-locks`: SPEC-02 also uses `SparseFilteredFillDiffTest`, `SparseMembershipTraversalDiffTest`, `DenseUniquenessPrefixDiffTest` and `SparseOverlapPolicyDiffTest`.
- `additional-locks`: SPEC-03 uses `SemanticKeyAddressAgreementTest`, `SelectedParallelUniquenessAgreementTest` and `SelectedContainmentAgreementTest`.
- `additional-locks`: SPEC-17 includes `AncestorStarredGroupCountComputationDiffTest`.
- `additional-locks`: SPEC-18 includes `OverRepetitionAncestorCacheDiffTest`.
- `additional-locks`: SPEC-11-01 includes `RuleMessageParameterRenderingDiffTest` and `ParallelValidationDispatchDiffTest`.
- `additional-locks`: SPEC-11-02 includes `RuleSlotLawsTest` and `ComputationSlotLawsTest`.

<a id="src-computation-clear-observability"></a>
#### Public result projection erases clear validity, audited October 12

- `source`: Owner-delivered `a12-kernel-lean-spec-corrections-2026-10-12.md`, 407a87084bb8843fb494bfe92679a96cf1c716ff0cca90dd3b84bd868b0786a0-256 `407a87084bb8843fb494bfe92679a96cf1c716ff0cca90dd3b84bd868b0786a0`; exact peer revision `20a5f36b1e325ab597ad2349c840707a8a8d97ba`. This instrument response is separate from [the consolidated ledger response](#src-inbound-2026-10-12).
- `review`: Inspected the committed KF240 correction, existing `DependencyClearKindDiffTest` and `ComputedDependencyCauseErasureDiffTest` routes, and the source-owned [CLI reproduction](../../../a12-rulekit/docs/KERNEL-PROBE-SPEC.md#distinguishing-cleared-targets). Existing Lean [dependency controls](../../A12Kernel/Conformance/NumericDependency.lean) already distinguish clean empty from poisoned reads.
- `reported-observation`: The four-row Number source/guard batch retains seeded Target/Reader. A malformed source with an absent guard clears Target and yields Reader=0; an enabled guard clears both. Target flags and the source-error inventory agree between those rows. Valid source/guard is the positive control. The peer ran both strategies; this receipt adds no locally replayed artifact.
- `mechanism`: At Kernel `cb66e51fa7ab90b650698f861bf670754e2e1e66`, `CalculationCache.getBerechneteFelder` exports values and clears without private invalid-field membership. `DocumentComputationResultImpl.init` synthesizes remaining clears as empty instances. Both loci and the public `IDocumentComputationResult` / `IComputedFieldInstance` interfaces were read locally.
- `denominator`: The audited public computation-result and computed-instance APIs, their result assembly, and the existing validateFull/compute/computeResults probe projections. Internal cache instrumentation and hypothetical future API additions are outside this claim.
- `claim`: These public result channels expose neither per-clear validity nor causal attribution. Error messages cover actual errored results; they do not restore silent poison. Formal operand errors are an inventory, not a cause graph.
- `method`: Seed the target and a numeric-copy dependent in the same call. The dependent distinguishes clean emptiness from poison; it does not uniquely identify an originating cause. An unseeded aborted target can be absent from the change projection.
- `disposition`: Instrument inquiry answered with an API boundary, not a missing adapter field. No inference field, new harness or outbound ledger entry is warranted. Reopen direct exposure only if the public API gains the information.

<a id="src-computation-diagnostic-assembly"></a>
#### Computation diagnostic assembly — Kernel source and peer law tests, 2026-10-12

- `source`: Inbound a12-dmkits `6b919e0870e36b9da7f33e6735ea7821474e68a0`, retained in reviewed `c0a564ad30ab0baf41c4b4cac33e5452b39993a4`; [ComputationDiagnosticAssemblyLawsTest](../../../a12-rulekit/adapter/src/test/kotlin/io/github/mbackschat/a12/dm/adapter/laws/ComputationDiagnosticAssemblyLawsTest.kt).
- `oracle`: Seven witnesses on both Kernel strategies cover reserved duplicate, accepted duplicate, reserved distinct, rejected distinct, unused collision, separate target errors and collision after an independent callback. Public compute/apply calls and original-document preservation are asserted separately.
- `mechanism`: Kernel `cb66e51fa7ab90b650698f861bf670754e2e1e66`, `kernel-md/kernel-md-runtime-service/src/main/java/com/mgmtp/a12/kernel/md/rt/a12internal/service/DocumentComputationResultImpl.java`, `init`: the complete result-message stream is keyed by full error pointer before target classification, with duplicate keys rejected.
- `claim`: Computation completes before duplicate report assembly fails. Distinct physical rows remain distinct; reserved Custom reports do not override index unavailability. Kernel 31.1.1 reserves no code, so its reserved-duplicate witness completes ([M7 adoption](#src-m7-runtime-values-adoption)). Root-only computation ignores an unused custom index. No result or applied snapshot exists on the assembly-failure arm.
- `limit`: The tests establish duplicate-key failure, not a portable choice of which collision wins when several pointers repeat. Exact exception text beyond the asserted prefix is not a language-neutral contract. The peer's separate first-admitted pointer policy does not replace this Kernel result-assembly oracle.
- `local`: [The implementation owner](../implementation/validation-messages-and-custom.md#cap-computation-message-partition) separates raw execution, checked assembly and projection. The ordinary malformed-source twin is an internal composition control, not a newly measured Kernel witness.
- `sync`: Inbound correction to [computation §3.3](../../spec/09-computations.md#33-what-compute-reports); no outbound acknowledgement request is created.

<a id="src-inbound-kf558-multiplicity"></a>
#### Model-check class multiplicity, peer KF558 at a12-dmkits `18dd8a23dedbdfc96bc62a6b0832c8aea4645430`, reconciled 2026-10-13

- `source`: [KF558](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf558), committed at the revision above, which also corrects the peer's distinct-only laws instrument.
- `local-confirmation`: rows `m-two-locales-no-text`, `m-three-locales-one-text` and `m-two-locales-two-empty` of the [R1 supplement](model-structure-and-declaration-probes.md#src-sort-list-capacity) reproduce the per-locale `RULE_HAS_NO_ERRORTEXT` at the measurement pin; [report locks](../../A12Kernel/Conformance/DeclarationReport.lean) assert them.
- `routing`: inbound, so no outbound ledger entry. The xml-prefix, value-validation-off String and unspecified-type multiplicities have no local implementation and join [K17](../PLAN.md#k17--model-declarations-and-static-denominator)'s matrix.

<a id="src-inbound-2026-10-18"></a>
## Reviewed October 18 peer response

- `source`: Owner-delivered `a12-kernel-lean-spec-corrections-2026-10-18.md`, SHA-256 `b026cbcfb6d313f796f2838dfc1f1f3b289f21c32c48e88b10be58b4e7396528`. It answers the sixteen pending entries `SPEC-2026-10-13-13` to `-16` and `SPEC-2026-10-14-01` to `-12` as committed at `84f50280`.
- `revision`: Reviewed a12-dmkits `d26873580`. Every checkpoint the letter names resolves, and every named lock class exists there; files were read with `git show` at this revision.
- `review`: A read-only HIGH review of the named Kernel-differential, `checkConsistency` and `rule check` assertions against each acceptance condition. No peer suite, Kernel call or replay of ours was run; the peer's replays of our captures through its interpreter and checker, and its lane counts, are peer-reported.
- `receipt`: [The reconciliation ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue) owns the per-entry dispositions.

| SPEC-2026 suffix | Committed lock class | Status |
|---|---|---|
| 10-13-13 | `NumberDeclarationIngressDiffTest` | accepted, extended |
| 10-13-14 | none | answered |
| 10-13-15 | `NumberDeclarationIngressDiffTest` | accepted |
| 10-13-16 | `CheckerDeclarationAdmissionAgreementTest`, `ShortNameFlagSpellingLawsTest`, `BooleanMemberBindingDiffTest`, `IndexDefaultStagingDiffTest` | accepted, corrected |
| 10-14-01 | none | answered |
| 10-14-02 | `ValidityConditionOperandLawsTest` | accepted, extended |
| 10-14-03 | `JoinedRowAggregateDiffTest` | accepted, extended |
| 10-14-04 | `EmptyEnumerationTokenDiffTest` | accepted, extended |
| 10-14-05 | `CheckerConditionCallOperandAgreementTest` | accepted |
| 10-14-06 | `CheckerKeyedReadErrorReferenceAgreementTest`, `JoinedRowAggregateDiffTest` | accepted |
| 10-14-07 | `KeyedNotAllFieldsFilledDiffTest` | accepted, extended |
| 10-14-08 | `CheckerSumOfProductsBoundOperandAgreementTest`, `SumOfProductsLawsTest` | accepted, extended |
| 10-14-09 | `RepetitionNotUniqueSiblingGroupKeyDiffTest` | accepted, extended |
| 10-14-10 | `RequirednessTextSubstitutionDiffTest` | accepted, corrected |
| 10-14-11 | `RuleConditionPreambleDiffTest`, `ScaleWaiverLanguageLawsTest`, `CheckerScaleWaiverAgreementTest` | accepted, extended |
| 10-14-12 | `JoinedSideChildReadDiffTest` | accepted, extended |

- `correction-a`: A boolean member binds by Java's `trim` and six exact spellings, the empty text and the text `null` being the default; our account read the text `true` in any letter case as set and every padded text as unreadable. The law binds every primitive boolean member, before the variant filter ([spec/01 §1.1](../../spec/01-data-model.md#member-binding), [locks](../../A12Kernel/Reference/Dm/MemberBindingLocks.lean)). The spellings `1e0` and `-0` are Kernel rows since the [October 22 answers](#src-inbound-2026-10-22).
- `correction-b`: An `sValue` is judged after `trim` against trimmed tokens, so `" BASIC"` names `BASIC` ([spec/01 §1.3](../../spec/01-data-model.md#13-declaration-generation-classes), [conformance](../../A12Kernel/Conformance/FieldTypeDeclarationNotification.lean)). The runtime stages a padded default as written, which the [written-member locks](../../A12Kernel/Reference/Dm/WrittenMemberLocks.lean) hold with peer KF574's rows.
- `correction-c`: The requiredness text replaces a fifth literal token, `$<fieldName>.Value$`, before the other four, and each pass reads the running text, so a token a label carries in meets every later pass; a German-condition model replaces both languages' tokens (rows `r10`–`r14`, `d01`; [spec/11](../../spec/11-messages-and-custom.md#part-a--13-error-message-interpolation), [locks](../../A12Kernel/Reference/Dm/FieldMessageTextLocks.lean)).
- `extension`: `Valid` and `Invalid` parse only `Date(...)` or a field and a type name ([spec/05 §3](../../spec/05-dates-and-time.md#3-constructing-dates-and-checking-validity)); `SumOfProducts`' lowest-level class needs no star once the level is bound, and its filter and star gates run operand by operand from the left ([spec/07](../../spec/07-repetition-and-iteration.md)). The [refusal-class locks](../../A12Kernel/Reference/Dm/RefusalClassLocks.lean) draw each family's class through the reader.
- `replay-only`: These acceptance rows rest on the peer's replay of our captures rather than a committed Kernel lock: `-13-13`'s cascade order, `-14-02`'s `v01`–`v16` and `g01`–`g20` with its runtime rows, `-14-06`'s values and references, `-14-09`'s static refusals, `-14-10`'s `q01`–`q23`, `rq` and `n01`–`n07`, `-14-11`'s static verdicts, on which the checker answers inconclusive, and `-14-12`'s filtered-star classes. Our own captures remain their Kernel evidence.
- `answered`: `-13-14` found no contradiction and claims no notification order; `-14-01`'s parallel refusals fell under a peer scoping decision, which the peer withdrew on 2026-10-22 ([October 22 answers](#src-inbound-2026-10-22)) before sending Kernel rows for both classes ([October 22b rows](#src-inbound-2026-10-22b)). Neither reconciles its acceptance rows.
- `instrument`: The kernel-probe request now carries a `customConditions` key (`bf56df1cd`, `14818d417`, lock `KernelProbeCustomConditionTest`), the capability [K18](../PLAN.md#k18--customcondition-callback-contract-and-calibration) waits on; the measurement checkout was [re-pinned](cross-layer-routes.md#src-measurement-checkout-route) to carry it on 2026-10-22.
- `sync`: Inbound corrections to clauses this project owns; no outbound ledger entry is created.

<a id="src-inbound-2026-10-21"></a>
## Reviewed October 21 peer measurements

- `source`: Owner-delivered `a12-kernel-lean-spec-corrections-2026-10-21.md`, SHA-256 `f3b764cfdfaf0ee0c2d495b445ed0d2e8a8d1ce98df63e4348051827de0574f0`, at a12-dmkits `dbbbdb5d8`. It answers no entry: every row is a Kernel fact the peer measured on its own models.
- `review`: A read-only HIGH triage of every row against `spec/` and the Lean theory at `63813608`, classifying agreement, contradiction and new behaviour. The rows' own revisions and locks were not reread; they are peer-reported Kernel outcomes. The letter's source readings and Section 4 hypotheses are not adopted as mechanisms.
- `implemented`: the boolean and `int` binding laws, with the base year, the bound text `null` and a count below one (§1.3, §2.17–§2.22); the document Boolean cell's `equalsIgnoreCase` fold (§1.13); date constants typed on the hybrid calendar (§2.15, §1.12). [Locks](../../A12Kernel/Reference/Dm/MemberBindingLocks.lean). Rule readers judging an out-of-range length (§2.2), stated in [spec/01 §1](../../spec/01-data-model.md#1-model--a-typed-tree) and [spec/04](../../spec/04-numbers-and-decimals.md); [locks](../../A12Kernel/Reference/Dm/WrittenMemberLocks.lean).
- `implemented`: the declaration rows of §2.1, §2.3–§2.8, §2.11, §2.12, §2.16 and §2.17 on the letter's hosts: the inversion withheld beside a refused printed bound, trimmed Enumeration texts and the supplementary withholding, trimmed executable alphabets and the deleted rule's empty-code notification, the group-path law over each element's trimmed path, the composed range format, a blank date format, blank names, the computed-path class with the operation and index classes before it beneath a refused group name, the ordering member and its gates, and the count class beneath a group. [Walk locks](../../A12Kernel/Reference/Dm/DeclarationWalkLocks.lean), [admission locks](../../A12Kernel/Reference/Dm/DeclarationAdmissionLocks.lean), [element-name locks](../../A12Kernel/Conformance/ElementNameNotification.lean).
- `implemented`: `Today`, `Now`, a pre-cutover Date or DateTime constant and a Base Year before the cutover valued on the hybrid calendar (§1.2, §1.12, §2.15), through the [model-zone label](../implementation/temporal.md#cap-model-zone-profile). [Locks](../../A12Kernel/Reference/Dm/HybridCalendarLocks.lean).
- `correction`: spec/01 had read §2.8 as an absent separator composing blank; peer [KF581](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf581) composes it as `/`, so only an empty or blank separator beside a blank format draws the missing class.
- `agrees`: §1.1 and §2.14 (ASCII digits, stated in [spec/12 §1](../../spec/12-concrete-syntax.md#1-lexical-structure)), §1.4–§1.11 (two message-key rows added to [spec/11](../../spec/11-messages-and-custom.md)), stored-date reality on the hybrid calendar (§1.12, stated in [spec/05 §4](../../spec/05-dates-and-time.md#4-the-gregorian-floor)), §2.9, §2.10, §2.20, and the time-zone and type-definition rows of §2.21. Report order (§1.6) matches `SPEC-2026-10-13-06`.
- `unmodeled`: Includes, model references and type-definition libraries (§2.21–§2.23); the reader reads no included model.
- `sync`: Inbound facts about clauses this project owns; no outbound ledger entry is created.

<a id="src-inbound-2026-10-22"></a>
## Reviewed October 22 peer answers

- `source`: Owner-delivered `a12-kernel-lean-spec-corrections-2026-10-22.md`, SHA-256 `be5dcbbadf716c690248623fa4c257049f76c3fbc6fd6d31f26291f836976c89`, at a12-dmkits `09f1352e5`. It answers our receipt at `bf2216b6` and no ledger entry.
- `revision`: `a50e0c86b`, `ede16bfa2` and `d8e0ba8d0` resolve as ancestors of `09f1352e5`, and every lock class and method the letter names exists there; read with `git` only.
- `review`: A HIGH reconciliation of every row against `spec/` and the Lean readers on 2026-10-22. The rows are peer-reported Kernel outcomes; no peer suite or Kernel run of ours was made.
- `implemented`: §1.2, a boolean member reads a number token by its kind, an integer set unless zero, `-0` clearing, and a fraction or an exponent refused whatever its value. Lean's JSON parser folded `1e0` into `1`, so every model file is now parsed through the exponent-respelling pass ([spec/01 §1.1](../../spec/01-data-model.md#member-binding), [locks](../../A12Kernel/Reference/Dm/MemberBindingLocks.lean)).
- `implemented`: §1.3, an `int` member reads a number alike in both spellings; every relabelled row is locked as written.
- `implemented`: §1.1, a lone U+0130 or U+212A draws what a lone long s draws ([spec/02](../../spec/02-logic-and-formal-errors.md)); that no other character outside ASCII completes either word is the letter's JDK 21 enumeration, recorded as a JDK row.
- `correction`: §2 relabels the October 18 `fieldRefByShortNameAllowed` row `1e0` as `1.0`; both tokens are now locked on that member.
- `withdrawn`: §3 offered to close `SPEC-2026-10-14-01` on the peer's scope of 2026-09-15, which declined to reproduce `MVK_PARALLEL_ITERATION_INVALID` and `MVK_NEG_CONDITION_IN_ITERATION` in its portable checker. The peer's follow-up letter `a12-kernel-lean-spec-corrections-2026-10-22a.md`, SHA-256 `d4f33f6145bc85bd030daab7f4fc63871f0211a0072321487cacf33a54ebca41`, replaces only that section: its owner reversed the scope on 2026-10-22, both codes are re-opened together, and a later letter is to bring Kernel rows for both. `-14-01` therefore stays answered but not closed, and nothing is asked of us; our captures remain the Kernel evidence for both classes. The follow-up carries a decision and no Kernel rows; that a portable report names both codes as unchecked since a12-dmkits `309ba4fd8` is peer-reported.
- `agrees`: §6's open rows of the October 21 letter. In §1.13 an empty, space or U+2003 label draws `MVK_INTERNAL_VALUES_AND_DISPLAY_VALUES` and a U+00A0 label is admitted, as the blank predicate of [spec/01](../../spec/01-data-model.md) reads them ([cases](../../A12Kernel/Conformance/FieldTypeDeclarationNotification.lean)); the U+00A0 label's rendering is not locked here. §1.14's literals and year digits agree and are stated in [spec/04](../../spec/04-numbers-and-decimals.md) and [spec/05](../../spec/05-dates-and-time.md), locked in the [document-number locks](../../A12Kernel/Reference/Dm/DocumentNumberLocks.lean) and the [binding locks](../../A12Kernel/Reference/Dm/MemberBindingLocks.lean).
- `disclosure`: §4's two peer defects touched no row sent here. The hazard it names, a writer re-serializing a model through a numeric tree, does not reach the Lean readers, which write no model.
- `sync`: Inbound facts about clauses this project owns; no outbound ledger entry is created.

<a id="src-inbound-2026-10-22b"></a>
## Reviewed October 22b iteration-guard rows

- `source`: Owner-delivered `a12-kernel-lean-spec-corrections-2026-10-22b.md`, SHA-256 `5026b4e22f46360f34275a09855deac94bd8aa16553a70797316ef88c5912a23`, at a12-dmkits `532cd2b28`, which corrects `74115d16a`; both resolve as ancestors of the peer's head, read with `git` only. It answers `SPEC-2026-10-14-01` with Kernel rows for `MVK_NEG_CONDITION_IN_ITERATION` and `MVK_PARALLEL_ITERATION_INVALID`, as the [October 22a follow-up](#src-inbound-2026-10-22) promised.
- `rows`: The peer locks `CheckerIterationGuardAgreementTest` and `CheckerUniquenessGuardAgreementTest` pin the Kernel's classes per rule through the peer's `RuleValidator`. The order model repeats `Lines` 50 times and `Picks` 10 times, both keyed by `LineNo`, `Lines/Parts` 5 times, `Gifts` twice keyed by `GiftNo` and `Wraps` twice without an index field. These are peer-reported Kernel outcomes; every divergent row was re-measured on our own model in the [K04 capture](model-structure-and-declaration-probes.md#src-iteration-guard-k04), and each agrees.
- `review`: A HIGH replay on 2026-10-22 of every row of both locks through our reader and checker at `219a12b7`, by a piped probe that rebuilt the order model. About 45 rows agree, among them the three computation rows, the shallowest refused level, and the group operands of `FieldValuesNotUnique`, which the [uniqueness guard locks](../../A12Kernel/Reference/Dm/UniquenessIterationGuardLocks.lean) already hold against our own capture.
- `diverges`: Lean exempts no level, admits about fifteen shapes its classifier leaves unjudged, answers the guard ahead of `MVK_ERROR_FIELD_NOT_REFERENCED`, and refuses four admitted shapes with no class or another one. The [K04 checkpoint](model-structure-and-declaration-probes.md#src-iteration-guard-k04)'s `implementation` record names the closed rows; the rest were returned omissions under K04 or K07, which closed with that checkpoint and the [K06 and K07 batch](model-structure-and-declaration-probes.md#src-blank-root-dispatch-k06).
- `source-reading`: Kernel `IterationNotValidVisitor` leaves out of the guard an iteration level whose group repeats exactly twice and, on an A12 model, declares an index field; the lock's two keyed `Gifts` rows show it. The flat model does not distinguish H models, whose exemption needs no index field.
- `ledger`: Neither lock holds a CustomCondition row, so `-14-01`'s six `pc-*` rows stay unreconciled and the entry stays `answered` in [the ledger at `bf2216b6`](https://github.com/mbackschat/a12-kernel-lean/blob/bf2216b69d5a3bbaefe182b76271ddf8d6b27ecf/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-10-14-01).
- `redaction`: The letter and the lock quote a rendered Kernel message for the nested-level row; it is not retained. The refusal names the `Lines` level.
- `sync`: Inbound facts about clauses this project owns; no outbound ledger entry is created.

<a id="src-inbound-2026-10-22c"></a>
## Reviewed October 22c selection, computation and parallel-binding rows

- `source`: Peer-session letter of 2026-10-22, its frozen copy `a12-kernel-lean-spec-corrections-2026-10-22c.md`, SHA-256 `8d916ab14963980d56c2e0165b12aac8bc02fdb2d286b03beee4ac3390af9fb1`. Its rows hold at a12-dmkits `e9747abbf`, with the selection and computation rows from `15e567b27` and the binding rows from `51304fc29`; all three resolve as ancestors of the peer's head, read with `git` only. It extends the [October 22b](#src-inbound-2026-10-22b) answer to `SPEC-2026-10-14-01` and replaces nothing.
- `rows`: The peer locks `CheckerIterationGuardAgreementTest` and `CheckerIterationBindingAgreementTest` pin the Kernel's classes through the peer's `RuleValidator`: nine rules on the 22b order model with `Wraps` holding `Bows` (three rows keyed by `BowNo`), selecting with a constant or a field key; five computation preconditions; six rules on a staffing plan whose `Demand` and `Supply` repeat six times keyed by `Shift`; and two on a rota nesting them in an unkeyed `Weeks` of four. Every row was re-measured at our pin in the [binding capture](model-structure-and-declaration-probes.md#src-iteration-binding-k04), and each agrees.
- `review`: A HIGH replay on 2026-10-22 of the 17 rule rows through our reader at `6e6ad094`, on DM-JSON models built to the letter's shapes. Seven agree. Ten diverge: two field-fill rules beside a constant selection that the Kernel refuses are admitted; two selections below the unkeyed `Wraps` and one field-keyed selection are refused with no class; a guarded nested pair beside a join is refused with no class; and four rules a parallel iteration binds only through a starred or nested reference of the error field are admitted or draw no class or another one where the Kernel draws `MVK_ERROR_FIELD_AND_ITERATION_INVALID`. The [binding capture](model-structure-and-declaration-probes.md#src-iteration-binding-k04) replays the computation rows too.
- `diverges`: Each divergence was a returned omission under K04 or K07, closed by the [K04 checkpoint](model-structure-and-declaration-probes.md#src-iteration-guard-k04) and the [K06 and K07 batch](model-structure-and-declaration-probes.md#src-blank-root-dispatch-k06). The binding rows share the mechanism of row `a09` of the [K04 capture](model-structure-and-declaration-probes.md#src-iteration-guard-k04), whose sides are both keyed by `LineNo`.
- `source-reading`: The letter's account, a constant selection fixing only its own level and the parallel binding asked after the per-level loop, is the peer's hypothesis with source pointers; it is not adopted here until measured.
- `sync`: Inbound facts about clauses this project owns; no outbound ledger entry is created.

<a id="src-inbound-2026-10-24"></a>
## Reviewed October 24 instrument handback

- `source`: Peer-session letter of 2026-10-24, delivered to this session and placed by the peer as `a12-kernel-lean-spec-corrections-2026-10-24.md`, SHA-256 `94f6ac4fcd9837875e92fd92f7c113e607b23dc8f48492b0e49227bee01489b0`. It answers this project's instrument note of the same day on the probe's `-6` fault and disposes of no ledger entry.
- `revision`: a12-dmkits `08b0d6499c98b132257ec961eb214de73fa223e3`; the fix `082ea50ee` and its review commits `61fb70c5f` and `08b0d6499` resolve, read with `git` only. The [measurement checkout](cross-layer-routes.md#src-measurement-checkout-route) was fast-forwarded to it for this fix.
- `review`: A HIGH reconciliation on 2026-10-24. The letter's `k8` table was not adopted from the letter: `request-k22kk8.json` was rerun unchanged at the new pin as `k22kk8b`, which reproduces every row's count, target, type, references and fill-to-fix the table states, and Lean's replay matches it ([checkpoint](key-join-and-parallel-probes.md#src-keyed-group-beside-join), `runtime-keyed`).
- `adopted`: The letter's scope limit, measured where the group's key differs from the join key, the error entity is a group and the condition a presence form, bounds the [spec clause](../../spec/07-repetition-and-iteration.md#1-when-a-rule-iterates-and-where-its-error-lands). That a harness reading Kernel messages with Java assertions enabled cannot observe these messages concerns the peer's harness, which this project runs only through the unchanged probe task.
- `instrument-limit`: The probe's slash-led address omits a group target's own-level coordinate on every artifact (the peer's CG24), as Lean's [renderer](../../A12Kernel/Reference/Dm/Validate.lean) already reproduces; the peer asked whether this project wants an opt-in lossless coordinate vector. The owner accepted it on 2026-10-24 in the peer's recommended shape, leaving existing artifact bytes unchanged, and the request went to the peer session that day; this project's replay does not consume it.
- `hypotheses`: None offered; why `k8`'s target stays at `Lines[1]` while its references name the joined line is not settled by either side.
- `sync`: Instrument facts and inbound rows about clauses this project owns; no outbound ledger entry is created. Our measurement extends the pending `SPEC-2026-10-24-03`.

<a id="src-inbound-2026-10-23"></a>
## Reviewed October 23 handback of the October 22 and 23 entries

- `source`: Peer-session letter of 2026-10-23, delivered by the owner as `a12-kernel-lean-spec-corrections-2026-10-23.md`, SHA-256 `2cc08d1a9592d8dedba37408dfb85308e17fe8f33bc7ef77b6c82a7a9fd12c28`. Its rows hold at a12-dmkits `e6850d0b9984d7df3f8eae3baa3639f4a7d25084`, which resolves as an ancestor of the peer's head; read with `git` only. It follows the [October 22c letter](#src-inbound-2026-10-22c) and replaces nothing.
- `revision`: Every lock class the letter names exists at `e6850d0b9`; the `slotkeys` document of `GroupTargetCarrierDiffTest` was read at its last change `4abbdd35d`, an ancestor.
- `review`: A HIGH reconciliation on 2026-10-23 of every entry disposition and every row against `spec/` and the Lean readers. The static rows of the letter's [KF598](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf598)–[KF606](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf606) tables were re-measured at our pin and replayed through `lake exe checkKernelEvidence` ([checkpoint](model-structure-and-declaration-probes.md#src-handback-rows-2026-10-23)); the runtime rows of [KF603](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf603) were re-measured and replayed through the parallel evaluator ([checkpoint](key-join-and-parallel-probes.md#src-nested-join-capacity)). The interpreter-side agreements are peer-reported.
- `agrees`: `SPEC-2026-10-22-01` to `-05` and `SPEC-2026-10-23-01` to `-03` are reconciled, none contradicted; the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue) owns the per-entry dispositions. For `-22-01` the peer corrected its own KF34 spelling to the bare `Length(F)`. For `-22-03` and `-22-04` the peer interpreter keeps its preparation-time refusal of an unregistered custom condition as declared policy, so it never reproduces the Kernel's report.
- `implemented`: A partial call reports no rule whose error entity is a group ([KF603](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf603)), so the [rule executor](../../A12Kernel/Elaboration/ValidationRule/Execution.lean) skips one there ([spec/07](../../spec/07-repetition-and-iteration.md)).
- `implemented`: The nested rows a parallel rule visits below a joined side follow the capacity rule with the joined level counted once and occupancy merged at the joined coordinate ([KF603](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf603)), an unmatched side included; the letter's two capacities agree with ours and our rows extend them.
- `implemented`: `-22-02`'s extension: an undeclared member of any JSON kind drops, a boolean, `null`, number or array member of a fixed group, an object in a nested fixed group or a row, and a string beside the root group ([KF1](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf1)); the [document reader](../../A12Kernel/Reference/Dm/Document.lean) previously refused the non-string, non-object kinds.
- `implemented`: A group operand of a field-form slot, a raw-type key in every selection carrier, a field-keyed group list and a filled-count pair now answer as [KF599](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf599), [KF601](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf601), [KF602](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf602) and [KF605](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf605) measure; the [handback checkpoint](model-structure-and-declaration-probes.md#src-handback-rows-2026-10-23)'s `lean` record names the readers.
- `agrees`: [KF604](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf604)'s call counts follow the classification pass Lean already runs; a [lock](../../A12Kernel/Reference/Dm/CustomConditionCaptureLocks.lean) pins both `Or` orderings beside a negative.
- `deferred`: The `SlotNo`-keyed `Lines/Slots` target beside the `Picks` join is admitted and fired on none of six peer documents and three of ours; its mechanism is measured, and `okt002` agrees, at the [keyed-group checkpoint](key-join-and-parallel-probes.md#src-keyed-group-beside-join).
- `hypotheses`: Section 4's source readings, that a field-keyed selection iterates where its key does, that a group target iterates the levels above it, the partial filter's locus, and the optimization flag behind the nested-row choice, are the peer's accounts. Only their measured rows were adopted.
- `sync`: Inbound facts about clauses this project owns; no outbound ledger entry is created for them. Our local supplements beyond the letter go out as `SPEC-2026-10-23-06`.

<a id="src-inbound-2026-10-13"></a>
## Reviewed October 13 peer response

- `source`: Owner-delivered `a12-kernel-lean-spec-corrections-2026-10-13.md`, SHA-256 `5005f7da4fffc207bb251398e7c7a507f388ce39c5109aa29b63d9d59520f5a8`. It answers `SPEC-2026-10-12-01` and `SPEC-2026-10-13-01` to `-12` as committed at `a4f769ba`; `SPEC-2026-10-13-13` postdates it.
- `revision`: Reviewed a12-dmkits `8addfd0bf5e1e6f1c21d20d49c1eb0acaac85358`; every checkpoint the table names resolves and is its ancestor, and every named lock class exists there. Files were read with `git show` at this revision.
- `review`: Source-reading review of the named Kernel-differential and `checkConsistency` assertions against each acceptance condition, plus local reader probes for the rendering rows. No peer suites, Kernel calls or local replay were run for this receipt; peer lane and performance figures are peer-reported.
- `receipt`: [The reconciliation ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue) owns the per-entry dispositions.

| SPEC-2026 suffix | Checkpoint | Committed lock class | Status |
|---|---|---|---|
| 10-12-01 | `43c4b1302` | `SelectedErrorReanchorEligibilityDiffTest` | accepted |
| 10-13-01 | `609eb41c3` | `FirstFilledDateTargetRenderingDiffTest` | accepted |
| 10-13-02 | `4b5e73812` | `CheckedInputOrderDiffTest` | accepted, corrected |
| 10-13-03 | `82bb2d977` | `CheckerMembershipReadOrderAgreementTest` | accepted |
| 10-13-04 | `09acf9995` | `CheckerEnumDeclarationStreamAgreementTest` | accepted |
| 10-13-05 | `796e060e4` | `OverRepetitionOccurrenceScopeDiffTest` | accepted |
| 10-13-06 | `c223b0f4c` | `RequiredEmptyReadDiffTest` | accepted |
| 10-13-07 | `399c728ef` | `UnmatchedKeyAggregatePolarityDiffTest` | accepted |
| 10-13-08 | `f3677bea0` | `CheckerDeclarationWithholdingAgreementTest` | accepted |
| 10-13-09 | `83d726617` | `RepetitionNotUniqueSiblingReferenceDiffTest` | accepted |
| 10-13-10 | `f01f1fc58` | `UniquenessGuardSlotLawsTest` | accepted |
| 10-13-11 | `058750e73` | `CheckerEnumDeclarationStreamAgreementTest` | accepted, corrected |
| 10-13-12 | `7b98fae62` | `MessageParameterRowDiffTest` | accepted, extended |

- `correction-a`: A computed String target meets its type's maximum, 99,999 units when none is declared, so 100,000 computed units are ERRORED while a Custom target stores them ([KF547](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf547), `CheckedInputOrderDiffTest`). Our entry's claim that the technical guard is absent stands; the default maximum was missing. Lean now checks computed String targets under it ([conformance](../../A12Kernel/Conformance/StringComputation.lean)); [spec/09 §4](../../spec/09-computations.md#4-the-stored-form--a-computed-value-lands-as-a-string-in-the-targets-shape).
- `correction-b`: Every sort entry beyond the third draws its own capacity notification; the peer's five-entry row draws two, which our four-entry rows could not separate ([conformance](../../A12Kernel/Conformance/IndexAndSortDeclaration.lean)); [spec/01](../../spec/01-data-model.md#index-and-sort-nomination-admission).
- `correction-c`: Enumeration charset notifications collapse per value and unit, so two values sharing a high surrogate draw two. The Lean notification already carried the value; only the spec prose generalized our one-value row ([lock](../../A12Kernel/Reference/Dm/EnumerationDeclarationNotificationLocks.lean)); [spec/01](../../spec/01-data-model.md#enumeration-declarations).
- `extension-d`: Any `supportedCharacters` entry holding a surrogate unit leaves the model unbuilt, a supplementary singleton included; [spec/06](../../spec/06-strings-and-enumerations.md#a2-legal-charset-definitions-and-atomic-matching) already states it and the charset elaborator refuses it.
- `extension-g-h`: An unmatched key faults a value parameter only, which [spec/11](../../spec/11-messages-and-custom.md#part-a--13-error-message-interpolation) already stated at `4097253d`. In a rule iterating the keyed group the fault reports once, at the first row (`KEYED_MISS_ROW`, a12-dmkits `7b98fae62`); the replay now ends the row loop at the fault through the existing runtime-failure handler ([lock](../../A12Kernel/Reference/Dm/MessageRowRenderingLocks.lean)). A fault first reached at a later row follows that handler's account and is not separately measured. The whitespace-spelling rows render tight through the local reader.
- `selected-key`: A formally invalid or partially irrelevant field-valued key selects no row ([KF549](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf549)); the local selected-error lookup already reads the authored-validation cell. [spec/08 §4.3](../../spec/08-paths-and-references.md#43-selected-references-in-validation-messages).
- `member-ranges`: [KF556](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf556) and [KF559](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf559) (`CheckerLengthLimitAgreementTest`, `CheckerDigitMemberRangeAgreementTest`, a12-dmkits `b20417768`, `97bbeaaf4`) give length and digit-count ranges, a fractional count below `-1` as signed, and an integer count above 15 as a codeless verdict rather than a build failure, correcting [spec/04](../../spec/04-numbers-and-decimals.md#4-other-numeric-constraints)'s earlier tier. [spec/01 §1](../../spec/01-data-model.md#1-model--a-typed-tree) owns the account. The model reader does not judge these ranges; [K17](../PLAN.md#k17--model-declarations-and-static-denominator) carries them.
- `corroborating`: [KF553](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf553) (partial validation runs a per-row rule on every covered declared slot, the content gate overridden) and [KF555](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf555) (a value outside `supportedCharacters` is formally invalid on every read) agree with [spec/10 §5](../../spec/10-validation-and-polarity.md#5-full-vs-partial-validation) and [spec/06](../../spec/06-strings-and-enumerations.md#a2-legal-charset-definitions-and-atomic-matching); no local replay was run for them. The peer's TIME-kind first-filled rows extend [KF211](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf211)'s declared-format rule.
- `name-length`: A 61-character nested group name draws the path-shape notification at the group and its field, with no separate length notification; no local clause states otherwise, and K17 carries it.
- `peer-residuals`: The peer reports Enumeration block 2 under its own code after block 5, omits block 7, declines a doubly declared index name for the display-label class, and keeps the [IF376](../../../a12-rulekit/docs/INTERPRETER-FINDINGS.md#if376) first-admitted pointer policy. These are compatibility choices of the peer, not contrary Kernel evidence.
- `hypotheses`: The letter's mechanism accounts (high-unit refusal, metamodel judging of out-of-range members, the unmatched-key throw, index-scan order) are unmeasured and were not adopted.
- `sync`: Inbound corrections to clauses this project owns; no outbound ledger entry is created.

<a id="src-inbound-2026-10-24a"></a>
## Reviewed October 24a handback of the ten open entries

- `source`: Peer-session letter of 2026-10-24, `a12-kernel-lean-spec-corrections-2026-10-24a.md`, SHA-256 `0a475a44422e350669775082c6a59b2fa3f85f3f60370c3c3d1393b23c49b442`, delivered by the a12-dmkits session. It answers the ledger as of `b5035bba` plus the then uncommitted `SPEC-2026-10-24-07`, which landed at `69faa20b`, and replaces nothing.
- `revision`: a12-dmkits `2539feea3b679bebb1c1dd9c2b346bc436311a0d`, committed on the peer's local `main` and unpushed, read with `git` only; it carries the fixes the letter names, `CheckerRepeatabilityCascadeAgreementTest` with the `AmountSet` rule and `NoteFromAmount` computation it injects, and `RuleGroupErrorEntityTest`.
- `review`: A HIGH reconciliation on 2026-10-24 of every disposition against the entries' acceptance conditions and `spec/`. The letter's rows re-run our own requests and captures through `checkConsistency` and the probe; none contradicts an entry, and every entry is `accepted` in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue).
- `adopted`: Under a group whose count is below one, a rule and a computation declared there draw no `MVK_MAX_VALUES_INVALID` (13 rows, the peer's measurement), which [spec/01](../../spec/01-data-model.md#repeatability) now states beside the groups and fields.
- `instrument`: `td29`'s retained `RK_REDUNDANT_OPERAND` and `ogt008`/`ogt009`'s `RK_ERROR_FIELD_OUTSIDE_GROUP` are the instrument's own findings; A12 admits `td29` and cannot build the injected `ogt` model. No local claim names either as a Kernel class.
- `limits`: The 45 message keys of `SPEC-2026-10-24-06` were reconciled by the same rendered-text method as ours, not by an independent observation of the selected key. The peer interpreter declines `g1`, `k1`, `k5` and `k8` (IG180); `k8`'s error pointer at `Lines[1]` beside references at `Lines[2]` and `Lines[-5]` stays unexplained on both sides.
- `sync`: Inbound facts about clauses this project owns; no outbound ledger entry is created for them.

<a id="src-inbound-2026-10-24b"></a>
## Reviewed October 24b instrument handback

- `source`: Peer-session letter of 2026-10-24, `a12-kernel-lean-spec-corrections-2026-10-24b.md`, SHA-256 `2027e0dbac4bc1522a30d04c4c4297a967f16f49bda7b62279c822d13ca989b9`, delivered by the a12-dmkits session. It answers this project's instrument note `A12-DMTOOL-FEEDBACK-2026-10-24-02` and disposes of no ledger entry.
- `revision`: a12-dmkits instrument `d2dd5453b`, adding the probe's `evaluationRaises` channel, and interpreter correction `3be383e24`, which records [KF615](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf615); both resolve, read with `git` only. The [measurement checkout](cross-layer-routes.md#src-measurement-checkout-route) stays at `08b0d6499`, since no local replay consumes the new channel.
- `review`: A HIGH reconciliation on 2026-10-24. KF615's outcome was re-measured on a local model of its shapes, adding a false and an unregistered name, the leaf first and an `Or` ([checkpoint](key-join-and-parallel-probes.md#src-k22-group-target-custom-abort)); every row agrees with the letter, and the retained `k22g` artifact's `g4` and `g5` show the same outcome.
- `adopted`: A reached custom condition on a group-target rule fails the rule before its name is looked up ([spec/11](../../spec/11-messages-and-custom.md#part-b--14-customcondition--the-escape-hatch)). The letter's `Kernel` origin for `g4` and `g5` is the peer's measurement at `d2dd5453b`, not repeated here.
- `source-reading`: The letter's account of why the name is empty, read from the Kernel's code generator and one observed stack, is the peer's hypothesis; this project adopts only the measured outcome.
- `instrument-limit`: `evaluationRaises` entries are not keyed to messages, and an artifact holding a raise-born message changes bytes when rerun at `d2dd5453b`; the retained `artifact-k22g.json` was produced at `08b0d6499` and is not rerun.
- `sync`: Inbound facts about clauses this project owns. The answer settles the `g4`/`g5` exclusion of the pending `SPEC-2026-10-24-10`, whose acceptance now points here; no new outbound entry is created.

<a id="src-inbound-2026-10-25"></a>
## Reviewed October 25 handback of the fifteen entries handed off at `e9c7259f`

- `source`: Peer-session letter of 2026-10-25, `a12-kernel-lean-spec-corrections-2026-10-25.md`, SHA-256 `ab8c5b3d8b8b777f0bf65e57a3fbc37279d0f69a040392cd0a80196fdc41c48b`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-24-08` to `-20` and `SPEC-2026-10-25-01` and `-02` as handed off at `e9c7259f`, and replaces nothing.
- `revision`: a12-dmkits `f3c2578194b7e2293707fe33980f31920b3983d5`, read with `git` only. Every fix the letter names resolves as its ancestor, the one commit after its replay revision `e6e01a01d` touches only tests and docs, and the lock tests it names exist there.
- `review`: A HIGH reconciliation on 2026-10-25 against each entry's acceptance condition. Two of the letter's corrections were re-measured locally before adoption ([declaration order](group-count-topology.md#src-k22-joined-declaration-order), [dispatch merge](group-count-topology.md#src-k22-partial-dispatch-merge)). Thirteen entries are `accepted`, `SPEC-2026-10-24-09` is `superseded` and `SPEC-2026-10-24-19` stays `handed-off`, since the letter does not name its generated-requiredness rows, as the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue) records.
- `adopted`: KF619's distinction between a leading declaration reading no partner field and one behind a joined lead, in [spec/09](../../spec/09-computations.md#5-where-a-computation-runs--scope-and-the-parallel-join); KF621's part-coordinate narrowing, its invalid-cell merge and the mandatory check reading only its own cell, in [spec/10](../../spec/10-validation-and-polarity.md); KF615's lookup order, from the peer's `CustomConditionGroupTargetLookupLawsTest`, in [spec/11](../../spec/11-messages-and-custom.md#part-b--14-customcondition--the-escape-hatch). The lookup order is the peer's measurement at that revision, not repeated here.
- `corrected`: KF619 states that a declaration behind a joined lead stores nothing where its guard selects it. The local `W02`, `WS2` and `WD2` rows contradict that clause, since the scan passes over such a declaration even where its guard holds. `SPEC-2026-10-25-03` carries the measured account outbound.
- `not-adopted`: §3.3 confirms spec/06 A.1 unchanged. §3.4's core `IData` view is a host API no clause here models. §3.6's keyed-category roles (extending KF568) and Enumeration-into-text rows (extending KF610) extend clauses spec/08 and spec/09 own but are not yet checked against Lean, as the [SG8 gap](../gaps/strings-and-messages.md#gap-sg8) records.
- `instrument`: The peer's probe and `rule check` now pin the JVM default zone to UTC (`d0a357ea8`, `b6fe8a2f8`), because by its KF231 a DateTime constant is judged against that default; the [measurement checkout](cross-layer-routes.md#src-measurement-checkout-route) stays at `08b0d6499`. Equal messages now order numerically by `repetitionIndexes` (`9bf922e33`), which no retained request observes.
- `sync`: Inbound facts about clauses this project owns create no outbound entry. `SPEC-2026-10-25-03` exists because the local measurement corrects the peer's account.

<a id="src-inbound-2026-10-25a"></a>
## Reviewed October 25a handback of the two entries left open at `1ac375a6`

- `source`: Peer-session letter of 2026-10-25, `a12-kernel-lean-spec-corrections-2026-10-25a.md`, SHA-256 `7331db2ddca69ef4f564f5d577499367e41db0b9bfa85e9a86e3a5bfbb52213f`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-25-03` and `SPEC-2026-10-24-19` as handed off at `1ac375a6`, and replaces nothing.
- `revision`: a12-dmkits `95b57fb4a3fb40cc7c605d9e3251e5ff35e60cc6`, read with `git` only. Its interpreter fix `50aeb5b45` and the [October 25](#src-inbound-2026-10-25) revision are its ancestors, the commits between the fix and it touch only test sources and docs, and KF619 there states the passing-over rule with its `JoinedTargetDeclarationTableDiffTest` and `JoinedTargetDeclarationTableTest` locks.
- `review`: A HIGH reconciliation on 2026-10-25 against both acceptance conditions; both entries are `accepted` in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). The peer's probe re-runs reproduce the [declaration-order capture](group-count-topology.md#src-k22-joined-declaration-order) and the generated-requiredness capture's seventeen rows, full and partial.
- `adopted`: No clause changes. The peer's own `Passed`, `PassedConstant` and `PassedBad` rows, a holding, an unguarded and a malformed-reading declaration behind a joined lead on Number targets, agree with the account [spec/09](../../spec/09-computations.md#5-where-a-computation-runs--scope-and-the-parallel-join) states.
- `sync`: The two answers close the outbound queue; no new entry is created.

<a id="src-inbound-2026-10-26"></a>
## Reviewed October 26 handback: required-empty cells in a `FirstFilledValue` group walk and list reads past capacity

- `source`: Peer-session letter of 2026-10-26, `a12-kernel-lean-spec-corrections-2026-10-26.md`, SHA-256 `1d3afb62b6f66aea37645574b1064548c4b16eb7deb3be3a5ced4558d2a7dab5`, delivered by the a12-dmkits session. It answers no entry and replaces nothing.
- `revision`: a12-dmkits `eaabfc1dc` (group-walk lock `RequiredEmptyFirstFilledGroupDiffTest` and interpreter fix), `a7f502259` (lock `OverCapacityRowReadDiffTest`) and `9afbc42f0` (changelog line, beside an unrelated clock fix), read with `git` only; all three are ancestors of the checkout's HEAD. Both locks assert the Kernel's own output on both strategies through `DocumentDifferential`; they were not re-run here.
- `review`: A HIGH reconciliation on 2026-10-26. The group-walk rows extend SPEC-2026-10-13-06's measured reads to the group and keyed-row operand of `FirstFilledValue`: a required-empty contained field leaves the walk undecided in full and partial validation, while a computation reads it as ordinary empty.
- `adopted`: No clause changes. The rows are the composition of three existing clauses, the group operand's declaration-order expansion and the stop at reached formal unavailability in [spec/03](../../spec/03-empty-and-required.md#a3-what-an-all-empty-selection-folds-to-the-aggregate-identities), and the validation/computation asymmetry of required-empty cells in [spec/02](../../spec/02-logic-and-formal-errors.md#b3-what-puts-a-cell-in-the-third-state) and [spec/03](../../spec/03-empty-and-required.md#part-b--4-the-required-property). The over-capacity rows for `MaxValue`, `NotAllFieldsFilled` and a filtered `NumberOfFilledFields` corroborate the evaluation-domain exclusion in [spec/07](../../spec/07-repetition-and-iteration.md).
- `local-readback`: no local Lean lock reproduces these rows. The peer's §4 mechanism hypothesis, that the group walk asks each contained cell the field operand's availability question, is not adopted as a mechanism claim.
- `sync`: Inbound facts about clauses this project owns create no outbound entry.

<a id="src-inbound-2026-10-26a"></a>
## Reviewed October 26a handback: `RuleGroup` in every operand gate, type-defined value-list mixes and group error targets

- `source`: Peer-session letter of 2026-10-26, `a12-kernel-lean-spec-corrections-2026-10-26a.md`, SHA-256 `39d6489c891c29759d999f079f8331e2b3352bb594ba524aee66e1a2c4aba8a1`, delivered by the a12-dmkits session. It answers no entry and replaces nothing.
- `revision`: a12-dmkits `eadcd1fedb32ad444049d07c1ae0205b154a3161` (lock `CheckerRuleGroupOperandAgreementTest`), `20e1c58431fe35f5135d000f12c5eef8ef124826` (lock `CheckerTypeDefinedValueListAgreementTest`) and `3217f21aa5d657527ab5e93fa385b1a701b9edd6` (lock `CheckerGroupTargetIterationAgreementTest`), read with `git` only and all ancestors of the checkout's HEAD. Each lock pins the Kernel's `RuleValidator` answer per row; they were not re-run here.
- `review`: A HIGH reconciliation on 2026-10-26 against the clauses each section extends.
- `adopted`: [spec/08](../../spec/08-paths-and-references.md) now states that `RuleGroup` draws its spelled path's class in every measured operand gate and that only the unquoted keyword is the group. [spec/01](../../spec/01-data-model.md) replaces the untested config-bearing typedef case with the measured date-range and Number rows.
- `confirmed`: the group error-target rows, `MVK_ERROR_FIELDGROUP_ITERATION4_INVALID` on a fixed and a repeatable group target and admission without the field read, follow the role sorting [spec/07](../../spec/07-repetition-and-iteration.md) already states against an error field that is itself a group.
- `local-readback`: no local lock asserts these rows; [SG9](../gaps/paths-and-groups.md#gap-sg9) records the `RuleGroup` operand gates, and model expansion of type definitions is outside the modelled surface by [spec/01](../../spec/01-data-model.md).
- `sync`: Inbound facts about clauses this project owns create no outbound entry.

<a id="src-inbound-2026-10-27"></a>
## Reviewed October 27 handback of the thirty-three spec-rewrite entries

- `source`: Peer-session letter of 2026-10-27, `a12-kernel-lean-spec-corrections-2026-10-27.md`, SHA-256 `23f9ee0f516da10625a0e95458289b7cb4bd44afad9acacd142b0e19f6b840e7`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-26-01` to `-30` and `SPEC-2026-10-27-01` to `-03` as handed off at `5192f2bb`, and replaces nothing.
- `revision`: a12-dmkits `fecf855251c1245fd7048b2a509ddbb2b72989dd`, read with `git` only. The findings KF623–KF645, KF71 and KF244 and the named locks exist at that revision. The letter's peer-session hypotheses about mechanisms are not adopted.
- `review`: A HIGH reconciliation on 2026-10-27 and 2026-10-28 against each acceptance condition. Two read-only surveys classified every row against `spec/`, and the rows that a Lean definition decides were probed against the theory.
- `corrected`: `-12`, `-24`, `-25`, `-28` and `SPEC-2026-10-27-01` contradicted the Lean account. The theory now poisons a joined target skipped at an invalid index column, arms the generated mandatory check of an index field nominated in a non-repeatable group, gives a `-1` maximum an unknown static scale, answers a root- or fixed-indexed chain over an unbound repetition by its walk, classes a keyed extent's star at the index level, and lifts three build failures under a deleting `ONLY` filter. On 2026-10-28 it also states a deleted field's, rule's or computation's empty name as its codeless sentence and admits a one-space one, so spec/01's build table, which admitted both, now separates them (KF626).
- `adopted`: spec/01 to spec/12 and spec/14 now state the measured cells the letter settles, keeps each part the letter leaves unmeasured as unmeasured, and carries this record on its `Sources:` lines.
- `agrees`: Lean already answered the letter's rows for `27-02`, `27-03` (b), `-07`, `-08` and `-10`, and the probed `-13`, `-17`, `-19`, `-21` and `-26` cells: diverging frames, `ValueAsDate` in `DateTime`'s Time argument, the blank S-value, `DateTime`'s Date-argument order and `Sum` over a raw String. The `-06` unstarred fixed group operand follows the field-by-field rule without a probe of its own.
- `open`: [SG4](../gaps/keystone.md#gap-sg4), [SG5](../gaps/numeric-and-temporal.md#gap-sg5) and [SG9](../gaps/paths-and-groups.md#gap-sg9) record the carriers the measurements leave unmeasured.
- `sync`: The thirty-three entries are terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-28"></a>
## Reviewed October 28 handback of the six runtime and static open-cell entries

- `source`: Peer-session letter of 2026-10-28, `a12-kernel-lean-spec-corrections-2026-10-28.md`, SHA-256 `58025bdbe1e3fc7c3760bf0d82ed9b25d72c4c9098857a7340d4c92e38a6e070`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-28-01` to `-06` as pending at `cf07b00d`, and replaces nothing.
- `revision`: a12-dmkits `aa2677f7dbc20f198f3b063947fb2da3d4f5cc04`, read with `git` only, its checkout clean. KF625, KF487, KF478, KF522, KF638, KF630 and KF639 carry their 2026-10-28 extensions there, IF445 and IF446 exist, and the nine named locks exist. The letter's mechanism hypotheses are not adopted.
- `review`: A HIGH reconciliation on 2026-10-28 against each acceptance condition. The letter reports every row of the four local captures reproduced unchanged on Kernel 30.8.1; the rows it measured beyond them were probed against the theory.
- `adopted`: [spec/07 §3.1](../../spec/07-repetition-and-iteration.md#31-the-filter-condition-and-its-static-gates) now states that a `$`-marked comparison side is typed as its field, so its comparison gates answer ahead of the filter scope class (KF487's carrier), and [spec/08 §4.3](../../spec/08-paths-and-references.md#43-selected-references-in-validation-messages) that a repeatable level below a key which the rule's iteration binds names the firing row in `referenced`, while a level the read's star reopens stays wildcard (KF522's extension).
- `agrees`: On the retained [unknown-scale batch](static-admission-and-class-probes.md#src-unknown-scale-and-root-index) model's `Shop/Rows`, Lean names KF487's class on all nine `$`-correlated bodies mapped to its scale-0, scale-2, unknown-scale and Enumeration fields, beside an admitted control; the [Having comparison locks](../../A12Kernel/Reference/Dm/HavingComparisonAdmissionLocks.lean) keep the marked unknown-scale and Enumeration members.
- `open`: Lean refuses the scalar read `[Qty For "b"]` from a rule in `Slots` below a repeatable `Bins` index (`incoherentCore`): a semantic-index source admits only a target at the index group's own repeatable scope, so the firing-row coordinate is not reached. [SG9](../gaps/paths-and-groups.md#gap-sg9) records it beside the root and fixed-group row-bound reads.
- `sync`: The six entries are terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-28b"></a>
## Reviewed October 28b handback of the keyed-read entries below a repeatable index and over a single-instance index

- `source`: Peer-session letter of 2026-10-28, `a12-kernel-lean-spec-corrections-2026-10-28b.md`, SHA-256 `0d3ee02f63f1b9621423aeb1cb7cf924172a5fc5bd8835bd8da9a8318b3fdec2`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-28-07` and `-08` as pending at `24a443f5`, and replaces nothing.
- `revision`: a12-dmkits `61378d4563b260b8152a39203bfe04e633d66995`, read with `git` only. KF475, KF476 and KF478 carry their 2026-10-28 extensions there, IF447 to IF450 exist, and the three named locks exist. The letter's mechanism hypotheses are not adopted.
- `review`: A HIGH reconciliation on 2026-10-29 against each acceptance condition. The letter reports all 75 static rows and all seven runtime requests of the local captures reproduced unchanged on Kernel 30.8.1, with the open-cells `ix*` rows at `cf07b00d`. Its own lock's further documents carry three-engine agreement only, so they add no value Lean could compare.
- `agrees`: The letter calls a keyed fixed group's `GroupFilled` references unmeasured. The retained [single-instance key](model-structure-and-declaration-probes.md#src-single-instance-key) capture measures them: wherever `LG4`, `GroupFilled(RuleGroup For "X")` from inside the indexed fixed `Cover`, fires, its references name every field of `Cover`, the index `CoverKey` among them, and the fields of its repeatable `Reps` at `[0]`, unlike the root's two. The Lean replay matches those rows.
- `sync`: Both entries are terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-29"></a>
## Reviewed October 29 findings on localized-text binding, the basic sentences' order and refused temporal formats

- `source`: Peer-session letter of 2026-10-29, `a12-kernel-lean-spec-corrections-2026-10-29.md`, SHA-256 `95d056f31f755f479464c2be84addf842e948ec5b4d2422b2b4ff58fb25155ee`, delivered by the user. It answers no ledger entry and extends [spec/01](../../spec/01-data-model.md) and [spec/05](../../spec/05-dates-and-time.md).
- `revision`: a12-dmkits `ceabf65576ab76d6993f2614085e5e82f67eb8eb`, read with `git` only. KF646, KF647 and KF648 exist there, as do the three named locks. The letter's mechanism hypotheses are not adopted; the duplicate-value order is settled locally instead.
- `review`: A HIGH reconciliation on 2026-10-29. Before the change Lean's reader disagreed on 312 of the 456 text-binding rows: 287 built a model and 25 refused only a declaration where the Kernel builds none. It also walked type definitions in declaration order, read a repeated type-definition id as a model and reported repeated Enumeration values in first-occurrence order. The temporal-format rows already agreed on all four kinds, `QQQ` and the type-definition rows included.
- `adopted`: [spec/01 §1.1](../../spec/01-data-model.md#member-binding) states the localized-text law on the twelve carriers and the locale grammar. The grammar beyond KF290's Kernel spellings is the [locale grammar](model-structure-and-declaration-probes.md#src-locale-spelling-grammar) checkpoint's. [spec/01 §1.2](../../spec/01-data-model.md#12-model-consistency-rules) states the id order and the repeated id as a no-model row, and [spec/05](../../spec/05-dates-and-time.md#the-format-vocabulary) the format notification's scope.
- `measured`: The [basic sentence order](model-structure-and-declaration-probes.md#src-basic-sentence-order) probe fixes the id order as case-sensitive and adds four repeated-value orders, none of which a simple rule gives. On the owner's decision of 2026-10-29 the spec states no repeated-value order.
- `implemented`: [`LocalizedTextBinding.lean`](../../A12Kernel/Reference/Dm/LocalizedTextBinding.lean) binds every carrier before the variant filter in all three model readers, which a bare uppercase locale pair and a non-ASCII locale leave outside the represented profile. [`ModelConsistency.lean`](../../A12Kernel/Elaboration/ModelConsistency.lean) walks definitions by id and fails a repeated id, as the model and declaration readers do. [Text locks](../../A12Kernel/Reference/Dm/LocalizedTextBindingLocks.lean), [consistency locks](../../A12Kernel/Reference/Dm/ModelConsistencyLocks.lean) and [declaration-walk locks](../../A12Kernel/Reference/Dm/DeclarationWalkLocks.lean).
- `sync`: The id order's case sensitivity, the repeated-value rows and the locale grammar's quirks originate here and travel as [SPEC-2026-10-29-01](https://github.com/mbackschat/a12-kernel-lean/blob/1f755d54874701c9056ef7be93a6ba6005779ad5/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-10-29-01); the rest is inbound and creates no entry.

<a id="src-inbound-2026-10-29a"></a>
## Reviewed October 29a handback of the type-definition order, the repeated-value rows and the locale grammar

- `source`: Peer-session letter of 2026-10-29, `a12-kernel-lean-spec-corrections-2026-10-29a.md`, SHA-256 `d8bef55b13936718af2d896a1b9f527f41c110999b4190866ba46f5263153537`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-29-01` as pending at `d9fd465c` and corrects one sentence of the [October 29 letter](#src-inbound-2026-10-29)'s mechanism section.
- `revision`: a12-dmkits `3dd931e4db5b63ac08c1a0a927989bb3b6b4b21e`, read with `git` only, its checkout clean. KF647 and KF290 carry their 2026-10-29 corrections there, KF649 exists, and the locks `CheckerBasicSentenceOrderAgreementTest` and `CheckerLocaleSpellingAgreementTest` exist. The letter's mechanism hypotheses are not adopted.
- `review`: A HIGH reconciliation on 2026-10-29 against the acceptance condition. The letter reports `order_DM` and `order2_DM` rerun through the Kernel's reader and builder with the type-definition order and all four repeated-value orders unchanged, and the 2,410 retained spellings as a label entry building exactly where the jar parses, which moves the entry grammar's basis from the jar to the Kernel.
- `adopted`: [spec/01 §1.2](../../spec/01-data-model.md#the-six-rules) states the id order by UTF-16 code unit with the letter's Latin-1 row, [spec/01 §1.1](../../spec/01-data-model.md#member-binding) the header locale code's two entry shapes and the repeated declaration of two codes naming one locale (KF649, KF290), and [spec/11 A.1](../../spec/11-messages-and-custom.md#a1-the-rule-owned-template-characters-dollars-and-locales) a rule message's entry answering its parsed locale, `en_US` not answering a declared `en` (KF290, KF158).
- `agrees`: `Dm.parseLocale?` gives the letter's verdict on every entry row it decides; `CH`, `EN`, `QQ`, `ée`, `de_ÄÖ` and `de_٣٣٣` are outside its profile. Lean walks the Latin-1 row in the letter's order. A `java.util.HashMap` filled through `computeIfAbsent` at every occurrence after the first reproduces the letter's third repeated-value row, where a fill at the second occurrence only does not; the [basic sentence order](model-structure-and-declaration-probes.md#src-basic-sentence-order) checkpoint carries the corrected wording.
- `refuted`: The header column's tag demands are not adopted. The [header locale codes](model-structure-and-declaration-probes.md#src-header-locale-codes) probe shows the Kernel admitting all 21 tag-refused codes beside the letter's `fr_CH`, the refusal coming from dmtool's own model index after the Kernel's gate. [SPEC-2026-10-29-02](https://github.com/mbackschat/a12-kernel-lean/blob/1f755d54874701c9056ef7be93a6ba6005779ad5/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-10-29-02) carries the correction.
- `instrument`: At the measurement pin `08b0d6499`, `ModelReader.readLocales` parses each object header code as a language tag inside `ModelIndex.of`, which `BoundModel.ofJson` runs after its Kernel gate, so `model check` answers `RK_INTERNAL_ERROR` on models the Kernel admits; the letter's lock helper `a12Verdict` reads any runtime exception from that route as A12's refusal. The [header locale codes](model-structure-and-declaration-probes.md#src-header-locale-codes) checkpoint carries the rows.
- `implemented`: The DM readers read a header's codes and every locale entry by one parsed-locale identity, [`DeclaredLocale.lean`](../../A12Kernel/Elaboration/DeclaredLocale.lean) and [`LocalizedTextBinding.lean`](../../A12Kernel/Reference/Dm/LocalizedTextBinding.lean), so `en-US` answers `en_US` and a repeated or language-less declared locale leaves no model; the model-level supported-language classes stay with [SG10](../gaps/strings-and-messages.md#gap-sg10).
- `sync`: The entry is terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). The header column's correction originates here as `SPEC-2026-10-29-02`; the rest of the column is inbound and creates no entry.

<a id="src-inbound-2026-10-29b"></a>
## Reviewed October 29b handback of the header locale code correction and the post-gate reader defect

- `source`: Peer-session letter of 2026-10-29, `a12-kernel-lean-spec-corrections-2026-10-29b.md`, SHA-256 `8901cc542173d8a73e8d08af58fd5cf1a7afb35140a1eb545f40a6c64f81366b`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-29-02` as handed-off at `26b7e752` and the instrument pointer sent with it, and withdraws the header half of the [October 29a letter](#src-inbound-2026-10-29a), whose entry column stands.
- `revision`: a12-dmkits `22c198c3a4186486446acbeea0eade6c7fdb3c07`, read with `git` only, its checkout clean, descending from `3dd931e4`. KF649, KF367 and KF290 are corrected there and DG163 is opened. The admission helpers `kernelModelClasses`, `KernelLaws.verdictOf` and the `EnumCategoryWireShapeLawsTest` helper ask `ModelLoader.loadSelfContained` alone, and the locks `CheckerLocaleSpellingAgreementTest`, `ModelHeaderSlotLawsTest`, `ModelIndexHeaderLocalesTest` and `HeaderLocaleEntryReadersTest` exist.
- `review`: A HIGH reconciliation on 2026-10-29 against the acceptance condition. The letter reports all 109 rows of the [header locale codes](model-structure-and-declaration-probes.md#src-header-locale-codes) projection replayed through the gate with the Kernel's verdict unchanged; that replay is not a committed artifact. The committed lock's 38 header rows and its `MVK_SUPP_LANGUAGES_DUPLICATE` row were compared with the retained projection, beside `en_US` where a row beside `fr_CH` was not measured locally, and all agree. The letter claims none of the three parts the acceptance row leaves unmeasured.
- `agrees`: The letter's 11 rows where its checker builds a model and the Kernel draws `MVK_SUPP_LANGUAGES_DUPLICATE` are the projection's 11 such rows. Its correction of KF367, that the class is reached from stored DM-JSON, matches the projection.
- `instrument`: The post-gate reader defect the October 29a record names is fixed at that revision: dmtool's model index keys a header code by the checker's entry grammar and reads every header the gate admits, and a bare-text entry is read by every header reader. The measurement pin stays `08b0d6499`, whose stack classification separates the defect.
- `sync`: The entry is terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No clause changes and no new entry is created.

<a id="src-inbound-2026-10-29c"></a>
## Reviewed October 29c handback of the starred group's non-repeatable descendant coordinate

- `source`: Peer-session message of 2026-10-29 from the a12-dmkits session, delivered inline with no letter file, so no file digest exists. It answers `SPEC-2026-10-29-03` as handed-off at `d10d07d4`, and replaces nothing.
- `revision`: a12-dmkits `eaa6faf0c6619e8aa61b2de16cb4c5af6648b42d`, read with `git` only, descending from KF650's `413880f4b`. The lock `StarredGroupFixedDescendantReferenceDiffTest` exists there and asserts `/Policy[1]/Claims[0]/Adjuster[1]/Name` and `Phone` under `NoGroupFilled` and `AtLeastOneGroupFilled` on a starred `Claims` and on its fixed `Adjuster`, naming `Adjuster[0]` as the rival account. KF183 carries its 2026-10-29 amendment.
- `review`: A HIGH reconciliation on 2026-10-29 against the acceptance condition. The letter reports the [mixed group predicates](group-count-topology.md#src-mixed-group-predicates) capture reproduced on its Kernel gate, 99 of 99 rows on both strategies with 12,158 reference pointers compared and no `Seal[0]`, and its interpreter differential agreeing on all 198 calls; that replay is not a committed artifact, while the second-domain lock is. Its domain lies inside the scope [spec/01 §3.1](../../spec/01-data-model.md#address-coordinates) states, one fixed level beneath one star on both presence predicates, so no clause changes.
- `agrees`: The letter's search of its own record found no statement of the exception, a phrasing search it marks as limited in recall, and confirms `b5aba1ec` and `bbbbf48e` do not resolve there. Its mechanism section offers no hypothesis.
- `sync`: The entry is terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-29d"></a>
## Reviewed KF650 account of how a model's frame binds and which shapes cost only the check

- `source`: a12-dmkits finding [KF650](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf650), committed 2026-10-29. It answers no ledger entry and extends [spec/12](../../spec/12-concrete-syntax.md) and [spec/01](../../spec/01-data-model.md).
- `revision`: a12-dmkits `413880f4b0a57f0a9c464653cd691a65deb42a01`, read with `git` only. Its locks `CheckerModelFrameAgreementTest`, `ModelFrameTest` and `ModelLevelMemberLoadTest` exist there; the first compares the checker against the Kernel gate on every grid row.
- `review`: A HIGH reconciliation on 2026-10-29. The local [model frame members](model-structure-and-declaration-probes.md#src-model-frame-members) grid reproduces every row `dmtool` admits, and the [check route](model-structure-and-declaration-probes.md#src-model-frame-check-route) probe reproduces all four check-only shapes; the rows the precheck refuses rest on the finding's Kernel-gate rows alone.
- `differs`: `header` absent or `{}` and `locales` absent or `null` end locally in a Kernel `NullPointerException` rather than a completed check, which the finding's harness folds into the same unbuilt verdict; both leave no class.
- `sync`: No new ledger entry is created.

<a id="src-inbound-2026-10-29e"></a>
## Reviewed October 29c letter reconciling the implicit message's fillToFix and the message cache derivation

- `source`: Peer-session letter of 2026-10-29, `a12-kernel-lean-spec-corrections-2026-10-29c.md`, SHA-256 `cc23032937fb32a1c76b79d54043195b7d4c56bc9da51931693c045f3d8b56a1`, delivered by the a12-dmkits session; its own numbering is independent of this file's [inline October 29c message](#src-inbound-2026-10-29c). It answers `SPEC-2026-10-29-04` and `-05` as handed-off at `0d13acf1`, and replaces nothing.
- `revision`: a12-dmkits `510e60321018c917bb4b507d0ca5dd23b937991e`, read with `git` only, descending from the October 29c message's `eaa6faf0`. The locks `ComputationImplicitFillToFixDiffTest` and `SelectedMessageReferenceDiffTest` exist there, the first stating the count-pruning control, and KF219 carries its correction note.
- `review`: A HIGH reconciliation on 2026-10-29 against both acceptance conditions. The letter reports its gate equal to the four `fillToFix` artifacts on 2,732 messages and to both topology artifacts on 554, and an independent replay of [spec/08 §4.3](../../spec/08-paths-and-references.md#43-selected-references-in-validation-messages) agreeing on 96 of 96 full-validation `Ref*` messages, with three mutants losing agreement; those replays are reported, not committed captures here.
- `measured`: On an insurance-policy model with one fixed group of Number fields and every implicit message typed OMISSION, `NumberOfFilledFields(Rider1, Rider2) > 0` as a precondition leaves both riders referenced and unlisted, as `AtLeastOneFieldFilled` and a common `FieldFilled` do, while an ordinary `[Discount] > 0` lists `Discount`. A count against a field, the reversed operand order and starred operands were not measured.
- `adopted`: The measured count pruning in [spec/09 §6](../../spec/09-computations.md#6-the-implicit-validation-rule-precisely), the chapter checklist's stale all-or-none wording the letter found, and a pointer from §4.3's group entries to the document reading that drops non-object rows, whose omission cost the peer's replay one row. The letter's citation note moved `AF2Comp` to its extension capture in the `-04` basis.
- `sync`: Both entries are terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-30"></a>
## Reviewed October 30 letter reconciling the check-only frame refusal and measuring the unchecked runtime

- `source`: Peer-session letter of 2026-10-30, `a12-kernel-lean-spec-corrections-2026-10-30.md`, SHA-256 `068a655689214912651f489edb20afd1bec632805e734af839371feff5dc42f0`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-29-06` as handed-off at `7df9a5ca`, and replaces nothing.
- `revision`: a12-dmkits `7b6623d6898ea5e4fb8830eec8414510d96a367d`, read with `git` only, descending from the [October 29e](#src-inbound-2026-10-29e) revision `510e6032`. Its lock `CheckOnlyFrameRuntimeDiffTest` exists there, and KF650 carries the runtime table.
- `review`: A HIGH reconciliation on 2026-10-30. On the runtime with no consistency check in front, the model deserialized and expanded by the Kernel's model service and evaluated by both engines, a model lacking `modelVersion` evaluates its rule, while one lacking `modelInfo`, with `locales` absent or `null`, or with a `null` supported character throws a `NullPointerException` before any rule: in generated-code naming, in the code generator's charset precheck, and in the expansion of a rule's localized messages respectively. That is a different route from the [check route](model-structure-and-declaration-probes.md#src-model-frame-check-route) probe, which never evaluates any of the four, so the two agree.
- `differs`: The peer's interpreter evaluates all four shapes; whether it refuses three of them is an open decision on its side. Its two stated limits stay unmeasured: a caller that skips expansion, and a model with no localized element.
- `adopted`: [spec/01 §1.1](../../spec/01-data-model.md#member-binding) states the unchecked runtime beside the checked route, replacing the sentence that called it unmeasured. The evaluation reader keeps refusing all four shapes, following the checked route every retained runtime observation comes from.
- `sync`: The entry is terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-30a"></a>
## Reviewed October 30a letter reconciling the unsupported condition language and reading it as a locale

- `source`: Peer-session letter of 2026-10-30, `a12-kernel-lean-spec-corrections-2026-10-30a.md`, SHA-256 `156bba72d7b31f0693017f9701b66d6b537248a31a0539a82ba8da42fe15022b`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-30-01` as handed-off at `d3bd7f65`, extends the [October 30](#src-inbound-2026-10-30) runtime table with two scopes, and replaces nothing.
- `revision`: a12-dmkits `f22972e27b7f376b450ed8b50ea527d05611f525`, read with `git` only, descending from the October 30 revision `7b6623d6`, with the runtime rows at its parent-line commit `78bfb716`. The locks `UnsupportedConditionLanguageStageDiffTest`, `CheckOnlyFrameRuntimeDiffTest` and `RuntimeFrameRefusalTest` exist there.
- `review`: A HIGH reconciliation on 2026-10-30. Called directly rather than through `dmtool`, the Kernel reads and expands a model declaring `zz` or the empty code, and its consistency check then throws from the generated meta-model validator with no class, both engines doing the same with no check in front. The read/unread split follows the locale parser: `en-US`, `de-DE`, `de_DE_x`, `de`, `en`, `fr_FR`, `zz` and the empty code are read, `en_us`, `EN_US`, `klingon`, `en_USA`, a lone space, a no-break space and an em space are not, and the Kernel's serializer writes `de-DE` back as `de_DE`.
- `extends`: With no rule in the model, missing locales still throw before evaluation, in the runtime's own settings rather than in expansion. On a reached model the version, model-info and `null`-character shapes are evaluated.
- `corrects`: The [model frame members](model-structure-and-declaration-probes.md#src-model-frame-members) checkpoint said its precheck rows measure nothing of the Kernel; the letter shows the precheck reporting the Kernel's own deserializer refusing `{"code":"en_us"}`, so the checkpoint now records which rows the deserializer refused as unknown.
- `adopted`: The condition language read as a locale and compared by key, an unsupported locale a check-only shape, in [concrete syntax §12](../../spec/12-concrete-syntax.md) and [spec/01 §1.1](../../spec/01-data-model.md#member-binding), and in the frame binder all three readers share. The empty code's reading as the root locale is the letter's hypothesis, which this repository's parser already implements.
- `sync`: The entry is terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-30b"></a>
## Reviewed October 30b letter reconciling the yearless direct copy and measuring the frame values judged by their text

- `source`: Peer-session letter of 2026-10-30, `a12-kernel-lean-spec-corrections-2026-10-30b.md`, SHA-256 `a61e8e5ff8b0437b1ba8fb4c3bbc93ae822f7056f0b865aa2835b75065e65392`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-30-02` as handed-off at `70adc180`, offers new frame-value evidence, and replaces nothing.
- `revision`: a12-dmkits `48ec4bcc5a4117600070be144704869cfc9d5b95`, read with `git` only, with the copy rows at its ancestor `c4a215c4f`. The locks `YearlessDateCopyDiffTest` and `CheckerFrameValueAgreementTest` exist there, and every adopted row was checked against the second. Where the letter's prose is wider than that lock, the lock decides: it pairs a refused name only with a computation cycle, and measures the version's order only for the mismatch finding of `29.0.0`. Its `CK_MODEL_NOT_BUILDABLE` is a Kernel exception escaping the check, which this repository reads as the check failing without a class.
- `review`: A HIGH reconciliation on 2026-10-30. The peer re-expressed the [yearless direct copy](temporal-constant-and-base-year-probes.md#src-yearless-direct-copy-base-year) on both strategies, all twenty pairs under both Base Years, and agrees on every row; its `02` row under 2023 separates the month-only completion from the day sources beside it.
- `extends`: Called directly on the entry model, the Kernel judges the generated-code name derived from `modelInfo.name` and `branch`, the version against `major.minor.patch` with a major of 28 and a minor and patch at most `4.0`, the time zone by the existing legacy-id rule, and a malformed supported character by leaving no model. The version's mismatch finding comes first beside a cycle, a missing entity and the time zone, a refused time zone withholds a cycle's class but not a missing entity's, a refused name withholds a cycle's class, and an included model carrying six measured values is checked without the refusal.
- `adopted`: The rows in [spec/01 §1.1](../../spec/01-data-model.md#member-binding) and the malformed character's consequence in [spec/06 A.2](../../spec/06-strings-and-enumerations.md#a2-legal-charset-definitions-and-atomic-matching). The time-zone rows confirm spec/05 §5 unchanged. The letter's §3 mechanisms, the lower-cased index cut and the rule order, are its hypotheses and are not adopted; its two codeless version sentences are named here only as findings.
- `sync`: The entry is terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-30c"></a>
## Reviewed October 30c lock rows widening the frame values beside another defect

- `source`: Peer-session message of 2026-10-30 from the a12-dmkits session, informational, pointing at the committed lock; nothing is answered or requested.
- `revision`: a12-dmkits `a0a2a667854bad1bf651b12a833d7aea0bf4bc7e`, read with `git` only. `CheckerFrameValueAgreementTest` there adds two rows to its beside-another-defect law: a computation cycle beside the version `x` draws the pattern finding, the mismatch finding and `MVK_ERROR_CALC_CYCLE` in that order, and `FieldFilled(Nope)` beside the name `xmlP` draws `MVK_INVALID_ENTITY` and `MVK_INVALID_NAME_4_GENERATED_CODE`, compared as a set.
- `review`: A HIGH reconciliation on 2026-10-30 checked both rows and their expected classes against the lock source at that revision. The lock compares classes as sets and equates the Kernel's listed order with its own checker's on every row naming a version; the order's content comes from that checker, which reports the pattern finding before the mismatch finding, and from peer KF650 at the same revision, which states it. The lock was read, not run.
- `extends`: [src-inbound-2026-10-30b](#src-inbound-2026-10-30b), whose record followed the lock where the letter's prose was wider: the version's order is now measured on `x` as well as `29.0.0`, and a refused name withholds a cycle's class but not a missing entity's, as the time zone does.
- `adopted`: The beside-another-defect bullet of [spec/01 §1.1](../../spec/01-data-model.md#member-binding).
- `sync`: Inbound from a committed peer revision, so no ledger entry is created.

<a id="src-inbound-2026-10-30d"></a>
## Reviewed October 30d letter reconciling the component-omitting date pair and the yearless shift anchor

- `source`: Peer-session letter of 2026-10-30, `a12-kernel-lean-spec-corrections-2026-10-30c.md`, SHA-256 `5f130c6fb319cd4c24a218b2572d546c40bc0b930b09b19ef37d0df40427af3f`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-30-03` and `-04` as handed-off at `d7da3a70`, and replaces nothing.
- `revision`: a12-dmkits `0ff5672ca393f98bb0284f2739d034ac4a1fc703`, read with `git` only. The locks `ComponentOmittingDatePairDiffTest` and `YearlessShiftAnchorDiffTest` exist there, and both locks' expected outcomes were checked against the [fragment pair comparison](temporal-constant-and-base-year-probes.md#src-fragment-pair-comparison) and [yearless shift anchor](temporal-constant-and-base-year-probes.md#src-yearless-shift-anchor) checkpoints; peer KF93 carries both entries' rows with their unmeasured lists. The locks were read, not run.
- `review`: A HIGH reconciliation on 2026-10-30. Every row the letter re-expressed agrees with those two captures, including `DifferenceInDays("01.01.", MD)` at 365 over `12-31` and 60 over `03-01`, 364 and 59 under Base Year 2001, which the local capture already holds and spec/05 §1 already states as one anchor year for both operands.
- `not-adopted`: The peer's KF239 extension reads the shared year as the field's and puts it at 2000 by the shift rows. A difference within one year shows only that both operands share a leap year, the letter's §3 disclaims which side supplies it, and the field's year under `DifferenceInDays` is inferred from the `AddDays` carrier rather than measured; spec/05 keeps the constants' exact anchor year open.
- `sync`: Both entries are terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-30e"></a>
## Reviewed October 30e letter reconciling the DateTime argument's completion and the starred joined read

- `source`: Peer-session message of 2026-10-30 from the a12-dmkits session, titled as its 2026-10-30d letter and also delivered as `a12-kernel-lean-spec-corrections-2026-10-30d.md`, SHA-256 `1fe647d4fff3592742dd2c3c9ad3819382313b6f3f40ccaa66ee5730889339c7`, answering `SPEC-2026-10-30-06` and `-07` as handed-off at `8fae94b5`; it replaces nothing.
- `revision`: a12-dmkits `0e40ab97641ec86390613894a22b57bbc29bf7f5`, read with `git` only. The locks `DateTimeComponentCompletionDiffTest` and `JoinedStarredReferenceDiffTest` exist there, and the first's expectations were checked against the letter. The locks were read, not run.
- `review`: A HIGH reconciliation on 2026-10-30. Under Base Year 2023, a clock of `2026-10-04T10:00:00Z` and `2022` and `2022-03` arguments, `DateTime(<arg>, Clock)` stores `2022-01-01`, `2022-03-01`, `2023-03-01` and `2023-03-31` at `12:30:00` in Berlin and UTC; at `02:30:00` Berlin clears `03-26`, 2023's spring-gap day, and stores `03-29`, 2026's, both strategies agreeing. Only the Base Year gives both, so the yearless argument's year is separated from the clock's and from the other arguments'.
- `extends`: the [DateTime component completion](temporal-constant-and-base-year-probes.md#src-datetime-component-completion) checkpoint, whose rows had all three years at 2024. For the starred joined read the peer reproduced every reference list on a parallel rule and three generated rules, and states that every measured message also reads the joined row, so the lock cannot see whether a starred read alone would bring the joined row's index; its interpreter mutant naming that index went uncaught.
- `adopted`: the yearless argument's Base Year in [spec/05 §3.3](../../spec/05-dates-and-time.md#33-datetimedate-time-and-the-datetime-projections) and its carrier row, and the unmeasured starred-read-alone case in [spec/07 §2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row).
- `sync`: Both entries are terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created.

<a id="src-inbound-2026-10-30f"></a>
## Reviewed October 30f letter reconciling the root error target, the declared comma separator and the kept overlap instant

- `source`: Peer-session letter of 2026-10-30, `a12-kernel-lean-spec-corrections-2026-10-30e.md`, SHA-256 `68ea4723775698e83520cc85cb7c43e5a44291ec8c7d8d51c78c473f0c5d3b82`, delivered by the a12-dmkits session. It answers `SPEC-2026-10-30-08`, `-09` and `-10` as handed-off at `6e78c963`, and replaces nothing.
- `revision`: a12-dmkits `d310167e8a9dcc6c11265cb16ef564d355b21e86`, read with `git` only. The locks `RootErrorTargetDiffTest`, `DeclaredCommaSeparatorDiffTest` and `OverlapInstantInComputationDiffTest` exist there, and their pinned outcomes were checked against the [root-target](key-join-and-parallel-probes.md#src-root-error-target), [declared-comma](domain-ingestion-probes.md#src-declared-comma-separator) and [overlap-instant](repeatable-temporal-computation-probes.md#src-overlap-instant-in-computation) checkpoints. The locks were read, not run.
- `review`: A HIGH reconciliation on 2026-10-30. The peer re-expressed each capture in its own domain on both strategies and its interpreter. The root-target rules, declared in a fixed group below the root, fire once at the bare root pointer: OMISSION on the empty root, VALUE once anything below it is filled, referencing and listing nothing unless the condition reads a field beside the root; a condition naming no group draws `MVK_ERROR_FIELD_NOT_REFERENCED`, and the root reporting on itself fails the build with no class. Twins differing only in the separator give identical codes, the stored comma text a formal error and the comma literal `MVK_UNEXPECTED_TOKEN` under both. In the Berlin overlap the two shifts are ordered, unequal to a stored `02:30` and `60` minutes apart, with the same-day and summer controls seeing equality. Every row agrees with the local captures.
- `not-adopted`: The peer's prose in its KF603, IF454 and the letter places the root target's message at `Policy[1]`, while its lock pins the bare `/Policy`; the checkpoint's bare root pointer follows the lock. The letter's §3 pointer to a code-generator separator parameter is a source read it disclaims, so spec/01 keeps a computed Number's rendering under `,` unmeasured.
- `sync`: All three entries are terminal in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created, and spec/ is unchanged.

<a id="src-inbound-2026-10-30g"></a>
## Reviewed October 30g letter narrowing the filter construct gate behind RepetitionNotUnique's own gates and confirming a category read in a body

- `source`: Peer-session letter of 2026-10-30, `a12-kernel-lean-spec-corrections-2026-10-30f.md`, SHA-256 `d102e1bac47e16cdeb13e6823cf289e376ee96c760ed661efe9a6b04ff03003f`, delivered by the a12-dmkits session on its own initiative. It answers no ledger entry and replaces nothing.
- `revision`: a12-dmkits `03f7e55332a4a1a47b1c38e055b3f12ab7292f61`, read with `git` only. The locks `CheckerRepetitionNotUniqueGateAgreementTest.insideAFilterBodyTheKeyListAndScopeAnswerAheadOfTheBody` and `CheckerEntitySpecModifierAgreementTest.aCategoryInAFilterBodyIsJudgedOnTheLevelsTheBodyAddresses` exist there and pin each row's Kernel class beside the peer checker's. The locks were read, not run.
- `review`: A HIGH reconciliation on 2026-10-31. Every row is an admission verdict of a rule declared at the root and reporting on a root field, over `Sum(<star> Having <body>)`. Inside the body a starred key in the filtered or another repetition draws `MVK_NO_WILDCARDS_ALLOWED`, also after a sound key, after an in-scope read and beside `@From`. A fixed-group key draws `MVK_NO_GROUPS_ALLOWED`, a key without value validation `MVK_INVALID_RAW_TYPE`, `@From` another repetition `MVK_NOT_IN_GROUP`, and `@From` a field of or below the filtered repetition `MVK_NO_FIELDS_ALLOWED`.
- `controls`: A sound key in the filtered repetition, with or without `@From`, draws `MVK_DISALLOWED_CONSTRUCT_IN_FILTER_CONDITION`, and a sound key in an index-sharing other repetition draws `MVK_INVALID_ITERATION_IN_FILTER_CONDITION`. A category read on the filtered group or a repeatable below it draws `MVK_NO_GROUPS_ALLOWED`, and one on a field of the filtered group is admitted.
- `locks`: The [repetition locks](../../A12Kernel/Reference/Dm/HavingRepetitionAdmissionLocks.lean) and [category locks](../../A12Kernel/Reference/Dm/HavingStarCategoryLocks.lean) reproduce all sixteen rows on the rule route. They were written from the letter's values and pass without a semantic change, and one flipped expectation in each fails.
- `not-adopted`: The letter's §3 order hypothesis is not adopted as a mechanism. The computation route's agreement with these rows is internal only; no computation precondition or operation, iterating rule or index-key carrier was measured.
- `sync`: [spec/07 §3](../../spec/07-repetition-and-iteration.md#3-the-filter-having-the--correlation-and-aggregation) is narrowed; spec/08 is unchanged. As an inbound correction from a committed peer revision, it creates no ledger entry.

<a id="src-inbound-2026-10-31a"></a>
## Reviewed October 31a handback locking cross-kind key joins and Custom `+` at runtime

- `source`: A handback summary the user pasted on 2026-10-31, with no letter file. It answers `SPEC-2026-10-31-01` and `-02` as handed-off at `3bd54cea`, and replaces nothing.
- `revision`: a12-dmkits `aa66320b6ab32b1ac664e908a40484f9a33e18ec`, read with `git` only and on its `origin/main` since 2026-10-31. The locks `CustomTextKindRuntimeDiffTest` and `CrossKindTemporalJoinDiffTest` exist there, with the KF353 and KF396 updates and two SEMANTICS-MAP rows. Their pinned outcomes were checked against the [cross-kind join](key-join-and-parallel-probes.md#src-cross-kind-join-keys) and [predefined-type](static-admission-and-class-probes.md#src-plus-over-predefined-type) checkpoints. The locks were read, not run.
- `review`: A HIGH reconciliation on 2026-10-31. The peer re-expressed both captures in its own domain, on both strategies and its interpreter. A String key joins a Custom key of the same text and fires on another text. Its Custom type declares no length or pattern, a carrier beyond the local checkpoint's pattern-validator limit. Date beside Date joins only on the same day. Date beside DateTime at midnight, Date beside Time `00:00:00`, Date beside a `yyyy-MM` fragment of its month, and DateTime beside its own clock time all fire OMISSION. `[Code] + "x"` computes `abx` from `ab`. Every row agrees with the local captures.
- `not-adopted`: The peer's "exactly String and Custom" rests on a read of its model mapper, which is reachability by reading; [spec/04 §4.1](../../spec/04-numbers-and-decimals.md#41-arithmetic-operand-kinds) keeps its search limit. The peer names a Time declared with a date format as a separating input; it is not measured.
- `sync`: Both entries are `accepted` in the [ledger](../A12-DMKITS-SPEC-SYNC-LEDGER.md#current-queue). No new entry is created, and spec/ is unchanged.

<a id="src-inbound-2026-11-03a"></a>
## Reviewed November 3a letter measuring kernel 31.1.1's document uniqueness criteria

- `source`: Peer-session letter of 2026-11-03, `a12-kernel-lean-spec-corrections-2026-11-03a.md` (Letter D of the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration)), SHA-256 `52da65365e75d334c5e3be70edaff6246a23209dd76a4f4883d69db63fc749df`, with its identity supplement `a12-kernel-lean-spec-corrections-2026-11-03b.md`, SHA-256 `7d6506a3614430c41b38e55fb1425b85ef07071d4999b9f15a4a2046cd32b638`, both delivered by the a12-dmkits session. It answers no ledger entry and replaces nothing.
- `revision`: a12-dmkits `d403d5058e55d4164b339b6143977fc96c947b2b`, re-run by the peer at `ab99f606363066ee6f3e4ef1736734cbedd84b7b`, which differs only in `cli/src/main/resources/schema/result.schema.json`; both read with `git` only. The locks `DocumentUniquenessCriterionLawsTest`, `UniquenessCriterionRewriteTest` and `UniquenessCriterionStructureKernelTest`, and the finding `KF671`, exist at both. The locks were read, not run.
- `oracle`: kernel 31.1.1 (`a12-kernel` `eec9134`), built and runtime, through in-process JUnit locks: the Kernel's model check for admission and includes, its move support for rename and move. No document is evaluated, so no strategy applies and no launcher was used.
- `review`: A HIGH reconciliation on 2026-11-03 adopted the admission classes, the field and text-parameter conditions, the expansion outcome and the move-support rewrite into [spec/01 §1.5](../../spec/01-data-model.md#15-document-uniqueness-criteria), naming each refusal in original words rather than by its rendered sentence.
- `not-adopted`: The letter's §4 source reading, that no runtime or code-generation source reads a criterion, is reachability by reading, so the spec leaves evaluation's use of a criterion unmeasured. Whether the parent's check reads an included model's criteria is not separated by the rows, and the spec says so rather than adopting the peer's summary that only the entry's criteria are checked. Mapping the refusals to the new consistency category keys is unmeasured.
- `sync`: spec/01 gains §1.5 as an inbound addition from a committed peer revision; no ledger entry is created. The Lean reader reads the member and judges its admission as the [criteria record](../implementation/data-and-core.md) states under its `criteria` key.

<a id="src-inbound-2026-11-03c"></a>
## Reviewed November 3c migration of the retained probe models to DM 29.4.0

- `source`: Peer-session message of 2026-11-03 with the bundle `a12-kernel-lean-probe-migration-2026-11-03/` in the owner's exchange directory, `report.json` SHA-256 `fa4ad440febf78f0369a4f2e00e225e0cceee674aab216dc8e944646c7dd8401`, delivered by the a12-dmkits session at this project's request in the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration). It answers no ledger entry.
- `revision`: the Kernel's own document-model migrator at kernel 31.1.1 (`a12-kernel` `eec9134`), target latest, one model per call, run in-process at a12-dmkits `5be5b26650cf7fb414179baa422371dec68b82f1` (clean), with no launcher. The input is every `*request*.json` under `evidence/kernel-30.8.1/captures/` at `f54b66b2` (tag `kernel-30.8.1-final`): 645 files, 8 of them named `<prefix>-request.json`.
- `review`: A HIGH check on 2026-11-03 compared every one of the 641 migrated models with its original, following symlinks, on an exact-decimal parse with the version member set aside: all 641 are equal and every version moves from `28.4.0` to `29.4.0`. No request file changes, since requests carry no model text. The bundle's bytes are not retained, because the change is fully stated here.
- `remapped`: four requests name a model by the file name it had before it was retained, so the first report left them unresolved. Their models are fixed by hashes the owning checkpoints pin, and the peer migrated those three models in a supplement, `report-four-supplement.json` SHA-256 `91d279e7b73bf4167a2e2c1e85bd605919a016bdd0a20d316bb60e70bc73820e`, after matching each source to its pinned hash; this project re-checked them the same way, equal apart from the version stamp. The mapping: `base-year-yearless-store/compact-request.json` reads `compact-Compact_DM.json` and its document `compact-d-empty.json` ([Base Year store](temporal-constant-and-base-year-probes.md#src-base-year-yearless-store)); `starred-operand-message-polarity/capacity-request.json` and `witness-request.json` read `witness-model.dm.json`, and `allfilled-request.json` reads `starred-group-count-computation/model.dm.json` ([message polarity](group-and-iteration-probes.md#src-starred-operand-message-polarity)).

<a id="src-inbound-2026-11-03d"></a>
## Reviewed November 3d letter measuring kernel 31.1.1's `SumOfTerms`

- `source`: Peer-session letter of 2026-11-03, `a12-kernel-lean-spec-corrections-2026-11-03.md` (Letter C of the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration)), SHA-256 `351c77d788c873167ac3320cf02e0795facdf16a3b0476644971c5a06f415106`, handed over by path and hash by the a12-dmkits session. It answers no ledger entry and replaces nothing.
- `revision`: a12-dmkits `7def7526711298bbf486fba342a8007f797b2271`, the further runtime shapes at `28432881b25193bcf402c14655bdebd45bba4a8b`, all re-run by the peer at `1124b523f090d4f999de0f74e4192b5046e13636`, of which both are ancestors; read with `git` only. The locks `SumOfTermsIterationEntityLawsTest`, `SumOfTermsTermLawsTest`, `SumOfTermsRuntimeLawsTest`, `SumOfTermsShapesRuntimeLawsTest` and `SumOfTermsAdmissionTest` exist at `1124b523f`, and the finding `KF670` at `7def75267`. The locks were read, not run.
- `oracle`: kernel 31.1.1 (`a12-kernel` `eec9134`): admission by the Kernel's rule check, runtime on dynamic Groovy with generated Java asserted equal on every row.
- `review`: A HIGH reconciliation on 2026-11-03 adopted the entity and term admission classes, the error-field reference rule, the evaluation over in-capacity rows, the capacity-decided message type, the reference and fill-to-fix sets and the partial-validation gate into [spec/07 §3.10](../../spec/07-repetition-and-iteration.md#310-sumofterms), with its [operator-reference row](../../spec/14-operator-reference.md) and [keyword pair](../../spec/12-concrete-syntax.md#5-keyword-catalog-english--german-verified-pairs). The German spelling `SummeVonTermen` was read from the 31.1.1 lexer, since no row authors it.
- `not-adopted`: The letter's claim that a row whose term has no value "counts as an empty row" was first adopted as an outcome only. On 2026-11-04 the `SumOfTerms` batch found that `SumOfTermsShapesRuntimeLawsTest`'s computation rows separate the accounts: an empty read counts as zero and the term's other reads are added, so spec/07 §3.10 states that, and only a division by zero leaves a row without a term value. The §4 mechanisms, `RuntimeController.summeVonTermen` and the shared set-expression parser flag, are source readings and are not adopted. The operator-reference cells for classification enablement, temporal gates, scale, raw String and keyed or category operands stay `not stated`.
- `sync`: spec/07 gains §3.10, and spec/12 and spec/14 gain the operator, as an inbound addition from committed peer revisions; no ledger entry is created. Lean implements the operator as the [`SumOfTerms` capability record](../implementation/numeric.md#cap-sum-of-terms) states.

<a id="src-inbound-2026-11-03e"></a>
## Received November 3e re-issued letter of kernel 31.1.1's reader, declaration, message and runtime deltas

- `source`: Peer-session letter of 2026-11-03, `a12-kernel-lean-spec-corrections-2026-11-03c.md` (Letter B of the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration), re-issued), SHA-256 `ccb74ac8994ea4e37dea8a16a8d44b60030a5f5ebc2a0d5e0f22857c1b523847`, handed over by path and hash by the a12-dmkits session. It replaces the never-sent `a12-kernel-lean-spec-corrections-2026-11-02a.md`, which this project did not adopt from. It answers no ledger entry.
- `revision`: a12-dmkits `fe4d26e1417cef069fafcbd5ca45234ac3a4c589`, re-run by the peer at `1124b523f090d4f999de0f74e4192b5046e13636`, of which it is an ancestor; read with `git` only.
- `oracle`: kernel 31.1.1 (`a12-kernel` `eec9134`): the Kernel's model check and reader, and runtime on dynamic Groovy with generated Java agreeing unless a row says otherwise.
- `state`: Received and read on 2026-11-03; adopted batch by batch through the [M8](#src-m8-temporal-adoption), [M7](#src-m7-runtime-values-adoption), [M1–M3](#src-m1m3-declarations-adoption) and [M4–M6](#src-m4m6-condition-language-adoption) records, the last of its batches. The [migration milestone](../PLAN.md#kernel-31-migration) owned its batch order, and each batch's record holds its review. Its §6 mechanisms are the peer's source readings, and its rendered Kernel sentences are not copied.

<a id="src-inbound-2026-11-03f"></a>
## Received November 3f letter of kernel 31.1.1's include mount, Document array elements and type-definition order

- `source`: Peer-session letter of 2026-11-03, `a12-kernel-lean-spec-corrections-2026-11-03d.md` (Letter E of the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration)), SHA-256 `851a8b660a1f48a18b3d23493012bbca3c389665ad4f6691d79c30c003a52805`, handed over by path and hash by the a12-dmkits session. It answers no ledger entry and amends no earlier letter.
- `revision`: a12-dmkits `ae67703efe43edba265d46098d01b7c4fb2681d3`, a descendant of `1124b523f`; read with `git` only. The locks `IncludeConfigShapeLawsTest`, `A12JsonIngressDiffTest`, `CheckerBasicSentenceOrderAgreementTest`, `CheckerImportedTypeDefinitionAgreementTest` and `WorkspaceTypeDefinitionCollisionKernelTest` exist there.
- `oracle`: kernel 31.1.1 (`a12-kernel` `eec9134`), built and runtime, through in-process JUnit locks: the Kernel's expansion and model check for §1 and §3, its Document reader for §2. No document is evaluated.
- `state`: Received and read on 2026-11-03. §2 is adopted by the [M7 record](#src-m7-runtime-values-adoption), §1 and §3 by the [M1–M3 record](#src-m1m3-declarations-adoption).

<a id="src-inbound-2026-11-04"></a>
## Reviewed November 4 peer answers on the 31.1.1 pin and calibration rows

- `source`: a12-dmkits session message of 2026-11-04 answering this project's closing message at `f59378d6`; no file. It answers no ledger entry and acknowledges `SPEC-2026-11-04-01` as queued for its next measurement batch, which leaves that entry `pending`.
- `revision`: a12-dmkits `e62c2059d78f896a0b6304891c76c113966cd069`, local to the peer checkout and not on its origin, a descendant of `7f82e971f`; read with `git` only. `PartialValidationFilterSkipDiffTest`, `SumOfTermsRuntimeLawsTest` and `CurrentRepetitionIterationGuardLawsTest` exist there with the rows the message names.
- `oracle`: kernel 31.1.1, through the peer's targeted run of those locks at `e62c2059d` on 2026-11-04, kernel and interpreter asserted equal; reported by the peer, not run here, since the peer checkout was dirty.
- `review`: A HIGH reconciliation on 2026-11-04 read each named row at `e62c2059d` and compared it with spec/10 §5.2 and the gap shards.
- `adopted`: `partialValidationSkipsHavingRulesEvenWhenEveryFieldInstanceIsRelevant` (a correlated filter inside `AtLeastOneFieldFilled` fires on full validation and not on partial validation with every counted instance relevant) and `partialValidationSkipsAFilteredTermSum` (a filtered `SumOfTerms` rule is skipped while its unfiltered twin fires) become spec/10 §5.2's 31.1.1 measured scope. Lean already skips both.
- `not-adopted`: `aRepetitionReadRefusesAtEveryLevelTheRuleIterates` holds the rows Lean already locks at `1124b523f` and no level-licensed outer group, so [SG19](../gaps/paths-and-groups.md#gap-sg19) stays open. No row answers [SG5](../gaps/numeric-and-temporal.md#gap-sg5)'s dividing computation or SG20's `f-list`. The message's claim that a launcher at `e62c2059d` reports kernel 31.1.1 rests on a build from the dirty `7f82e971f` tree; the pin record names the revision and the re-pin verifies it.
- `sync`: spec/10 §5.2 gains a 31.1.1 measured scope as an inbound addition from a committed peer revision; no ledger entry is created.

<a id="src-inbound-2026-11-05"></a>
## Reviewed Letter F of 2026-11-05: the dividing `SumOfTerms` computation, two release-log rendering fixes and three uniqueness-criterion rows

- `source`: Peer-session letter of 2026-11-05, `a12-kernel-lean-spec-corrections-2026-11-05.md` (Letter F of the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration)), with its citation correction F1: `KF671` came in [Letter D](#src-inbound-2026-11-03a) and `KF655` in Letter B and its re-issue; nothing measured changes. It answers `SPEC-2026-11-04-02`.
- `revision`: a12-dmkits `da388eeac1f26c954947c8d9639b78104276e925`, read with `git` only; `KERNEL-FINDINGS.md` there holds `KF670` to `KF673`, and `SumOfTermsDivisionComputationLawsTest`, `UnmatchedParallelValueMessageDiffTest`, `CustomFieldValueParameterDiffTest`, `BaseYearInSetExpressionDiffTest`, `UniquenessCriterionRuntimeDiffTest`, `CheckerUniquenessCriterionAgreementTest` and `DocumentUniquenessCriterionReachLawsTest` exist there.
- `oracle`: kernel 31.1.1 (`a12-kernel` `eec9134`) on both strategies with the peer's interpreter asserted equal, through those locks; reported by the peer, not run here. The parallel and `BaseYear` rows were also measured here on the pinned checkout.
- `review`: A HIGH reconciliation on 2026-11-05 read each letter row against `KF670` to `KF673` and the lock named for it, measured the two runtime rows on 31.1.1 and ran Lean's reader, check and renderer on every row, red before each change.
- `adopted-sum`: §1's four `UnitPriceSum` rows answer `SPEC-2026-11-04-02`'s acceptance.
- `adopted-rendering`: spec/11 A.11's unmatched parallel side as an absent cell and a custom-typed value's stored text whatever its validator says. The local [unmatched-side capture](message-parameter-rendering-probes.md#src-unmatched-parallel-side) reproduces the value rows and extends them. Lean renders caller-supplied display text without a validity gate, so the custom row needs no change; the custom validator host is outside the probe's reach and is not re-measured.
- `adopted-base-year`: §2's `BaseYear` rows change no clause: spec/05 §7's typed `BaseYear` already gives a numeric comparison and a Number term the year. The local [capture](../../evidence/kernel-31.1.1/captures/base-year-set-expressions-2026-11-05/) (manifest SHA-256 `08d58f7538f5081fd802927df69b0628a64b04e0a2451d01205ce8c6c9d3d830`) reproduces every row with a `NumberOfFilledFields` filter beside them, and the population replay matches it.
- `adopted-criteria`: spec/01 §1.5 gains §3's three rows and `KF671`'s reach and order rows: fields as a set, an item without `fullName` skipped, a parsed text locale, every declared locale asked, an empty text missing, the three text gates' keyed classes, any repeatable ancestor, shared names first, and no evaluation reading a criterion. The DM reader and the check follow, with [locks](../../A12Kernel/Reference/Dm/UniquenessCriterionLocks.lean) per row but one: Lean fails the measured order of two distinct shared names, recorded in [SG9](../gaps/paths-and-groups.md#gap-sg9), and the peer's hash-map account of it is a source reading, not adopted. The text gates' precedence on a criterion text and an undeclared locale's text are unmeasured.
- `not-adopted`: §4's release-log mapping is the peer's disposition record and changes no clause; §5's two source readings are hypotheses. The peer's account of why a dividing row adds nothing is not adopted as a mechanism.
- `sync`: inbound additions from a committed peer revision; no ledger entry is created for them. `SPEC-2026-11-04-02` is accepted at that revision.

<a id="src-hash-map-order-adoption"></a>
## Adopted the Java hash-map order of repeated Enumeration values and shared criterion names from a12-dmkits locks

- `source`: a12-dmkits locks `CheckerBasicSentenceOrderAgreementTest` (peer `KF647`) and `CheckerUniquenessCriterionAgreementTest` (peer `KF671`) at `c7afca597e812de26b0f758653643107b1e072f8`, read with `git` only; the first's rows were measured on kernel 30.8.1 and are asserted against kernel 31.1.1 at that revision, the second's on kernel 31.1.1.
- `oracle`: kernel 31.1.1 through those locks; reported by the peer, not run here. The two collectors, a grouping of the criteria by name and a duplicate collector called once per later occurrence, were read in kernel source at `eec9134` to learn which map each fills and in what sequence; the map's order is the JDK's documented `HashMap` behaviour, restated in original Lean.
- `review`: A HIGH adoption on 2026-11-05 ran the five rows, `Status`, `Frequency`, `Line`, `Line` with a third occurrence and the interleaved `ProductKey`/`PolicyKey` pair, through one Lean model of the map before wiring it in; all five agreed, the bucket-head and deferred-resize rows separating it from simpler orders.
- `adopted`: spec/01's [hash-map order](../../spec/01-data-model.md#hash-map-order) for block 6 and §1.5's shared names, one owner for both ([`JavaHashMapOrder`](../../A12Kernel/Elaboration/JavaHashMapOrder.lean)), with [Enumeration](../../A12Kernel/Reference/Dm/EnumerationDeclarationNotificationLocks.lean) and [criterion](../../A12Kernel/Reference/Dm/UniquenessCriterionLocks.lean) locks. Lean had stated both in first-occurrence order.
- `not-adopted`: a tree bucket, and where the absent token falls among stored values, stay unmeasured.
- `sync`: inbound additions from a committed peer revision; no ledger entry is created for them.

<a id="src-inbound-2026-11-10"></a>
## Reviewed the 2026-11-10 handback: SPEC-2026-11-07-01, -07-02, -08-01 and -09-01 reconciled, one by a checker fix

- `source`: Peer-session message of 2026-11-10 from the a12-dmkits session, carried by the owner and kept as no file. It answers `SPEC-2026-11-07-01`, `SPEC-2026-11-07-02`, `SPEC-2026-11-08-01` and `SPEC-2026-11-09-01`.
- `revision`: a12-dmkits `8b290c30b4288daf266c8e083f8d4ea5d20dc093` on `main`, read with `git` only, with `8cc671cd0` an ancestor; `NumberFormalDomainDiffTest`, `RuleSeverityChannelDiffTest`, `CheckerComputationGateGridAgreementTest`, `EnumComputationSuppressedShapesDiffTest`, `consistency.EnumComputationSourceTest` and KF681, KF684, KF685, KF298 and KF411 exist there, each finding change inside `505683610..8b290c30b`.
- `oracle`: kernel 31.3.1, both strategies and the peer's interpreter, or `checkConsistency` and the peer's checker, through those locks on the peer's own-domain models; reported by the peer, not run here. The row counts the message gives, 36 shapes, 13 checker disagreements and 7 runtime documents, are the peer's and were not recounted.
- `review`: A HIGH reconciliation on 2026-11-10 read the four findings' diffs and the locks' rows against each entry's acceptance condition, and ran KF681's eleven rows, three beyond the [formal-domain capture](kernel-31-calibration-probes.md#src-q2-formal-domain), through Lean's reader and cascade: every row agreed, and the three new ones are locked in [`FormalDomainLocks`](../../A12Kernel/Reference/Dm/FormalDomainLocks.lean). KF684, KF685 and the KF298 and KF411 extensions state the same verdicts as this project's [severity](kernel-31-calibration-probes.md#src-severity-channel), [tolerance-band](kernel-31-calibration-probes.md#src-tolerance-band-target-kinds), [precedence](kernel-31-calibration-probes.md#src-computation-precedence) and [suppressed-shape](kernel-31-calibration-probes.md#src-suppressed-enum-calculation-shapes) checkpoints.
- `limit`: Lean's own divergences on the precedence batch's `t2`, `u2`, `f1`, `f3`, `f5`, `f6`, `j1` and `j3`, which that checkpoint records, are unchanged and stay with [SG4](../gaps/keystone.md#gap-sg4) and [SG8](../gaps/strings-and-messages.md#gap-sg8).
- `adopted`: no clause changes: spec/04 §4.8, spec/10 §2 and spec/09 §1.4 and §4.3 already state every row. The peer's checker defect is its own and moves no clause.
- `not-adopted`: KF684's formal row, where a formally invalid field draws no rule over it, is spec/02's unknown verdict, which the entry did not carry.
- `sync`: the four entries are accepted at the revision above; no new ledger entry.

<a id="src-inbound-2026-11-08"></a>
## Received the 2026-11-08 handback: a bare number in a `Time` or `Date` component is a name

- `source`: Peer-session message of 2026-11-08, carried in the session and kept as no file, framed as a delta against this repository's `6d754c056`. It answers no ledger entry.
- `revision`: a12-dmkits `2c6869c8fe78a0e864c044bef3ad5c8ef4562224`, clean, whose `UnquotedConstantCorrectiveTest`, added in `f8453c07fb6038f081ac303513b78c213ed36073`, locks `Time(9)` refused `MVK_INVALID_ENTITY` and `Time("9")` admitted; the peer reports `Time("09")`, `Time(9, "30")`, `Time("9", 30)` and both `Date` rows as measured without a lock.
- `oracle`: kernel 31.3.1's static rule check through dmtool, as reported by the peer. This project re-measured every row, extended them by the third `Time` position and settled the peer's hypothesis that the token is read as a name with a field named `1` ([checkpoint](kernel-31-calibration-probes.md#src-bare-temporal-components)).
- `adopted`: [spec/05 §3.2](../../spec/05-dates-and-time.md#32-time-and-the-clock-anchor) and [concrete syntax §2](../../spec/12-concrete-syntax.md#2-literals) gain the `Time` positions; Lean already agreed. The message says neither `Date` paragraph states what a bare number draws, but [spec/05 §3.1](../../spec/05-dates-and-time.md#31-date) already did, from the [constructed-Date comparison measurement](temporal-and-message-probes.md#src-temporal-construction-route).
- `not-adopted`: §4's notice changes dmtool surfaces only: a field `kind` spelling, a modify warning, the `model describe` card and the `MVK_INVALID_ENTITY` corrective. It moves no clause, and this project's measurement models are authored as JSON.
- `sync`: inbound measurement from a committed peer revision, re-measured here; no ledger entry.

<a id="src-inbound-2026-11-07b"></a>
## Received 31.3.1 Letter L of 2026-11-07: a sort order is trimmed at both ends

- `source`: Peer-session letter of 2026-11-07, `a12-kernel-lean-spec-corrections-2026-11-07b.md`, SHA-256 `537eb97dd2bb416b3464ac43742b59a9254217cad0ee9e52da361def7e576f59`. It corrects one row of [Letter J](#src-inbound-2026-11-07) §3, the unreadable order there being `"ASC"` followed by an em space.
- `revision`: a12-dmkits `1d6762340`, clean, whose `GroupIndexAndSortReferenceLawsTest` adds the trailing-space and line-break rows.
- `oracle`: kernel 31.3.1's model reader and consistency check through that test; reported by the peer, not run here.
- `adopted`: [spec/01's sort entry](../../spec/01-data-model.md#index-and-sort-nomination-admission) and `ElementBinding.bindSortEntry`, with the [ordering-member locks](../../A12Kernel/Reference/Dm/OrderingMemberLocks.lean) admitting `"ASC "` and `"DESC\n"` and refusing the em-space row.
- `sync`: inbound correction from a committed peer revision; no ledger entry.

<a id="src-inbound-2026-11-07a"></a>
## Received 31.3.1 Letter K of 2026-11-07: what the 31.3.1 migrator does to the retained models

- `source`: Peer-session letter of 2026-11-07, `a12-kernel-lean-spec-corrections-2026-11-07a.md`, SHA-256 `32149df0a34bce68e5e83261c468a4f4838894723f69a65e595802b7251c3732`. It answers the migration plan's `models` assumption and corrects nothing in [Letter J](#src-inbound-2026-11-07).
- `revision`: a12-dmkits `f39ef89c2`, clean, with one throwaway test class deleted after the run; the frozen population at this repository's `ebba0b7df`.
- `oracle`: the kernel 31.3.1 document-model migrator called directly, UTC, no custom code, each model with one representative of every other model id in its directory; parsed-tree diff with decimals as `BigDecimal`. Reported by the peer, not run here.
- `rows`: 987 of 996 distinct models change only `header.modelVersion`. Eight, 21 computations, fold `errorCodesToSuppress` into `additionalParserInformation` and move that member: `aggregate-repeatable-warning-suppressed-division`, `date-range-bound-component-scale-suppression`, `filter-suppression-and-row-carriers-2026-10-14`, `filter-waiver-carriers-2026-10-14`, both `string-integer-source-scale-suppression` models, `tolerance-family-2026-10-11` and `uniqueness-computation-guards-2026-10-04`. `model-frame-check-route-2026-10-29/noversion_DM.json` throws in the migrator.
- `consequence`: the [31.3.1 re-capture](kernel-31-calibration-probes.md#src-kernel-313-recapture) keeps the stamp-only restamp, since the Kernel folds a stored list on read (Letter J §5), and writes the same fold into computation specs dmtool 0.15.0 reads.
- `sync`: inbound measurement; no ledger entry.

<a id="src-inbound-2026-11-07"></a>
## Received 31.3.1 Letter J of 2026-11-07: what kernel 31.3.1 changed, measured

- `source`: Peer-session letter of 2026-11-07, `a12-kernel-lean-spec-corrections-2026-11-07.md`, SHA-256 `01aadea3e71ff84b0c3a641564b1dadb055a7930cd87736fb9c21cbcf636b4f3`, the first letter of the [kernel 31.3.1 migration](../PLAN.md#kernel-313-migration). The peer names it Letter J, a name this record already gives the [2026-11-05 key-read letter](#src-inbound-2026-11-05e); this project cites it as the 31.3.1 Letter J. It answers no ledger entry.
- `revision`: a12-dmkits `505683610a0c57711fe59fb6ca70d315e6a2f2a1`, clean; the peer reports every named lock green at `c6893a848`, one release-tooling commit earlier.
- `oracle`: kernel 31.3.1, the peer's `checkConsistency`, both-strategy runtime differentials, reader, serializer and typed-API rows as each row names; source readings at `a12-kernel` `6363abf`. Reported by the peer, not run here.
- `state`: adopted in the migration's batches N1–N8 by 2026-11-07, as the `adoption-*` lines state; §7's channel is spec-only in Lean, [consumer-gated](../gaps/strings-and-messages.md#gap-sg10), and §10's mechanisms are source reading that moves no clause.
- `adoption-n1-n5`: §1–§5 adopted 2026-11-07. §3's sort-order row `"ASC "` was a transcription of `"ASC"` followed by an em space, which [Letter L](#src-inbound-2026-11-07b) corrects; Lean trims the order at both ends as Java's `trim` does. §5's suppressed `MVK_ERROR_INVALID_ENUM_CALCULATION` is admitted at the check; a12-dmkits KF298 measures what such a computation stores from a text at `f39ef89c2`, adopted into spec/09 by the close's review, which Lean implements as [SG8](../gaps/strings-and-messages.md#gap-sg8)'s next capsule.
- `adoption-n7`: §7 adopted 2026-11-07 into [spec/01's possibly-causing groups](../../spec/01-data-model.md#the-possibly-causing-groups) and [referenced-entity inventory](../../spec/01-data-model.md#the-referenced-entity-inventory), with the inventory's operator classes in [spec/14's Q column](../../spec/14-operator-reference.md#referenced-entity-inventory). Lean implements the inventory for the possible-cause filter only; the channel itself is [consumer-gated](../gaps/strings-and-messages.md#gap-sg10).
- `adoption-n8`: §8 adopted 2026-11-07 into spec/01's member binding, converter and build table. Lean's converter already read a group computation target as one naming no field, so only the docs and comments claiming the 31.1.1 build failure change; the refused type-definition id's new message is not modelled. Lean builds a model whose `locales` are absent or `null`, and its consistency check reports `MVK_SUPP_LANGUAGES_MISSING`; the Kernel's refusal to evaluate that model is the check-before-runtime composition the readers leave to the caller, as for every finding with a class.
- `adoption-n6`: §6 adopted 2026-11-07 into [spec/01's possible-cause filter](../../spec/01-data-model.md#the-possible-cause-filter), giving the two classes the witness the 30.8.1 [no-witness](model-structure-and-declaration-probes.md#src-error-target-declaration) row, measured on another member name, lacked; its rows are locked in [`PossibleCauseFilterLocks`](../../A12Kernel/Reference/Dm/PossibleCauseFilterLocks.lean). The letter's "a starred group is not one" is read as the starred group on the way to a field, the only starred row it measures, since §7 names a starred `NumberOfFilledGroups` operand among the same visitor's entities. The join index field a parallel iteration adds, which §7 lists, is not read by the filter's check: no §6 row measures it. The reference check reaches the model's [static verdict](../../A12Kernel/Reference/Dm/ModelVerdictFixture.lean) beside the rule and computation checks since the close's review.
- `having-body-row`: §7's `Sum(Lines*/Amount Having [Note] == "x") < [Premium]` row ran on a model allowing short names, which is how its unprefixed body read reaches `Lines/Note`; Lean admits it under that flag and refuses it without, as the Kernel does ([body-read checkpoint](having-filter-probes.md#src-having-body-short-name)). It is locked by a12-dmkits `PossiblyCausingEntitiesLawsTest`, last changed at `397b46bdf`.
- `sync`: inbound measurements from a committed peer revision; no ledger entry is created for them.

<a id="src-inbound-2026-11-05e"></a>
## Reviewed Letters J and K of 2026-11-05: a field key's read joins its level for a message without proving its row

- `source`: Peer-session messages of 2026-11-05 from the a12-dmkits session, Letter J of the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration) carrying KF675's key-read rows and Letter K amending their provenance; they answer no ledger entry.
- `revision`: a12-dmkits `2d86c44fbbbf40e397dd71b088cca541d4282fc4` (Letter J) and its descendant `74e77a32577fc2e0d6e2acc7d3a74375e9e63578` (Letter K), read with `git` only; at the second, `CheckerKeyReadMarkingAgreementTest` holds all six rows, the control's `Picks/LineNo` row added. The six rows with `Picks` keyed by `Code` come from the peer's throwaway probe, not locked; whether their class needs the rule or the model shape alone was not measured.
- `oracle`: kernel 31.1.1 (`a12-kernel` `eec9134`), `checkConsistency`, through that lock; reported by the peer, not run here.
- `review`: A HIGH reconciliation on 2026-11-05 rebuilt the peer's order model and ran the six rows and the six `Code` rows through Lean's reader, rule check and template check ([locks](../../A12Kernel/Reference/Dm/ParallelJoinMessageLocks.lean)). All twelve already agreed: spec/07's [iteration scope](../../spec/07-repetition-and-iteration.md#11-iteration-scope) already lets a field-valued key keep its own iteration, and the joined-row proof's leaf list already lets no operand outside a group prove its row.
- `adopted`: spec/11 states the key-read rows beside the join's index-field members in [A.6](../../spec/11-messages-and-custom.md#a6-name-position-field-references), naming `Lines/LineNo` as the discriminating row, and in the [joined-row proof](../../spec/11-messages-and-custom.md#the-joined-row-proof)'s measured rows, each scoped to the measured carrier.
- `not-adopted`: The `Code` rows enter no spec clause: they rest on an unlocked probe, the rule check refuses each condition before any parameter, and whether a key expression's read alone meets the index-name gate of spec/07's [static gates](../../spec/07-repetition-and-iteration.md#22-static-gates) is the peer's reading, unmeasured; Lean agrees and locks them. §2's account of the peer checker's marking pass states no Kernel mechanism.
- `sync`: inbound additions from a committed peer revision; no ledger entry is created for them.

<a id="src-inbound-2026-11-05d"></a>
## Reviewed Letter I of 2026-11-05: SPEC-2026-11-05-04 and -05 reconciled, a group list proves a joined row as its operands do, and a labelled empty Enumeration token draws the missing-token classes

- `source`: Peer-session letter of 2026-11-05, `a12-kernel-lean-spec-corrections-2026-11-05d.md` (Letter I of the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration)), SHA-256 `4e70d1055ad6933e9984099399c6116a6a88195ad47d73a707cdf339cb715c41`, 11223 bytes, read from the user's exchange directory. It answers `SPEC-2026-11-05-04` and `SPEC-2026-11-05-05`.
- `revision`: a12-dmkits `65bf78eabf02d575fab7418a76298dea97af8487`, read with `git` only; `CheckerJoinedRowProofResidualAgreementTest`, `JoinedRowListQuantifierDiffTest`, `CheckerDeclarationWithholdingAgreementTest`, `KeyedRowTokenListProofDiffTest`, `EnumValueAndLabelLawsTest`, `LocaleWriteSpellingLawsTest` and `CheckerBasicSentenceOrderAgreementTest.anEighthKeyInOneBucketResizesTheMap` exist there, and its commits `7ef4640cf`, `7bd382813`, `a32e640aa` and `45f160ace` are ancestors.
- `oracle`: kernel 31.1.1 (`a12-kernel` `eec9134`) through those locks; reported by the peer, not run here. The peer reports replaying the [residual capture](message-parameter-rendering-probes.md#src-joined-row-proof-residuals) with every static observation and runtime row equal, the redacted index-overflow texts apart.
- `review`: A HIGH reconciliation on 2026-11-05 read the R12 row, the eighth-key rows and the two empty-token rows in the peer's lock source, re-expressed R12 and two keyed rows, with a keyed `FieldNotFilled` standing in for the peer's unkeyed conjunct, on the residual carrier and ran them through Lean's reader, rule check and template check ([locks](../../A12Kernel/Reference/Dm/UnmatchedParallelMessageLocks.lean)), ran the eighth-key rows through the [Enumeration notification locks](../../A12Kernel/Reference/Dm/EnumerationDeclarationNotificationLocks.lean) and the empty-token rows through the [declaration-shape locks](../../A12Kernel/Reference/Dm/DeclarationShapeLocks.lean). R12 and both empty-token rows were red before the change; the eighth key and the keyed group lists already agreed.
- `adopted`: spec/11's [joined-row proof](../../spec/11-messages-and-custom.md#the-joined-row-proof) counts `AtLeastOneGroupFilled` among the every-operand calls, and the keyed guard's measured scope gains the group lists; spec/01 states the eighth-key rows under the [map order](../../spec/01-data-model.md#hash-map-order), the names-only target's withholding of an unparseable condition, and the two labelled empty-token rows, Lean reading a labelled empty token as storing none, an account the rows do not separate from another ([SG8](../gaps/strings-and-messages.md#gap-sg8)).
- `not-adopted`: §6's locale write spelling (KF676) is the serializer's output, which no validation or computation outcome of this project reads; the model reader's locale parse is unchanged. §8 states no mechanism.
- `sync`: inbound additions from a committed peer revision; no ledger entry is created for them. `SPEC-2026-11-05-04` and `SPEC-2026-11-05-05` are accepted at the revision above.

<a id="src-inbound-2026-11-05c"></a>
## Reviewed Letter H of 2026-11-05: SPEC-2026-11-05-03 reconciled, and a joined level's row token needs a proved row

- `source`: Peer-session letter of 2026-11-05, `a12-kernel-lean-spec-corrections-2026-11-05c.md` (Letter H of the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration)), SHA-256 `906eaec92aacf6358b4c1ab2d4f10a69cb7ae0e645de8746511f25cf1947a5d6`, 7402 bytes, read from the user's exchange directory. It answers `SPEC-2026-11-05-03`.
- `revision`: a12-dmkits `c7afca597e812de26b0f758653643107b1e072f8`, read with `git` only; `CheckerParallelJoinMessageAgreementTest`, `UnmatchedParallelValueMessageDiffTest` and `KF675` exist there.
- `oracle`: kernel 31.1.1 (`a12-kernel` `eec9134`) through those locks; reported by the peer, not run here. The peer's replay of the [unmatched-side capture](message-parameter-rendering-probes.md#src-unmatched-parallel-side) reproduces its artifact's rows and its three models' classes.
- `review`: A HIGH reconciliation on 2026-11-05 read each KF675 row against the lock's own condition and ran it through Lean's reader, rule check and template check on the peer's carrier, red before the change on every refused row-token row.
- `adopted`: spec/11's membership bullet gains the computation's generated rule, the rule declared in a joined group and the starred control, where Lean already agreed; spec/11's [joined-row proof](../../spec/11-messages-and-custom.md#the-joined-row-proof), where Lean admitted every row token and now refuses an unproved one ([locks](../../A12Kernel/Reference/Dm/ParallelJoinMessageLocks.lean)).
- `not-adopted`: §5's mechanisms are hypotheses. The letter's reading that `AtLeastOneFieldFilled` and `MoreThanOneFieldFilled` prove nothing for a keyed token rests on KF546's rows `key-any-fields`, `key-many-fields` and `key-any-groups`, the first two pairing the keyed field with a field outside the keyed group and the third the keyed group with another group, so it does not separate "never" from "only when every operand lies in the group", which spec/11's keyed guard states; that guard is unchanged, and the [residual rows](message-parameter-rendering-probes.md#src-joined-row-proof-residuals) later measured both quantifiers guarding under one key. Lean's reader since admits `AllGroupsFilled` beside a join.
- `sync`: inbound additions from a committed peer revision; no ledger entry is created for them. `SPEC-2026-11-05-03` is accepted at the revision above.

<a id="src-inbound-2026-11-05b"></a>
## Reviewed Letter G of 2026-11-05: three ledger entries reconciled, the string slots' containers and executables named as references

- `source`: Peer-session letter of 2026-11-05, `a12-kernel-lean-spec-corrections-2026-11-05b.md` (Letter G of the [kernel 31.1.1 migration](../PLAN.md#kernel-31-migration)), SHA-256 `cc70a8b55379135c9a78db0c8cead2e52083c566a7262b00161dc385b352eae7`, 8840 bytes, read from the user's exchange directory. It answers `SPEC-2026-11-04-03`, `SPEC-2026-11-05-01` and `SPEC-2026-11-05-02`, and not `SPEC-2026-11-05-03`.
- `revision`: a12-dmkits `3f7f6887830a08665e12895db2fb268e96420e80` for its §1 and §2 and `35a09951fcb0812e7dbfac2292f915e51ad2674e`, a descendant, for its §3 and §4, read with `git` only; `CheckerUnresolvedParallelIndexAgreementTest`, `CheckerRuleGroupFormLineAgreementTest` and `CheckerBasicSentenceAgreementTest` exist at the first, `CheckerClockShiftAgreementTest`, `StringSlotContainerLawsTest`, `StringSlotBindingTest` and `CheckerExecutableAsReferenceAgreementTest` and `KF674` at the second.
- `oracle`: kernel 31.1.1 (`a12-kernel` `eec9134`) through those locks; reported by the peer, not run here.
- `review`: A HIGH reconciliation on 2026-11-05 read each row against the lock and finding named for it and ran Lean's reader and rule check on every row, red before each change.
- `adopted`: spec/07 §2.2's two groups nominating one undeclared name, where Lean already agreed; spec/01 §1.1's container in six string slots (KF304, its `errorCode` row new on 31.1.1), where Lean's reader read a container in a rule's `errorEntityRelPath` and `errorCondition` and in an alternative's `precondition` as an empty text and now leaves no model ([locks](../../A12Kernel/Reference/Dm/StringSlotContainerLocks.lean)); spec/01 §3.1's path naming a rule or a computation, which names nothing (KF674), where Lean already agreed in every slot but the error target, whose refusal stays [SG9](../gaps/paths-and-groups.md#gap-sg9)'s ([locks](../../A12Kernel/Reference/Dm/ExecutableReferenceLocks.lean)).
- `not-adopted`: §5's mechanisms are hypotheses. The peer checker's under-report on a model without a text `header.id` is its own design choice and changes no clause.
- `sync`: inbound additions from committed peer revisions; no ledger entry is created for them. The three answered entries are accepted at the revisions above.

<a id="src-m7-runtime-values-adoption"></a>
## Adopted kernel 31.1.1 runtime values from a12-dmkits locks (batch M7)

- `source`: [Letter B](#src-inbound-2026-11-03e) §5l, §5m and §5n and [Letter E](#src-inbound-2026-11-03f) §2, with the a12-dmkits kernel-executing locks that assert their rows; every lock runs against kernel 31.1.1 (`a12-kernel` `eec9134`) on both strategies.
- `review`: A HIGH reconciliation on 2026-11-04 read each letter row against the asserting lock's name and wrote one Lean row per letter row, red before the implementation changed.
- `locks`: at `1124b523f090d4f999de0f74e4192b5046e13636`, under `adapter/src/test/kotlin/io/github/mbackschat/a12/dm/adapter/laws/`: `CustomTestRangeLawsTest` (`testIDNummer` against `PROJECT_REJECT`, `aRejectionBesideADuplicateIndexReportsBothOnEveryRow`), `ComputationDiagnosticAssemblyLawsTest` (one rejection per row in the computation inventory), `MessageParameterRowDiffTest` (unselected value, KF668), `PartialGroupCountRelevanceDiffTest` and `PartialDeclaredListExtentDiffTest` (wholly relevant group instances, KF667); at `ae67703efe43edba265d46098d01b7c4fb2681d3`, `A12JsonIngressDiffTest.notificationOnlyNodesPreserveSiblingsWhileFatalInputsRefuseTheDocument`.
- `adopted`: spec/06's ordinary `testIDNummer` rejection, spec/09's rejected-attempt poison and duplicate-index assembly, spec/02's reserved-report removal; spec/11 A.11's empty value for a key selecting no row and spec/08's pointer to it; spec/01 §2.3's whole-document refusal and its dropped shape-mismatched members; spec/10 §5.6's wholly relevant extent of a partial group count. The extent's member intersection, own-level propagation and fold were read from the kernel source at `eec9134` to choose among accounts the three measured rows leave open, and are expressed in original terms.
- `not-adopted`: The mechanism that keeps a rejected key in the uniqueness scan while the computation inventory carries only the rejection is this project's account of the two measured outcomes, not a source reading, and its reach to a partial call is unmeasured; kernel 31.3.1 measures no such scan ([kinds](fc3c-index-key-probes.md#src-fc3c-kinds)), which supersedes it. A malformed non-custom duplicate key, a present-empty or unmatched message key, the reference lists beside an unselected value and the mismatched shapes the letter does not list stay unmeasured; `A12JsonIngressDiffTest`'s document-level `id` rows and `MessageParameterRowDiffTest`'s category, absent-key and pattern-failing-key rows are adopted with them. Two later-partial-coverage rows of the local multiplicity matrix and the remaining `kf464` rows are derived from the extent, not re-measured; a declared empty sub-group and a capacity-one level follow the source read and are unmeasured.
- `sync`: an inbound adoption from committed peer revisions; no ledger entry is created. The Lean implementation lands in batch `M7` of the [migration milestone](../PLAN.md#kernel-31-migration).

<a id="src-m8-temporal-adoption"></a>
## Adopted kernel 31.1.1 temporal semantics from a12-dmkits locks (batch M8)

- `source`: [Letter B](#src-inbound-2026-11-03e) §5j, §5k and §5g's runtime range-separator rows, together with the a12-dmkits kernel-executing locks at `1124b523f090d4f999de0f74e4192b5046e13636` that assert spec/05's cases; every test there runs against kernel 31.1.1 (`a12-kernel` `eec9134`), so a lock's assertion is a 31.1.1 measurement of exactly the case it asserts.
- `review`: A HIGH reconciliation on 2026-11-03. A read-only HIGH inventory mapped every concrete spec/05 claim to the lock asserting it, as same, changed or unlocked, citing file and line; the coordinator spot-checked the gap, overlap, constructed-instant, day-landing and clock-reading passages and re-read the zone-split and overlap-computation locks before writing their rows.
- `locks`: under `adapter/src/test/kotlin/io/github/mbackschat/a12/dm/adapter/laws/`: `CalendarStepDifferenceInDaysDiffTest` (wall-clock day count, Apia), `OverlapInstantInComputationDiffTest` (kept instant, 24 hours across the overlap), `DstTimeZoneDiffTest` (earlier overlap offset, gap forward), `WallDayArithmeticDiffTest` (day landing past the gap), `ConstructedDateInstantDiffTest` (source-offset preference, fresh construction earlier), `ConstructedDateCalendarDiffTest` (proleptic construction and cutover rows, Apia), `HybridCalendarClockDiffTest` (proleptic clock reading), `StoredDateCalendarDiffTest` (zone-dependent stored reality), `BerlinHistoricalTzDiffTest` (local mean time, 1945 gap).
- `locks-runtime`: also under that directory: `DateTimeComponentCompletionDiffTest` (gap completion), `DateTimeConstantZoneSplitDiffTest` (gap and Julian constants), `ComputedDateTimeJoinDiffTest` (join round trip), `CalendarTargetCompletionDiffTest` (assembly failure, signed year), `DateRangeOddTokenFormalDiffTest` and `DateRangeFormalDiffTest` (empty separator), `EmptyTimeZoneDiffTest` and `CheckerFrameValueAgreementTest` (zone ids), `ClockDeclaredDateGateDiffTest` (Time's injected check), `YearlessShiftAnchorDiffTest` (yearless long shifts, added at the M8 closure review).
- `locks-checker`: under `src/test/java/io/github/mbackschat/a12/dm/rulekit/validate/laws/`: `TemporalAdditionalCheckCarrierLawsTest` (twelve range pairs).
- `adopted`: spec/05 §1's runtime constant reading and yearless long-shift labels, §2.3's scope, §2.5, §2.7, §2.8, §3.1's assembly failure, signed year and year bound, §3.3, §3.4, §3.5, §4, §4.1, §4.2's scope, §5, its nonexistent-label table, §5.1, §7 and §8.1; spec/09 §4.1's zone paragraph; spec/07 §3.9's filter-failure scope; spec/01 §1.1's empty time zone.
- `not-adopted`: Claims no lock asserts and that the move to `java.time` may change are marked unmeasured on 31.1.1 rather than inferred: a month or year landing in a gap, the autumn-fold `DateTime(...)` choice, a historical CEMT to CEST overlap, a gap literal in validation, month and year shifts' millisecond and clock handling, the runtime year bound, Time's injected check on DATE_TIME and the stored-Date message keys. The peer's §6 account of the parser fallback is not adopted as a mechanism; only its outcomes are stated.
- `sync`: an inbound adoption from committed peer revisions; no ledger entry is created. The Lean implementation follows in batch `M8` of the [migration milestone](../PLAN.md#kernel-31-migration).

<a id="src-m4m6-condition-language-adoption"></a>
## Adopted kernel 31.1.1 condition language, Enumeration entries and message texts from a12-dmkits locks (batch M4–M6)

- `source`: [Letter B](#src-inbound-2026-11-03e) §5c's value entry without a `value`, §5d, §5e but its `SumOfTerms` rows, §5g's message-text, parameter and locale rows and its empty alternative precondition, and §5i's rule-group key, with Letter A row 8's source reading of the two retired comparison codes; every lock named below runs against kernel 31.1.1 (`a12-kernel` `eec9134`).
- `review`: A HIGH reconciliation on 2026-11-04 read each letter row against the lock named for it and wrote one Lean row per measured row, red before each implementation step changed. Where a lock measures no row for a Lean branch the step changed, the row says derived and unmeasured on 31.1.1.
- `locks-labels`: at `1124b523f090d4f999de0f74e4192b5046e13636`, under `src/test/java/io/github/mbackschat/a12/dm/rulekit/validate/laws/`: `EnumComparabilityLawsTest`, `EnumDisplayComparabilityLawsTest`, `StringEnumComparisonAgreementLawsTest`, `ArithmeticOperandKindLawsTest`, `EnumIntoTextComputationLawsTest`, `EnumComputationSourceLawsTest`, `KeyedEnumerationConcatenationLawsTest`, `EnumValueAndLabelLawsTest`, `EnumCategoryWireShapeLawsTest`; under `adapter/src/test/kotlin/io/github/mbackschat/a12/dm/adapter/laws/`: `CheckerReaderBindingAgreementTest`, `CheckerDeclarationAdmissionAgreementTest`.
- `locks-iteration`: at the same revision, under the first directory: `FilterBodyComparisonLawsTest`, `FilteredOperandGateOrderLawsTest`, `GroupOperandRepetitionScopeLawsTest`, `FirstFilledOperandShapeLawsTest`, `ConditionClassWithholdingLawsTest`, `IterationBindingLawsTest`, `SelectedIterationGuardLawsTest`, `CurrentRepetitionIterationGuardLawsTest`, `SumOfProductsLawsTest`.
- `locks-messages`: at the same revision, under the first directory: `ErrorTextCharacterGateLawsTest`, `FieldTypeMessageTextLawsTest`, `EmptyCategoryNamePrerequisiteLawsTest`, `ErrorTextLocaleScopeLawsTest`; under the second: `MessageFormAlternativeAgreementTest`, `MessageGroupDottedBoundaryAgreementTest`, `MessageNamePositionAgreementTest`, `RuleMessageFormLineParameterDiffTest`, `MessageParameterDecoderAgreementTest`, `CheckerEmptyMemberAgreementTest`.
- `adopted-labels`: spec/06's `+` over a labelled Enumeration and B.1's comparison whatever the labels; spec/09's String-and-Enumeration copy without a display arm and its labelled targets; spec/07's filter-body pair table without the two retired classes; spec/01 §1.3's labels in any locale, value entries without a token, positional pairing across a token-less entry and the seventh notification block.
- `adopted-iteration`: spec/07's four renamed codes, the filtered group's kind asked after its body and repetition walk, the three negative list leaves and `CurrentRepetition` refused at every iterated level they reference, whatever level their operands iterate, and `SumOfProducts` joining the mixed-reference refusal.
- `adopted-messages`: spec/11 A.1's encoding gate between the line break and `\p{C}` and the model build's read of an undeclared locale's message, A.3's nine terminals and `Vordruckname` as an ordinary name, A.6's empty category name asked after entity resolution, A.8's form-line pointer with its runtime fault text and the rule-group key, A.10's dotted group row, and A.13's skipped empty pair and per-locale field-message report. spec/01 §3.3's empty alternative precondition, adopted by `M1–M3`, gets its Lean row.
- `not-adopted`: A labelled Enumeration compared inside a `Having` body, a wider labelled Enumeration copied into an Enumeration target, the separator classes over an undeclared locale's label, a token-less position with no category token, the new seventh block's place relative to blocks 4–6, the token-less classes' multiplicity, are unmeasured on 31.1.1 and marked so. The value-list quantifiers' changed guard test is recorded in [SG20](../gaps/paths-and-groups.md#gap-sg20). Lean's evaluation reader keeps refusing a token-less entry and judging labels without the declared locales, recorded in [SG8](../gaps/strings-and-messages.md#gap-sg8). The message deviations Lean keeps, the build failure's precedence and the unmeasured message rows are recorded in [SG10](../gaps/strings-and-messages.md#gap-sg10). `SumOfTerms` and its two codes move to their own batch.
- `sync`: an inbound adoption from committed peer revisions; no ledger entry is created. The Lean implementation lands in batch `M4–M6` of the [migration milestone](../PLAN.md#kernel-31-migration).
- `late-adoption`: the batch missed KF566's correction at `fe4d26e14`, which reads a declared empty Enumeration token as no token and so no literal; the [31.1.1 re-capture](kernel-31-calibration-probes.md#src-kernel-31-recapture) measured the same rows on 2026-11-04, and spec/06 and the DM reader adopted it then.

<a id="src-m1m3-declarations-adoption"></a>
## Adopted kernel 31.1.1 declarations, reader binding and model check from a12-dmkits locks (batch M1–M3)

- `source`: [Letter B](#src-inbound-2026-11-03e) §1, §2, §3a–§3c, §4, §5, §5b, §5c, §5f, §5g's declaration and empty-member rows, §5h and §5i's locale rows, [Letter E](#src-inbound-2026-11-03f) §1 and §3, and the placement of [Letter D](#src-inbound-2026-11-03a)'s criteria rule, with the a12-dmkits kernel-executing locks that assert their rows against kernel 31.1.1 (`a12-kernel` `eec9134`).
- `review`: A HIGH reconciliation on 2026-11-04 read each letter row against the lock named for it and wrote the Lean rows from the locks' tables, red before each implementation step changed; the rule registration order and the expansion trigger of the type-definition order were read from the kernel source to choose between accounts, and are stated as source reading.
- `locks-binding`: at `1124b523f090d4f999de0f74e4192b5046e13636`: `ShortNameFlagSpellingLawsTest`, `CheckerDeclarationAdmissionAgreementTest`, `BooleanMemberBindingDiffTest`, `FieldTypeIntMemberBindingDiffTest`, `RepeatabilityTextReadingDiffTest`, `ElementBodyReadingDiffTest`, `WorkspaceIncludeStructureKernelTest`, `WorkspaceReachedModelDiffTest`, `WorkspaceBlankTextDiffTest`, `RetiredVariantMembersLawsTest`, `InterpreterRealModelDiffTest`.
- `locks`: at the same revision: `CheckerConverterSentenceAgreementTest`, `GroupIndexAndSortReferenceLawsTest`, `GroupOrderingFieldTypeLawsTest`, `GroupOrderingMultipleDefectLawsTest`, `CheckerOrderingNameSentenceAgreementTest`, `FieldTypeBindingLawsTest`, `EnumCategoryWireShapeLawsTest`, `EnumDeclarationShapeLawsTest`, `TemporalConfigWireShapeLawsTest`, `RuleCodeAndSeverityLawsTest`, `RuleConditionAndTargetSlotLawsTest`, `ModelHeaderSlotLawsTest`, `CheckerReaderBindingAgreementTest`, `CheckerNumberBoundMagnitudeAgreementTest`, `ModelTextReadingDiffTest`, `CheckerEmptyMemberAgreementTest`, `EmptyCategoryNamePrerequisiteLawsTest`, `CheckerCategoryTokenAgreementTest`, `CheckerDuplicateIdAgreementTest`, `DateRangePairAdmissionLawsTest`, `TemporalDeclarationWithoutFormatLawsTest`, `CheckerLocaleSpellingAgreementTest`, `ExpandCopyEmptyMemberLawsTest`, `DocumentUniquenessCriterionLawsTest`.
- `locks-expansion`: at `ae67703efe43edba265d46098d01b7c4fb2681d3`: `IncludeConfigShapeLawsTest`, `CheckerBasicSentenceOrderAgreementTest`, `CheckerImportedTypeDefinitionAgreementTest`, `WorkspaceTypeDefinitionCollisionKernelTest`.
- `adopted`: spec/01 §1's repeatability without a value, and §1.1's member binding: unknown members, element bodies, the twelve field types, required members, primitive and boxed integers and the 1000-character number. Also §1.1's frame shapes, the version's measured scope, the two specially tagged locales and the new model-expansion subsection.
- `adopted-checks`: spec/01 §1.2's stages, build-defect table with its measuring kernel, rule order, type-definition order, the restored basic classes and the validation-model converter; §1.3's converted model, the deleted magnitude rule, `UnspecifiedType`, the empty range pair, positional category tokens and nameless categories, and the last-segment ordering law; §1.4 replaced by the retired variant members; and the removal of filter statements from spec/05, spec/09 and spec/11.
- `not-adopted`: Rows measured only on kernel 30.8.1 keep their statement and are marked unmeasured on 31.1.1 rather than inferred. The peer's mechanisms in Letter B §6 and Letter E §4 are adopted only where named as source reading. Lean models no expansion, so the expansion subsection, the specially tagged locales and the version's current value are spec-only; their divergence and the exponent rows outside Lean's number profile are recorded in [SG9](../gaps/paths-and-groups.md#gap-sg9). Letter B §5d, §5c's value entry without a `value`, §5e, §5g's message-text and locale rows and §5i's rule-group key belong to batch `M4–M6`, as does the Lean row of §5g's empty alternative precondition, whose spec/01 §3.3 clause this batch adopts.
- `sync`: an inbound adoption from committed peer revisions; no ledger entry is created. The Lean implementation landed in batch `M1–M3` of the [migration milestone](../PLAN.md#kernel-31-migration).
