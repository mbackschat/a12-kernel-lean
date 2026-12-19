# Authoritative sources and drill routes

<a id="authoritative-sources--how-to-drill"></a>
<a id="authoritative-sources-how-to-drill"></a>

This hub and bounded [`sources/`](sources/) records own provenance: routes from semantic questions to authoritative kernel layers and maintained a12-dmkits knowledge. Specification, findings, implementation, evidence inventory and review history have separate owners.

Authority order is **[`../../a12-kernel`](../../a12-kernel) → project-owned [`../spec/`](../spec/) and Lean theory → [a12-dmkits](../../a12-rulekit)**. The real kernel is the behavioral oracle. The spec and Lean theory are this project’s working semantics-of-record. a12-dmkits is a peer clean-room implementation, source of maintained kernel-executing differentials, and knowledge corpus.

The kernel source routes below target kernel **31.3.1**, the [migration target](PLAN.md#kernel-313-migration), at revision `6e6b3a6` of the `../a12-kernel` checkout, its 2026.06-ext2 release commit. Every source reading cited for kernel 31.1.1 was taken at `eec9134` and stays cited there, readable with `git -C ../a12-kernel show eec9134:<path>`. Every source reading cited for kernel 30.8.1 was taken at `cb66e51fa7ab90b650698f861bf670754e2e1e66` and is cited as plain text pinned to `cb66e51`, readable with `git -C ../a12-kernel show cb66e51:<path>`. Read source to learn behavior; never link, call, ship, or transcribe it.

## Query contract

Start from the relevant [`spec/` clause](../spec/SEMANTICS-MAP.md), then:

1. identify the claim class with the engine routing rule;
2. use the clause table for the subsystem, then the [question-to-locus index](sources/kernel-loci.md#question-to-locus-index) for the exact decisive class, template, backing bean, method, or service;
3. follow a12-dmkits’ guard-checked [`SEMANTICS-MAP.md`](../../a12-rulekit/docs/SEMANTICS-MAP.md) for its exhaustive prose/test/corpus inventory;
4. consult the [cross-layer packets](sources/cross-layer-routes.md#focused-cross-layer-packets) only for mechanisms not answered by one locus.

Search a topic with `rg -n '<topic>' docs/SOURCES.md docs/sources/`, then read only its linked record. Follow the family link directly; historical handbacks are consulted only for their provenance. Detailed claims and limits belong in the destination, so new navigation labels should name the topic briefly.

### How far to trust a 40-character revision receipt

**A revision citation certifies what was read when it was written, not that it still resolves.** Measured 2026-09-06: of 426 distinct 40-hex citations across `docs/` and `spec/`, **176 resolve in no local checkout**. Restricted to the live provenance owners — this file, `EVIDENCE.md`, the current ledger, and the `sources/` shards — **182 citations resolve at 80%**. The remaining dead ones concentrated in the since-deleted `archived/` directory, `LEAN-FORMALIZATION.md` and `PRODUCTION-RELEASE.md`, where they name frozen history or external repositories such as Cedar and Lean that no local checkout is expected to hold. Peer history is rewritten upstream and this repository's early history was rewritten too, so decay is the normal condition of an old receipt rather than evidence of a fabricated one.

Two consequences. A reader resolving an old citation and failing has learned nothing about the claim: re-derive it from the record's own `claim` and `separator` rows instead. And a *newly written* citation is different in kind — [`check-doc-hygiene.sh`](../scripts/check-doc-hygiene.sh) resolves every 40-hex string a commit range introduces that was not already in the tree, so a receipt is verified live at authoring time and never afterwards. Set `A12_REVISION_RANGE` to widen that range; the check reports `UNVERIFIABLE` rather than passing when a sibling checkout is absent.

Search reusable provenance entries with `rg -n '^<a id="src-' docs/sources/`, then read the selected record. Search the shard directly when updating a checkpoint. Add a route only when it is reusable by later work. A one-capsule source narrative belongs in working context and Git history, while a durable surprising mechanism belongs in [`LEAN-FINDINGS.md`](LEAN-FINDINGS.md).

### Engine routing rule — pick the layer by the question, not by habit

| Question | Authoritative layer | What it cannot establish |
|---|---|---|
| Which operations, diagnostics, or cases exist | runtime/tool class inventory and error enums | runtime behavior |
| General lowering, emission order, generated branch shape | semantics-bearing StringTemplate (`.st`) file | behavior delegated to a backing bean/runtime call |
| General lowering when the template interpolates a `*Code*` property | the corresponding codegen backing bean | runtime behavior of emitted calls |
| Exact order for one concrete authored shape | generated program for that shape | generality beyond the shape |
| One operation’s local meaning | runtime helper/class | reachability or interaction with other classes |
| Public result partition, application, or service orchestration | runtime-service/API layer | local evaluator details not visible there |
| Whether a source-derived account actually manifests | maintained kernel-executing differential/probe | completeness beyond its cases |

Use the CLI’s static consistency checks for admission claims; its runtime evaluation verbs run the peer interpreter. Follow the [static observation identity and limits](sources/cross-layer-routes.md#src-static-observation-route) before interpreting envelopes: `MVK_*` is extracted from a rendered message, and neither `verification` nor a code alone establishes a Kernel observation.

Observation commands use the owner-approved measurement checkout, while the primary peer checkout remains the read-only knowledge source. The [measurement pin and calibration](sources/cross-layer-routes.md#src-measurement-checkout-route) own exact identities and authorization limits. Revalidate availability before use; [probe procedures](TESTING-KERNEL-PROBES.md) own operating steps.

For runtime claims, consult the maintained probe’s [observation channels and limits](sources/cross-layer-routes.md#src-runtime-observation-route). Full, partial, computation and applied-result channels establish different claims; a schema version alone does not identify an artifact’s observed shape.

<a id="src-static-observation-route"></a>
- [Static observation identity and diagnostic limits](sources/cross-layer-routes.md#src-static-observation-route)
<a id="src-measurement-checkout-route"></a>
- [Measurement checkout, pin and calibration](sources/cross-layer-routes.md#src-measurement-checkout-route)
<a id="src-runtime-observation-route"></a>
- [Runtime observation channels and claim limits](sources/cross-layer-routes.md#src-runtime-observation-route)
- [Interpreter corpus sample](sources/cross-layer-routes.md#src-interpreter-corpus-sample): the interpreter against kernel 31.3.1 over 61 corpus requests at the measurement pin, 2026-11-12.
- [Interpreter fixes](sources/cross-layer-routes.md#src-interpreter-fixes): the fixed interpreter against kernel 31.3.1 over the whole 672-request corpus, accepted 2026-11-13.
- [Field move probe](sources/cross-layer-routes.md#src-field-move-probe): moves the Kernel accepts that change which rules fire, 2026-12-15.
- [Field move conditions](sources/cross-layer-routes.md#src-field-move-conditions): each reader of a field's location that a move can change, Kernel capture, 2026-12-15.
- [Interpreter law properties](sources/cross-layer-routes.md#src-interpreter-law-properties): four Lean-proved laws sampled as a12-dmkits interpreter properties, accepted 2026-11-13.

The `.st` files are mandatory review inputs whenever generated control flow matters. They decide, among other things, rule-level early returns, computation alternative continuation, loop placement, exception handling, and validation-versus-computation structure. A template that only interpolates a backing-bean property does not decide the operation.

**Pass-through rule:** follow an interpolated attribute to the backing bean that computes it. Most small operation templates are pass-through. A citation such as “`CompositeOperation`” is ambiguous unless it says template, backing bean, or runtime class.

**Composition rule:** source reading of one runtime class can establish its local clause but not reachability, precedence, short-circuiting, or interaction between classes. Such claims remain hypotheses until a semantics-bearing template, backing bean, generated program, or probe establishes the composition.

**Route-engagement rule:** a size- or dialect-selected path must be shown to engage before its result is compared. Known Groovy-specific thresholds include calculation closure chunks and condition-line splitting. Template equality can be meaningless in pass-through regions; dialect asymmetry is a lead, not proof.

**Search hygiene:** exclude generated copies with an anchored `/build/` path. A bare `build` exclusion also removes `builder/` and `buildscripts/` and has already produced plausible undercounts. Treat a small count disagreement as a filter defect before a scope theory.

## Kernel repository entry points

<a id="a12-kernel--the-engine-ground-truth"></a>
<a id="a12-kernel-the-engine-ground-truth"></a>

The main reusable roots are:

- runtime core: [`kernel-rt/kernel-core-runtime/.../_31_3/internal/core/`](../../a12-kernel/kernel-rt/kernel-core-runtime/src/main/java/com/mgmtp/a12/kernel/core/rt/_31_3/internal/core/);
- runtime format definitions: [`kernel-rt/kernel-core-runtime/.../_31_3/internal/formatdef/`](../../a12-kernel/kernel-rt/kernel-core-runtime/src/main/java/com/mgmtp/a12/kernel/core/rt/_31_3/internal/formatdef/);
- parser/static checks: [`kernel-tool/kernel-core-parser/.../check/`](../../a12-kernel/kernel-tool/kernel-core-parser/src/main/java/com/mgmtp/a12/kernel/core/parser/internal/check/);
- parse-tree creation/representation: [`kernel-tool/kernel-core-parser/.../parsebaum/`](../../a12-kernel/kernel-tool/kernel-core-parser/src/main/java/com/mgmtp/a12/kernel/core/parser/internal/parsebaum/);
- static diagnostic identities and their message text: [`ParserErrorTypesEnum`](../../a12-kernel/kernel-tool/kernel-core-parser/src/main/java/com/mgmtp/a12/kernel/core/parser/internal/error/ParserErrorTypesEnum.java) and [`error_messages_en.properties`](../../a12-kernel/kernel-tool/kernel-core-parser/src/main/resources/internal/vk_parser_error_messages/error_messages_en.properties), which is where an `MVK_*` code found in an envelope is resolved back to its raising gate;
- declared field types and their format handling: [`kernel-md-documentmodel/.../a12internal/fieldtypes/`](../../a12-kernel/kernel-md-documentmodel/src/main/java/com/mgmtp/a12/kernel/md/model/a12internal/fieldtypes/);
- condition grammar: [`GrammarOnly_ConditionParser.g4`](../../a12-kernel/kernel-tool/kernel-core-parser/src/main/antlr4/com/mgmtp/a12/kernel/core/parser/internal/grammar/gen/GrammarOnly_ConditionParser.g4), authoritative for surface spelling where an operator inventory is not;
- codegen templates: [`kernel-tool/kernel-core-codegen*/src/main/resources/internal/templates/`](../../a12-kernel/kernel-tool/kernel-core-codegen/src/main/resources/internal/templates/);
- codegen backing beans: [`kernel-tool/kernel-core-codegen/.../backingbeans/`](../../a12-kernel/kernel-tool/kernel-core-codegen/src/main/java/com/mgmtp/a12/kernel/core/codegen/internal/generator/backingbeans/);
- immutable DocumentV2 API: [`kernel-md-document-v2`](../../a12-kernel/kernel-md-document-v2/src/main/java/com/mgmtp/a12/kernel/md/document/apiV2/immutable/);
- runtime service/result assembly: [`kernel-md-facade`](../../a12-kernel/kernel-md-facade/src/main/java/com/mgmtp/a12/kernel/md/rt/);
- model API and codegen parameters: [`kernel-md-documentmodel`](../../a12-kernel/kernel-md-documentmodel/src/main/java/com/mgmtp/a12/kernel/md/model/api/) and [`kernel-md-model`](../../a12-kernel/kernel-md/kernel-md-model/src/main/java/com/mgmtp/a12/kernel/md/model/);
- shared conversion utilities, Date construction among them: [`kernel-conversion-java/.../a12internal/util/`](../../a12-kernel/kernel-conversion-java/src/main/java/com/mgmtp/a12/utils/conversion/a12internal/util/).

Read only `src/main` trees. A sibling `build/generated/` tree can hold delombok copies of an older runtime package such as `_30_8`, which differ from 31.3.1: one gave a wrong Date-constructor year ceiling on 2026-11-14 ([constructor checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-constructor-boundaries)).

## Clause-to-source drill map

<a id="immutable-document-and-checked-input-construction-14"></a>
<a id="truth-scalar-operators-and-list-consumers-15-812"></a>
<a id="paths-repetition-and-checked-entities-910"></a>
<a id="presence-projection-and-extracted-sources-5-79-12"></a>
<a id="numeric-and-temporal-aggregate-primitives-56-11"></a>
<a id="group-lists-and-stringenumeration-policy-78-1214"></a>
<a id="temporal-values-and-calendar-behavior-6"></a>
<a id="computation-application-iteration-and-messages-9-1114"></a>

| Clause | Primary kernel loci | Typical peer route |
|---|---|---|
| §1 truth | `ValidierungsErgebnis`, `DreiWertBool`, condition templates, rule templates | interpreter truth/verdict algebra and property tests |
| §2 empty values | `BedingungsOperatorHelper`, `RuntimeController`, `VkBigDecimal`, `NumberCombiner`, type format definitions, row-gate templates | empty/polarity law and differential families |
| §3 formal/UNKNOWN | `CheckCommand`, `FormalChecker`, `ValidationCache`, `VkBigDecimal.NICHT_PRUEF_REL_ZAHL`, format definitions | formal-error, partial-validation, raw-cell tests |
| §4 required | `AutogeneratedRulesService`, `IndexFieldCache`, requiredness model API, preliminary validation controllers | required/partial-required differentials |
| §5 Number | numeric parser checkers, `CompositeOperation` backing bean, `VkBigDecimal`, `BedingungsOperatorHelper.vergleiche`, `FormatDefinitionZahl` | arithmetic, scale, power, wrapper, target, and aggregate laws |
| §6 temporal | date/time parser checkers and construction templates, `NoMetaModelChecks.checkTimeZone`, `MetaDataValidierungIntern.getTimeZone`, `ValidationDateParser`, `BedingungsOperatorHelper`, `DateUtil.clearTime`, `RuntimeController` | Date/Time/DateTime construction, DST, difference, shift, target tests |
| §7 String/pattern/custom field | `FormatDefinitionString`, `PatternUtils`, `LegalCharTester`, String checkers and conversion, custom-field model/runtime classes | String, pattern, charset, and custom-field tests |
| §8 Enumeration/value list | Enumeration model API, `CheckVergleichsBedingungImpl`, `CheckEntityListenUtils`, value-list checkers, `RuntimeController`, `ValidationCache` | Enumeration/category/value-list law and differential families |
| §9 repetition/iteration | `EntityIterator`, `KontextIterator`, `EbenenIterator`, `IterationNotValidVisitor`, `GroupFillCache`, RNU/index helpers, iteration templates | star, correlation, RNU, semantic-index, and partial-validation tests |
| §10 paths/references | parser path creators/checkers, `ExpandService`, `SemanticIndexLevelVisitor`, entity reference types, semantic-index routes | model loader, path, correlation, and static-legality tests |
| §11 computations | calculation dependency/normalization utilities, calculated-field backing beans, `calcDir/*.st`, `CalculationCache`, `CalculationController`, `CalculationCommand`, result service | computation engine plus computation differential/law families |
| §12 validation/polarity | rule backing beans/templates, `MainValidatorController`, `VkBigDecimal.kannGroesser`/`kannKleinerWerden`, partial-validation dispatch, message creation | full/partial/polarity and rule-emission tests |
| §13 messages | message model/API, `FehlerHandler`, `CheckCommand.ersetzeFeldParameter`, `DocumentComputationResultImpl`, service errortext grammar | message rendering/display and computation-channel tests |
| §14 custom condition | `ApplicationCondition.st`, `MainValidatorController.applikationsBedingung`, `CustomConditionWrapper`, `ICustomCondition` | custom-condition invocation tests |
| concrete syntax | `LexerTerminals_en`, `LexerTerminals_de` (the source characterization of the keyword table) | a12-dmkits `KeywordCaseVariantParseTest` and `SemanticIndexFieldKeyedDiffTest`; the full measured concrete syntax §3.1 rows at `spec/12-concrete-syntax.md` revision `7742f8e34b61f6a799ef60ff01034656fb090fc6` |

This table names search loci, not semantic conclusions. The canonical account remains in [`spec/`](../spec/), and exact Lean coverage remains in [`IMPLEMENTATION-MAP.md`](IMPLEMENTATION-MAP.md).

## Provenance checkpoint index

These links open the detailed source owners directly. Search their `src-` anchors or headings for a bounded record; exact revisions, observations and claim limits remain there.

- [Kernel locks](sources/kernel-locks.md)
- [Cross-layer mechanisms and observation routes](sources/cross-layer-routes.md)
- [DateRange construction](sources/date-range-construction.md)
- [Temporal values and extraction](sources/temporal-and-message-probes.md)
- [Temporal runtime folds](sources/temporal-runtime-fold-probes.md), including [minute/second and quarter calibration](sources/temporal-runtime-fold-probes.md#src-temporal-calibration-c19), [membership/Date-validity calibration](sources/temporal-runtime-fold-probes.md#src-membership-validity-calibration-c20) and [first-filled extrema](sources/temporal-runtime-fold-probes.md#src-first-filled-extrema)
- [Temporal constants and BaseYear](sources/temporal-constant-and-base-year-probes.md)
- [Repeatable temporal computations](sources/repeatable-temporal-computation-probes.md)
- [Having filters](sources/having-filter-probes.md), including [captured predicate compositions](sources/having-filter-probes.md#src-captured-filter-compositions)
- [Kernel 31.1.1 calibration](sources/kernel-31-calibration-probes.md), this repository's own measurements on the migration target
- [FC1b computation tables](sources/fc1b-computation-table-probes.md), this repository's kernel 31.3.1 controls for FC1b's and FC7d's computation-table requests
- [FC3b index defaults](sources/fc3b-index-default-probes.md), this repository's kernel 31.3.1 controls for FC3b's index-default request
- [FC3 and FC3c index keys](sources/fc3c-index-key-probes.md), this repository's kernel 31.3.1 controls for FC3's index request and FC3c's index-composition requests
- [FC4b nested compositions](sources/fc4b-nested-probes.md), this repository's kernel 31.3.1 controls for FC4b's nested-composition requests
- [FC8b patterns](sources/fc8b-pattern-probes.md), this repository's kernel 31.3.1 measurements of FC8b's pattern constructs: classes, inline flags, anchors and lookahead
- [FC10b partial calls](sources/fc10b-partial-probes.md), this repository's kernel 31.3.1 controls for FC10b's partial calls: extents, keyed reads and index defaults, parallel rules, computations, root targets and requiredness, and custom callbacks
- [Groups and iteration](sources/group-and-iteration-probes.md), including [sparse filter traversal](sources/group-and-iteration-probes.md#src-sparse-filter-traversal) and [Number parallel tokens](sources/key-join-and-parallel-probes.md#src-parallel-number-index-tokens)
- [Group lists and capacity](sources/group-list-and-capacity-probes.md)
- [Group-count topology and declared extent](sources/group-count-topology.md), including [reviewed inbound fixed-suffix coverage](sources/group-count-topology.md#src-group-fixed-suffix-coverage) and the [Enumeration literal gate](sources/group-count-topology.md#src-group-value-count-literal-domain).
- [Group-operand inbound evidence](sources/inbound-group-operand-batches.md)
- [Over-repetition](sources/over-repetition-probes.md)
- [Path resolution and literal index-key fitting](sources/path-resolution-class-probes.md), including the [reviewed one-pass and custom-bound controls](sources/path-resolution-class-probes.md#src-index-key-literal-fitting) and a12-dmkits' inbound kernel 31.3.1 [named ancestor controls](sources/path-resolution-class-probes.md#src-named-ancestor-controls) at `9c7a4f39f0e495c0eddbf9f15289ce832ca39d42`.
- [Static admission and classes](sources/static-admission-and-class-probes.md)
- [Field-value read gates](sources/field-value-read-probes.md)
- [Diagnostic vocabulary and sweeps](sources/diagnostic-class-vocabulary-and-sweeps.md)
- [Model structure and declarations](sources/model-structure-and-declaration-probes.md), including a12-dmkits' inbound [mount resolution](sources/model-structure-and-declaration-probes.md#src-mount-resolution) at `67979877aa64c319475df51f98480eb75dd96ba8`, replayed on the measurement route, its follow-up on which layer reports the expansion's refusal, from direct Kernel calls at the same revision and not replayed, and its [header reference order](sources/model-structure-and-declaration-probes.md#src-header-reference-order) at `29654ab4cecede7a6825e9d6284eca91561d6f03`, replayed.
- Type definitions across sources and references ([model structure and declarations](sources/model-structure-and-declaration-probes.md)): a12-dmkits' inbound [definition binding](sources/model-structure-and-declaration-probes.md#src-definition-binding) at `6d60b897429c456bdb9bd4f0741a8bfd52c266ec` with its three-source follow-up at `d12d82e42b5875690be9084b8dacc1fe83378754`, and [definition boundaries](sources/model-structure-and-declaration-probes.md#src-definition-boundaries) at that revision with its follow-up at `c01cbf54ca7509d7fa2acb9e75e56f21cc2d1d53`, [date settings](sources/model-structure-and-declaration-probes.md#src-date-settings) with its 31.1.1 history check against `fe4d26e1417cef069fafcbd5ca45234ac3a4c589`, and [Enumeration entries](sources/model-structure-and-declaration-probes.md#src-enumeration-entries) at that revision, each replayed on the measurement route.
- Enumeration declaration counts, class order and stored blank tokens ([model structure and declarations](sources/model-structure-and-declaration-probes.md)): a12-dmkits' inbound [Enumeration counts and order](sources/model-structure-and-declaration-probes.md#src-enumeration-counts-order) at `03191d7a425bb9107d46793db897a20c7cf372dc`, its discriminating rows replayed on the measurement route.
- Enumeration domains by declaration source, Number conversion over token-less entries and the supplementary count exception ([model structure and declarations](sources/model-structure-and-declaration-probes.md)): a12-dmkits' inbound [Enumeration domains by source](sources/model-structure-and-declaration-probes.md#src-enumeration-domains-by-source) at `03191d7a425bb9107d46793db897a20c7cf372dc`, its discriminating rows replayed on the measurement route.
- Enumeration assignment, index-key and non-repeatable index-gate uses of a token-less entry ([model structure and declarations](sources/model-structure-and-declaration-probes.md)): a12-dmkits' inbound [Enumeration uses](sources/model-structure-and-declaration-probes.md#src-enumeration-uses) at `03191d7a425bb9107d46793db897a20c7cf372dc`, its discriminating rows replayed on the measurement route.
- Java hash orders with tree buckets in the Enumeration conversion and repeat checks ([model structure and declarations](sources/model-structure-and-declaration-probes.md)): a12-dmkits' inbound [colliding set order](sources/model-structure-and-declaration-probes.md#src-enumeration-colliding-order) at `03191d7a425bb9107d46793db897a20c7cf372dc`, its discriminating rows replayed on the measurement route.
- Rules over a category with a missing position ([model structure and declarations](sources/model-structure-and-declaration-probes.md)): a12-dmkits' inbound [category gaps](sources/model-structure-and-declaration-probes.md#src-enumeration-category-gaps) at `03191d7a425bb9107d46793db897a20c7cf372dc`, its direct and imported rows replayed on the measurement route, adopted for the single-model rows.
- [Field declarations, locale spellings and hint lists](sources/declaration-locale-and-hint-probes.md), including [executable declaration phases](sources/declaration-locale-and-hint-probes.md#src-executable-declaration-admission) (peer reconciliation at `6bc5e75337a6b2caea5b563e26d346cf53e163c8`), and a12-dmkits' inbound checkpoints, each replayed on the measurement route:
  - [hint-list selection](sources/declaration-locale-and-hint-probes.md#src-hint-selection) and [empty hint entries](sources/declaration-locale-and-hint-probes.md#src-hint-empty) at `af189eb246c49016a4211e05ad2c1451902e4ac7`
  - [locale `#` controls](sources/declaration-locale-and-hint-probes.md#src-locale-hash) at `67979877aa64c319475df51f98480eb75dd96ba8`
  - [hint text](sources/declaration-locale-and-hint-probes.md#src-hint-text), [pattern priority](sources/declaration-locale-and-hint-probes.md#src-pattern-priority), [hint copy](sources/declaration-locale-and-hint-probes.md#src-hint-copy), [message line break](sources/declaration-locale-and-hint-probes.md#src-message-line-break), [message copy](sources/declaration-locale-and-hint-probes.md#src-message-copy) , [message fallback](sources/declaration-locale-and-hint-probes.md#src-message-fallback) and [message display name](sources/declaration-locale-and-hint-probes.md#src-message-display-name) at `6d60b897429c456bdb9bd4f0741a8bfd52c266ec`
- [Key joins and parallel rules](sources/key-join-and-parallel-probes.md)
- [Rule-set metadata](sources/rule-set-meta-information.md)
- [Computation placement and constants](sources/computation-placement-and-constant-probes.md), including [String/Enumeration crossings](sources/computation-placement-and-constant-probes.md#src-string-enumeration-crossings), [tolerance calibration](sources/computation-placement-and-constant-probes.md#src-tolerance-family-calibration) and [C21 independent controls](sources/computation-placement-and-constant-probes.md#src-peer-independent-controls-c21)
- [Computation scheduling and guards](sources/computation-scheduling-probes.md), including [guard-derived operand scope](sources/computation-scheduling-probes.md#src-computation-guard-operand-scope) and [nested String first-filled sources](sources/computation-scheduling-probes.md#src-nested-string-first-filled); [empty-prefix provenance](sources/computation-scheduling-probes.md#src-first-filled-empty-prefix) covers the validation follow-up
- [Evaluation and application](sources/evaluation-and-application-routes.md)
- [Consumer readiness](sources/consumer-readiness-probes.md): the [K21 capture](sources/consumer-readiness-probes.md#src-consumer-readiness-k21) behind the frozen Execute and Analyze/Synthesize readbacks
- [String and custom-domain ingestion](sources/domain-ingestion-probes.md), including restricted charset input, registered-domain identity and ordered computation membership admission
- [Custom-field ingestion and outcomes](sources/custom-field-probes.md), including inbound [reserved-report admission, core validation modes and computed-target checks](sources/custom-field-probes.md#src-custom-test-range) from a12-dmkits `c0a564ad30ab0baf41c4b4cac33e5452b39993a4`
- [Messages and pointers](sources/message-and-pointer-probes.md)
- [Message-cache population](sources/message-cache-probes.md)
- [Message-reference carriers](sources/message-reference-carrier-probes.md), including [filtered distinct counts and repeatable group presence](sources/message-reference-carrier-probes.md#src-message-reference-carriers)
- [Message-parameter rendering and keyed membership](sources/message-parameter-rendering-probes.md), including a12-dmkits' inbound [row-parameter star gate](sources/message-parameter-rendering-probes.md#src-row-parameter-star-above-fixed-child) at `6d60b897429c456bdb9bd4f0741a8bfd52c266ec`, replayed on the measurement route
- [Inbound handbacks and historical Git stubs](sources/inbound-handbacks.md), including [2026-10-09 reconciliation and additional observations](sources/inbound-handbacks.md#inbound-2026-10-09-reconciliation)
- [Test data generator handbacks](sources/inbound-test-data-generator.md), those reviewed through 2026-11-20 in [the earlier shard](sources/inbound-generator-early.md) and those from 2026-11-21 through record `2026-11-29d` in [the November shard](sources/inbound-generator-november.md):
  - [2026-11-11a retained Number reads](sources/inbound-generator-early.md#src-inbound-2026-11-11a): a12-dmkits `79a7171c873d8ed44767dac8411de2dd7960336e`, KF686 and KF687. Retained Number text keeps its length, is read by amount and, on positive integer text, counts every digit toward the two digit caps, adopted in spec/04 §4.8.
  - [2026-11-11b rows](sources/inbound-generator-early.md#src-inbound-2026-11-11b): a12-dmkits `11c888c0ad504ed7616d0f1aff8d30286f6befed`, KF688. Retained sign, fraction, zero and amount-trait text, the seven-place native zero and the native Confirm, adopted in spec/04 and spec/01 §2.3.
  - [2026-11-11c power range failure](sources/inbound-generator-early.md#src-inbound-2026-11-11c): a12-dmkits `b334b0e73da9693e31815d8f532c7df619e0f740`, KF690. A power whose magnitude leaves the host decimal range fails the rule, adopted in spec/04 §3 and spec/10 §3.1.
  - [2026-11-11e Q2 terminal handback](sources/inbound-generator-early.md#src-inbound-2026-11-11e): a12-dmkits `166530750a756574558f396b1b7097733b6b0c44`, KF691 and KF692. Q2's gates 1 to 4 pass; a `$`-marked read inside `Having` makes the rule iterate its level, adopted in spec/07 §1.1.
  - [2026-11-12 Q2-P9 handback](sources/inbound-generator-early.md#src-inbound-2026-11-12): a12-dmkits `543a718e0348bcdcad8f3b403ebe2ece122bd932`. Contradiction detection passes gates 1 to 3; no semantic change.
  - [2026-11-12a Q2-P10 handback](sources/inbound-generator-early.md#src-inbound-2026-11-12a): a12-dmkits `d2ac4c0397d5629c9934739e55159ff95d0fd152`. Field fillability passes gates 1 to 3; no semantic change.
  - [2026-11-27 FC3c spellings checkpoint handback](sources/inbound-generator-november.md#src-inbound-2026-11-27): a12-dmkits `2bc4ca6c53f26f0dc53f0d7a132950119504e5c8`, KF295. Its report that an empty step of a nomination spelling is undone by a following `..`, re-measured in the [empty-step checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-empty-steps), adopted in spec/01 §1.3.
  - [2026-11-25d FC3c keyed interim handback](sources/inbound-generator-november.md#src-inbound-2026-11-25d): a12-dmkits `20650068865286c5cbdc1cd58a6f58f41de02ffb`. Its report that a comma-spelled Number key selects no row, re-measured in the [comma-key checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-number-comma-keys) under both separators, adopted in spec/08 §4.
  - [2026-11-29 FC3c second joins interim handback](sources/inbound-generator-november.md#src-inbound-2026-11-29): a12-dmkits `3a5ba14ac15b68a43ecb0d09a82adf870913c518`, its interpreter correction `4f11f34adcd63d32fada68065d977d4a7ad8c691` and KF695, archived as `a12-fc3c-calendar-comparison-4f11f34ad.zip`. A String operand keeps calendar-shaped text under `==` and `!=`, adopted in spec/05 and locked in `IndexJoinWideLocks`.
  - [2026-11-29e ordering nominations with a blank kept name or a namesake index](sources/inbound-test-data-generator.md#src-inbound-2026-11-29e): a12-dmkits `4d0353b6214773fdbdce985b0f73c68b832bfbf6`. A sort name keeping a blank or empty short name draws the unfilled-entry class, and an empty index beside a field named like its group only the empty-index notification, adopted in spec/01 §1.3.
  - [2026-11-29f parallel uniqueness past two index kinds](sources/inbound-test-data-generator.md#src-inbound-2026-11-29f): a12-dmkits `9ba09733223e11e1fd8786cc72c949d316066e25`. `RepetitionNotUnique` beside a join of two index kinds still draws the parallel-iteration class, adopted in spec/07 §2.2 with no Lean change.
  - [2026-11-30 FC7d omitted-year clarification](sources/fc1b-computation-table-probes.md#src-fc7d-temporal-omitted-year): a12-dmkits `436b4979e56d0b4574ec544bd050f056e4a94e12`, a measurement only, re-measured here. A difference over an omitted year's `ValueAsDate` is UNKNOWN in a condition and the empty operand's zero in a Number operation, adopted in spec/05 §6.3.
  - [2026-11-30 FC7d nested shift](sources/fc1b-computation-table-probes.md#src-fc7d-temporal-nested-shift): a12-dmkits `c88713fcf420a58dc6a61fbdfb937e2b3c33ddf1`, a measurement only, re-measured here. A Date shifted by an omitted-year difference reads empty to a Number difference, a `SumOfTerms` term written to a Number reads it as an operation, and the same `SumOfTerms` as a shift amount clears the shift, adopted in spec/05 §6.3.
  - [2026-12-01 FC2c empty-group filter](sources/kernel-31-calibration-probes.md#src-fc2c-empty-group-filter): an a12-dmkits observation against this repository's `1f7e383ee36356be7d92f27a72cfd967f75d7df6`, a measurement only, re-measured here. A computation's filter runs once at the first coordinate of a group with no row and a fault it reaches there poisons the sum, adopted in spec/07 §3.10.
- [Computation diagnostic assembly](sources/inbound-handbacks.md#src-computation-diagnostic-assembly): inbound a12-dmkits `6b919e0870e36b9da7f33e6735ea7821474e68a0`, retained in reviewed `c0a564ad30ab0baf41c4b4cac33e5452b39993a4`; post-execution full-pointer collisions and application availability.
- [Partial declared-slot walks (KF527)](sources/inbound-handbacks.md#inbound-2026-10-09-extensions): inbound `f641cc24f`, `PartialFillWalkRelevanceDiffTest` and `PartialProductCapacityDiffTest`; the route for fill, prefix and product relevance distinctions adopted in spec/10 §5.
- [Model-check class multiplicity (KF558)](sources/inbound-handbacks.md#src-inbound-kf558-multiplicity): inbound a12-dmkits `18dd8a23dedbdfc96bc62a6b0832c8aea4645430`, `CheckerClassMultiplicityAgreementTest`; the per-locale `RULE_HAS_NO_ERRORTEXT` is confirmed locally by three retained rows.
- [October 13 peer response](sources/inbound-handbacks.md#src-inbound-2026-10-13): reviewed a12-dmkits `8addfd0bf5e1e6f1c21d20d49c1eb0acaac85358`; dispositions of thirteen entries, the computed String maximum, per-entry sort capacity, per-value charset collapse, the row-loop key fault and the declaration member ranges.
- [October 18 peer response](sources/inbound-handbacks.md#src-inbound-2026-10-18): reviewed a12-dmkits `d2687358024c8622a02eb054fd4fdcffc8825807`; dispositions of sixteen entries, the boolean binding law, the trimmed `sValue`, the fifth requiredness token and the probe's `customConditions` key.
- [October 21 peer measurements](sources/inbound-handbacks.md#src-inbound-2026-10-21): a12-dmkits `dbbbdb5d8294f48f7c8187773c7168ecb230968c`; unsolicited Kernel facts on the hybrid calendar, member binding, the Boolean cell fold, model-admission notifications, the element walk's path, count and ordering laws, the date-range composition, blank names and formats, the computed-path class and the rule readers that judge an out-of-range String length (spec/01 §1, spec/03, spec/04).
- [October 22 peer answers](sources/inbound-handbacks.md#src-inbound-2026-10-22): a12-dmkits `09f1352e5d24e9d661f692ddc5b2fdcf65a786e6`; the boolean-member token kind, the relabelled `int` rows, two more Boolean-fold characters, and a scope for `SPEC-2026-10-14-01` that the peer withdrew the same day.
- [October 22b iteration-guard rows](sources/inbound-handbacks.md#src-inbound-2026-10-22b): a12-dmkits `532cd2b28`; Kernel classes for the ordinary and parallel iteration guards on an order model, and the levels exempt from them.
- [October 22c selection, computation and binding rows](sources/inbound-handbacks.md#src-inbound-2026-10-22c): a12-dmkits `e9747abbf`; Kernel classes for the guard beside constant and field-keyed selections, five computation preconditions, and the error-field binding under parallel iteration.
- [October 24 instrument handback](sources/inbound-handbacks.md#src-inbound-2026-10-24): a12-dmkits `08b0d6499c98b132257ec961eb214de73fa223e3`; the probe publishes the Kernel's `-6` coordinate, and its address form omits a group target's own coordinate.
- [October 23 handback](sources/inbound-handbacks.md#src-inbound-2026-10-23): a12-dmkits `e6850d0b9984d7df3f8eae3baa3639f4a7d25084`; the reconciliation of the eight October 22 and 23 entries, the partial-call and nested-capacity extensions for group targets and joined sides, an undeclared member of every JSON kind, and Kernel classes for KF598–KF606.
- [October 24a handback](sources/inbound-handbacks.md#src-inbound-2026-10-24a): a12-dmkits `2539feea3b679bebb1c1dd9c2b346bc436311a0d`; the reconciliation of the ten entries `SPEC-2026-10-23-04` to `-06` and `SPEC-2026-10-24-01` to `-07`, and the measured absence of the count-below-one class at rules and computations.
- [October 24b handback](sources/inbound-handbacks.md#src-inbound-2026-10-24b): a12-dmkits instrument `d2dd5453b` and interpreter correction `3be383e24`; the probe's rule-raise channel and the group-target custom-condition abort of KF615.
- [October 25 handback](sources/inbound-handbacks.md#src-inbound-2026-10-25): a12-dmkits `f3c2578194b7e2293707fe33980f31920b3983d5`; the reconciliation of the fifteen entries handed off at `e9c7259f`, KF619's declaration position, KF621's dispatch merge and KF615's lookup order.
- [October 25a handback](sources/inbound-handbacks.md#src-inbound-2026-10-25a): a12-dmkits `95b57fb4a3fb40cc7c605d9e3251e5ff35e60cc6`; acceptance of `SPEC-2026-10-25-03` and `SPEC-2026-10-24-19`, and KF619 corrected to the passing-over rule.
- [October 26 handback](sources/inbound-handbacks.md#src-inbound-2026-10-26): a12-dmkits `eaabfc1dc29098045a602bab3c48772cea2e5bf6`, `a7f502259a5160976813629f1765e6da986bdf69` and `9afbc42f0c8113ec7b18329ad93ef82dbfdd4ead`; required-empty cells stop a `FirstFilledValue` group walk, and list readers skip rows past capacity.
- [October 26a handback](sources/inbound-handbacks.md#src-inbound-2026-10-26a): a12-dmkits `eadcd1fedb32ad444049d07c1ae0205b154a3161`, `20e1c58431fe35f5135d000f12c5eef8ef124826` and `3217f21aa5d657527ab5e93fa385b1a701b9edd6`; `RuleGroup` in every operand gate, type-defined date-range value lists and group error targets.
- [October 27 handback](sources/inbound-handbacks.md#src-inbound-2026-10-27): a12-dmkits `fecf855251c1245fd7048b2a509ddbb2b72989dd`; the dispositions of the thirty-three spec-rewrite entries, with corrections for the skipped joined target, the non-repeatable index field, the `-1` maximum's static scale, the root- or fixed-indexed key, the filtered build failures and a filtered empty name.
- [October 28 handback](sources/inbound-handbacks.md#src-inbound-2026-10-28): a12-dmkits `aa2677f7dbc20f198f3b063947fb2da3d4f5cc04`; the dispositions of the six open-cell entries, a `$`-marked comparison side typed as its field, and the firing row named below a selected key.
- [October 28b handback](sources/inbound-handbacks.md#src-inbound-2026-10-28b): a12-dmkits `61378d4563b260b8152a39203bfe04e633d66995`; the dispositions of the keyed read below a repeatable index and the key over a root or fixed-group index.
- [October 29 findings](sources/inbound-handbacks.md#src-inbound-2026-10-29): a12-dmkits `ceabf65576ab76d6993f2614085e5e82f67eb8eb`; localized-text binding on twelve carriers, the basic sentences' type-definition order and repeated id, and the refused temporal format's scope.
- [October 29a handback](sources/inbound-handbacks.md#src-inbound-2026-10-29a): a12-dmkits `3dd931e4db5b63ac08c1a0a927989bb3b6b4b21e`; the disposition of the type-definition order and locale grammar entry, a Latin-1 id row, the header locale code's entry shapes and locale identity, its tag demands refuted locally, and a rule message's parsed-locale match with peer KF290 and KF158.
- [October 29b handback](sources/inbound-handbacks.md#src-inbound-2026-10-29b): a12-dmkits `22c198c3a4186486446acbeea0eade6c7fdb3c07`; the disposition of the header locale code correction, the withdrawal of the October 29a letter's header column, and the post-gate reader defect fixed upstream.
- [October 29c handback](sources/inbound-handbacks.md#src-inbound-2026-10-29c): a12-dmkits `eaa6faf0c6619e8aa61b2de16cb4c5af6648b42d`; the disposition of the starred group's non-repeatable descendant coordinate, with a second-domain lock.
- [KF650 frame binding](sources/inbound-handbacks.md#src-inbound-2026-10-29d): a12-dmkits `413880f4b0a57f0a9c464653cd691a65deb42a01`; how a model's frame binds member by member and which shapes cost only the check.
- [October 29e reconciliation](sources/inbound-handbacks.md#src-inbound-2026-10-29e): a12-dmkits `510e60321018c917bb4b507d0ca5dd23b937991e`; the implicit message's fillToFix and the message cache derivation.
- [October 30 handback](sources/inbound-handbacks.md#src-inbound-2026-10-30): a12-dmkits `7b6623d6898ea5e4fb8830eec8414510d96a367d`; the check-only frame refusal and the unchecked runtime.
- [October 30a handback](sources/inbound-handbacks.md#src-inbound-2026-10-30a): a12-dmkits `f22972e27b7f376b450ed8b50ea527d05611f525`; the unsupported condition language and its reading as a locale.
- [October 30b handback](sources/inbound-handbacks.md#src-inbound-2026-10-30b): a12-dmkits `48ec4bcc5a4117600070be144704869cfc9d5b95`; the yearless direct copy's reconciliation and the frame values judged by their text.
- [October 30c lock rows](sources/inbound-handbacks.md#src-inbound-2026-10-30c): a12-dmkits `a0a2a667854bad1bf651b12a833d7aea0bf4bc7e`; the version's order beside a cycle on `x` and a refused name beside a missing entity.
- [October 30d handback](sources/inbound-handbacks.md#src-inbound-2026-10-30d): a12-dmkits `0ff5672ca393f98bb0284f2739d034ac4a1fc703`; the component-omitting date pair and the yearless shift anchor reconciled.
- [October 30e handback](sources/inbound-handbacks.md#src-inbound-2026-10-30e): a12-dmkits `0e40ab97641ec86390613894a22b57bbc29bf7f5`; the DateTime argument's Base Year separated from the clock and the starred joined read reconciled.
- [October 30f handback](sources/inbound-handbacks.md#src-inbound-2026-10-30f): a12-dmkits `d310167e8a9dcc6c11265cb16ef564d355b21e86`; the root error target, the declared comma separator and the kept overlap instant reconciled.
- [October 30g handback](sources/inbound-handbacks.md#src-inbound-2026-10-30g): a12-dmkits `03f7e55332a4a1a47b1c38e055b3f12ab7292f61`; `RepetitionNotUnique`'s own gates ahead of the filter body's classes, and a category read in a body, reconciled.
- [November 3a letter](sources/inbound-handbacks.md#src-inbound-2026-11-03a): a12-dmkits `d403d5058e55d4164b339b6143977fc96c947b2b`, re-run at `ab99f606363066ee6f3e4ef1736734cbedd84b7b`, kernel 31.1.1; document uniqueness criteria admission, expansion and move rewrite adopted as spec/01 §1.5.
- [November 3c model migration](sources/inbound-handbacks.md#src-inbound-2026-11-03c): kernel 31.1.1's migrator run at a12-dmkits `5be5b26650cf7fb414179baa422371dec68b82f1`; the retained probe models change only their version stamp.
- [November 3d letter](sources/inbound-handbacks.md#src-inbound-2026-11-03d): a12-dmkits `7def7526711298bbf486fba342a8007f797b2271` and `28432881b25193bcf402c14655bdebd45bba4a8b`, re-run at `1124b523f090d4f999de0f74e4192b5046e13636`, kernel 31.1.1; `SumOfTerms` adopted as spec/07 §3.10, its empty-read rule corrected from `SumOfTermsShapesRuntimeLawsTest` and its spec/14 empty-read and empty-gate cells set on 2026-11-04, a computation's dividing row left unmeasured.
- [November 3e letter](sources/inbound-handbacks.md#src-inbound-2026-11-03e): a12-dmkits `fe4d26e1417cef069fafcbd5ca45234ac3a4c589`, re-run at `1124b523f090d4f999de0f74e4192b5046e13636`, kernel 31.1.1; received, adopted batch by batch.
- [November 3f letter](sources/inbound-handbacks.md#src-inbound-2026-11-03f): a12-dmkits `ae67703efe43edba265d46098d01b7c4fb2681d3`, kernel 31.1.1; received, adopted in batches `M7` and `M1–M3`.
- [November 4 peer answers](sources/inbound-handbacks.md#src-inbound-2026-11-04): a12-dmkits `e62c2059d78f896a0b6304891c76c113966cd069`, kernel 31.1.1; the partial filter skip on two carriers and the named 31.1.1 measurement pin.
- [Letter F](sources/inbound-handbacks.md#src-inbound-2026-11-05): a12-dmkits `da388eeac1f26c954947c8d9639b78104276e925`, kernel 31.1.1; the dividing `SumOfTerms` computation, an unmatched parallel side's and a custom-typed value's rendering, `BaseYear` in set expressions, and the uniqueness criteria's reach, order and lack of runtime effect.
- [Letter I](sources/inbound-handbacks.md#src-inbound-2026-11-05d): a12-dmkits `65bf78eabf02d575fab7418a76298dea97af8487`, kernel 31.1.1; SPEC-2026-11-05-04 and -05 reconciled, a group list proves a joined row as its operands do, and a labelled empty Enumeration token draws the missing-token classes.
- [Letters J and K](sources/inbound-handbacks.md#src-inbound-2026-11-05e): a12-dmkits `2d86c44fbbbf40e397dd71b088cca541d4282fc4` and `74e77a32577fc2e0d6e2acc7d3a74375e9e63578`, kernel 31.1.1; a field key's read joins its level for a message without proving its row, rows Lean already agreed with.
- [31.3.1 Letter J](sources/inbound-handbacks.md#src-inbound-2026-11-07): a12-dmkits `505683610a0c57711fe59fb6ca70d315e6a2f2a1`, kernel 31.3.1; the measured changes of 2026.06-ext2, adopted batch by batch in the [31.3.1 migration](PLAN.md#kernel-313-migration), §1–§8 into spec/01, 02, 04, 05, 07, 08, 09, 11, 12 and 14 on 2026-11-07.
- [31.3.1 Letter K](sources/inbound-handbacks.md#src-inbound-2026-11-07a): a12-dmkits `f39ef89c2`, kernel 31.3.1 migrator; what migration does to the retained models.
- [2026-11-08 handback](sources/inbound-handbacks.md#src-inbound-2026-11-08): a12-dmkits `2c6869c8fe78a0e864c044bef3ad5c8ef4562224`, kernel 31.3.1; a bare number in a `Time` or `Date` component is read as an entity name, re-measured here, into spec/05 and 12 on 2026-11-08.
- [31.3.1 Letter L](sources/inbound-handbacks.md#src-inbound-2026-11-07b): a12-dmkits `1d6762340`, kernel 31.3.1; a sort order is trimmed at both ends, correcting Letter J §3, into spec/01 on 2026-11-07.
- a12-dmkits KF298 and KF251 at `f39ef89c2` and `1d6762340`, kernel 31.3.1, both strategies and the check: a suppressed enumeration calculation's stored value from a text, and the precision refusal's message parameter echoing the declared format, into spec/09 and spec/01 on 2026-11-07 by the [migration close's](PLAN.md#kernel-313-migration) review, with KF682's measured scope narrowed in spec/01, 05, 08, 09, 12 and 14.
- [Letter H](sources/inbound-handbacks.md#src-inbound-2026-11-05c): a12-dmkits `c7afca597e812de26b0f758653643107b1e072f8`, kernel 31.1.1; SPEC-2026-11-05-03 reconciled, and a joined level's row token needs a proved row.
- [Letter G](sources/inbound-handbacks.md#src-inbound-2026-11-05b): a12-dmkits `3f7f6887830a08665e12895db2fb268e96420e80` and `35a09951fcb0812e7dbfac2292f915e51ad2674e`, kernel 31.1.1; three ledger entries reconciled, containers in six string slots, and a rule's or computation's path naming nothing.
- [M7 runtime-values adoption](sources/inbound-handbacks.md#src-m7-runtime-values-adoption): a12-dmkits locks at `1124b523f090d4f999de0f74e4192b5046e13636` and `ae67703efe43edba265d46098d01b7c4fb2681d3`, kernel 31.1.1; `testIDNummer` as an ordinary rejection, the unselected message value, the Document reader's array and document-`id` refusals, the absent and pattern-failing message keys and the partial group count's wholly relevant extent.
- [Hash-map order adoption](sources/inbound-handbacks.md#src-hash-map-order-adoption): a12-dmkits locks at `c7afca597e812de26b0f758653643107b1e072f8`, kernel 31.1.1; repeated Enumeration values and shared criterion names in Java `HashMap` order.
- [M1–M3 declarations adoption](sources/inbound-handbacks.md#src-m1m3-declarations-adoption): a12-dmkits locks at `1124b523f090d4f999de0f74e4192b5046e13636` and `ae67703efe43edba265d46098d01b7c4fb2681d3`, kernel 31.1.1; member binding, the validation-model converter, the consistency rules and their order, declaration classes, the empty alternative precondition, the retired variant members and the host's model expansion.
- [M4–M6 condition-language adoption](sources/inbound-handbacks.md#src-m4m6-condition-language-adoption): a12-dmkits locks at `1124b523f090d4f999de0f74e4192b5046e13636`, kernel 31.1.1; the retired display-label comparability, labels in any locale, value entries without a token, the four renamed filter and iteration codes, the filtered group's and group key's filter order, the widened negative-iteration guard, the message character-gate order, `Vordruckname` as a name, the empty category name's order, the rule-group key and the undeclared-locale message build.
- [M8 temporal adoption](sources/inbound-handbacks.md#src-m8-temporal-adoption): a12-dmkits locks at `1124b523f090d4f999de0f74e4192b5046e13636`, kernel 31.1.1; the runtime calendar, zone resolution, day arithmetic and yearless long-shift labels of spec/05.
- [Scalar membership member order (KF519)](sources/kernel-31-calibration-probes.md#src-fc10-scalar-membership): inbound a12-dmkits `6c692a35ef1a6317077ddcac580423f789cd77aa`, KF519's malformed-member split, raised again for partial calls by FC10's message `a12-dmkits-agent-20261117T124549Z-fc10-scalar-membership`; remeasured here on kernel 31.3.1 before spec/06 B.4 changed.
- [Question-to-locus lookup](sources/kernel-loci.md)

## a12-dmkits drill route

<a id="a12-dmkits--peer-clean-room-engine--verified-knowledge-a12-rulekit-checkout"></a>
<a id="a12-dmkits-peer-clean-room-engine-verified-knowledge-a12-rulekit-checkout"></a>
<a id="interpreter--a-peer-clean-room-kmp-evaluator-the-closest-reference"></a>
<a id="interpreter-a-peer-clean-room-kmp-evaluator-the-closest-reference"></a>
<a id="adapter--the-kernel-as-oracle-differential-jvm-kernel-linked"></a>
<a id="adapter-the-kernel-as-oracle-differential-jvm-kernel-linked"></a>
<a id="the-doc-set-indexed-by-the-hub"></a>
<a id="corpus-and-the-catalog"></a>
<a id="the-n-drill-down-topology-and-synchronization-provenance"></a>
<a id="what-the-coverage-tells-us"></a>

Use a12-dmkits as maintained knowledge and a kernel-executing test estate, never as the oracle:

- [`docs/SEMANTICS-MAP.md`](../../a12-rulekit/docs/SEMANTICS-MAP.md) — exhaustive per-clause index;
- [`docs/KERNEL-SEMANTICS.md`](../../a12-rulekit/docs/KERNEL-SEMANTICS.md) — peer canonical prose;
- [`docs/KERNEL-FINDINGS.md`](../../a12-rulekit/docs/KERNEL-FINDINGS.md) and [`docs/INTERPRETER-FINDINGS.md`](../../a12-rulekit/docs/INTERPRETER-FINDINGS.md) — evidence-qualified findings and implementation consequences;
- [`docs/RT-SEMANTICS-LEDGER.md`](../../a12-rulekit/docs/RT-SEMANTICS-LEDGER.md) and [`docs/MVK-LEDGER.md`](../../a12-rulekit/docs/MVK-LEDGER.md) — kernel-mined runtime/static inventories;
- [`interpreter/`](../../a12-rulekit/interpreter/) — peer clean-room semantics and common tests;
- [`adapter/src/test/`](../../a12-rulekit/adapter/src/test/) — kernel-executing laws and differentials;
- [`corpus/`](../../a12-rulekit/corpus/) and catalog semantics facets — retained reusable model/case families where present.

An a12-dmkits interpreter agreement is triangulation. A maintained adapter test that executes the kernel is a Kernel lock. Neither is a project-local retained observation; [`EVIDENCE.md`](EVIDENCE.md) owns that stronger replay boundary.

## Maintenance rule

Edit the source shard when its provenance or drill route changes; change this hub only for navigation. [Documentation discipline](DOC-DISCIPLINE.md) owns the update boundaries.

- [Selected Boolean, Confirm and DateRange comparisons](sources/inbound-group-operand-batches.md#src-selected-typed-comparisons): static admission, comparison spelling, phase observations and first-filled prefix behavior.
- [Selected overlap streams](sources/date-range-construction.md#src-selected-overlap-streams): both-arm admission, selected scalar/list roles and reached-versus-bypassed poison.

<a id="src-json-row-normalization"></a>
- [Document JSON row normalization](sources/evaluation-and-application-routes.md#src-json-row-normalization): kernel 30.8.1's non-object removal and dense surviving coordinates, superseded on 31.1.1 by the whole-document refusal; nested parent scope and the separate V1 placement route.

<a id="src-non-number-direct-alternatives"></a>
- [Direct Boolean, Confirm and DateRange alternative matrix](sources/computation-placement-and-constant-probes.md#src-non-number-direct-alternatives)
