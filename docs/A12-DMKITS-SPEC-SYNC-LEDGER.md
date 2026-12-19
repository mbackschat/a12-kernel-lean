# a12-dmkits specification synchronization ledger

This is the live outbound reconciliation queue for changes to the project-owned language-neutral semantics under [`../spec/`](../spec/). It owns open `SPEC-` corrections and `EXP-` observation requests without becoming a second semantic specification. Terminal receipts leave this queue after their useful live facts are preserved in the canonical spec, source or gap owner.

The terminal receipts retired on 2026-10-10 remain in [the ledger at `e2bc04e5`](https://github.com/mbackschat/a12-kernel-lean/blob/e2bc04e5cefbcce7b380a1c8f0687b5c2cd4a730/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md), the accepted receipts retired on 2026-10-28 remain in [the ledger at `0a56df16`](https://github.com/mbackschat/a12-kernel-lean/blob/0a56df1698fe9a9f2d64bad3c9ed22a728c9121c/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md), the answered, rejected and superseded receipts retired later that day remain in [the ledger at `5868c3d2`](https://github.com/mbackschat/a12-kernel-lean/blob/5868c3d270f6b4c87c5a8f98ba51d07adcbd0a7c/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md), the accepted receipts `SPEC-2026-10-28-01` to `SPEC-2026-10-30-10` retired on 2026-10-31 remain in [the ledger at `1f755d54`](https://github.com/mbackschat/a12-kernel-lean/blob/1f755d54874701c9056ef7be93a6ba6005779ad5/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md), and the accepted receipts `SPEC-2026-10-31-01` to `SPEC-2026-11-09-01` retired on 2026-11-10 remain in [the ledger at `1acebbaf`](https://github.com/mbackschat/a12-kernel-lean/blob/1acebbaf8dc9cccc8c19f1d061292a3f9bc43e97/docs/A12-DMKITS-SPEC-SYNC-LEDGER.md), all under their stable entry anchors. Earlier deleted receipts remain in [the historical ledger](https://github.com/mbackschat/a12-kernel-lean/blob/a050f1506bedaab7078d4121ad2b3378c2a43052/docs/archived/A12-DMKITS-SPEC-SYNC-LEDGER-THROUGH-2026-08-28.md) and [the accepted receipts through 2026-09-24](https://github.com/mbackschat/a12-kernel-lean/blob/a050f1506bedaab7078d4121ad2b3378c2a43052/docs/archived/A12-DMKITS-SPEC-SYNC-LEDGER-ACCEPTED-THROUGH-2026-09-24.md) at `a050f150`. Recover any exact receipt with `git show <revision>:<path>` and find its stable ID; retired IDs are never reused.

## Ledger contract

Every commit that corrects, narrows, or extends kernel behavior in `spec/` and still needs a12-dmkits reconciliation must add or update an entry here in the same change. The spec clause owns the complete semantic account; an entry links to that clause and records only the transport facts needed by a12-dmkits.

An inbound correction whose exact source revision is already committed and reviewed in a12-dmkits does not create a new outbound entry. Record that revision and its evidence route in [`SOURCES.md`](SOURCES.md). If the inbound result answers an existing `pending` or `handed-off` entry, update that same entry instead.

Pure spelling, formatting, link, and non-semantic navigation edits do not enter the ledger. One entry may group several clauses only when they express one coherent behavioral correction with one upstream acceptance decision.

Each entry has a stable `SPEC-YYYY-MM-DD-NN` or `EXP-YYYY-MM-DD-NN` ID that is unique across the live queue and its retired Git history. IDs are never reused. An entry records its exact status, canonical clause or experiment question, concise delta, evidence basis and kernel version, expected reconciliation surfaces, acceptance condition, local introducing revision, and reviewed a12-dmkits revision and disposition when terminal. A later correction creates a new entry with `Supersedes`; it never rewrites a terminal receipt.

Statuses are exactly `pending`, `handed-off`, `accepted`, `answered`, `resolved`, `rejected`, or `superseded`. `accepted` requires review of an exact a12-dmkits revision against the entry's acceptance condition. `resolved` is only for an `EXP-` closed locally without an upstream observation. **`answered` is for an entry the peer engaged whose outcome is neither acceptance nor refutation**, and it exists because four entries reached exactly that state and the six-status list could not express any of them: an `EXP-` closed *by* an upstream observation rather than locally, and a `SPEC-` where the peer could not corroborate in the way its own acceptance condition anticipated, or found reconciliation unnecessary, or stated a free choice not to carry it. An `answered` entry owes nothing in either direction and carries a `disposition` or `answered` row saying which of those it was; do not relabel one as `accepted`, which asserts an acceptance review that never happened. An inconclusive handback remains `handed-off`. Contrary kernel evidence prevents acceptance and requires the local semantic account to be corrected before the entry is rejected or superseded.

Pending entries reach a12-dmkits as [the routing rules](#entry-kinds-and-routing) state. Treat the entire `../a12-rulekit/` checkout as read-only. Reconciliation here means inspecting an exact committed a12-dmkits revision and recording the reviewed outcome in the existing entry. Do not create a second feedback ledger. A `dmtool-release` instrument defect goes to a12-dmkits as a message or a dated feedback note in the user's `~/Downloads` folder, as [instrument feedback](TESTING-KERNEL-PROBES.md#structured-dmtool-probes-and-feedback) defines; neither belongs in this ledger.

The introducing revision cannot name itself inside the same commit. Until handoff, `introducing commit` means the first commit containing the stable entry ID; resolve it with:

```sh
git log --reverse -S 'SPEC-YYYY-MM-DD-NN' --format='%H' -- docs/A12-DMKITS-SPEC-SYNC-LEDGER.md | head -n 1
```

An exact a12-dmkits revision must resolve when its handback is reviewed. If later upstream history rewriting makes it unreachable, retain the historical citation, do not invent a replacement mapping, and re-discharge any reused claim against the maintained owner at the then-current reviewed revision. The measured boundary and claim limit are the older receipt file's `#receipt-continuity` section at that revision.

## Entry kinds and routing

- **`SPEC-…`** records a locally originated semantic correction that still needs a12-dmkits reconciliation. A locally measured static-legality finding is a `SPEC-`, not an experiment request.
- **`EXP-…`** requests one specific kernel-runtime observation only after the available local source, static-check, retained-evidence, and runtime-probe routes have been checked and shown unable to settle it. State the exact input, competing accounts, prediction under each account, negative result, and route limit. If no input distinguishes the accounts, the entry is not ready.
- **A pending entry reaches a12-dmkits through the user, or through an owner-authorized message that points at it** on a [peer route](TESTING-PEER-COORDINATION.md#peer-session-coordination). Prepare the stable ID and its checkpoint anchor in the same change. Never send an entry without that authorization; reconcile the exact committed handback when it arrives, following [the repository authority](../CLAUDE.md#%EF%B8%8F-hard-rule--request-a12-dmkits-improvements-upstream-never-patch-a-copied-harness).
- **The routing test is one question: is kernel behavior in question, or only this project's ability to observe it?** A `dmtool-release` command, schema, diagnostic, exit, or artifact defect is instrument feedback rather than kernel semantics: it goes to a12-dmkits as a message or, when no message route is available, as a dated feedback note in the user's `~/Downloads` folder per [instrument feedback](TESTING-KERNEL-PROBES.md#structured-dmtool-probes-and-feedback), and **never to this ledger**, because a note has no acceptance condition or reviewed-revision receipt. A missing tool capability that blocks a measurement is such a note, while the semantic question it blocks is an entry. A cross-project capability or retirement request follows the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule).

[`SOURCES.md`](SOURCES.md#engine-routing-rule--pick-the-layer-by-the-question-not-by-habit) owns the current observation-route inventory and [`TESTING.md`](TESTING.md#the-kernel-runtime-probe-route) owns its method. Every claim leaving this repository must also satisfy the discharge rule in [`../CLAUDE.md`](../CLAUDE.md#%EF%B8%8F-hard-rule--discharge-a-claim-before-stating-it-or-flag-it-and-surface-it).

## Current queue

<a id="spec-2026-12-16-01"></a>
### SPEC-2026-12-16-01 — Under a partial call a rule iterating any level is gated at repetition 1 of every error-path level it does not iterate, a keyed level included, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/10 §5.2](../spec/10-validation-and-polarity.md#52-which-rules-run-and-where) item 4, with the implementation note and checklist line that restate it.
- `delta`: Corrects "levels below the bound ones are ignored", which holds only for a rule that iterates nothing. A rule with at least one iterated level needs the compressed error-field selector to hold a wildcard or `1` at each level only a star, a key or a group operand reaches; the row a key selects never enters the gate.
- `basis`: Kernel 31.3.1, the [unread-level checkpoint](sources/fc10b-partial-probes.md#src-partial-unread-error-levels).
- `acceptance`: a12-dmkits' interpreter agrees with the checkpoint's 259 rows, full and partial messages with their pointers.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `84edae52f15445acb1468af5eb2c63d45a7aeabf`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-19: its interpreter agrees with all 259 rows, full and partial, after its correction `4dc630dfa4812ca16e8cd62ba2d1a438af795554` for 18 full and 75 partial calls, by a12-dmkits' differentials over its uncommitted fix, kernel probes from dmtool 0.16.0 and Kernel 31.3.1 at clean baseline `bd935b39556652845878ec83d4d2e360980edd16`, compared with the dynamic Kernel and replayed against the archived observations of both strategies, reported in `a12-dmkits-20261219T204003Z-rthb`, rerun neither after commit nor here; a12-dmkits states in `a12-dmkits-20261219T204558Z-e6hz` that the run's seven runtime files equal those committed, and their recorded hashes match the reviewed revision, which changes no code after the fix; the 40 requests, models and artifacts its scorecard names match this repository's retained bytes.

<a id="spec-2026-12-15-01"></a>
### SPEC-2026-12-15-01 — Under a partial call nested repetition changes no extent predicate: every level an operand reopens is asked at once, below the rule's bound row, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/10 §5.4](../spec/10-validation-and-polarity.md#54-the-extent-of-a-multi-cell-operand)'s nested-levels paragraph, [§5.6](../spec/10-validation-and-polarity.md#56-group-presence-and-group-counts)'s group-count measurement scope, and the measured scopes of §5.2 items 2 and 3 and §5.3's `CurrentRepetition` paragraph.
- `delta`: States, measured, that `NumberOfFilledFields` and `Sum` over two reopened levels decide only under one pattern wildcarding both, and with the outer level bound in the outer rows whose inner level is wildcarded; that concrete rows fold into a group count's own level only, so a count over both levels stays UNKNOWN under every inner row named concretely while a count bound to the outer row, and a count of the outer group, decide; and widens the measured scope of `CurrentRepetition` and of the skipped filtered rule to nested levels, and of the skipped group-target rule to repeatable groups.
- `basis`: Kernel 31.3.1, the [nested rows checkpoint](sources/fc10b-partial-probes.md#src-fc10b-nested-rows).
- `acceptance`: a12-dmkits' interpreter agrees with the checkpoint's 1,006 rows, full and partial messages with their pointers, generated findings included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `84edae52f15445acb1468af5eb2c63d45a7aeabf`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-19: its interpreter agrees with all 1,006 rows, full and partial, generated findings included, unchanged by the correction, by a12-dmkits' differentials over its uncommitted fix, kernel probes from dmtool 0.16.0 and Kernel 31.3.1 at clean baseline `bd935b39556652845878ec83d4d2e360980edd16`, compared with the dynamic Kernel and replayed against the archived observations of both strategies, reported in `a12-dmkits-20261219T204003Z-rthb`, rerun neither after commit nor here; a12-dmkits states in `a12-dmkits-20261219T204558Z-e6hz` that the run's seven runtime files equal those committed, and their recorded hashes match the reviewed revision, which changes no code after the fix; the 40 requests, models and artifacts its scorecard names match this repository's retained bytes. The FC10b `nested rows` request that first carried it was withdrawn the same day; the message asks for no [deferred](DEFERRED.md) partial-validation work.

<a id="spec-2026-12-12-03"></a>
### SPEC-2026-12-12-03 — Under a partial call a computation copying a defaulted empty index key draws no generated finding, and a lone row's defaulted key stays unavailable under a field wildcard, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/03 §B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique)'s partial clause and [spec/10 §5.3](../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set)'s index-default measurement scope.
- `delta`: States, measured, that a computation copying an Enumeration index key with an `sValue` draws no generated finding under a partial call while the key is empty, unavailable or read as empty, whatever its target holds, and checks a filled key's copy where target and key are covered; widens the lone-row default's measured scope to a field wildcard beside the key.
- `basis`: Kernel 31.3.1, the [keyed defaults checkpoint](sources/fc10b-partial-probes.md#src-fc10b-keyed-defaults).
- `acceptance`: a12-dmkits' interpreter agrees with the checkpoint's 125 rows, full and partial messages with their pointers, generated findings included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `0d691cd62849ef06df1ee66c111cd4cb18250c0f`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261212T112810Z-fc10b-keyed-defaults`, pinned at `5597ad4f12ca01c98f93914b7acd7fc880f1e10c`; accepted at `test-data-v85` as [recorded](sources/inbound-test-data-generator.md#src-inbound-2026-12-12e), the interpreter agreeing with the 125 rows after its correction `0a71e51e5c043093a60bb3dc130c4d8256f76344` for four partial rows.

<a id="spec-2026-12-12-02"></a>
### SPEC-2026-12-12-02 — Under a partial call an extent reached through fixed groups keeps its operator's predicate, each fixed segment one more covered path segment, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/10 §5.4](../spec/10-validation-and-polarity.md#54-the-extent-of-a-multi-cell-operand)'s fixed-segment clause and [§5.6](../spec/10-validation-and-polarity.md#56-group-presence-and-group-counts)'s step-1 measurement scope.
- `delta`: States, measured, that an operand whose starred group lies below fixed groups or holds fixed groups takes its operator's predicate with each fixed segment covered by name, wildcard or an enclosing group, for the all-rows, declared-slot, per-slot, ordered-prefix and group-count operators; widens `NumberOfFilledGroups` step 1's measured scope to kernel 31.3.1 over fixed sub-groups one and two levels deep, side by side, and below fixed groups.
- `basis`: Kernel 31.3.1, the [fixed-group extents checkpoint](sources/fc10b-partial-probes.md#src-fc10b-fixed-group-extents).
- `acceptance`: a12-dmkits' interpreter agrees with the checkpoint's 236 rows, full and partial messages with their pointers, generated findings included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `3fdce0f9c6bb4c5311f670352e2f146e714a26b6`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261212T062138Z-fc10b-fixed-group-extents`, pinned at `b4263231c30d5a723bbc9b2d1693c03b0bf534c5`; accepted at `test-data-v84` as [recorded](sources/inbound-test-data-generator.md#src-inbound-2026-12-12d), the interpreter agreeing with the 236 rows without a correction.

<a id="spec-2026-12-12-01"></a>
### SPEC-2026-12-12-01 — Under a partial call a custom field type's verdict, an unregistered type's raise included, belongs to the call exactly where it covers the cell, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/06 A.3](../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation)'s registration-and-lookup clause, with [spec/10 §2](../spec/10-validation-and-polarity.md#2-severity-is-metadata)'s acceptance consequence.
- `delta`: Under `validatePart` a filled cell of an unregistered type fails the call exactly where the relevant set covers it, by path, wildcard, row or enclosing group, and the call answers normally where it does not; a registered type's pattern and length rejections, a computation's custom target and a custom operand show only at a covered cell, in a non-repeatable root and in a repeatable group below it. It answers this repository's `EXP-2026-12-12-01`, which a12-dmkits' probe at `1ec8986b8dd5d1972219817176a8609771ee2404` made observable.
- `basis`: Kernel 31.3.1, the [custom types checkpoint](sources/fc10b-partial-probes.md#src-fc10b-custom-types).
- `acceptance`: a12-dmkits' interpreter agrees with the checkpoint's 118 rows: full and partial messages with their pointers, generated findings, and the raises, a covered filled unregistered cell failing the partial call and an uncovered one not.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `3d48e1af613146023a344f871d9190420ab65650`, the `test-data-v83` landing, its interpreter at `bfb29f10398ed98a3e717d26ad807334c7b1a844`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261212T041020Z-fc10b-custom-types`, pinned at `edc368b02b9c54830c6f131e7786368a4eb32859`; accepted on 2026-12-12 with [the `test-data-v83` landing](sources/inbound-test-data-generator.md#src-inbound-2026-12-12c), whose interpreter agrees with the checkpoint's 118 rows, the raises included, against both Kernel strategies with no correction.

<a id="spec-2026-12-11-07"></a>
### SPEC-2026-12-11-07 — Under a partial call a computation aggregating a repeatable group reads each extent as an authored rule does, and a filtered operand skips its generated rule, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/09 §1](../spec/09-computations.md#1-the-ground-rules)'s generated-rule clause.
- `delta`: Widens the measured partial account of a computation's generated rule to Number targets in the root aggregating a repeatable group directly below it by `SumOfProducts`, `NumberOfFilledFields`, `NumberOfFilledGroups`, `FirstFilledValue` and `SumOfTerms`, each under the operator's own extent predicate; states that a computation whose operand holds `Having` generates a filtered rule, skipped under every partial call while full validation checks it.
- `basis`: Kernel 31.3.1 at a12-dmkits `647a90677f15a4e1cb8bf427bb5f31c30e106f13`, the [computed aggregates checkpoint](sources/fc10b-partial-probes.md#src-fc10b-computed-aggregates).
- `acceptance`: a12-dmkits' interpreter agrees with the checkpoint's 575 rows, full and partial messages with their pointers, generated findings included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `676651d6c01a45c6b76c4b72d254c5c28b5395fc`, the `test-data-v82` landing, its interpreter at `bfb29f10398ed98a3e717d26ad807334c7b1a844`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261211T221100Z-fc10b-computed-aggregates`, pinned at `5e8703399688e49b75cb577b80988b0432a7e3b2`; accepted on 2026-12-12 with [the `test-data-v82` landing](sources/inbound-test-data-generator.md#src-inbound-2026-12-12b), whose interpreter agrees with the checkpoint's 575 rows against both Kernel strategies with no correction.

<a id="spec-2026-12-11-06"></a>
### SPEC-2026-12-11-06 — Under a partial call a computation writing below fixed groups or reading group presence or another root is decided as its generated rule, and two computations of one target keep a generated rule each, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/09 §1](../spec/09-computations.md#1-the-ground-rules)'s generated-rule clause and [§5.3](../spec/09-computations.md#53-selection-across-alternatives-and-declarations)'s table clause.
- `delta`: Widens the measured partial account of a computation's generated rule to Number targets one and two fixed levels below the root and in a fixed group of a row, `GroupFilled` of a fixed group, of the own root, of a second root and of its fixed group, and a second root's fields; adds that two computations writing one target keep one generated rule each under their own code, in either declaration order, while the computed value still follows the first-selected table.
- `basis`: Kernel 31.3.1 at a12-dmkits `647a90677f15a4e1cb8bf427bb5f31c30e106f13`, the [computed reach checkpoint](sources/fc10b-partial-probes.md#src-fc10b-computed-reach).
- `acceptance`: a12-dmkits' interpreter agrees with the checkpoint's 295 rows, full and partial messages with their pointers, generated findings included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `d529da5b96878fb46a84f7636fcd4e5c54cccf26`, the `test-data-v81` landing, its interpreter at `2452b0a2f9cea35f230b2473bf3a8dab5665c4d6`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261211T213000Z-fc10b-computed-reach`, pinned at `253e176f10cbc6ef92a452b65d434fbcf3eeb482`; accepted on 2026-12-12 with [the `test-data-v81` landing](sources/inbound-test-data-generator.md#src-inbound-2026-12-12), whose interpreter agrees with the checkpoint's 295 rows against both Kernel strategies with no correction.

<a id="spec-2026-12-11-05"></a>
### SPEC-2026-12-11-05 — A `SumOfProducts` key on one side draws `MVK_INVALID_PARAMS_FOR_OP` only on a root group's index, and an unbound indexed level draws the index class, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/07 §3.8](../spec/07-repetition-and-iteration.md#38-sumofproducts)'s admission paragraph, its table row and its one-key bullet.
- `delta`: Adds `MVK_INVALID_PARAMS_FOR_OP` for a pair keyed on one side when the key selects a root group's row, fixed or repeatable, from either side, on a rule and a computation, while keys on both sides are admitted; adds that the same one-key pair below a nested group's index is admitted when the declaring group binds the unkeyed operand's rows, the keyed operand reading the selected row's list and the unkeyed one the caller's own, paired by position, an unpaired entry adding nothing and a missed key reading an empty list; and states that an unbound level the pair reads draws the walk's class, `MVK_ERROR_FIELD_NO_INDEX` for an indexed level read from a second root, where the clause named only the missing star.
- `basis`: Kernel 31.3.1 at a12-dmkits `647a90677f15a4e1cb8bf427bb5f31c30e106f13`, the [product root-index key checkpoint](sources/static-admission-and-class-probes.md#src-product-root-index-key): the peer's twelve stored models re-measured and 48 further ones; the [nested mixed-key checkpoint](sources/static-admission-and-class-probes.md#src-product-nested-mixed-key): the peer's runtime layout re-measured with ragged lists and a missed key, 60 rows.
- `acceptance`: a12-dmkits' KF285 and `MVK_INVALID_PARAMS_FOR_OP` reachability rows agree with the checkpoint's 60 rows, the admitted nested one-key pair included, and the interpreter's values agree with the nested checkpoint's 60 rows, or record per row why their account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `dc54f243a158a9ac32a4ebe4f52d4508b3d222f6` for the static half; for the runtime half the interpreter at `2452b0a2f9cea35f230b2473bf3a8dab5665c4d6`, built from clean `647a90677f15a4e1cb8bf427bb5f31c30e106f13`.
- `disposition`: accepted on 2026-12-12. Static half: at `dc54f243` a12-dmkits' KF285 table and `SumOfProductsOperandIndexLawsTest` agree with the 60 static rows, six layouts, five spellings and both carriers, `MVK_INVALID_PARAMS_FOR_OP` now kernel-delegated (`a12-dmkits-agent-20261212T010801Z-kf285-admission-reconciled`). Runtime half: the interpreter's full and partial messages on all 60 nested rows, by code, field, severity and type, equal both captured Kernel strategies, checked here against the capture with no difference (`a12-dmkits-agent-20261212T012340Z-kf285-runtime-comparison`, evidence archive SHA-256 `8c2295a4ab62571e710a8b4fcdbe1d3b8278ea907eb0cc473f86d7ebb4ad5e04`, kept as no file here).

<a id="spec-2026-12-11-04"></a>
### SPEC-2026-12-11-04 — Under a partial call a single-cell computation of any target kind is decided where its target and every cell its holding alternatives read are covered, and a Date Range comparison reads its operands as a scalar comparison does, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/09 §1](../spec/09-computations.md)'s generated-rule clause and [spec/10 §5.3](../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set)'s Date Range comparison clause.
- `delta`: Widens the measured partial account of a computation's generated rule from Number `+`, `Sum` and preconditions to Date, String, Enumeration and Date Range targets, date functions, extractors and arithmetic, constants and `Today` decided by the target alone, overlapping alternatives each decided over its own cells, a common precondition, and an operand in a fixed group of the target's row; adds that a Date Range stored equality, endpoint bound or endpoint pair is decided only where every range it reads is covered.
- `basis`: Kernel 31.3.1 at a12-dmkits `9c7a4f39`, the [computed scalar checkpoint](sources/fc10b-partial-probes.md#src-fc10b-computed-scalar).
- `acceptance`: a12-dmkits' interpreter agrees with the checkpoint's 306 rows, full and partial messages with their pointers, generated findings included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `647a90677f15a4e1cb8bf427bb5f31c30e106f13`, the `test-data-v80` landing, its interpreter at `2452b0a2f9cea35f230b2473bf3a8dab5665c4d6`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261211T151237Z-fc10b-computed-scalar`, pinned at `df390a42167ae9245392b12d84b4c5797b431628`; accepted on 2026-12-11 with [the `test-data-v80` landing](sources/inbound-test-data-generator.md#src-inbound-2026-12-11e), whose interpreter agrees with the checkpoint's 306 rows against both Kernel strategies with no correction.

<a id="spec-2026-12-11-03"></a>
### SPEC-2026-12-11-03 — Under a partial call a temporal key decides as a String key does, and the temporal extractors decide where their keyed read does, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/10 §5.5](../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row)'s scalar keyed read row.
- `delta`: Adds that under a partial call a root key field of another temporal format or kind than the index decides as a String key does, a key whose text no index cell can store reading as a miss on every document, that two temporal nominations side by side decide each at its own segment, and that `DateFromDateTime` of a keyed DateTime and `StartOfDateRange` of a keyed Date Range decide on a match where the keyed read does.
- `basis`: Kernel 31.3.1 at a12-dmkits `c652eeaf`, the [keyed temporal checkpoint](sources/fc10b-partial-probes.md#src-fc10b-keyed-temporal).
- `acceptance`: a12-dmkits' interpreter agrees with the checkpoint's 481 rows, full and partial messages with their pointers, generated findings included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `9c7a4f39f0e495c0eddbf9f15289ce832ca39d42`, the `test-data-v79` landing, its interpreter at `2452b0a2f9cea35f230b2473bf3a8dab5665c4d6`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261211T105325Z-fc10b-keyed-temporal`, pinned at `09914c2a13ebff454616476a51fe127552595c8a`; accepted on 2026-12-11 with [the `test-data-v79` landing](sources/inbound-test-data-generator.md#src-inbound-2026-12-11d), whose gate 3 reports the interpreter agreeing with the checkpoint's 481 rows against both Kernel strategies with no correction.

<a id="spec-2026-12-11-02"></a>
### SPEC-2026-12-11-02 — On a no-match a keyed read of an error field in a fixed group or a non-repeatable root reports at that group's unresolved instance, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/08 §4.3](../spec/08-paths-and-references.md#43-selected-references-in-validation-messages), the single-instance bullet, and [spec/10 §5.5](../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row)'s scalar keyed read row.
- `delta`: Extends the reanchoring account to a single instance: where every selection of the error field reads the field itself, a no-match writes `-5` at the fixed group or root and `[1]` at every other nonrepeatable level, as `/P[1]/N[-5]/X`, a match keeping the plain address, under full and partial validation; the keyed presence of the group holding the error field keeps the plain address, and a mixture of the two, or an unkeyed read of the error field beside its keyed read, is unmeasured. Adds to spec/10 that a keyed read in a rule declared in a fixed group of the nomination's chain reporting on a root field or a field of that group, in a rule declared in the nominated group reporting on a root field, in a rule declared in a fixed sibling of a repeatable keyed group, or in the root, reporting on a field of the keyed group only the keyed read names, and in a root rule reporting on a fixed nominated group's field it reads unkeyed beside a keyed read of another of its fields, decide under a partial call as a root rule's read does.
- `basis`: Kernel 31.3.1 at a12-dmkits `e6e8b3cc`, the [keyed placements upward checkpoint](sources/fc10b-partial-probes.md#src-fc10b-keyed-placements-upward) and, for `PChainA` and `PRootFix`, the [first keyed placements checkpoint](sources/fc10b-partial-probes.md#src-fc10b-keyed-placements-forcing) at a12-dmkits `01a980ce`; the retained `NIn`, `NKey` and `KSel` full-validation pointers.
- `acceptance`: a12-dmkits' interpreter agrees with the upward checkpoint's 325 rows and the first checkpoint's `PChainA` and `PRootFix` rows, full and partial messages with their pointers, generated findings included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `c652eeaf849053e64b0e50add9d021b9a5ad1368`, the `test-data-v78` landing, its interpreter at `2452b0a2f9cea35f230b2473bf3a8dab5665c4d6`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261211T054753Z-fc10b-keyed-placements`, pinned at `c3756a5d0f65680491aade0efeb3ad47c945c31d`; accepted on 2026-12-11 with [the `test-data-v78` landing](sources/inbound-test-data-generator.md#src-inbound-2026-12-11c), whose gate 3 reports the interpreter agreeing with both checkpoints' 494 rows, pointers and generated findings included, with no correction.

<a id="spec-2026-12-11-01"></a>
### SPEC-2026-12-11-01 — A rule declared in the root reporting on a fixed nominated group may read a keyed field of it, fires once at the group in full validation and stays silent under a partial call, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/07 §1.4](../spec/07-repetition-and-iteration.md#14-the-reference-set), the keyed field presence bullet, and [spec/10 §5.2](../spec/10-validation-and-polarity.md#52-which-rules-run-and-where) item 3.
- `delta`: Narrows "other leaves over a group target are unmeasured": a keyed field's presence beside the target's own presence is admitted reporting from the root on a fixed group directly below it that nominates the key, and fires once at the bare group, a `VALUE_ERROR` on a filled match and an `OMISSION_ERROR` listing the selected fields on a miss or an empty target, silent where an empty index cell compromises the column. Extends item 3's measured scope to that root-declared rule, silent under every partial set measured, the group's wildcard and concrete spelling included, while the group's generated `mandatoryField` still fires.
- `basis`: Kernel 31.3.1 at a12-dmkits `01a980ced`, the [keyed placements checkpoint](sources/fc10b-partial-probes.md#src-fc10b-keyed-placements-forcing)'s `PRootFixG`.
- `acceptance`: a12-dmkits' interpreter agrees with `PRootFixG`'s 20 rows, full and partial messages, generated findings included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `c652eeaf849053e64b0e50add9d021b9a5ad1368`, the `test-data-v78` landing, its interpreter at `2452b0a2f9cea35f230b2473bf3a8dab5665c4d6`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261211T054753Z-fc10b-keyed-placements`, pinned at `c3756a5d0f65680491aade0efeb3ad47c945c31d`; accepted on 2026-12-11 with [the `test-data-v78` landing](sources/inbound-test-data-generator.md#src-inbound-2026-12-11c), whose gate 3 reports the interpreter agreeing with both checkpoints' 494 rows, pointers and generated findings included, with no correction.

<a id="spec-2026-12-10-01"></a>
### SPEC-2026-12-10-01 — A partial call decides a keyed no-match only under a wildcard at the keyed group's own segment, fixed group and non-repeatable root included, and not for a root's own group presence under any measured set, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/10 §5.5](../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row), its no-match and matched-key bullets and the scalar keyed read row, and [spec/03 B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), the partial-call paragraph.
- `delta`: Narrows the no-match rule: the selected level is the keyed group's own path segment even where the group is fixed or the non-repeatable root, so a concrete coordinate there leaves a no-match UNKNOWN, while an enclosing repeatable row may stay concrete; this also holds for a fixed group directly below the root, a placement `test-data-v69` already admits. Adds that a non-repeatable root's own keyed group presence stays UNKNOWN on a no-match under every measured set, and extends the partial keyed account to a root nominating its own key, a nested pair's repeatable side on a match and a fixed nomination read from its own repeatable row. Extends the partial `mandatoryField` account to a root's own nomination and to fixed nominations inside a repeatable row, judged per row, the separation across rows **unverified**.
- `basis`: Kernel 31.3.1 at a12-dmkits `200c97b44` and `3e3ed5860`, the [keyed-nomination checkpoint](sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing)'s forcing and wildcard captures.
- `acceptance`: a12-dmkits' interpreter agrees with both captures' rows, partial calls read with the captures' `relevant` entries verbatim and generated findings included, under FC10b `keyed nominations`, whose gate 3 covers both captures.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `01a980ced067499c6d2145d95063c387b0079cba`, the `test-data-v76` landing, its interpreter at `2452b0a2f9cea35f230b2473bf3a8dab5665c4d6`.
- `disposition`: handed off in `a12-kernel-lean-agent-20261210T224730Z-fc10b-keyed-nominations`, re-pinned at `f26e3f8a1bd1e494b3290663c477c6cc9eff7706`; accepted on 2026-12-11 with [the `test-data-v76` landing](sources/inbound-test-data-generator.md#src-inbound-2026-12-11), whose gate 3 reports the interpreter agreeing with both captures' 200 rows, generated findings included.

<a id="spec-2026-12-09-01"></a>
### SPEC-2026-12-09-01 — A partial call decides keyed reads alike over every key kind and placement, leaves a miss beside a covered malformed key undecided, and reads a fixed nomination's content over covered cells, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/10 §5.5](../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row), the scalar keyed read row, and [spec/03 B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), the partial-call paragraph.
- `delta`: Removes the limit that left the index column's formal availability unmeasured: a no-match is not decided while a covered key in the column is malformed. Extends the partial keyed account to every key kind, a path-spelled nomination, a group below a fixed one and two nominations, each read decided alone, re-measuring the fixed group and the repeatable root over String keys. Adds that a partial call fires a non-repeatable nomination's `mandatoryField` only where it covers the key and the group's content, reading the content over covered cells only.
- `basis`: Kernel 31.3.1 at a12-dmkits `7baefc21b`, the [kinds forcing](sources/fc10b-partial-probes.md#src-fc10b-kinds-forcing) and [generated-check](sources/fc10b-partial-probes.md#src-fc10b-kinds-checks) captures.
- `acceptance`: a12-dmkits' interpreter agrees with both captures' rows, generated findings included, under the request that admits these keyed reads in a partial call.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `08e3323dd1d528d7ca8934e56593530e8b2d5009`, its interpreter correction, landed at `fd41c3f2f732805e219a50208356f83e1d583b23`.
- `disposition`: accepted on 2026-12-09: the [FC10b `kinds` handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-09e) reports the interpreter agreeing on all 901 rows of both captures, generated findings included, after its correction left a miss undecided where the call does not cover the nomination; not re-run here.

<a id="spec-2026-12-08-01"></a>
### SPEC-2026-12-08-01 — An era-crossing day or month shift into a Date target renders its year of era and fails the call on a common-year 29 February, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/05 §2.7](../spec/05-dates-and-time.md#27-calendar-basis), the closing measurement paragraph of the year-0 bullets.
- `delta`: Removes the limit that left an era-crossing `AddDays` and `AddMonths` unmeasured. Both store a landing at year −2000 as its year of era, as `AddYears` does, and a landing on 29 February of year 0 or below draws two findings at the target and fails the whole compute call.
- `basis`: Kernel 31.3.1 at a12-dmkits `6ab9b1373`, the [Q3 M1 capture](sources/fc1b-computation-table-probes.md#src-q3-m1-capture), models `QShiftEra`, `QShiftMonths` and `QShiftYears`.
- `acceptance`: a12-dmkits' interpreter agrees with those models' rows, a failing row failing as a whole call, under the request that admits a Date target computed through a negative or non-constant shift in Q3.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `042cdf8c1d3b73915ebfabb6ca707bfadd956efc`.
- `disposition`: accepted on 2026-12-08: the [batch Q3 M1 handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-08h) reports the interpreter agreeing on all 491 rows of the Q3 M1 capture, the twelve whole-call failures included; not re-run here.

<a id="spec-2026-12-05-01"></a>
### SPEC-2026-12-05-01 — A faulting stored month faults only the readers that complete it, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/05](../spec/05-dates-and-time.md#where-a-yearless-value-gets-its-year), the paragraph on which readers complete a cell, after the paragraph on such a cell staying admitted and filled.
- `delta`: Narrows [SPEC-2026-11-14-06](#spec-2026-11-14-06)'s completion fault to the readers that complete the cell. `FieldValuesNotUnique` and `RepetitionNotUnique` compare a faulting `MM` Date's stored text and never fault. `MinValue`, `MaxValue` and `NumberOfDifferentValues` complete every cell, and `FirstFilledValue` only its result. A `Having` comparison faults at a faulting row, while `Having` presence and a filtered count read the cell as filled.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [stored yearless readers checkpoint](sources/kernel-31-calibration-probes.md#src-fc2c-stored-yearless-readers), models `SY_z`, `SY_big` and `SY_top` beside the control `SY_ctl`.
- `acceptance`: a12-dmkits' interpreter agrees with the capture's rows, or records per row why its account differs, under the request that admits `baseYear.storedYearless`; until then that refusal stands and this entry gates no Q2 answer.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `af189eb246c49016a4211e05ad2c1451902e4ac7`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: after its own review its interpreter agrees with all 19 `SY` rows, compared with the dynamic Kernel, and the Kernel replay agreed with the capture on both strategies; the `storedYearless` refusal stands, by a12-dmkits' run at that revision, reported in `a12-dmkits-20261218T135814Z-lzta` and not rerun here.

<a id="spec-2026-12-04-05"></a>
### SPEC-2026-12-04-05 — A fixed nomination at a declared slot without a row reads a clean no-match, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/08 §4](../spec/08-paths-and-references.md#4-rows-are-addressed-by-semantic-key-never-by-position-), the paragraph on a key over a root or fixed-group index.
- `delta`: Extends the single-instance selection to a declared slot the document does not hold: a rule walking it reads the fixed group's empty column there, so a keyed read is a clean no-match at that slot.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [fixed-siblings checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-fixed-siblings), models `KFsRead` and `KFsReadB`.
- `acceptance`: a12-dmkits' interpreter agrees with the capture's rows, under the [fixed-siblings request](MODEL-ANALYSIS-CONTRACT.md#fc3c-fixed-siblings).
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `608badda0331b4ffe71357acc18596f456d93260`, its batch C member, landed at `6fa7f03b2369c35cf4f386590027eaf6df085f3a`.
- `disposition`: accepted on 2026-12-07: the [batch C handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07c) reports the interpreter agreeing on the member's captures; not re-run here.

<a id="spec-2026-12-04-04"></a>
### SPEC-2026-12-04-04 — A root's keyed group presence ignores its index column's compromise, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/08 §4.2](../spec/08-paths-and-references.md#42-per-lookup-validation-vs-per-column-compute) and the validation-read table of §4.1.
- `delta`: Narrows the compromised no-match's UNKNOWN: a root's keyed group presence decides on whether some instance carries the key, a duplicated key holding and any other key not, while keyed field reads of the root and every keyed read below a root keep it.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [keyed-beside checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-keyed-beside), models `KRr2`, `KRb2` and `KSf3`.
- `acceptance`: a12-dmkits' interpreter agrees with the capture's rows, under the [keyed-beside request](MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-beside).
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `43ee9a549fe5c2b9abf78e0919a5d511b7c22c7b`, its batch C member, landed at `6fa7f03b2369c35cf4f386590027eaf6df085f3a`.
- `disposition`: accepted on 2026-12-07: the [batch C handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07c) reports the interpreter agreeing on the member's captures; not re-run here.

<a id="spec-2026-12-04-03"></a>
### SPEC-2026-12-04-03 — A computation beside an index nomination reads the key as any field at every admitted placement, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/03 §B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique)'s placement paragraph.
- `delta`: Adds that a computation beside a nomination at each FC3c and FC4b placement reads the key in full validation and in the compute call as §B.4 and spec/09 state: a stored computed value in the nominating group is validation content, a stored copy of an empty key draws no generated finding, and a repeatable row's empty or duplicated key draws its finding in the compute call and clears the row's copy.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [computations-beside checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-beside-computations) and its [controls](sources/fc3c-index-key-probes.md#src-fc3c-beside-computation-controls).
- `acceptance`: a12-dmkits' interpreter agrees with both captures' rows, under the [computations-beside request](MODEL-ANALYSIS-CONTRACT.md#fc3c-beside-computations).
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `64299c43c48a4128bea1ea4994bfd665d51605a8`, its batch C member, landed at `6fa7f03b2369c35cf4f386590027eaf6df085f3a`.
- `disposition`: accepted on 2026-12-07: the [batch C handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07c) reports the interpreter agreeing on the member's captures; not re-run here.

<a id="spec-2026-12-04-02"></a>
### SPEC-2026-12-04-02 — An untypeable index default is staged as written, `FieldValueAsNumber` raises on it, and a trimmed `sValue` holding a line break draws the line-break class, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/01](../spec/01-data-model.md#enumeration-declarations)'s S-value law, [spec/03 §B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique)'s staged-default readers and [spec/04](../spec/04-numbers-and-decimals.md)'s `FieldValueAsNumber` runtime.
- `delta`: Adds that an `sValue` still holding a CR or LF once trimmed draws the codeless line-break class instead of `MVK_S_VALUE_INVALID`, that a default no document can type is staged as written, reads filled and unequal to every value and is copied unchanged by a computation, and that `FieldValueAsNumber` parses its token as written, so reaching a staged ` 1` raises and a validation rule comparing it fires with no references, `== 1` and `== 2` alike; corrected on 2026-12-07 from an earlier trim-to-1 reading the first capture could not separate.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [untypeable-default checkpoint](sources/fc3b-index-default-probes.md#src-fc3d-untypeable-default), and at `eb90df0d`, the [conversion checkpoint](sources/fc3b-index-default-probes.md#src-fc3d-number-conversion).
- `acceptance`: a12-dmkits' interpreter agrees with both captures' rows and its static gate with their model-check classes, under the [FC3d request](MODEL-ANALYSIS-CONTRACT.md#fc3d-untypeable-defaults).
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `1b0623c97abc2151aa9b78deaf91de5910aa7a3c`, its batch B member, landed at `3ba9722c568799456b68935f0a3e15b3de515aa6`.
- `disposition`: accepted on 2026-12-07: the [batch B handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07b) reports the interpreter agreeing on the member's captures; not re-run here.

<a id="spec-2026-12-04-01"></a>
### SPEC-2026-12-04-01 — `ValueAsDate` reads as its resolved day under month and year shifts and differences and in `DateTime`, and a constructed range compares with a computed one, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/05 §6.3](../spec/05-dates-and-time.md#63-valueasdate)'s Date-operand positions and [§8.4](../spec/05-dates-and-time.md#84-construction-and-equality)'s runtime construction.
- `delta`: Adds that `AddMonths`, `AddYears`, `DifferenceInMonths` and `DifferenceInYears` admit `ValueAsDate` and read its resolved day, `AddMonths` clamping and `AddYears` correcting into a leap February as for any Date, that `DateTime` over it takes the resolved day, that an unfilled source's month and year differences read 0, that `AddHours` and `DifferenceInHours` over it draw `MVK_WRONG_DATE_FORMAT_FOR_OP`, and that `DateRange(S, E)` beside a computed range compares with its stored form, the range's rejected or poisoned attempt aborting the reader.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [FC7d temporal positions](sources/fc1b-computation-table-probes.md#src-fc7d-temporal-positions).
- `acceptance`: a12-dmkits' static gate gives the capture's model-check classes on its 19 one-computation models, and its interpreter agrees with `QTempPos`'s rows, under the [FC7d temporal positions request](MODEL-ANALYSIS-CONTRACT.md#fc7d-temporal-positions).
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `968175dfda55cc79532dda455c3c9739eca89576`, its batch B member, landed at `3ba9722c568799456b68935f0a3e15b3de515aa6`.
- `disposition`: accepted on 2026-12-07: the [batch B handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07b) reports the interpreter agreeing on the member's captures; not re-run here.

<a id="spec-2026-12-02-07"></a>
### SPEC-2026-12-02-07 — Group lists, group counts and side group operands read a keyed join's rows as fixed groups, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/07 §2.4](../spec/07-repetition-and-iteration.md#24-reading-the-joined-row)'s group-presence paragraph.
- `delta`: Adds that `GroupsNotCollectivelyFilled`, `NoGroupFilled`, `NotAllGroupsFilled` and `NumberOfFilledGroups` over the sides follow from the sides' presences at the joined row, the negative lists over both sides alone drawing `MVK_PARALLEL_ITERATION_INVALID`; that a side named in a field list or `NumberOfFilledFields` means its fields at the joined row, its key included; and that a starred operand of a side counts every row of that side, `AllGroupsFilled` over a starred side drawing `MVK_NO_WILDCARDS_G_ALLOWED`. Message references and types of these leaves are unmeasured.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [group-list checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-join-group-lists).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 224 rows, or records why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `d4f1b8ca17149dd72f961b9621acd80e5345e6dc`, batch A's landing, its interpreter comparisons bound at `f944f6506bacfc9e4ccaf4fb565227bc4ef8f5c6`.
- `disposition`: accepted on 2026-12-07: the [batch A handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07) reports the interpreter agreeing on the capture's rows, none corrected; not re-run here.

<a id="spec-2026-12-02-06"></a>
### SPEC-2026-12-02-06 — Group presence and field lists read a keyed join's rows as fixed groups, measured on kernel 31.3.1

- `status`: accepted
- `canonical`: [spec/07 §2.4](../spec/07-repetition-and-iteration.md#24-reading-the-joined-row)'s lead paragraph and its group-presence paragraph.
- `delta`: Adds that `GroupNotFilled` of either side fires exactly where the join leaves that side unmatched, the error side's at its `-5` address, never beside a key-only partner row; and that the field lists over one field of each side follow the fixed-group reading on kernel 31.3.1, `AtLeastOneFieldFilled`, `FieldsNotCollectivelyFilled` and `NotAllFieldsFilled` beside the partner's presence firing at the error side's `-5` address for a key only the partner carries, and `NoFieldFilled` beside the error side's `GroupFilled` firing on key-only rows. Longer lists and starred or group operands are unmeasured.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [list-leaf checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-join-list-leaves).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 542 rows, or records why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `d4f1b8ca17149dd72f961b9621acd80e5345e6dc`, batch A's landing, its interpreter comparisons bound at `f944f6506bacfc9e4ccaf4fb565227bc4ef8f5c6`.
- `disposition`: accepted on 2026-12-07: the [batch A handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07) reports the interpreter agreeing on the capture's rows, none corrected; not re-run here.

<a id="spec-2026-12-02-05"></a>
### SPEC-2026-12-02-05 — A keyed join reads a field outside its pair once per visit

- `status`: accepted
- `canonical`: [spec/07 §2.4](../spec/07-repetition-and-iteration.md#24-reading-the-joined-row)'s lead paragraph.
- `delta`: Adds that a field outside both sides in a non-repeatable group reads its one value at every visit: `FieldFilled` of a root field or a fixed group's field beside a pair, and an equality of the error side's field with a root field or a fixed group's own index key, fire on a matched row exactly when the outside value meets them. Other outside leaves, an outside read on the partner side and an outside field in a repeatable group are unmeasured.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [outside-read checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-join-outside-reads).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 272 rows, or records why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its interpreter agrees with all 272 rows, compared with the dynamic Kernel and replayed against the archived observations of both strategies, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135430Z-9ak9` and not rerun here.

<a id="spec-2026-12-02-04"></a>
### SPEC-2026-12-02-04 — A keyed join pairs alike with a side inside a fixed group and beside an unread further nomination

- `status`: accepted
- `canonical`: [spec/07 §2.1](../spec/07-repetition-and-iteration.md#21-frames)'s transparency sentence.
- `delta`: Adds that with one side or each side inside its own fixed group the join pairs by key as between siblings, and that a third indexed repeatable group or a fixed group nominating its own field beside a sibling pair, unread by the rule, leaves the join unchanged. A further nomination the rule reads and deeper fixed nesting are unmeasured.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [join-shapes checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-join-shapes).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 153 rows, or records why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its interpreter agrees with all 153 rows, compared with the dynamic Kernel and replayed against the archived observations of both strategies, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135430Z-9ak9` and not rerun here.

<a id="spec-2026-12-02-03"></a>
### SPEC-2026-12-02-03 — Two join keys of different temporal kinds pair exactly when their stored texts are equal

- `status`: accepted
- `canonical`: [spec/07 §2.2](../spec/07-repetition-and-iteration.md#22-static-gates)'s runtime sentence and [§3.6](../spec/07-repetition-and-iteration.md#36-value-identity)'s parallel-join-key row.
- `delta`: replaces "two kinds declaring one format … whether such keys match is unmeasured" and the identity table's "two keys of different kinds: unmeasured" by the measured rule: each ordered pair of Date, DateTime, Time and date fragment pairs equal text under one shared format, and under their own distinct formats never pairs, so no account reading the kinds themselves separates these keys.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [join temporal-kinds checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-join-temporal-kinds).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 36 rows, or records why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its interpreter agrees with all 36 rows, compared with the dynamic Kernel and replayed against the archived observations of both strategies, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135430Z-9ak9` and not rerun here.

<a id="spec-2026-12-02-02"></a>
### SPEC-2026-12-02-02 — Enumeration, Boolean, Date, `Length` and value-list leaves read the joined row as a fixed group's, with no other pair leaf

- `status`: accepted
- `canonical`: [spec/07 §2.4](../spec/07-repetition-and-iteration.md#24-reading-the-joined-row)'s measured members and its firing sentence.
- `delta`: adds, as a rule's only leaf across a pair, an Enumeration `==` and `!=`, a Boolean `==`, a Date `<` and `==` and a comparison of the two sides' `Length`s, and value-list membership of a partner field beside the error side's presence test, each admitted and firing as over a fixed group; a `Length` comparison fires on an empty or unmatched partner, reading its `Length` as `0`. The earlier members were measured beside a pair leaf only.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [join other-leaves checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-join-other-leaves).
- `acceptance`: a12-dmkits' static checker admits the capture's seven models, and its interpreter agrees with their 35 rows, or each records why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its Kernel-backed model check admits all seven models, its portable checker raises no finding on them with its usual inconclusive verdict, and its interpreter agrees with all 35 rows, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135430Z-9ak9` and not rerun here.

<a id="spec-2026-12-02-01"></a>
### SPEC-2026-12-02-01 — Two join keys pair exactly when their kinds share a class, in either direction, Confirm and custom keys joining at runtime

- `status`: accepted
- `canonical`: [spec/07 §2.2](../spec/07-repetition-and-iteration.md#22-static-gates)'s key-kind paragraph and its runtime sentence.
- `delta`: replaces the table measured in one direction, its reverses unmeasured, by a class rule measured over all 121 ordered pairs of eleven kinds: String with a String-based custom type, Number, Enumeration, Boolean, Confirm, the four temporal kinds together, and date range; every other pair draws `MVK_ERROR_FIELD_INVALID_INDEX_TYPE` in both directions. Adds that two equal Confirm keys and two equal custom keys join, and that a custom key its type rejects keys no row. a12-dmkits' KERNEL-FINDINGS already reads the pairing as a base-type match; this measures what its rows left to source reading.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [join-kind checkpoint](sources/fc3c-index-key-probes.md#src-fc3c-join-kinds).
- `acceptance`: a12-dmkits' static checker agrees with the capture's `model-check.json` on every `JX` model, and its interpreter with `JKConf`'s and `JKCust`'s rows, or each records why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `d4f1b8ca17149dd72f961b9621acd80e5345e6dc`, batch A's landing, its interpreter comparisons bound at `f944f6506bacfc9e4ccaf4fb565227bc4ef8f5c6`.
- `disposition`: accepted on 2026-12-07: the [batch A handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07) reports the interpreter agreeing on the capture's rows, none corrected; not re-run here.

<a id="spec-2026-12-01-03"></a>
### SPEC-2026-12-01-03 — A repeated group ends its loop at an iteration matching no text, even below its minimum

- `status`: accepted
- `canonical`: [spec/06](../spec/06-strings-and-enumerations.md#pattern-admission-and-execution)'s anchor and lookahead paragraph.
- `delta`: a group repeated with a minimum of two or more whose body can match no text, through `^`, `$` or a lookahead, follows Java's loop on the Kernel's declared-pattern carrier, where spec/06 stated it from JDK 21 alone: an iteration matching no text ends the loop even below its minimum, so `(?:^|a){2}`, `(?:^a?){2}` and `(?:a|(?=b)|b){3}` refuse `a`, `a` and `ab`, which free repetition of the body takes.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [group loop checkpoint](sources/fc8b-pattern-probes.md#src-fc8b-pattern-loops).
- `acceptance`: a12-dmkits' interpreter agrees with every cell of the capture's `PLoop`, or records per cell why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its JVM interpreter agrees with every `PLoop` cell, by a12-dmkits' run at that clean revision with Kernel 31.3.1, reported in `a12-dmkits-20261218T163012Z-0kvc` and not rerun here. Its JavaScript interpreter keeps native `RegExp`; at `da123896f98ac5f7b260c13712fcb87e9c81363c` its interpreter guide's portable-patterns section records the differing forms as outside its guaranteed subset: it differs on 14 `PLoop` cells, where native JavaScript continues a repeated group after an empty iteration below its minimum.

<a id="spec-2026-12-01-02"></a>
### SPEC-2026-12-01-02 — A quantified anchor or lookahead holds as it holds once, and a brace quantifier with no item quantifies the empty string

- `status`: accepted
- `canonical`: [spec/06](../spec/06-strings-and-enumerations.md#pattern-admission-and-execution)'s anchor and lookahead paragraph.
- `delta`: a quantifier over `^`, `$`, `(?=…)` or `(?!…)`, named unmeasured until now, is measured on the Kernel's declared-pattern carrier: with a minimum of one or more the item holds as it holds once, with a zero minimum it constrains nothing, over the measured forms the checkpoint lists; a brace quantifier with no item before it, at the start or after `|`, `(`, a flag switch or another quantifier, quantifies the empty string, so `a{2}{3}` takes `aa` and not six `a`; a model declaring `a{2}*` and three `{` forms opening no valid quantifier draws four `MVK_PATTERN_INVALID`.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [quantified zero-width checkpoint](sources/fc8b-pattern-probes.md#src-fc8b-pattern-quantified).
- `acceptance`: a12-dmkits' interpreter agrees with every cell of the capture's `PQuant` and refuses each `PQuantRefused` pattern, or records per cell why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its JVM interpreter agrees with every `PQuant` cell and refuses each `PQuantRefused` pattern, as the Kernel-backed model check does, by a12-dmkits' run at that clean revision with Kernel 31.3.1, reported in `a12-dmkits-20261218T163012Z-0kvc` and not rerun here. Its JavaScript interpreter also agrees on every `PQuant` cell and refuses each refused spelling at binding.

<a id="spec-2026-12-01-01"></a>
### SPEC-2026-12-01-01 — A pattern's backreferences keep Java's meaning, stale captures where Java keeps them included

- `status`: accepted
- `canonical`: [spec/06](../spec/06-strings-and-enumerations.md#pattern-admission-and-execution)'s backreference paragraph and its qualified reluctance sentence.
- `delta`: `\n` is measured on the Kernel's declared-pattern carrier, where spec/06 named backreferences only as a portability separator: Java's further-digit rule, failure on a group that captured nothing, ASCII-only caseless comparison by the flag at the reference, and a capture made inside a fixed-length repeated group or a successful positive lookahead surviving the backtracking that abandons it; which compiled forms keep such a capture, and that reluctance and alternative order then decide the verdict, are stated from JDK 21 and unmeasured on the Kernel.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [backreference checkpoint](sources/fc8b-pattern-probes.md#src-fc8b-pattern-backreferences).
- `acceptance`: a12-dmkits' interpreter agrees with every cell of the capture's `PBackref` and `PBackrefStale`, or records per cell why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its JVM interpreter agrees with every `PBackref` and `PBackrefStale` cell, by a12-dmkits' run at that clean revision with Kernel 31.3.1, reported in `a12-dmkits-20261218T163012Z-0kvc` and not rerun here. Its JavaScript interpreter keeps native `RegExp`; at `da123896f98ac5f7b260c13712fcb87e9c81363c` its interpreter guide's portable-patterns section records the differing forms as outside its guaranteed subset: it differs on four `PBackref` cells, a case-insensitive backreference, and two `PBackrefStale` cells, a capture Java keeps after backtracking.

<a id="spec-2026-11-30-02"></a>
### SPEC-2026-11-30-02 — A pattern's anchors and lookahead keep Java's meaning anywhere in it

- `status`: accepted
- `canonical`: [spec/06](../spec/06-strings-and-enumerations.md#pattern-admission-and-execution)'s anchor and lookahead paragraph.
- `delta`: `^` and `$` inside a pattern, with and without `m` and `d`, and positive, negative and nested lookahead are measured on the Kernel's declared-pattern carrier, where spec/06 stated only the inert outer anchors; `$` holds before a final terminator and a final CR LF pair, and no anchor holds between a CR and its LF without `d`; a group repeated at least twice that holds one follows Java's loop, stated from JDK 21 and unmeasured on the Kernel.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [assertion checkpoint](sources/fc8b-pattern-probes.md#src-fc8b-pattern-assertions).
- `acceptance`: a12-dmkits' interpreter agrees with every cell of the capture's `PAssert`, or records per cell why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its JVM interpreter agrees with every `PAssert` cell, by a12-dmkits' run at that clean revision with Kernel 31.3.1, reported in `a12-dmkits-20261218T163012Z-0kvc` and not rerun here. Its JavaScript interpreter also agrees on every `PAssert` cell.

<a id="spec-2026-11-30-01"></a>
### SPEC-2026-11-30-01 — A pattern's inline flags keep Java's meaning and scope, and a declared pattern holding a raw CR or LF is refused

- `status`: accepted
- `canonical`: [spec/06](../spec/06-strings-and-enumerations.md#pattern-admission-and-execution)'s inline-flag paragraph and its admission bullet on raw line breaks.
- `delta`: the default-flag classes now yield to an inline flag in the source; `i`, `s`, `d`, `m` and `x` are measured on the Kernel's declared-pattern carrier, including comments ending before NEL, LS or PS, which stay literals; a raw CR or LF in a declared pattern is a codeless model-check refusal, formerly stated nowhere.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [flag checkpoint](sources/fc8b-pattern-probes.md#src-fc8b-pattern-flags).
- `acceptance`: a12-dmkits' interpreter agrees with every cell of the capture's `PFlags`, or records per cell why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its JVM interpreter agrees with every `PFlags` cell, and the Kernel-backed model check refuses a raw CR or LF and admits the escaped ones, by a12-dmkits' run at that clean revision with Kernel 31.3.1, reported in `a12-dmkits-20261218T163012Z-0kvc` and not rerun here. Its JavaScript interpreter also agrees on every `PFlags` cell.

<a id="spec-2026-11-27-01"></a>
### SPEC-2026-11-27-01 — A rule iterating a repeatable root runs at its content, or at the root's declared slots when it reads a second root

- `status`: accepted
- `canonical`: [spec/07 §1.3](../spec/07-repetition-and-iteration.md#13-evaluation-domains)'s root dispatch.
- `delta`: a rule declared in a repeatable root reading a second root, or holding a small-side count, beside a positive presence or value comparison of the instance's fields is admitted and fires only at instances holding that content, formerly unobserved. A rule there reading a second root bypasses root dispatch and walks the root's declared slots under the declared-product rule, a missing instance's fields reading empty, so `[N] < 5 And [/Q/O] > 5` fires at both slots of a `P` of two holding no instance. A negative, a small-side count alone and `Invalid` over a field stay refused statically there.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [root-iteration checkpoint](sources/model-structure-and-declaration-probes.md#src-root-iteration-content) and the [dispatch checkpoint](sources/model-structure-and-declaration-probes.md#src-root-iteration-dispatch).
- `acceptance`: a12-dmkits' interpreter agrees with every row of the first capture's `RAnd`, `RAlone`, `RCountAnd` and `RNe` and the second's `RNumQ`, `RNumAlone`, `RNumQ3`, `RNumQ7`, `RAnd3` and `RAnd7`, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `b49d6f6a9eab320fef148eabcebbf776d5a48e3d`, its batch B member, landed at `3ba9722c568799456b68935f0a3e15b3de515aa6`.
- `disposition`: accepted on 2026-12-07: the [batch B handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07b) reports the interpreter agreeing on the member's captures; not re-run here.

<a id="spec-2026-11-25-13"></a>
### SPEC-2026-11-25-13 — A custom condition reads a cell the partial call leaves uncovered, and a generated computation rule answers a partial call

- `status`: accepted
- `canonical`: [spec/11 B.3](../spec/11-messages-and-custom.md#b3-the-invocation)'s data-view bullet and [spec/09 §1](../spec/09-computations.md#1-the-ground-rules)'s generated-rule bullet.
- `delta`: the callback's view reads a nonrepeatable cell the call does not cover as full validation does, where the bullet named a repeatable cell only; measured on kernel 31.3.1 beside a repeatable row the call does not name; a computation's generated rule is gated by its target and reads operands and preconditions as an authored rule under a partial call, formerly stated nowhere.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [partial custom checkpoint](sources/fc10b-partial-probes.md#src-fc10b-partial-custom) and the [partial computation checkpoint](sources/fc10b-partial-probes.md#src-fc10b-partial-computations).
- `acceptance`: a12-dmkits' interpreter agrees with the partial channel of the custom capture's `UCond` and `URows` rows and the computation capture's rows, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `3a62dd1a93b9a19bd535dc408491f6280343eda9`, its batch B member, landed at `3ba9722c568799456b68935f0a3e15b3de515aa6`.
- `disposition`: accepted on 2026-12-07: the [batch B handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07b) reports the interpreter agreeing on the member's captures; not re-run here.

<a id="spec-2026-11-25-12"></a>
### SPEC-2026-11-25-12 — A partial call reports no rule on the root, and the root's repetition answers under it

- `status`: accepted
- `canonical`: [spec/10 §5.2](../spec/10-validation-and-polarity.md#52-which-rules-run-and-where) item 3 and §5.3's structural-coordinate paragraph, and [spec/03 B.1](../spec/03-empty-and-required.md#b1-the-generated-rule-precisely)'s partial relevance of the generated rule.
- `delta`: a rule reporting on a nonrepeatable root reports nothing under a partial call, formerly unmeasured; `CurrentRepetition` of a nonrepeatable root answers under a coverage naming only the error field, as at one repetition level; a parent-relative requirement's partial gate is measured below the root and on a fixed parent in a repeatable row.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [partial structure checkpoint](sources/fc10b-partial-probes.md#src-fc10b-partial-structure).
- `acceptance`: a12-dmkits' interpreter agrees with the partial channel of the capture's `SRootT`, `SRel` and `SCur` rows, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `3a62dd1a93b9a19bd535dc408491f6280343eda9`, its batch B member, landed at `3ba9722c568799456b68935f0a3e15b3de515aa6`.
- `disposition`: accepted on 2026-12-07: the [batch B handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07b) reports the interpreter agreeing on the member's captures; not re-run here.

<a id="spec-2026-11-25-11"></a>
### SPEC-2026-11-25-11 — A partial call judges an index default over the rows it touches, and a keyed no-match under wildcards decides

- `status`: accepted
- `canonical`: [spec/10 §5.3](../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set)'s default-staging paragraph, [spec/10 §5.5](../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row)'s scalar keyed read and [spec/03 B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique)'s partial-call paragraph.
- `delta`: a partial call judges a repeatable nomination's lone-row `sValue` default over the rows its patterns touch, per parent, a nested group's field touching its row, so one key named alone in a group of two or three empty rows is silently unavailable and draws no requirement, while beside a field of another row it draws one; a non-repeatable nomination's `sValue` leaves its empty key silently unavailable where the requirement would fire over covered content, and empty elsewhere; no partial call stages a default value, and a repeatable key's unavailability still creates no error full validation lacks; a scalar keyed read selecting no row decides under index and target wildcards alone, formerly unmeasured.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [partial keyed checkpoint](sources/fc10b-partial-probes.md#src-fc10b-partial-keyed) and its touched-row follow-up.
- `acceptance`: a12-dmkits' interpreter agrees with the partial channel of the capture's `DRoot`, `DRootMand`, `DRep`, `DNest`, `DRepGate`, `DRepRows`, `DNestRep`, `DRootNF`, `DRepNF`, `DRep3` and `DNestS` rows and with `KMiss` row `kq`, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `84edae52f15445acb1468af5eb2c63d45a7aeabf`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-19: its interpreter agrees with the partial channel of all eleven `D` requests and `KMiss` row `kq`, unchanged by the correction, by a12-dmkits' differentials over its uncommitted fix, kernel probes from dmtool 0.16.0 and Kernel 31.3.1 at clean baseline `bd935b39556652845878ec83d4d2e360980edd16`, compared with the dynamic Kernel and replayed against the archived observations of both strategies, reported in `a12-dmkits-20261219T204003Z-rthb`, rerun neither after commit nor here; a12-dmkits states in `a12-dmkits-20261219T204558Z-e6hz` that the run's seven runtime files equal those committed, and their recorded hashes match the reviewed revision, which changes no code after the fix; the 40 requests, models and artifacts its scorecard names match this repository's retained bytes.

<a id="spec-2026-11-25-10"></a>
### SPEC-2026-11-25-10 — A joined-row proof: filtered aggregates, five operands, a nested repeatable group and the gate's order

- `status`: accepted
- `canonical`: [spec/11](../spec/11-messages-and-custom.md#the-joined-row-proof)'s joined-row proof.
- `delta`: a filtered aggregate over a joined group proves no row; a five-operand call is judged as over two; a repeatable group inside a joined one is read starred; a rule drawing its own class reports it alone, the gate not running; a computation's tokens are gated by its generated rule.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [remaining-forms checkpoint](sources/message-parameter-rendering-probes.md#src-joined-row-remaining-forms) and the [computation checkpoint](sources/message-parameter-rendering-probes.md#src-joined-computation-message).
- `acceptance`: a12-dmkits' rule check agrees with the remaining-forms capture's 12 rows and its model check with the computation capture's four models, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its rule check, which checks through the Kernel, agrees with all 12 rules and its model check with all four computation models, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135814Z-lzta` and not rerun here.

<a id="spec-2026-11-25-09"></a>
### SPEC-2026-11-25-09 — Three or four keyed repeatable groups join by key

- `status`: accepted
- `canonical`: [spec/07 §2](../spec/07-repetition-and-iteration.md#2-parallel-iteration--joining-two-repeatable-groups-by-key) and [spec/11](../spec/11-messages-and-custom.md#the-joined-row-proof)'s joined-row proof.
- `delta`: a rule reading three or four keyed repeatable groups is admitted and joins them by key, outer over the union of every group's keys, a key only the partners carry binding the error side's sentinel and one only the last partner carries both pair sides'; each partner meets the pair's static gates beside the error side, in read order, and the prohibited combinations, reference rule and parallel guard apply over the whole condition; a group list naming a third keyed group or a nonrepeatable group beside the two proves both joined rows; a message token naming a partner renders the row the join pairs.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [three-group checkpoint](sources/key-join-and-parallel-probes.md#src-three-group-join), the [gates checkpoint](sources/key-join-and-parallel-probes.md#src-three-group-gates) and the [partner-control checkpoint](sources/key-join-and-parallel-probes.md#src-partner-controls).
- `acceptance`: a12-dmkits' rule check agrees with the three-group capture's 18 static rows, the gates capture's 31 and the partner-control capture's 6, and its interpreter with the three captures' runtime findings, rendered texts included, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its rule check, which checks through the Kernel, agrees with all 18, 31 and 6 rules of the three captures, and its interpreter with all six runtime rows, the rendered texts of all 26 messages included, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135814Z-lzta` and not rerun here.

<a id="spec-2026-11-25-08"></a>
### SPEC-2026-11-25-08 — A hint-list locale the parser refuses leaves no model

- `status`: accepted
- `canonical`: [spec/01](../spec/01-data-model.md#defects-that-leave-no-model)'s no-model table.
- `delta`: a hint-list locale the locale parser refuses, such as `en_us`, `EN_US`, `english` or `en_US#x`, makes the model unreadable.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [hint-locale checkpoint](sources/declaration-locale-and-hint-probes.md#src-hint-locale-refusal).
- `acceptance`: a12-dmkits' model reader refuses the four spellings and reads the two controls, or records per model why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `67979877aa64c319475df51f98480eb75dd96ba8`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its interpreter reader and portable checker refuse the four spellings and read both controls, which reach the same notifications as the Kernel, by a12-dmkits' run with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T195353Z-zzmx` on the change that revision commits and confirmed for it in `a12-dmkits-20261218T201559Z-5tlu`, not rerun here; that revision's reader test refuses the four spellings. Its portable predicate refuses the bare non-ASCII spellings `ÉÉ` and `ÄÄ` as the Kernel does from `d12d82e42b5875690be9084b8dacc1fe83378754`, whose `LanguageTagPredicatesTest` and `CheckerLocaleSpellingAgreementTest` list both, reported in `a12-dmkits-20261219T104204Z-6vkz`, read here with `git` and not rerun.

<a id="spec-2026-11-25-07"></a>
### SPEC-2026-11-25-07 — A join offers both sides' index fields to the possible-cause filter

- `status`: accepted
- `canonical`: [spec/01](../spec/01-data-model.md#the-possible-cause-filter)'s candidates bullet.
- `delta`: beside a join both sides' index fields are admitted filter entries, which a rule joining nothing refuses.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [join-index checkpoint](sources/key-join-and-parallel-probes.md#src-possible-cause-join-index).
- `acceptance`: a12-dmkits' model check agrees with the capture's seven models, or records per model why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its model check, which checks through the Kernel, agrees with all seven models, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135814Z-lzta` and not rerun here.

<a id="spec-2026-11-25-06"></a>
### SPEC-2026-11-25-06 — A dangling index nomination counts as a second index group on a join's error side

- `status`: accepted
- `canonical`: [spec/07 §2.2](../spec/07-repetition-and-iteration.md#22-static-gates)'s unresolved-nomination paragraph.
- `delta`: a nomination naming no child, beside a keyed group on the error side's chain, above or below it, makes a join draw `MVK_MULTIPLE_INDEX_FIELDS`, for a field and a group target alike.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [dangling shared-index checkpoint](sources/model-structure-and-declaration-probes.md#src-dangling-shared-index).
- `acceptance`: a12-dmkits' rule check agrees with the capture's rows, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its rule check, which checks through the Kernel, agrees with all 19 dispatched rules, and the two retained `H_DM` rows that never dispatch reproduce as refused inputs, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135814Z-lzta` and not rerun here.

<a id="spec-2026-11-25-05"></a>
### SPEC-2026-11-25-05 — `AtLeastOneDateRangeOverlaps` takes one operand and an `In` list

- `status`: accepted
- `canonical`: [spec/05](../spec/05-dates-and-time.md)'s `AtLeastOneDateRangeOverlaps` admission bullet.
- `delta`: a `,` or `)` after the operator's operand draws `MVK_UNEXPECTED_TOKEN`, starred or keyed operands alike.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [operand-list checkpoint](sources/static-admission-and-class-probes.md#src-overlap-operand-list).
- `acceptance`: a12-dmkits' rule check agrees with the capture's 6 rows, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its static gate, which checks through the Kernel, gives the capture's verdicts and diagnostic codes on all 6 rules, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135430Z-9ak9` and not rerun here.

<a id="spec-2026-11-25-04"></a>
### SPEC-2026-11-25-04 — A joined-row proof: a keyed operand proves nothing, a nested nonrepeatable presence proves, and four operands count as two

- `status`: accepted
- `canonical`: [spec/11](../spec/11-messages-and-custom.md#the-joined-row-proof)'s joined-row proof.
- `delta`: a keyed operand inside a joined group proves no row; a `GroupFilled` of a nonrepeatable group below it proves; calls of three or four operands are judged as over two in every measured form, an `AtLeastOneFieldFilled` or `MoreThanOneFieldFilled` across both groups proving neither row.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [unmeasured-forms checkpoint](sources/message-parameter-rendering-probes.md#src-joined-row-unmeasured-forms).
- `acceptance`: a12-dmkits' rule check agrees with the capture's 22 rows, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its rule check, which checks through the Kernel, agrees with all 22 rules, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135814Z-lzta` and not rerun here.

<a id="spec-2026-11-25-03"></a>
### SPEC-2026-11-25-03 — Hint lists and Enumeration labels match locales by parsed identity, and an undeclared locale's parameter needs one declared spelling

- `status`: accepted
- `canonical`: [spec/01](../spec/01-data-model.md#field-type-bodies)'s hint-list bullet and [Enumeration](../spec/01-data-model.md#enumeration-declarations) label bullet, and [spec/11 §A.1](../spec/11-messages-and-custom.md#a1-the-rule-owned-template-characters-dollars-and-locales)'s build read of an undeclared locale's message.
- `delta`: a hint-list entry and an Enumeration label match a declared locale by parsed identity, `en-US` under a declared `en_US`; an undeclared locale's message parameter needs its spelling in one declared text, not every one.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [locale identity checkpoint](sources/declaration-locale-and-hint-probes.md#src-locale-identity-carriers).
- `acceptance`: a12-dmkits' model check reading agrees with the capture's 10 models, or records per model why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its model check, which checks through the Kernel, agrees with all 10 models, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135814Z-lzta` and not rerun here.

<a id="spec-2026-11-25-02"></a>
### SPEC-2026-11-25-02 — A field written JSON `null` reads as an omitted one

- `status`: accepted
- `canonical`: [spec/01 §2.3](../spec/01-data-model.md#23-reading-a-document-from-json)'s unquoted-value bullet.
- `delta`: a declared Number or Date field written `null` reads as the omitted field and as `""` do, on validation and on compute's change partition, as a computation's source and as its target; the applied document's placement stays unobserved.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [null-field checkpoint](sources/domain-ingestion-probes.md#src-document-null-fields).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 32 rows, validation codes and computation outcomes, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its interpreter agrees with all 32 rows, compared with the dynamic Kernel and replayed against the archived observations of both strategies, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135430Z-9ak9` and not rerun here.

<a id="spec-2026-11-25-01"></a>
### SPEC-2026-11-25-01 — Base Year reads outside 1 to 9999 on the remaining reader positions

- `status`: accepted
- `canonical`: [spec/05](../spec/05-dates-and-time.md#where-a-yearless-value-gets-its-year)'s Base Year paragraphs after the completion table.
- `delta`: three readers [SPEC-2026-11-14-06](#spec-2026-11-14-06) left unnamed or unmeasured.
  - `bounds`: a `BaseYear` range bound's fault below 1 and beyond ±999999999 also reaches a shift amount, `DifferenceInMonths` and `DifferenceInYears`, and a precondition, a shift or difference whose other operand is empty included.
  - `baseYear`: the date-typed `BaseYear` is its year's 1 January below 1 also to `DifferenceInMonths`, `DifferenceInYears`, a precondition and a `Having` filter's shift, and reads as empty there beyond ±999999999, the differences storing 0.
  - `dayMonth`: the two-argument `Date(Day, Month)` completes to the Base Year's day and month within ±999999999, below year 1 too, a Date target computing it erroring with its year-of-era or five-digit text, and is no date beyond ±999999999 and under Base Year 0, as a constructed year 0 is, its computation there unmeasured.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [Base Year completion checkpoint](sources/kernel-31-calibration-probes.md#src-fc2c-base-year-completion), the [Base Year controls checkpoint](sources/kernel-31-calibration-probes.md#src-fc2c-base-year-controls), the [Base Year separators checkpoint](sources/kernel-31-calibration-probes.md#src-fc2c-base-year-separators) and the [day-month year checkpoint](sources/kernel-31-calibration-probes.md#src-fc2c-base-year-daymonth-year).
- `acceptance`: a12-dmkits' interpreter agrees with the four captures' rows, validation codes and computation outcomes, under [FC2c](MODEL-ANALYSIS-CONTRACT.md#fc2c-base-year-reads), which admits these reads.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `64589f1320c33a90688aa6e2f2ef96b43f2bb4d1`, FC2c's repaired successor.
- `disposition`: accepted on 2026-12-07: the [FC2c closeout](sources/inbound-test-data-generator.md#src-inbound-2026-12-06b) reports no replay disagreement; not re-run here.

<a id="spec-2026-11-24-02"></a>
### SPEC-2026-11-24-02 — A range operator's slot reads only an entity, a reversed construction compares in a condition, and an omitted year computes no `ValueAsDate`, measured

- `status`: accepted
- `canonical`: [spec/05 §8.4](../spec/05-dates-and-time.md#84-construction-and-equality)'s reference-gate classes and runtime construction, and [§6.3](../spec/05-dates-and-time.md#63-valueasdate)'s computation operation.
- `delta`: Adds that a constructed range `DateRange(S, E)` draws `MVK_UNEXPECTED_TOKEN` as a `DateRangesOverlap` operand, as `StartOfDateRange`'s and `EndOfDateRange`'s operand and as a constructor endpoint, and so do a bracketed read in each of those slots and a braced operation, a shift and `Today` as an endpoint, while a digit-only number as `StartOfDateRange`'s operand draws `MVK_INVALID_ENTITY`; that `DateRange(S, E) != [R]` fires for `S` after `E`, a table's precondition reading it met without aborting, while a poisoned computed `S` aborts that precondition even with `E` empty; that the constructor operation computes nothing when `E` is empty; and that `ValueAsDate` as an operation computes `2024-01-01` and `2024-12-31` from `2024-00-00` and nothing from a year-optional source with its year omitted.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [FC7d temporal tables](sources/fc1b-computation-table-probes.md#src-fc7d-table-temporal).
- `acceptance`: a12-dmkits' static gate gives the capture's model-check classes on its 23 one-computation models, and its interpreter agrees with `QTemporal`'s rows, under FC7d's `temporal` request.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `62527b8399894c56bd2d13801156eb16da7295c0`, the temporal handback, and `1c3cfea16ad0f8d737cd82f94a0a00b4557de9ca`, the FC7d checkpoint re-running its gates.
- `disposition`: accepted 2026-12-01 by the [FC7d checkpoint review](sources/inbound-test-data-generator.md#src-inbound-2026-12-01c): a12-dmkits' static gate gives the capture's 24 model-check classes and its interpreter agrees with all 23 `QTemporal` rows ([temporal review](sources/inbound-test-data-generator.md#src-inbound-2026-12-01a)).

<a id="spec-2026-11-24-01"></a>
### SPEC-2026-11-24-01 — A keyed value read guards no selected row, and compared with zero none of the rule's rows, measured

- `status`: accepted
- `canonical`: [spec/07 §1.8](../spec/07-repetition-and-iteration.md#18-the-negative-condition-guard)'s semantic-index clause.
- `delta`: A keyed value comparison leaves its selected row unreferenced as a selected presence does, so from `Slots` below an indexed `Bins`, `FieldFilled(Note) Or [Qty For "b"] > 0` reporting on `Note` draws `MVK_NEG_CONDITION_IN_ITERATION` at `Bins`; and a keyed Number value, String length or `Abs` compared with zero guards none of the rule's rows, so from a repeatable `Par` over an indexed `Rows`, `FieldFilled(Anchor) Or [Rows/N For Key] == 0` draws `MVK_NEG_CONDITION_IN_ITERATION` at `Par` where Lean had admitted it.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [keyed guard scope](sources/fc4b-nested-probes.md#src-keyed-guard-scope).
- `acceptance`: a12-dmkits' static gate gives the capture's model-check classes on its 11 models.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its static gate, which checks through the Kernel, gives the capture's verdicts and diagnostic codes on all 11 models, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135430Z-9ak9` and not rerun here.

<a id="spec-2026-11-20-06"></a>
### SPEC-2026-11-20-06 — An unmarked `CurrentRepetition(G)` references `G`'s subtree for the error-field gate, measured

- `status`: accepted
- `canonical`: [spec/07 §1.4](../spec/07-repetition-and-iteration.md#14-the-reference-set)'s reference set.
- `delta`: Adds a row: an unmarked `CurrentRepetition(G)` outside every filter body references every field and group in `G`'s subtree, as a non-root group operand naming `G` does, while still giving a message no `referenced` pointer; so `FieldFilled(X) And CurrentRepetition(/P/O) > 1` reporting on a field of `O`, of a fixed group below it, on that group or on a repeatable child group is admitted, a group target firing once at the firing `O` row's group pointer, where the control without `CurrentRepetition` draws `MVK_ERROR_FIELD_NOT_REFERENCED`. A root or non-repeatable `G` references its subtree too: `FieldFilled(Z) And CurrentRepetition(/P) == 1` from the root `P` reporting on a fixed `Box`'s field is admitted. Beside `[Qty For "b"] > 0` from `Slots` below an indexed `Bins`, `CurrentRepetition(/Depot/Bins) > 1` reporting on `Qty` draws `MVK_NEG_CONDITION_IN_ITERATION`, the keyed read not guarding the `Bins` row it selects ([SPEC-2026-11-24-01](#spec-2026-11-24-01)).
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [CurrentRepetition reference](sources/fc4b-nested-probes.md#src-current-repetition-reference).
- `acceptance`: a12-dmkits' static gate gives the capture's model-check classes on its 42 models, `RootBox` included, and its interpreter the nine runtime models' rows at their pointers, the group targets' bare `O[2]/I` included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its static gate, which checks through the Kernel, agrees with all 42 models, and its interpreter with all 28 runtime rows of the nine runtime models, message pointers included, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135814Z-lzta` and not rerun here.

<a id="spec-2026-11-20-05"></a>
### SPEC-2026-11-20-05 — A coinciding `MMdd` and `ddMM` key selects by text in both directions, measured

- `status`: accepted
- `canonical`: [spec/08 §4](../spec/08-paths-and-references.md#4-rows-are-addressed-by-semantic-key-never-by-position-)'s key identity at lookup.
- `delta`: Extends `SPEC-2026-11-20-04`'s coinciding-spelling clause to the converse direction: over a `ddMM` Date index an `MMdd` field key `0102`, the second of January, selects the row `0102`, the first of February, and the same day spelled `0201` selects nothing.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [keyed coinciding spellings](sources/fc3c-index-key-probes.md#src-fc3c-keyed-coinciding).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's rows under FC3c `kinds`' `coinciding` request.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `67a76aad05b6d7bf364b5cfaa24b104725f61594`, the coinciding-key handback and the final checkpoint.
- `disposition`: accepted 2026-11-29 by the [FC3c final checkpoint review](sources/inbound-generator-november.md#src-inbound-2026-11-29d): the uncorrected interpreter agrees with all 34 rows of the request's seven requests, both directions of the coinciding key among them.

<a id="spec-2026-11-20-04"></a>
### SPEC-2026-11-20-04 — A key spelling that coincides across formats or kinds selects by text, and keyed value comparisons and presences read each key kind alike, measured

- `status`: accepted
- `canonical`: [spec/08 §4](../spec/08-paths-and-references.md#4-rows-are-addressed-by-semantic-key-never-by-position-)'s key identity at lookup.
- `delta`: Adds that a field key of another format or kind whose spelling coincides with a stored key selects that row even for another day, as a `ddMM` field key `0102` selects an `MMdd` index's row `0102` while the same day spelled `0201` selects nothing, and a Date field key declaring `HH:mm:ss` selects a Time index's row of its spelling; and extends the measured scope of the temporal, Boolean, Confirm, leading-zero Number and Custom key kinds to the value comparisons `==` and `!=`, both field-presence polarities over a Number or String field and both group-presence polarities, a no-match reading as a clean no-match, and a rejected stored Custom key, as its group's only row, compromising the column so that every keyed read reads UNKNOWN and stays silent, either polarity included.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [keyed-kind leaves](sources/fc3c-index-key-probes.md#src-fc3c-keyed-kind-leaves) and [their controls](sources/fc3c-index-key-probes.md#src-fc3c-keyed-kind-leaf-controls).
- `acceptance`: a12-dmkits' interpreter agrees with both captures' rows, every row included, under the first FC3c request that reads them, FC3c `kinds`' keyed-leaf request, whose handback settles the whole entry; the later `coinciding` request admits that part without reopening it.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `f675ea8622d7e7d16598be62437c5b759104339d`, the keyed-leaf handback, and `67a76aad05b6d7bf364b5cfaa24b104725f61594`, the final checkpoint re-running its gates.
- `disposition`: accepted 2026-11-29 by the [FC3c final checkpoint review](sources/inbound-generator-november.md#src-inbound-2026-11-29d): the uncorrected interpreter agrees with all 559 rows of the keyed-leaf request's 107 requests, and the coinciding request's 34 rows add the `MMdd` and `ddMM` directions without reopening the entry.

<a id="spec-2026-11-20-03"></a>
### SPEC-2026-11-20-03 — A keyed read over every key kind selects by the declared index field's identity, measured

- `status`: accepted
- `canonical`: [spec/08 §4](../spec/08-paths-and-references.md#4-rows-are-addressed-by-semantic-key-never-by-position-)'s key identity at lookup.
- `delta`: Extends the measured scope: over a Number index allowing leading zeros, each of the literal keys `7`, `007` and `7.00` selects each of the stored keys `7`, `007` and `7.00`, and the field keys `007`, `7` and `07` select the stored keys `7`, `007` and `7.00` respectively; a key spelled as its index stores selects over Time, DateTime, date-range, date-fragment, Boolean, Confirm and Custom indexes; a `dd.MM.yyyy` field key never selects a `yyyy-MM-dd` Date index's row of the same day, nor the converse; and a stored Custom key its registered validator rejects selects nothing.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [keyed reads over key kinds](sources/fc3c-index-key-probes.md#src-fc3c-keyed-kinds) and [their controls](sources/fc3c-index-key-probes.md#src-fc3c-keyed-kind-controls).
- `acceptance`: a12-dmkits' interpreter agrees with both captures' rows under the FC3c request that admits these keyed reads.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `bf4e653db49319c59bd57bd14a8f308e2250a1ad`, the keyed-kinds handback, and `67a76aad05b6d7bf364b5cfaa24b104725f61594`, the final checkpoint re-running its gates.
- `disposition`: accepted 2026-11-29 by the [FC3c final checkpoint review](sources/inbound-generator-november.md#src-inbound-2026-11-29d): the uncorrected interpreter agrees with all 129 rows of the keyed-kinds request's 45 requests.

<a id="spec-2026-11-20-02"></a>
### SPEC-2026-11-20-02 — A temporal join key pairs by its stored text, so one day in two formats never pairs, measured

- `status`: accepted
- `canonical`: [spec/07 §3.6](../spec/07-repetition-and-iteration.md#36-value-identity)'s parallel-join temporal cell.
- `delta`: Adds that a temporal join key's declared-kind projection is its stored text, so two Date keys of one day stored at `yyyy-MM-dd` and `dd.MM.yyyy` never pair; keys of different kinds stay unmeasured.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [join leaves](sources/fc3c-index-key-probes.md#src-fc3c-join-leaves) and [join controls](sources/fc3c-index-key-probes.md#src-fc3c-join-controls).
- `acceptance`: a12-dmkits' interpreter agrees with both captures' rows under the FC3c request that admits these joins.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `3a5ba14ac15b68a43ecb0d09a82adf870913c518`, the second `joins` handback, its interpreter corrected at `4f11f34ad`, and `67a76aad05b6d7bf364b5cfaa24b104725f61594`, the final checkpoint re-running its gates.
- `disposition`: accepted 2026-11-29 by the [FC3c final checkpoint review](sources/inbound-generator-november.md#src-inbound-2026-11-29d): the interpreter, corrected at `4f11f34ad` to choose a calendar comparison only by declared types, agrees with all 209 rows of the second `joins` request's 42 requests, `JKDateFmt`'s unpaired day among them.

<a id="spec-2026-11-20-01"></a>
### SPEC-2026-11-20-01 — A rejected index key meets no uniqueness check, and every key kind's identity is its stored text but Number's value, measured

- `status`: accepted
- `canonical`: [spec/03 §B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique).
- `delta`: Replaces the statement that two equal keys a registered custom validator rejects draw `uniqueIndex` beside the rejection on every row: on kernel 31.3.1 they draw only the rejection, read by a rule or not. Adds that a temporal, date-range, date-fragment, Boolean or Confirm key meets the check by its stored text, and a Number key allowing leading zeros by its value.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [kinds](sources/fc3c-index-key-probes.md#src-fc3c-kinds). a12-dmkits' interpreter at `35bcbe2cd64a2620b878ac19926661b99fa414f4` already excludes a formally invalid key from index identity (`FormalResultCache.participatesInIdentityAt`), while its KF669 table row and the name of `CustomTestRangeLawsTest.aRejectionBesideADuplicateIndexReportsBothOnEveryRow` state the replaced account; whether kernel 31.1.1 differed is unmeasured.
- `acceptance`: a12-dmkits' KF669 row and that test's name no longer state `uniqueIndex` beside a rejection on kernel 31.3.1, and its interpreter agrees with the capture's 37 rows.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `9e19c1def2f4da855f9f6be591b3cd5e2a416f72`, the `kinds` handback, and `67a76aad05b6d7bf364b5cfaa24b104725f61594`, the final checkpoint re-running its gates.
- `disposition`: accepted 2026-11-29 by the [FC3c final checkpoint review](sources/inbound-generator-november.md#src-inbound-2026-11-29d): the uncorrected interpreter agrees with the kinds capture's 37 rows, and a12-dmkits' KF669 row and the renamed `CustomTestRangeLawsTest` case no longer state `uniqueIndex` beside a rejection, since `e2ec284f8`.

<a id="spec-2026-11-19-04"></a>
### SPEC-2026-11-19-04 — Every index placement and spelling arms its own group kind's checks, and a repeatable root's index alone is admitted, measured

- `status`: accepted
- `canonical`: [spec/03 §B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), [spec/07 §1.5](../spec/07-repetition-and-iteration.md#15-error-field-admission)'s root-group cascade bullets and [spec/01](../spec/01-data-model.md#index-and-sort-nomination-admission)'s runtime nomination bullet.
- `delta`: Adds that a nomination arms its own group kind's checks wherever it lies, at any depth, the repeatable root and the non-repeatable root's own nomination included, independently of any other nominations, that a path-spelled nomination arms at runtime the checks of its group's own field its last segment names, wherever the path lands, as spec/01's admission account resolves it, and narrows spec/07's statement that a repeatable root carrying an index draws `MVK_MULTIPLE_INDEX_FIELDS` to the measured model, whose cross-reading chain then holds two indexed groups. A Number key at depth, a fixed key's content gate over content nested below its group and compositions not measured are assumed, **unverified**.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [placements](sources/fc3c-index-key-probes.md#src-fc3c-placements), [placement content](sources/fc3c-index-key-probes.md#src-fc3c-placement-content), [placement controls](sources/fc3c-index-key-probes.md#src-fc3c-placement-controls), [spellings](sources/fc3c-index-key-probes.md#src-fc3c-spellings), [second nominations](sources/fc3c-index-key-probes.md#src-fc3c-second), [root](sources/fc3c-index-key-probes.md#src-fc3c-root) and [depth](sources/fc3c-index-key-probes.md#src-fc3c-depth); the narrowed statement's Kernel 30.8.1 [checkpoint](sources/model-structure-and-declaration-probes.md#src-error-target-declaration).
- `acceptance`: a12-dmkits' interpreter agrees with the seven captures' rows, each under the FC3c request owning its placement: `placements`, `second`, `spellings`, `root` and `depth`, the joins `PJoin0`'s and `PJoinDeep`'s rows under FC3c's `joins`.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `2bc4ca6c53f26f0dc53f0d7a132950119504e5c8`, for the placement, placement-content, placement-control and spelling captures; `0a6111a5b4cf95fc37b03fffaf13129b75d696aa`, `626542d7d61126bca8c168a083f3183c78734e22` and `086e68b121bf5273a5723f8fc5a26114175552dc`, for the second-nomination, join and root captures; `e386ec1efacf3adf7796ec5896d1f2a13cbc0cd5` and `67a76aad05b6d7bf364b5cfaa24b104725f61594`, for the depth capture; `d4f1b8ca17149dd72f961b9621acd80e5345e6dc`, batch A's landing, its interpreter comparisons bound at `f944f6506bacfc9e4ccaf4fb565227bc4ef8f5c6`, for `PJoinDeep`.
- `disposition`: the `placements` and `spellings` portion is accepted by the [FC3c checkpoint review](sources/inbound-generator-november.md#src-inbound-2026-11-27), the interpreter corrected at `ce343e45f` and agreeing with `placements`' 84 rows and `spellings`' 94; the `second` and `root` portions and `PJoin0`'s rows under the first `joins` are accepted by the [`root` checkpoint review](sources/inbound-generator-november.md#src-inbound-2026-11-28), the interpreter agreeing uncorrected with `second`'s 101 rows, the first `joins`' 41 and `root`'s 40; the `depth` portion is accepted by the [FC3c final checkpoint review](sources/inbound-generator-november.md#src-inbound-2026-11-29d), the interpreter agreeing uncorrected with `depth`'s 57 rows. `PJoinDeep`'s rows, the last portion, are accepted with [FC3c joins other](MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-other)'s `further nominations` at batch A's landing `d4f1b8ca17149dd72f961b9621acd80e5345e6dc` on 2026-12-07, the [batch A handback](sources/inbound-test-data-generator.md#src-inbound-2026-12-07) reporting the interpreter agreeing uncorrected; not re-run here.

<a id="spec-2026-11-19-03"></a>
### SPEC-2026-11-19-03 — Keyed reads: an absent or empty fixed instance is a clean no-match, a keyed group presence may report on its group, and a keyed level is not iterated, measured

- `status`: accepted
- `canonical`: [spec/08 §4](../spec/08-paths-and-references.md#4-rows-are-addressed-by-semantic-key-never-by-position-)'s fixed-group selection bullets.
- `delta`: Adds that a key over a fixed indexed group reads an absent instance, and one present and holding nothing, as a clean no-match, that over an absent or empty root only the presence negations fire, that `GroupFilled(N For "a")` may report on `N` itself, and that over an indexed repeatable `R` the keyed group presence reporting on `R` or a group inside it reports at the bare group path. Adds that a keyed level adds nothing to a field key's declared product, that a rule whose only repeatable references are keyed runs once wherever it is declared, and that an Enumeration key selects as a String one.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [non-repeatable keyed reads](sources/fc3c-index-key-probes.md#src-fc3c-keyed-nonrep) and [keyed read loci](sources/fc3c-index-key-probes.md#src-fc3c-keyed-loci).
- `acceptance`: a12-dmkits' interpreter agrees with the `NKey` and `NKeyG` rows and the locus capture's rows, under FC3c's `keyed` request.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `580ff82f8f0d6f8c118533763235cc267e9e8f81`, the `keyed` handback, and `2bc4ca6c53f26f0dc53f0d7a132950119504e5c8`, the checkpoint re-running its gates.
- `disposition`: accepted 2026-11-27 by the [FC3c checkpoint review](sources/inbound-generator-november.md#src-inbound-2026-11-27): the interpreter agrees with all 224 rows of the `keyed` request's 31 requests at both revisions, the `NKey`, `NKeyG` and locus rows among them.

<a id="spec-2026-11-19-02"></a>
### SPEC-2026-11-19-02 — A shifted yearless Date reaching a leap day fails a day-month target's whole compute call under a common Base Year, measured

- `status`: accepted
- `canonical`: [spec/05 §3.1](../spec/05-dates-and-time.md#31-date)'s computed component-omitting target paragraph.
- `delta`: Adds that a shift of a yearless source fails the whole call alike wherever the year it reaches makes the day-month label `02-29` under a common Base Year, as `AddDays` by 365 and 366 under Base Year 2023 do, while a direct copy and a shift by 1 store.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [shifted yearless checkpoint](sources/fc1b-computation-table-probes.md#src-fc1b-yearless-shift), re-running a12-dmkits' own observation.
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 15 rows, the two whole-call failures included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `ac1692a9dd90d360c76f394d0a1de6f022eafa06`, its evidence at `ab7bfd59a3f17780ac3720b3b2ae76a57297fb22`.
- `disposition`: the interpreter at `317e01031f5fbe5b5aaba1ba2707946b798a58f1` agrees on all 15 rows of the shifted yearless capture, the two whole-call failures raised on both sides ([FC1b `temporal` review](sources/inbound-generator-early.md#src-inbound-2026-11-19b)).

<a id="spec-2026-11-19-01"></a>
### SPEC-2026-11-19-01 — `Today` and `DateFromDateTime(Now)` fail a computation on the first representable UTC day, measured

- `status`: accepted
- `canonical`: [spec/05 §7](../spec/05-dates-and-time.md#7-the-point-in-time-and-reference-sources)'s first-representable-day bullet.
- `delta`: Adds that a day whose model-zone midnight precedes the millisecond range is no runtime date: on the first representable UTC day `Today` and `DateFromDateTime(Now)` fail as a shift landing past the range does, a computation whose precondition reaches either reporting `berechnungsWertFehler` and storing nothing, and from the next midnight both read as dates.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [first representable day](sources/fc1b-computation-table-probes.md#src-fc1b-first-representable-day), re-running a12-dmkits' own observation.
- `acceptance`: a12-dmkits' interpreter agrees with the first-day capture's 16 rows, computed outcomes and operand errors.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `ac1692a9dd90d360c76f394d0a1de6f022eafa06`, its evidence at `ab7bfd59a3f17780ac3720b3b2ae76a57297fb22`.
- `disposition`: the interpreter at `317e01031f5fbe5b5aaba1ba2707946b798a58f1` agrees on all 16 rows of the first-day capture, computed outcomes, operand errors and validation codes ([FC1b `temporal` review](sources/inbound-generator-early.md#src-inbound-2026-11-19b)).

<a id="spec-2026-11-17-02"></a>
### SPEC-2026-11-17-02 — Computed fields run in the least topological order by full name, measured

- `status`: accepted
- `canonical`: [spec/09 §1.1](../spec/09-computations.md#11-group-derived-scheduling-dependencies)'s run-order paragraph.
- `delta`: Adds that, among computed fields whose required producers have run, the Kernel runs the one with the least full name in Java's `String` order, not the next in model order, and a field waiting on a producer holds back no other; a pair the conditional rule leaves unordered observes it.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [self-group checkpoint](sources/fc1b-computation-table-probes.md#src-fc1b-table-self-group): `QSelfCY` against `QSelfBCY`, which differ only in the producer's name; `QSelfDeep`, `QSelfDeepRule` and `QSelfFlat`, which only the full name orders alike; `QOrderKahn` and `QOrderPass`, which a depth-first sort by name and a sweep in name order running each field as soon as its producers have run would order otherwise, respectively.
- `acceptance`: a12-dmkits' interpreter agrees with the Kernel's computed outcomes on every row of the self-group capture's run-order models: the six `QSelf` models, `QSelfDeep`, `QSelfDeepRule`, `QSelfFlat`, `QOrderKahn` and `QOrderPass`.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `dd4028afc9f612544a44e4fa64d9c7e728b2d6d2`, its evidence at `5fabfd5036070af39618efb33e9e00e14b416f45`.
- `disposition`: the interpreter at `8e7834f1d1e2f617ab60ca81f9dc0b90209db6b7` agrees with the Kernel's computed outcomes, operand errors and validation codes on every row of the self-group capture, its run-order models included ([FC1b `containing` and `self-group` review](sources/inbound-generator-november.md#src-inbound-2026-11-24)).

<a id="spec-2026-11-17-01"></a>
### SPEC-2026-11-17-01 — An operand list is scanned in authored order, one star after the other, measured

- `status`: accepted
- `canonical`: [spec/02 A.4.1](../spec/02-logic-and-formal-errors.md#a41-operand-expansion)'s operand-list paragraph.
- `delta`: Adds that a computation's field list is one stream in authored order, each operand's cells completed before the next's, a star's in row order and a filtered star's kept rows only, so two stars over one group are read star by star rather than row by row, a third operand and an unfiltered star after a filtered one included, that `FieldsNotCollectivelyFilled`'s and `NotExactlyOneFieldFilled`'s second scans restart the stream, that the operators reading every cell reach every kept cell in either order, and that under a declared-range scan a star's missing declared slots follow its own rows, before the next operand.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [star-list tables](sources/fc1b-computation-table-probes.md#src-fc1b-table-star-lists) and the [star-operator tables](sources/fc1b-computation-table-probes.md#src-fc1b-table-star-operators)' `lists` row.
- `acceptance`: a12-dmkits' interpreter agrees with the star-list capture's computed outcomes and operand errors.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `a11e8dfadc4f54766782f7e26a2724d2228e2776`, its evidence at `dd333260557c7f249258452b5e79d26611851426`.
- `disposition`: the interpreter at `c2c2d08918f13281d637347b00f1b675a3e4b21d` agrees on all 140 rows of the star-list capture and all 428 of the star-operator capture, computed outcomes, operand errors and validation codes ([FC1b `star-operators` and `lists` review](sources/inbound-generator-early.md#src-inbound-2026-11-20c)).

<a id="spec-2026-11-15-05"></a>
### SPEC-2026-11-15-05 — A computed `SumOfTerms` reads a row's term only where its filter keeps the row, measured

- `status`: accepted
- `canonical`: [spec/07 §3.10](../spec/07-repetition-and-iteration.md#310-sumofterms)'s evaluation paragraph.
- `delta`: Adds, for a computation, that the filter decides each row before its term is read, so a dropped row's rejected computed term leaves the sum computed while a kept row's aborts the computation.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [filter tables](sources/fc1b-computation-table-probes.md#src-fc1b-table-filters) (`terms`).
- `acceptance`: a12-dmkits' interpreter agrees with the filter-table capture's computed outcomes and operand errors.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `624888388918ffe75cafeb134c2852deacf76250`, its evidence at `58408eb5e898ce6c8fecc8445fab442498824edf`.
- `disposition`: the interpreter at `c2c2d08918f13281d637347b00f1b675a3e4b21d` agrees on all 365 rows of the filter-table capture, computed outcomes, operand errors and validation codes ([FC1b `filters` review](sources/inbound-generator-early.md#src-inbound-2026-11-20b)).

<a id="spec-2026-11-15-04"></a>
### SPEC-2026-11-15-04 — A computation reaching a constructed Date's runtime-range failure clears its target, measured

- `status`: accepted
- `canonical`: [spec/05 §3.1](../spec/05-dates-and-time.md#31-date)'s runtime-instant paragraph.
- `delta`: States as measured, where it was assumed, that a computation reaching a constructed Date whose model-zone midnight leaves the runtime range clears its target with `berechnungsWertFehler`, and adds that a precondition reaching it poisons its computation's scan and that under `Europe/Berlin` August 18 of 292278994 fails while August 17 constructs.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [temporal tables](sources/fc1b-computation-table-probes.md#src-fc1b-table-temporal) (`faults`).
- `acceptance`: a12-dmkits' interpreter agrees with the temporal-table capture's computed outcomes and operand errors.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `ac1692a9dd90d360c76f394d0a1de6f022eafa06`, its evidence at `ab7bfd59a3f17780ac3720b3b2ae76a57297fb22`.
- `disposition`: the interpreter, corrected at `36d9aa06cecd54f752a149508ea940cbb9cfee2c` to respect a precondition guarding a temporal overflow, agrees at `317e01031f5fbe5b5aaba1ba2707946b798a58f1` on all 58 rows of the temporal-table capture, computed outcomes, operand errors and validation codes ([FC1b `temporal` review](sources/inbound-generator-early.md#src-inbound-2026-11-19b)).

<a id="spec-2026-11-15-03"></a>
### SPEC-2026-11-15-03 — A group operand of a quantifier or count references a group target it names or contains; a lone starred root count and one fixed field under the admitting pair are admitted

- `status`: accepted
- `canonical`: [spec/07 §1.4](../spec/07-repetition-and-iteration.md#14-the-reference-set)'s group-target paragraph and [§1.7](../spec/07-repetition-and-iteration.md#17-a-group-as-error-entity)'s root-target bullet; [spec/02 A.4.9](../spec/02-logic-and-formal-errors.md#a49-static-admission-of-group-and-field-slot-operands)'s starred-operand count cell, its repeatable-root paragraph and its field-fill arity paragraph.
- `delta`: a group error target is referenced by a group-list quantifier's group operand and by a filled-group count's operand, fixed or starred, naming it or a group containing it, not only by group presence; a starred operand binds no level at or below its first star. A repeatable root is a target referenced through its own star, from a subgroup reporting `../..`, firing once at the bare root pointer while the root has no row. A lone starred repeatable root is admitted under `NumberOfFilledGroups` in a rule and counts the root's rows, the root class answering only beside another operand. One fixed field is admitted by `NoFieldFilled` and `AtLeastOneFieldFilled` and refused `MVK_PARAMSIZE_INVALIDN` by the other five field-fill quantifiers. The former wording listed only presence as a group target's reference and left the lone root and the singleton field unstated.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [FC11 fillability entities](sources/kernel-31-calibration-probes.md#src-fc11-fillability-entities) (`goals`, `targets`, `arity`).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 579 rows, and its goal rules built on these admissions pass the Kernel's model check in FC11's controls.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `47559102bfefb641e429ee26786ff083b473d895`, its evidence at `474c329f13ec1b6e695393b574d456d21c7eb609`.
- `disposition`: the interpreter agrees without correction, its sources equal to `489436a3d913fdb69ce2e7d0e490f5f0b0a3c4f6`'s, on all 579 rows of the entity capture, and every goal rule passes the Kernel's model check in FC11's controls ([FC11 review](sources/inbound-generator-early.md#src-inbound-2026-11-18b)).

<a id="spec-2026-11-15-02"></a>
### SPEC-2026-11-15-02 — A Global field joins even an empty relevant set

- `status`: accepted
- `canonical`: [spec/10 §5.2](../spec/10-validation-and-polarity.md#52-which-rules-run-and-where)'s first item and [spec/03 B.1](../spec/03-empty-and-required.md#b1-the-generated-rule-precisely)'s partial-validation paragraph.
- `delta`: the empty set reports nothing only for a model without a Global field; the Global fields join the set before the test, so an empty set beside a required Global field reports that field's rule, and a declared-required Global field reports `mandatoryField`. The former wording excluded every rule from an empty call.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [FC10 partial controls](sources/kernel-31-calibration-probes.md#src-fc10-partial-controls) (`PGlobal`'s `a0` and `PGlobalReq`'s `none0`, beside `PEmpty`).
- `acceptance`: a12-dmkits' interpreter reports `PGlobal`'s `a0` row as the Kernel does, and its partial messages agree with the partial controls' observed rows.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `489436a3d913fdb69ce2e7d0e490f5f0b0a3c4f6`, its evidence at `1e992484f7efb1c876b2c2238fd774bf5e99e9dd`.
- `disposition`: the interpreter agrees without correction, its sources equal to `3851d87999a0d24ee6825ad50feb157415418689`'s, on all 94 rows of the partial controls ([FC10 review](sources/inbound-generator-early.md#src-inbound-2026-11-18)).

<a id="spec-2026-11-15-01"></a>
### SPEC-2026-11-15-01 — A full validation that fails as a call accepts the document under neither relation

- `status`: accepted
- `canonical`: [spec/10 §2](../spec/10-validation-and-polarity.md#2-severity-is-metadata)'s failed-call paragraph and [spec/06 A.3](../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation)'s kernel 31.3.1 measured scope, and [spec/05 §3.7](../spec/05-dates-and-time.md#37-valid-and-invalid-over-a-named-type)'s String text.
- `delta`: a filled cell of a custom field type the host does not register makes full validation raise, so the document is neither message-free nor error-free; a reached unregistered `CustomCondition`, and `Valid` or `Invalid` naming an unregistered type, fail only their own rule, which reports its message; a registered validator receives the stored text before CR LF normalization, with no line-break finding ahead of it, and a cell of an unregistered type holding a placed empty text, or failing a blank or charset gate, raises nothing, the latter reporting its finding; `Valid` and `Invalid` hand a String's CR LF-normalized read to the validator instead.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [callback controls](sources/kernel-31-calibration-probes.md#src-fc9-callback-controls), [callback text](sources/kernel-31-calibration-probes.md#src-fc9-callback-text) and [callback gates](sources/kernel-31-calibration-probes.md#src-fc9-callback-gates).
- `acceptance`: a12-dmkits' sample acceptance treats a raised full validation as accepting under neither relation, and agrees with the callback controls' 59 rows, the callback text's 20 and the callback gates' 16 under each request's declared callbacks.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `e0942ab14f276b45e068ff218e032afb8a6dfb8d`, its evidence at `b6185ca5f932a45a3ea1b632afe989fd80a28449`.
- `disposition`: the interpreter is corrected at `5ea9af5977768f82c23e74846d25339d0d315392` and `3851d87999a0d24ee6825ad50feb157415418689`: a reached missing condition or named validator fails its rule, and a filled cell of an unregistered type fails the whole call, reported as `ValidationFailedError` and accepted under neither relation; it agrees with all 95 rows of the four callback captures ([FC9 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-17)).

<a id="spec-2026-11-14-17"></a>
### SPEC-2026-11-14-17 — A declared pattern runs under Java's default flags; a supplementary character in its source draws the repertoire notification; the charset finding preempts pattern and maximum-length findings

- `status`: accepted
- `canonical`: [spec/06 §7](../spec/06-strings-and-enumerations.md#pattern-admission-and-execution)'s default-flag paragraph and its supplementary-source bullet, [spec/06](../spec/06-strings-and-enumerations.md#stored-value-checking-and-normalization)'s formal-check measured scope, and [spec/01 §1.1](../spec/01-data-model.md#the-models-own-texts-meet-the-default-charset)'s field row and surrogates bullet.
- `delta`: the dot refuses LF, CR, NEL, LS and PS; `\d`, `\s` and `\w` are ASCII-only; no canonical equivalence applies; reluctance and outer anchors change no whole-value answer; a supplementary character anywhere in a declared pattern, `U+10FFFF` included, draws the field's codeless repertoire notification in place of `MVK_PATTERN_INVALID`, even when Java rejects the source; the same default-flag classes hold in a pattern condition; on one String value the charset finding preempts a pattern and a declared maximum-length finding, and a pattern finding preempts a declared maximum-length finding; other pairs stay unmeasured.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [pattern sweep](sources/kernel-31-calibration-probes.md#src-fc8-pattern-sweep), [pattern controls](sources/kernel-31-calibration-probes.md#src-fc8-pattern-controls), [pattern review](sources/kernel-31-calibration-probes.md#src-fc8-pattern-review) and [pattern compositions](sources/kernel-31-calibration-probes.md#src-fc8-pattern-compositions).
- `acceptance`: a12-dmkits' interpreter agrees with the sweep's ten rows field by field, the controls' 86 rows, the review's 24 rows and the compositions' eleven, and its portable model checker (`model check --engine portable`) gives the admission models' notifications and the review's `PatFvn-noPattern` refusal, or records per row why its account differs, a Java-compile verdict off the JVM included.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `2f325c2b1ae723b2453a9e2818fbbc74b1803d7c`, its evidence at `2eec6ac9cfb6361630a7dc100e73afad9e3c1ed9`.
- `disposition`: the interpreter agrees, without correction, with the sweep's ten rows field by field, the controls' 86 rows and the admitted `PAdm-AEmojiEsc` row, the review's 24 and the compositions' eleven, `PatComp`'s computed outcomes included. The portable checker, on the JVM and under Node alike, refuses `PatFvn-noPattern` with `MVK_NO_CONVERT_IN_NUMBER` at `/P/NotTwelve` as the Kernel does, and reports the seven `PAdm` models `INCONCLUSIVE`, incomplete and without findings, recording per row its two disclosed gaps: a declared pattern lies outside the repertoire carriers it enumerates, and it gives no Java-compile verdict, off the JVM included; its evidence is at `1c34120966015352dbaa47e9bea1afcb36cc8e79`. [FC8 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-16c).

<a id="spec-2026-11-14-16"></a>
### SPEC-2026-11-14-16 — The group-list pair over any starred field is the field-fill quantifier; further refusals and resolved reads

- `status`: accepted
- `canonical`: [spec/02 §1 A.4.9](../spec/02-logic-and-formal-errors.md#a49-static-admission-of-group-and-field-slot-operands)'s table and pair paragraph, [spec/06 §8 B.4](../spec/06-strings-and-enumerations.md#b4-scalar-membership-is-a-singleton-specialization-not-boolean-negation-), [spec/05 §6.3 and §8.4](../spec/05-dates-and-time.md#84-construction-and-equality), [spec/04 §4.5](../spec/04-numbers-and-decimals.md#45-number-valued-sources) and [spec/07 §3.10](../spec/07-repetition-and-iteration.md#310-sumofterms).
- `delta`: `NoGroupFilled` and `AtLeastOneGroupFilled` whose list holds a starred field beside any other operand read its field and fixed-group operands as `NoFieldFilled` and `AtLeastOneFieldFilled` do over that list, in rules and computation preconditions, while a starred group keeps its group-list reading, so its empty created row counts as filled and an invalid cell inside the row neither unfills nor poisons it, in rules and preconditions, beside one or two starred groups (narrowed 2026-11-16 by a12-dmkits' [empty-row counterexample](sources/kernel-31-calibration-probes.md#src-fc7-group-list-empty-row) and extended by the [composition capture](sources/kernel-31-calibration-probes.md#src-fc7-group-list-composition)); a `Having` filter on a starred group is refused `MVK_NO_GROUPS_ALLOWED`, a fixed group below a star in the trio `MVK_NO_WILDCARDS_G_ALLOWED`, and a starred subject of the scalar value-list forms `MVK_NO_WILDCARDS_ALLOWED`; `ValueAsDate` resolves a stored omitted day to the month's first or last day, `DateRange` and `FieldValueAsNumber` compute as their rule reads predict, and a filtered `SumOfTerms` adds only instantiated rows above a reopened product of 100 too.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [operator-control checkpoint](sources/kernel-31-calibration-probes.md#src-fc7-operator-controls), [empty-row counterexample](sources/kernel-31-calibration-probes.md#src-fc7-group-list-empty-row) and [composition capture](sources/kernel-31-calibration-probes.md#src-fc7-group-list-composition).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 381 rows, computed outcomes included, and with the counterexample's document and the composition capture's five, and its specification states the refusals, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `7e5825086e072a2fa490d637df89774079ae8702`, its evidence at `a19d8a5f2d6b3c7d0d4cba7809fab8354a3a07e4`.
- `disposition`: the interpreter agrees with the capture's 381 rows, computed outcomes included, the counterexample's document and the composition capture's five, after peer fix `93e8148de` (category runtime); its specification states the refusals. [FC7 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-16b).

<a id="spec-2026-11-14-15"></a>
### SPEC-2026-11-14-15 — The group-list pair over starred fields is the field-fill quantifier; further star refusals and empty reads

- `status`: accepted
- `canonical`: [spec/02 §1 A.4.9](../spec/02-logic-and-formal-errors.md#a49-static-admission-of-group-and-field-slot-operands)'s table and pair paragraph, [spec/08 §3.2 and §3.3](../spec/08-paths-and-references.md#33-a-field-named-as-an-operators-parameter), [spec/07 §3.10](../spec/07-repetition-and-iteration.md#310-sumofterms), [spec/05 §6.3 and §8.4](../spec/05-dates-and-time.md#84-construction-and-equality), and the F, T and N cells of [spec/14](../spec/14-operator-reference.md#having-filter-effect) they decide.
- `delta`: `NoGroupFilled` and `AtLeastOneGroupFilled` over starred fields, filtered or not, give exactly what `NoFieldFilled` and `AtLeastOneFieldFilled` give; `GroupFilled` and `GroupNotFilled` refuse a fixed group below a star, and `FieldValueAsNumber` and the field forms a starred field, each `MVK_NO_WILDCARDS_ALLOWED`; a filtered `SumOfTerms` reopens no declared slot; an empty `ValueAsDate` source and an empty `DateRange` endpoint leave a comparison unevaluated.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [operator-shape checkpoint](sources/kernel-31-calibration-probes.md#src-fc7-operator-shapes).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's 47 rows and its specification states the refusals, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `7e5825086e072a2fa490d637df89774079ae8702`, its evidence at `a19d8a5f2d6b3c7d0d4cba7809fab8354a3a07e4`.
- `disposition`: the interpreter agrees with the capture's 47 rows after peer fix `0de70de55` (group-list dispatch), and its specification states the refusals. [FC7 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-16b).

<a id="spec-2026-11-14-14"></a>
### SPEC-2026-11-14-14 — `Length`, `FieldValueAsString` and the category read refuse a starred field

- `status`: accepted
- `canonical`: [spec/08 §3.3](../spec/08-paths-and-references.md#33-a-field-named-as-an-operators-parameter)'s parameter table, the `n/a` basis of [spec/14's filter-effect column](../spec/14-operator-reference.md#having-filter-effect), and the possibly-causing groups' "Given" bullet of [spec/01](../spec/01-data-model.md#the-possibly-causing-groups).
- `delta`: The parameter table gains a starred-field column: `Length` and `FieldValueAsString` draw `MVK_NO_WILDCARDS_ALLOWED`, as the bracketed category read `[F -> Category]` does under §3.2's star gate, so the three operators' F, X and T cells move from `not stated` to `n/a`. The "Given" bullet loses a contrast with a rule-level `NotAllGroupsFilled(G*)`, which the model check refuses.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, rows `s3-len-star`, `s3-fvs-rowsstar` and `s3-cat-rowstar` of the [static-class batch](sources/group-count-topology.md#src-k22-static-classes) as [re-run on 31.3.1](sources/kernel-31-calibration-probes.md#src-kernel-313-recapture).
- `acceptance`: a12-dmkits' specification states the three refusals, or records why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `7e5825086e072a2fa490d637df89774079ae8702`, its evidence at `a19d8a5f2d6b3c7d0d4cba7809fab8354a3a07e4`.
- `disposition`: no row; a12-dmkits' specification states the model check's refusal of starred scalar reads, and `OperatorShapeAdmissionTest.rejectedStarredModelsRetainTheirKernelAdmissionErrors` requires `MVK_NO_WILDCARDS_ALLOWED` for each of the three. [FC7 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-16b).

<a id="spec-2026-11-14-13"></a>
### SPEC-2026-11-14-13 — A constructed Date whose midnight leaves the millisecond range fails at runtime

- `status`: accepted
- `canonical`: [spec/05 §3.1](../spec/05-dates-and-time.md#31-date)'s reality paragraph, and the runtime-failure list of [spec/12 §3.1](../spec/10-validation-and-polarity.md#31-truth-testing-and-message-classification).
- `delta`: The paragraph said a year beyond the host's range makes the Date unreal, with the range's end unmeasured. It now states that a constructed year starts at 1, that reality is judged first, and that a real label whose model-zone midnight leaves the signed 64-bit epoch-millisecond range is a runtime failure, a VALUE rule failure with empty reference sets under `<`, `Valid` and `Invalid` alike, with the UTC endpoint between August 17 and 18 of year 292278994; only a year above 999999999, which only the extensible String reaches, stays unreal, as the Kernel's conversion helper shows.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [constructor checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-constructor-boundaries), re-running a12-dmkits' own FC2 constructor probes.
- `acceptance`: a12-dmkits' interpreter agrees with the capture's ten rows, messages and empty reference sets included, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `853d6eca703f7d130410e619ed77e62e5c98e08f`, on its local `feature/q2` branch, its evidence at `51091a3c6c9594c5207f59fad3f08dbf445fc8c2`.
- `disposition`: Reconciled by peer fix `37c531bc9`: at that revision the interpreter agrees with the ten constructed-Date rows, empty reference sets included, where its baseline agreed on seven. [FC2 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-14b).

<a id="spec-2026-11-14-12"></a>
### SPEC-2026-11-14-12 — A root field required only with its parent waits for root content

- `status`: accepted
- `canonical`: [spec/03 §B.1](../spec/03-empty-and-required.md#b1-the-generated-rule-precisely)'s "Parent-filled" paragraph.
- `delta`: A field directly below a root group under `relativeToParent` was unmeasured; its parent is the root group, so its requirement fires once the root holds content and not on an empty document, where an absolutely required field's does.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [relative-requiredness checkpoint](sources/kernel-31-calibration-probes.md#src-fc5-relative-requiredness).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's `RRoot` rows, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `8741b0a3d3de15a873fc3cb383cd7ce094596da0`, its evidence at `17077cd3ee3dc7698c0979c19d60c5849e699809`.
- `disposition`: the interpreter agrees with the capture's `RRoot`, `RRoot-noForbid`, `RRoot-noNeedZ` and `RRoot-noReq` rows without a correction. [FC5/FC6 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-16).

<a id="spec-2026-11-14-11"></a>
### SPEC-2026-11-14-11 — A filtered overlap scan keeps its one-row lookahead in validation

- `status`: accepted
- `canonical`: [spec/05 §8.6](../spec/05-dates-and-time.md#86-overlap-evaluation)'s lookahead paragraph.
- `delta`: The paragraph named the computation iterator only; it now states that validation's scan prefetches the same kept successor and decides there, so a filter failure two rows past the deciding overlap stays unread and fails no rule, with the four-row witness for each operator.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [year-shift range checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-year-shift-range), re-running a12-dmkits' own FC2 boundary probes.
- `acceptance`: a12-dmkits' interpreter agrees with the capture's twelve `overlap-…` rows, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `853d6eca703f7d130410e619ed77e62e5c98e08f`, on its local `feature/q2` branch, its evidence at `51091a3c6c9594c5207f59fad3f08dbf445fc8c2`.
- `disposition`: Reconciled by peer fix `a8afdecfc`: at that revision the interpreter agrees with the twelve overlap rows, keeping the deciding prefix and one kept successor in full validation, where its regression reproduced three disagreements. [FC2 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-14b).

<a id="spec-2026-11-14-10"></a>
### SPEC-2026-11-14-10 — The runtime calendar runs through year 0 and below to the millisecond range, reading the year of era

- `status`: accepted
- `canonical`: [spec/05 §2.7](../spec/05-dates-and-time.md#27-calendar-basis)'s year-0 paragraph, and the runtime-failure list of [spec/12 §3.1](../spec/10-validation-and-polarity.md#31-truth-testing-and-message-classification).
- `delta`: Adds that shift landings at year 0 and below are ordinary proleptic dates for leap years, differences and comparisons; that `YearFromDate` reads the year of era; that a Date target renders and judges the year of era, storing year −2000 as `2001`; and that a landing outside the signed 64-bit epoch-millisecond range is a runtime failure, a VALUE rule failure in validation and a `berechnungsWertFehler` clear in computation.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [year-shift range checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-year-shift-range).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's six `shift…` rows and its `Era…` rows, computed outcomes, formal-error channel and validation codes, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `853d6eca703f7d130410e619ed77e62e5c98e08f`, on its local `feature/q2` branch, its evidence at `51091a3c6c9594c5207f59fad3f08dbf445fc8c2`.
- `disposition`: Reconciled by peer fix `65c004f3f`: at that revision the interpreter agrees with the six shift rows and the 48 era rows, where its baseline agreed on 19 of 54. [FC2 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-14b).

<a id="spec-2026-11-14-09"></a>
### SPEC-2026-11-14-09 — The four `…Value` field forms read an empty field as 0

- `status`: accepted
- `canonical`: [spec/04 §2](../spec/04-numbers-and-decimals.md#2-rounding)'s field-form sentence and the four field forms' empty-read cells of [spec/14](../spec/14-operator-reference.md#empty-read).
- `delta`: Settles the cells that were `not stated`: `AbsValue`, `RoundDownValue`, `RoundUpValue` and `RoundAccountingValue` read an absent or empty field as the fillable 0 in rules, operations and computation preconditions, a rule over an instance without content staying silent.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [Q3 target-class checkpoint](sources/kernel-31-calibration-probes.md#src-q3b-computation-table-classes).
- `acceptance`: a12-dmkits' interpreter agrees with the capture's `QValue` rows, computed outcomes, formal-error channel and validation codes, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `50746e62a7d7ee3c72b1b02b177559368278432c`, its evidence at `3997313fa94c22edaead3108b19f88ce9e2e16c1`.
- `disposition`: the interpreter agrees with the q3b capture's rows without a correction. [FC1 tables handback review](sources/inbound-generator-early.md#src-inbound-2026-11-15a).

<a id="spec-2026-11-14-08"></a>
### SPEC-2026-11-14-08 — A non-Number comparison in a computation precondition holds neither way on an unfilled operand

- `status`: accepted
- `canonical`: [spec/09 §2](../spec/09-computations.md#2-separate-operations-and-the-three-outcomes)'s non-Number precondition bullet.
- `delta`: Adds that `==` and `!=` of a String, Enumeration or Boolean in a computation precondition both fall through on an unfilled operand, a computed target's included, while `Length` reads `0` and `NumberOfFilledFields` skips it, and that such a left operand leaves `And`'s right operand unread and makes `Or` read it; the clause before stated the Number rule only.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [Q3 target-class checkpoint](sources/kernel-31-calibration-probes.md#src-q3b-computation-table-classes).
- `acceptance`: a12-dmkits' interpreter agrees with the Q3 target-class capture's `StrRead`, `EnRead`, `BoRead`, `StrEq`, `LenRead` and `CountRead` rows and its `QAnd` rows, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `50746e62a7d7ee3c72b1b02b177559368278432c`, its evidence at `3997313fa94c22edaead3108b19f88ce9e2e16c1`.
- `disposition`: the interpreter agrees with the q3b capture's rows without a correction. [FC1 tables handback review](sources/inbound-generator-early.md#src-inbound-2026-11-15a).

<a id="spec-2026-11-14-07"></a>
### SPEC-2026-11-14-07 — Declarations for one target concatenate in the model's element walk, across groups

- `status`: accepted
- `canonical`: [spec/09 §5.3](../spec/09-computations.md#53-selection-across-alternatives-and-declarations)'s combined-table paragraph.
- `delta`: Adds that the order of the combined table is the model's element walk, so a declaration in a child group listed before the root's own declaration for a root target is scanned first and one listed after it later, whatever the names.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [Q3 target-class checkpoint](sources/kernel-31-calibration-probes.md#src-q3b-computation-table-classes).
- `acceptance`: a12-dmkits' interpreter agrees with the Q3 target-class capture's `QTable2` and `QTable3` rows, computed outcomes and formal-error channel, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `50746e62a7d7ee3c72b1b02b177559368278432c`, its evidence at `3997313fa94c22edaead3108b19f88ce9e2e16c1`.
- `disposition`: the interpreter agrees with the q3b capture's rows without a correction. [FC1 tables handback review](sources/inbound-generator-early.md#src-inbound-2026-11-15a).

<a id="spec-2026-11-14-06"></a>
### SPEC-2026-11-14-06 — A yearless value completes only from year 1 within the millisecond range

- `status`: accepted
- `canonical`: [spec/05](../spec/05-dates-and-time.md#where-a-yearless-value-gets-its-year)'s Base Year paragraphs after the completion table.
- `delta`: the yearless completion bounds, in four parts.
  - `completion`: every read completing a stored `MM` Date or fragment, a month-only range endpoint, an omitted-year constant or a `BaseYear` range bound faults below Base Year 1 and where the completed date leaves the millisecond range, reads that use no year included, while their documents stay admitted and a presence test reads such a cell as filled (stated 2026-12-04 from the carriers rows `RBY` and `RyBY`, which the accepted review covered, so it asks nothing new). A comparison reaching such a constant faults directly, as a precondition and in a `Having` filter, a computation's even over an empty field or no row. A `BaseYear` range bound's fault is measured below 1 and beyond ±999999999, not at the millisecond range's edge, and reaches each measured reader: extractors, comparisons, `Having` filters and numeric atoms, day differences, Date targets and a constructed Date's component.
  - `dayMonth`: a stored `MM-dd`, `MMdd`, `ddMM` or `dd.MM.` Date or `MM-dd` fragment draws `datumFormatFalsch` outside 1 to 9999. From 10000, wherever it completes to a runtime instant, it reads as empty, its computations storing what they store for an empty one. A computed `MM-dd` target from 10000 errors with its text while the call completes. The day-and-month DateRanges are range format failures at every Base Year outside 1 to 9999.
  - `baseYear`: the date-typed `BaseYear` is its year's 1 January below 1 to every reader, a Date target computing it erroring with its year-of-era text, and no date beyond ±999999999, read as empty. A Base Year whose 1 January leaves the millisecond range within ±999999999 fails the model's runtime.
  - `former`: the former wording read Base Year 10000's `MM-dd` computation as storing 0 without naming the empty reading and stated no year beyond 10000.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [Base Year bounds checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-base-year-bounds), after a12-dmkits' observation `a12-dmkits-agent-20261114T064335Z-fc2-baseyear-observation`, the [Base Year carriers checkpoint](sources/kernel-31-calibration-probes.md#src-fc2b-base-year-carriers), the [Base Year reads checkpoint](sources/kernel-31-calibration-probes.md#src-fc2b-base-year-reads), the [Base Year bound routes checkpoint](sources/kernel-31-calibration-probes.md#src-fc2b-base-year-bound-routes) and the [Base Year date readers checkpoint](sources/kernel-31-calibration-probes.md#src-fc2b-base-year-date-readers).
- `acceptance`: a12-dmkits' interpreter agrees with the five captures' rows, validation codes and computation outcomes, or records per row why its account differs, and refuses a model of the failing band; under FC2 a model declaring a Base Year outside 1 to 9999 is refused, so this entry gates no FC2 answer, and FC2b's request carries it.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `1397fd3e27080bf19e12b4dde17f8debcc9acbba`
- `disposition`: accepted 2026-11-25 by the [FC2b final handback review](sources/inbound-generator-november.md#src-inbound-2026-11-25b); the interim review verified the captures' rows and the failing band's refusal, the final review the 66 inherited obligations.

<a id="spec-2026-11-14-05"></a>
### SPEC-2026-11-14-05 — A temporal key matches only its own stored spelling, and a non-repeatable nomination's content is group presence's

- `status`: accepted
- `canonical`: [spec/08](../spec/08-paths-and-references.md#key-identity-at-lookup)'s key identity at lookup and [spec/03 §B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique)'s non-repeatable nomination paragraph.
- `delta`: Adds the runtime measurement that a temporal key selects only a row whose index stores its own spelling, a Date key of another format or a DateTime key naming the same instant reading the empty target, and that a non-repeatable nomination's mandatory check reads spec/07 §5.1's content, a repeatable child row, empty or filled, and a filled nested group arming it and an empty nested group not; its rows also show a field-valued key read in each row of a sibling repeatable group selecting the row its own key names and firing on that group's declared slots without rows, a rule inside the indexed group whose only reads of it are keyed running once rather than per row, and a Number index's literal keys `5`, `05`, `5.00` and `5.0` selecting one row.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [key checkpoint](sources/fc3c-index-key-probes.md#src-fc3-index-keys).
- `acceptance`: a12-dmkits' interpreter agrees with the key capture's 30 rows, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `09a5d5d615c2ed36642ba81963bc9c8f923c3ff5`, on its local `feature/q2` branch, its evidence at `c01a3b43eaf29f09730a5ae94e6cb9833aee2ac1`.
- `disposition`: Reconciled by a12-dmkits' fix `77d2f842170a449166ee023308e936e67a806c52`, which keeps the selected iteration's content when it reconstructs a selected error address: at that revision the interpreter agrees with the key capture's 30 rows, both strategies. [FC3 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-15).

<a id="spec-2026-11-14-04"></a>
### SPEC-2026-11-14-04 — A non-repeatable index nomination's default replaces its mandatory check and is read by validation's readers, and a compute call judges the nomination's content through referenced fields alone

- `status`: accepted
- `canonical`: [spec/03 §B.4](../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique)'s non-repeatable nomination paragraph and [spec/09 §1](../spec/09-computations.md#1-the-ground-rules)'s index-target rule, pointed to from [spec/10 §5.3](../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set)'s index-default staging.
- `delta`: Adds that validation's readers see a staged index default, measured on a computation's generated validation rule, `FieldNotFilled` and a starred `NumberOfFilledFields`, which counts a repeatable lone row's default and does not fire over two rows with empty keys. Adds that a non-repeatable nomination whose Enumeration declares an `sValue` draws no `mandatoryField` wherever that check would fire, in every instance of its group, each outer row's included; the `sValue` is read there; an absent or empty group instance is unaffected, an explicitly mandatory nomination receives no default, and a padded or blank `sValue` is staged as written, filled and equal to no value. A compute call counts as the nominating group's content only filled cells of fields some computation of the model references, statically: where the check fires there, the empty key draws `mandatoryField` among the operand errors and a read of it poisons, or under an `sValue` reads the `sValue`; elsewhere it reads as a clean empty, a Number as 0. A repeatable row below the nomination counts only when a computation references a field of its group, an empty row included, a computation only targeting a field there referencing it through its implicit row guard's group read even behind a false guard, and a computed field never counts. The former wording had a computation read the field as a clean empty under every `sValue` and report the finding beside any other content. A computation writing a fixed group's nominated key draws `MVK_ERROR_INDEX_AS_CALCULATED_FIELD`, as one writing a repeatable group's index does ([computed key](sources/fc1b-computation-table-probes.md#src-fc1b-index-computed-key)).
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [index-default checkpoint](sources/fc3c-index-key-probes.md#src-fc3-index-default), [default reads](sources/fc3b-index-default-probes.md#src-fc3b-index-default-reads), [table admission](sources/fc1b-computation-table-probes.md#src-fc1b-table-admission) (`index`, `gate`) [index layouts](sources/fc1b-computation-table-probes.md#src-fc1b-index-layouts) and the [row target](sources/fc1b-computation-table-probes.md#src-fc1b-index-row-target), a12-dmkits' measurement re-run here.
- `acceptance`: a12-dmkits' interpreter agrees with the index-default capture's 34 rows and the default-reads capture's 9, validation codes and computation outcomes, and with the table-admission capture's `QIndex`, `QIdxKind` and `Gate` and the two layout captures' and the row-target capture's computation outcomes and operand errors, and refuses both computed-key models with `MVK_ERROR_INDEX_AS_CALCULATED_FIELD`, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `ce5f68b01ce678654911a6aeef11036d8467703f`, for the table-admission capture; `eeac382bcfb06513155b8764c3259e37b57c3c26`, for the layout, inner, row-target and computed-key captures; `9feffd2ba03522772068910902a25af0cffcbecb`, for the index-default and default-reads captures.
- `disposition`: accepted 2026-11-25: the table-admission portion by the [FC1b `admission` review](sources/inbound-generator-early.md#src-inbound-2026-11-18c), the layout, inner and row-target portion by the [FC1b `index` review](sources/inbound-generator-early.md#src-inbound-2026-11-19), and the index-default and default-reads portion by the [FC3b final handback review](sources/inbound-generator-november.md#src-inbound-2026-11-25c), the interpreter corrected at `7b82031e7` and agreeing on all 106 rows of FC3b's five captures.

<a id="spec-2026-11-14-03"></a>
### SPEC-2026-11-14-03 — An empty semantic-index key reads as no match, the keyed read's traversal and temporal gate, and the open K cells

- `status`: accepted
- `canonical`: [spec/08 §4.1](../spec/08-paths-and-references.md#41-what-a-semantic-index-read-yields)'s validation-read table and [spec/14](../spec/14-operator-reference.md)'s T and D cells of `[F For key]` and its K cells with the `slot refused` class.
- `delta`: Adds that an empty field-valued key over a clean column reads the target kind's empty value, as a key no row carries does, measured with and without a non-matching row, states the keyed read's traversal as the instantiated rows, since a declared slot beyond them carries no key and an empty key selects nothing, states its temporal gate as the plain read's, every class admitted and a partial precision refused, and states 54 open K cells: a keyed operand is selected in every slot measured but `CurrentRepetition`'s and `SumOfTerms`' group slots, and a category operand is refused by the category gate or, where the slot's kind or star gate refuses the Enumeration field itself, by that gate.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [FC3 index-control](sources/fc3c-index-key-probes.md#src-fc3-index-controls) , [keyed-read gate](sources/fc3c-index-key-probes.md#src-fc3-keyed-read-gates) and [keyed and category sweep](sources/fc3c-index-key-probes.md#src-fc3-k-operand-gates) checkpoints.
- `acceptance`: a12-dmkits' interpreter agrees with the index-control capture's 28 rows, and its static account with the keyed-read gate capture's 20 rows and the sweep's 198, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `09a5d5d615c2ed36642ba81963bc9c8f923c3ff5`, on its local `feature/q2` branch, its evidence at `c01a3b43eaf29f09730a5ae94e6cb9833aee2ac1`.
- `disposition`: Reconciled without a peer fix: at that revision the interpreter agrees with the index-control capture's 28 rows, both strategies, and the portable checker's static account gives every one of the keyed-read gate's 20 and the sweep's 198 rows a recorded disposition: 61 matching refusals, 156 inconclusive and one other refusal class on `dday-cat`, which a12-dmkits' DG188 carries to FC3c. [FC3 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-15).

<a id="spec-2026-11-14-02"></a>
### SPEC-2026-11-14-02 — The stored-text domain of every temporal declaration: skipped wall times, blanks, year zero, extra range pieces, wrapping-pair order and the UTC Julian reading

- `status`: accepted
- `canonical`: [spec/05's stored temporal text](../spec/05-dates-and-time.md#stored-temporal-text), [§8.1](../spec/05-dates-and-time.md#81-declaration-and-stored-text) and [§8.2](../spec/05-dates-and-time.md#82-the-two-stage-runtime-reading); [spec/06](../spec/06-strings-and-enumerations.md#stored-value-checking-and-normalization)'s blank-code scope.
- `delta`: Corrects a skipped wall time from a format error to a value; adds that a blank around a valid temporal value draws the blank codes, that year `0000` is unreal, that range conversion ignores pieces after the second, that an uninterpreted wrapping day-and-month range under a Base Year asks reality before order, that a range's order check compares endpoints as read, a UTC Julian leap day as its instant's date, that under UTC a Julian leap Base Year admits a yearless `02-29` the floor then refuses, and that a stored skipped wall label is, for every reader, the stored label one gap later, its hour and its stored-text identity included, that an interpreted sharing class's effective format writes and reads its stored values, that Berlin's skipped midnight of 1893-04-01 is admitted as a stored Date and a range endpoint, and that a format-less declaration stores its kind's default spelling alone.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, the [stored-text domain](sources/kernel-31-calibration-probes.md#src-fc2-stored-text-domain), [controls](sources/kernel-31-calibration-probes.md#src-fc2-sample-controls), [effective-spelling](sources/kernel-31-calibration-probes.md#src-fc2-effective-spelling) and [format-less](sources/kernel-31-calibration-probes.md#src-fc2-format-less) checkpoints.
- `acceptance`: a12-dmkits' interpreter accepts each of the domain capture's 1,614 rows in seven worlds exactly when the Kernel does and agrees with the controls capture's `Gap` rows and the effective-spelling capture's 44 rows and the format-less capture's 23 rows, and its test data generator emits only the effective format's renderings of stored values, the declared format but for an interpreted DateRange, or a12-dmkits records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `853d6eca703f7d130410e619ed77e62e5c98e08f`, on its local `feature/q2` branch, its evidence at `51091a3c6c9594c5207f59fad3f08dbf445fc8c2`.
- `disposition`: Reconciled by peer fixes `5b4741fc0` (range conversion), `19244d7b4` (placed endpoints), `2c7208270` (ingested DateTime normalization) and `0506715f5` (raw DateTime keys): at that revision the interpreter agrees with the domain capture's 1,614 rows in seven worlds, the four `Gap` rows, the effective-spelling capture's 44 rows and the format-less capture's 23, where its baseline disagreed on 52 calls, and FC2's gate 2 checks every witness's rendering. [FC2 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-14b).

<a id="spec-2026-11-14-01"></a>
### SPEC-2026-11-14-01 — Temporal operand gates over every declaration class, starred temporal constructions and shifts, and stored-text `RepetitionNotUnique` keys

- `status`: accepted
- `canonical`: [spec/05 §9.3](../spec/05-dates-and-time.md#93-operators-measured-over-every-declaration-class) and its §2.9 starred-operand paragraph; [spec/14](../spec/14-operator-reference.md)'s D cells and the constructors', validity checks' and shifts' T, F and X cells; [spec/07 §6](../spec/07-repetition-and-iteration.md#6-repetitionnotunique-precisely-)'s key kinds and participation; [spec/01 §1.2](../spec/01-data-model.md#12-model-consistency-rules)'s precision-format scope.
- `delta`: Extends the account where spec/14 said `not stated`: per operator, which temporal declaration classes a rule check admits and which class it draws otherwise; no `Date`, `Time` or `DateTime` construction, validity check over `Date(...)` or shift takes a starred operand; a partial precision is admitted on the three complete-date formats alone; `RepetitionNotUnique` admits temporal, DateRange, Boolean and Confirm keys and fires on equal stored text.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, [FC2 operand-gate checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-temporal-operand-gates).
- `acceptance`: a12-dmkits' interpreter agrees with the key capture's 80 runtime rows; the gate capture's 1,117 rule rows are static verdicts, which its test data generator takes from the 31.3.1 model check it runs before admission, so a12-dmkits' spec states them and no interpreter verdict judges them; or a12-dmkits records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `853d6eca703f7d130410e619ed77e62e5c98e08f`, on its local `feature/q2` branch, its evidence at `51091a3c6c9594c5207f59fad3f08dbf445fc8c2`.
- `disposition`: Reconciled without a peer fix: at that revision the interpreter agrees with the key capture's 80 runtime rows, both strategies, and a12-dmkits' FC2 record states that the 1,117 static operand-gate rows belong to the Kernel model check its generator runs before admission. [FC2 handback review](sources/inbound-generator-early.md#src-inbound-2026-11-14b).

<a id="spec-2026-11-13-01"></a>
### SPEC-2026-11-13-01 — A power's scale-range raise ends a computation from a `SumOfTerms` term, a `Having` filter and a precondition too

- `status`: accepted
- `canonical`: [spec/04 §3](../spec/04-numbers-and-decimals.md#3-arithmetic-domain-failures-are-consumer-sensitive)'s computation bullet.
- `delta`: Extends SPEC-2026-11-12-01's computation consumer beyond the operation's own arithmetic: a raise reached in a `SumOfTerms` term, which a division by zero there does not do, in a `Having` filter of the operation, or in a precondition ends the computation with `berechnungsWertFehler` at its target and poisons its readers; in a precondition it aborts the scan instead of falling through to a later alternative that holds. A raise behind an `And` already decided is never reached.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, both strategies agreeing, [raise-placement checkpoint](sources/kernel-31-calibration-probes.md#src-raise-placement).
- `acceptance`: a12-dmkits' interpreter reproduces the kernel's computed outcomes and formal-error channel on all 5 rows of the capture, or records per row why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `53a6563de0c6b81b2f59e3ef56c550df1da675ba`.
- `disposition`: handed off on 2026-12-16 in `a12-kernel-lean-20261216T000541Z-o40l`; accepted 2026-12-18: its interpreter agrees with all 5 rows, compared with the dynamic Kernel and replayed against the archived observations of both strategies, by a12-dmkits' run at that clean revision with dmtool 0.16.0 and Kernel 31.3.1, reported in `a12-dmkits-20261218T135430Z-9ak9` and not rerun here.

<a id="spec-2026-11-10-01"></a>
### SPEC-2026-11-10-01 — A document may write a value as a native `true`, `false` or `null`, and a Boolean field reads native `true` and `false` as its tokens

- `status`: accepted
- `canonical`: [spec/01 §2.3](../spec/01-data-model.md#23-reading-a-document-from-json)'s unquoted-value bullet.
- `delta`: Withdraws the statement that every unquoted document value must be a JSON number, which contradicted the same section's dropped boolean and `null` members: the JSON literals `true`, `false` and `null` are read, and a Boolean field takes native `true` and `false` as its tokens; whether a `null` field is absent or present-empty stays unmeasured. Test data generator witnesses for `test-data-v1` write a Boolean value natively.
- `basis`: Kernel 30.8.1 at a12-dmkits `ad4d5ff64`, [Boolean first-filled checkpoint](sources/evaluation-and-application-routes.md#src-firstfilled-string-boolean-runtime), re-run on kernel 31.3.1 at a12-dmkits `505683610` ([re-capture](sources/kernel-31-calibration-probes.md#src-kernel-313-recapture)).
- `acceptance`: a12-dmkits' document reader reads native `true` and `false` on a Boolean field as its tokens and reads a document carrying `null`, or records why its account differs.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `327f1c061ecd2ff7217ba0808d1d693975ffb81a`, on its local `feature/q2` branch.
- `disposition`: Reconciled without a peer fix: a12-dmkits' document reader already read native `true` and `false` on a Boolean field as its tokens and read a document carrying `null` on a declared field, each against the Kernel's document serializer and dynamic-Groovy full validation, the quoted twins writing back the same native literals (`A12JsonIngressDiffTest.nativeBooleanTokensAndNullReadThroughBothDocumentReaders`); whether a `null` field is absent or present-empty stays unmeasured, and test data generator witnesses write no `null`.

<a id="spec-2026-11-12-01"></a>
### SPEC-2026-11-12-01 — A power's scale-range raise also comes from a comparison's rescale of an in-range result, reaches the rule past any sibling operand, fails WARNING rules and partial validation alike, and ends a computation

- `status`: accepted
- `canonical`: [spec/04 §3](../spec/04-numbers-and-decimals.md#3-arithmetic-domain-failures-are-consumer-sensitive)'s power-range paragraphs and [spec/10 §3.1](../spec/10-validation-and-polarity.md#31-truth-testing-and-message-classification)'s power case.
- `delta`: Extends the KF690 account with the measured bound of the scale range, a second raise at a comparison's or a target's rescale of a power result inside that range, the raise reached past a malformed, empty or zero-divided sibling on either side, WARNING severity and partial validation under the same handler, and the computation consumer, where the raise ends evaluation and invalidates the Number target with `berechnungsWertFehler` instead of acting as a domain failure.
- `basis`: Kernel 31.3.1 at a12-dmkits `505683610`, both strategies agreeing, [power-range checkpoint](sources/kernel-31-calibration-probes.md#src-power-scale-range).
- `acceptance`: a12-dmkits' interpreter reproduces the kernel's messages and computed outcomes on all 26 rows of the capture's six requests, or records per row why its account differs. IV-P7's KF690 repair at a12-dmkits `db0dac19a` covers only the raise inside the power under full validation of an ERROR rule.
- `introducing commit`: first commit containing this stable entry ID, resolved by the ledger contract above.
- `reviewed a12-dmkits revision`: `73a86745c945ce0a6dbbd9722a6969f2fe5108fc`, on its local `feature/q2` branch.
- `disposition`: Reconciled by a peer fix (a12-dmkits IF469, KF690 extended): its JVM interpreter now keeps the host's rescale failure at a comparison, a tolerance, a rounding and a computed target's store, failing the rule under its own severity or invalidating the target with `berechnungsWertFehler`. Re-run here at that revision through its unchanged `:adapter:probeDifferential` over the capture's six requests, all 26 rows and 33 calls agree with Kernel 31.3.1 on messages, computed outcomes and operand errors, and `PowerRescaleDiffTest`, `PowerScaleBoundaryDiffTest`, `PowerDomainFailureComputationDiffTest` and `Scale19JvmTest` pass; before the fix exactly the four rescale-raise calls of `PowA`, `PowB1` and `PowC` disagreed. That differential does not compare severity, so the WARNING case rests on `PowerRescaleDiffTest`'s severity assertions for both raises under full and partial validation. JavaScript parity at this range and the numerical rescale threshold stay outside the claim.
