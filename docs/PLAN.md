# Conformance closure and consumer transition

This is the cross-session resumption packet: the active programme, its open items with their next steps, blockers and awaited handbacks, and the owner decisions still in force. The model-analysis consumer contract is [`MODEL-ANALYSIS-CONTRACT.md`](MODEL-ANALYSIS-CONTRACT.md); captures and handbacks are in their [source records](SOURCES.md). Closed sections keep only their anchors in [Historical navigation](#historical-navigation).

<a id="active-unit"></a>
## Next action and accepted baseline

- `active`: the [Q1 screen, then a Transform consumer](#q1-screen-then-transform), by owner direction of 2026-12-12; its screen and T1 closed on 2026-12-15, and `T1-a12-dmkits` awaits a12-dmkits' handback.
- `rule`: by owner direction of 2026-12-16, only this file's open items are work. [`DEFERRED.md`](DEFERRED.md) holds the deferred work, the FC items and partial validation among it; nothing there is ever pulled in, by "work on the plan", "continue" or an empty task list alike, until the owner says otherwise by naming the item, which then moves back here. When no open item here can start, stop and say so.
- `priority`: peer handbacks come first. Performance stays the top-priority defect class (2026-11-15); the [programme](#performance-and-scalability)'s sweep closed on 2026-11-17, its known open costs listed under P4.
- `baseline`: the committed Lean state passes the integrated build, `lake test` and the trust audit of the [tier gates](TESTING.md#tier-gates); the population replay follows its [cadence](TESTING.md#population-replay-cadence).
- `stop`: a genuine blocker keeps its item unchecked. Do not append an automatic conformance-tail programme.

<a id="q1-screen-then-transform"></a>
## Q1 screen, then a Transform consumer

Owner direction of 2026-12-12: first measure Q1 over the corpus, then a Transform consumer, the category where Lean proofs rather than the spec alone carry the value, then a round that applies its result in a12-dmkits. The owner starts each.

- [x] `T0 Q1 corpus screen`: closed 2026-12-15, no refusal over the 2,404 models ([record](sources/fc1b-computation-table-probes.md#src-q1-corpus-screen)).
- [x] `T1 Transform consumer`: closed 2026-12-15 on the [field rename and move check](implementation/transform.md#cap-field-relocation-check), whose two theorems cover scalar rules and generated requirements under [Kernel-measured conditions](sources/cross-layer-routes.md#src-field-move-conditions); a cold consumer [agreed with Lean](consumer-probes/TRANSFORM.md#run-transform-field-relocation-02) on all 35 inputs.
- [ ] `T1-a12-dmkits`: apply T1's transformation in a12-dmkits, as a contract this repository owns and a12-dmkits implements, the way the [model-analysis contract](MODEL-ANALYSIS-CONTRACT.md) served its SMT analyzer.
  - `why`: a12-dmkits' editor is where a proved relation would be used. Its refactoring commands (rename, move, extract, inline; `docs/CLI-SPEC.md` §6 in `../a12-rulekit`) promise that the Kernel accepts the result, not that meaning is preserved, and its gap `CG18` was a move that changed which fields a group operand covers while the Kernel accepted the model. Its operator catalog names each predicate's `opposite` and states that the pairing is no strict complement (its finding `AF29`), which is what the rule-negation proofs supply.
  - `shape`: the contract states the relation, its preconditions, its refusals and what lies outside it; Lean computes the cases, input and result or refusal, that a12-dmkits locks as its own law tests; a12-dmkits implements the transformation in its own code. Linking Lean into a12-dmkits is excluded, as a dependency change.
  - `channel`: the owner carries the request, under [peer coordination](TESTING-PEER-COORDINATION.md); the owner is also a12-dmkits' product owner and decides whether a transformation earns a `dmtool` command.
  - `context`: the owner's goal of a kernel-free dmtool, whose findings and open questions the [planning record](KERNEL-FREE-DMTOOL-PROPOSAL.md) keeps; nothing in it is settled.
  - `exit`: a committed a12-dmkits revision, verified here, agrees with every Lean case and refuses where Lean refuses, or a12-dmkits declines with its reason.
  - `request`: the [field-move request](upstream/FIELD-MOVE-IMPACT-UPSTREAM-PROPOSAL.md) asks for the five effects a12-dmkits' move warnings and model diff do not name yet.
  - `awaiting`: a12-dmkits' handback; the owner approved the request and it was sent on 2026-12-15.

<a id="performance-and-scalability"></a>
## Performance and scalability programme

Owner direction of 2026-11-15: performance and scalability are the top priority; sweeps and reviews find and fix existing issues, and guardrails keep them from returning. The trigger: `QStarOps`, a 407-field, 395-computation capture model, costs over a minute per document in the native reference and does not finish its lock in an hour, while the 119-field `QSeams` costs about 2.5 seconds per document. A native profile names the cause: the mixed computation plan recomputes, for every document, which fields each step reads, through two full field scans per field and step.

- [x] `P1 scaling guard`, `P2 per-document plan work`, `P3 per-model checks` and `P5 guardrails`: closed, their full lines at revision `67693df4cc6e3915d4ad780860829827e769b106`; [`check-scaling.sh`](../scripts/check-scaling.sh) and [`check-build-budget.sh`](../scripts/check-build-budget.sh) guard the classes [LF228](LEAN-FINDINGS.md) and the CLAUDE.md rule state.
- [x] `P4 sweep`: the phases still superlinear and the per-document classes the profile names, then a static sweep and a cold review. By owner direction of 2026-11-17 it closed on 2026-11-17 after three per-document items: computation-phase keyed reads (`computation keyed reads`), the index column rebuilt per read (`index column`) and star or group reads per parent (`star reads`). Every `open` below is a known open cost, and partial validation's moved to `FC10b partial extents`.
  - `open costs`: known, each left as found:
    - `parallel ordinary leaves`: a pair's instance view reads the model's tables through an overlay of the levels and groups it drops (`FlatLookup.joined`) and takes its check from the model's (`FlatModel.joinedCheck`, by `validate_ok_of_joined`), but a rule still copies the model's field list once, linear in the model while `FlatModel.fields` is a list. Linear needs leaves lowered against the model and the overlay rather than a copied model; the guard leaves that shape out until then. A joined computation's groups and view are built once per joined set (`JoinedViews`, 2026-11-29).
      - `rules`: a rule with an ordinary leaf per block checked in 8.6, 28.1 and 99.8G instructions beyond size 1 at 64 to 256 blocks (2026-11-28), then 3.3, 6.9, 14.5, 31.3 and 71.0G at 64 to 1024, ×2.27 for the last doubling.
      - `computations`: a joined Number computation per block, now in the guard, planned in 4.0 and 15.4G instructions beyond the model without it at 256 and 512 blocks, then 0.65 and 1.57G (2026-11-29). A guard leaf falling back to a partner reading still lists and tries the partner groups, and a guard with a partner leaf lists the joined groups per step for its keys (by reading); partner-guarded, a computation per block cost 50 and 200G beyond the model without it at 256 and 512 blocks before the views were shared (2026-11-29), unmeasured since.
    - `other keyed reads`: found by the slice-3 review's reading (2026-11-17), unmeasured but for the Number table and the row step.
      - `held`: the mixed plan's tables, row, document, parallel and joined-row steps and the row tables' first-filled operations hold a keyed read's column lookup or join column per parent row once per run (`SelectedIndexPreliminaries.sharing`, `HeldIndexColumns`, 2026-11-27, guard phases `rows` and `compute`; Git history from `0d1830af7` to `1ac7226d5` has the measurements). The parallel and joined-row steps also share the input's index preliminary per run (`agreeingFields`, `ParallelPreliminaryAgreement`), and their guards' keyed reads its column lookups (`parallelGuardContextAtWith`, unmeasured): a joined Number and Date computation per block computed in 2.4, 8.9 and 33.2G instructions beyond planning at 64 to 256 blocks, then 0.45, 1.21 and 2.42G (2026-11-28).
      - `per read`: the scalar run (`ScalarComputationRun`, unused by the reference), a run's selection of a nominated key whose group holds a target, and `TemporalExtremumStream`'s shared reader still derive their preliminary per read, though a keyed extremum computation and rule per block computed and validated linearly to 2048 blocks (2026-11-29); a generated computation's validation derives its columns per read (`GeneratedComputationValidation`'s `indexColumn?`, which only lock modules reach: the reference writes each generated rule as rule text and validates it as an ordinary rule).
    - `index column`: validation's keyed reads hold one parent table per group and target, built when the target is first read (`cachedColumns`, 2026-11-28: one keyed read per row over a nested group as wide as its rows cost 14.6G instructions at 2048, then 6.9G), but list each group's own-scope targets per document, which is model work, and hold none for a target outside the index group's own scope (unmeasured). Keyed reads over duplicated keys and over rows without a key were measured linear to 16,384 and 8,192 rows (2026-11-28).
    - `review`: a parallel duplicate-key pointer's retry reads `MessageReferenceInputs.cache`, which derives per lookup, rather than its `prepared` twin (`runValidationRuleWith`, by reading; no composition tried draws a message on a duplicated key, 2026-11-28). No guard phase reaches it.
    - `review`: two recursions take a frame per element (`dedupMarked`, `computationAuthoredOrderFast`); a 65,536-step chain planned without overflowing (2026-11-28).
    - `guard reach`: the guard passes a quadratic term up to a quarter of a phase, and its block model has no filter over 100 candidates (a root chain authored backwards, each step before the one it reads, planned and computed linearly, 2026-11-29); only `column` and `rows` hold a keyed group of over two rows per parent.
    - `locks`: a static sweep for slow locks starts with the lock modules that check rules or prepare a string context inside a loop over rows; `PowerScaleRangeLocks` and `ComputationTableStarOperatorLocks` elaborated in 44 and 20 seconds alone on a quiet machine (2026-11-29), and in 84 and 51 seconds of CI's 120-second budget (2026-12-04). The first's time is GMP's `Nat.pow`, 82% of its active samples (profile, 2026-12-04): a power chain's middle value at scale −3000000 reaches the next power as a `Rat` of three million digits, and each crossing rebuilds `10^3000000`: `HostDecimal.toRat` once, `HostDecimal.ofRat` and `roundMathContext50` about four times each (timed on one value with runtime inputs, 2026-12-04). A fix needs a value domain carrying a decimal's scale, not a rational. The second's profile is the IR interpreter throughout, with no hot theory function (2026-11-29), so only less evaluated work speeds it ([LF227](LEAN-FINDINGS.md) rules out precompiling).

<a id="interpreter-verification-checklist"></a>
## Interpreter verification checklist

Chosen by the owner on 2026-11-12: a12-dmkits' interpreter is compared with kernel 31.3.1 over this repository's retained corpus, and every disagreement is classified and disposed; the code and the fixes are a12-dmkits'.

- [x] `IV-P1`–`IV-P3` relation, corpus and power control: closed 2026-11-12 with IV-P4 ([corpus sample](sources/cross-layer-routes.md#src-interpreter-corpus-sample)).
- [x] `IV-P4 baseline request`: closed 2026-11-12 ([baseline](sources/cross-layer-routes.md#src-interpreter-baseline)).
- [x] `IV-P5 power range in Lean`: closed 2026-11-12 ([checkpoint](sources/kernel-31-calibration-probes.md#src-power-scale-range)).
- [x] `IV-P6 classification` and `IV-P7 fix request`: closed 2026-11-13 ([fixes](sources/cross-layer-routes.md#src-interpreter-fixes)).
- [x] `IV-P8 law properties`: closed 2026-11-13 ([law properties](sources/cross-layer-routes.md#src-interpreter-law-properties)).
  - `deferred`: validity following ERROR severity alone, which `DmInterpreter` exposes no verdict for; negation exclusivity and exhaustiveness, whose complement lives outside the multiplatform pack.
- [x] `IV-P8b computation law property` and `IV-P8c self-validation typing property`: closed 2026-12-11 ([computation law properties](sources/cross-layer-routes.md#src-interpreter-computation-law-properties)).
  - `deferred`: C1's non-goals, a fixed group below a starred level, a nested, filtered or multi-operand `Sum` and scales other than 0.

## Historical navigation

Each anchor below names a closed or moved section. A closed section's full text is at revision `e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6`, read with `git show e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6:docs/PLAN.md` or through the linked permalink.

<a id="q2-full-coverage-programme"></a>
<a id="q3-coverage-programme"></a>
<a id="remaining-gap-routing"></a>
<a id="build-audit-deferrals"></a>
- Deferred, and moved on 2026-12-16: the [Q2 full-coverage programme](DEFERRED.md#q2-full-coverage-programme) with every FC item, the [Q3 coverage programme](DEFERRED.md#q3-coverage-programme), the [residual routing](DEFERRED.md#remaining-gap-routing) of the gap families and the [build work](DEFERRED.md#build-audit-deferrals).

<a id="single-track-breadth-queue"></a>
- The [K-era priority and closure rules](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#single-track-breadth-queue) and the context groups beside them; the order that followed them is the deferred Q2 programme's `order` rule.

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
- Its acceptance records: Q2-P7 [Q2](sources/inbound-generator-early.md#src-inbound-2026-11-11e), Q2-P9 [contradictions](sources/inbound-generator-early.md#src-inbound-2026-11-12), Q2-P10 [fillability](sources/inbound-generator-early.md#src-inbound-2026-11-12a), Q2-P11 [reachability](sources/inbound-generator-early.md#src-inbound-2026-11-13) and Q2-P12 [computation tables](sources/inbound-generator-early.md#src-inbound-2026-11-14a).

<a id="u01-plan"></a>
<a id="u02-plan"></a>
<a id="spec-rewrite-plan"></a>
- The [U01 plan](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#u01-plan), the [U02 plan](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#u02-plan) and the [spec rewrite plan](https://github.com/mbackschat/a12-kernel-lean/blob/e622f6c5d8df3d8ffe6964b6f93e452c604e7ec6/docs/PLAN.md#spec-rewrite-plan), all closed; that revision alone holds the evaluator packets' versions and `MANIFEST.sha256` digests, and [`../reviews/`](../reviews/) holds the rewrite's audit, chapter notes and closure tables.

<a id="reconciliation-checklist"></a>
<a id="ordered-checklist"></a>
<a id="deferred-work"></a>
- The completed R/C records and detailed C exclusions are retained in the [frozen prior plan](https://github.com/mbackschat/a12-kernel-lean/blob/126404f220f7c78fb7eff68c1356340120105ab7/docs/PLAN.md).
