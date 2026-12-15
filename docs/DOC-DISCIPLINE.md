# Documentation discipline

This policy keeps semantic truth, provenance, architecture, live status, open work, and history in different owners. The canonical registry of documents, audiences, and lifecycles is [`README.md`](README.md); mandatory contributor rules remain in [`../CLAUDE.md`](../CLAUDE.md).

## Exclusive ownership

Ownership is exclusive, not merely primary. A detailed fact has one canonical owner. Another document may state only the consequence needed by its own audience and link to that owner.

Before editing documentation, classify each changed fact:

| Fact | Sole owner |
|---|---|
| Kernel behavior and static legality | the relevant project-owned [`spec/`](../spec/) clause |
| Reusable source or measurement checkpoint, revision, route, and source-level claim limit | the [`SOURCES.md`](SOURCES.md) hub and its bounded [`sources/`](sources/) records |
| Implemented fragment, proof/non-law state, and external-evidence status | the [`IMPLEMENTATION-MAP.md`](IMPLEMENTATION-MAP.md) hub and its bounded [`implementation/`](implementation/) records |
| Retained observation, artifact identity, projection, replay, and empirical claim limit | [`EVIDENCE.md`](EVIDENCE.md) |
| Open semantic obligation, prerequisite, discriminator, verified change route, route limit, or reopening trigger | [`SEMANTICS-GAPS.md`](SEMANTICS-GAPS.md) |
| Persisted handoff action, oracle, stop condition, baseline, blocker, probe trigger, and resume command | [`PLAN.md`](PLAN.md) |
| Stable representation, semantic ownership, dependency direction, composition invariant, or accepted/rejected encoding decision | [`ARCHITECTURE.md`](ARCHITECTURE.md) |
| Durable non-obvious formalization or research lesson | [`LEAN-FINDINGS.md`](LEAN-FINDINGS.md) |
| Current cross-project semantic reconciliation state | [`A12-DMKITS-SPEC-SYNC-LEDGER.md`](A12-DMKITS-SPEC-SYNC-LEDGER.md) |
| Terminal reconciliation receipts through 2026-08-28 | the frozen historical ledger (`docs/archived/A12-DMKITS-SPEC-SYNC-LEDGER-THROUGH-2026-08-28.md` at `a050f150`) |
| Test method and executable gate contract | [`TESTING.md`](TESTING.md) |
| Public process, artifact, consumer, product, or release contract | the exact owner named in [`README.md`](README.md#canonical-ownership-registry) |

The update trigger is also an exclusion rule. If a document's owned responsibility did not change, leave it untouched. A routine semantic capsule normally updates the implementation map and changes a gap or the plan only when their owned current facts changed; it does not automatically update architecture, sources, findings, README, or public contracts.

Adding a fact to its owner requires deleting or replacing any displaced detailed copy in the same change. Correcting a stale sentence is always in scope, but the correction should point to the owner instead of creating another maintained account. “Prefer links” means consequence plus link, not a shorter duplicate inventory.

Links point from a record that needs a fact to the record that owns it. Canonical records do not maintain reverse consumer inventories. Bidirectional navigation is allowed only when both records own distinct current facts, such as a gap linking to its implemented baseline while that capability links to its open remainder.

## Normative semantics and implementation guidance

Project-owned [`../spec/`](../spec/) is the canonical language-neutral behavioral account and the bridge to a12-dmkits. It is never a work log, implementation map, evidence inventory, roadmap, or Lean status surface. Clearly labeled non-normative implementation notes may explain a representation constraint that follows from the clause, but Lean-specific workflow and proof guidance belongs under `docs/`.

A verified behavioral correction, narrowing, or extension updates the canonical clause. If it originated here and still needs a12-dmkits reconciliation, the same change adds or updates the matching entry in [`A12-DMKITS-SPEC-SYNC-LEDGER.md`](A12-DMKITS-SPEC-SYNC-LEDGER.md). An inbound correction already committed and reviewed in a12-dmkits is recorded as provenance in [`SOURCES.md`](SOURCES.md), not sent back as a new outbound request.

## Update procedure

For every documentation change:

1. Name the changed fact and its canonical owner.
2. Apply only the exact triggers below; “not triggered” means the document must remain unchanged.
3. Search the live documentation for detailed copies of the changed fact.
4. Replace stale copies with the local consequence and a link, or delete them when they add no local consequence.
5. Delete completed work from volatile owners. Git history is the work log and the archive. An owner nearing its size ceiling deletes its oldest terminal records and leaves each anchor a one-line pointer to the Git revision that last held its text; it never copies them into a new file under `spec/` or `docs/`, and a clause keeps one discriminating row per branch, citing the revision that holds the rest.
6. Verify links, stable anchors, and the document's query contract before commit.

The capsule closure assessment in [`TESTING.md`](TESTING.md#same-context-capsule-closure-assessment) must reject an unnecessary document touch, a duplicated detailed fact, an appended completed narrative in an open-only owner, and a new paragraph that leaves superseded prose in place.

## Same-change triggers

- Change [`ARCHITECTURE.md`](ARCHITECTURE.md) only for a representation or semantic-ownership boundary, dependency direction, composition invariant, or adopted/rejected encoding alternative. A new module or a wider implemented family is not by itself architecture.
- Change the [`IMPLEMENTATION-MAP.md`](IMPLEMENTATION-MAP.md) owner when executable, proof, non-law, protocol, or evidence support changes. Edit the matching shard record; change the hub only when its summary or stable entry set changes.
- Change the [`SOURCES.md`](SOURCES.md) owner only when a reusable provenance checkpoint, authoritative source locus, or drill route changes. Edit the matching shard record; change the hub only when its navigation or stable entry set changes. Capsule-specific source narratives and review chronology stay in working context and Git history.
- Change [`SEMANTICS-GAPS.md`](SEMANTICS-GAPS.md) only when the open set, prerequisite, discriminator, consumer consequence, evidence need, verified change route, route limit, or reopening trigger changes. Delete a completed entry; never append a shipped-status narrative.
- Change [`PLAN.md`](PLAN.md) when a resumption state must survive the current session, a blocker must outlive it, a consumer-probe trigger changes, or the owner-requested ordered checklist changes. The checklist owns priority, deferral and a one-line acceptance criterion per item; control matrices and their results stay in the source and implementation records; detailed semantic obligations stay in the gap shards. Completed-unit narratives, in-session gate logs and durable findings do not belong there.
- Change [`LEAN-FINDINGS.md`](LEAN-FINDINGS.md) only for a durable non-obvious lesson or a visible correction to an existing finding.
- Change [`EVIDENCE.md`](EVIDENCE.md) only for retained observations, provenance, projections, replay, or claim limits.
- Change [`TESTING.md`](TESTING.md) only for test layers, executable gates, assurance cadence, or contributor test method.
- Change a public process, artifact, consumer, product, release, or formalization document only when the responsibility assigned to it by [`README.md`](README.md#canonical-ownership-registry) changes.
- Change the top-level [`README.md`](../README.md) only for a user-visible purpose, qualitative status, quick-start, or navigation change. Change this registry when a document is added, removed, renamed, or its audience/lifecycle/ownership changes.

Reading a source, running a gate, or completing work is not by itself a documentation trigger. A partially closed gap is split when necessary and its closed obligation is deleted. A completed gap is deleted completely.

| Event | Required owners | Conditional owners | Owners normally untouched |
|---|---|---|---|
| Persist selected open work for handoff | `PLAN.md` | Gap if its route is missing or stale | Implementation map, sources, spec |
| Add or refine an open discriminator | `SEMANTICS-GAPS.md` | `PLAN.md` only if the persisted handoff action or blocker changes | Implementation map, sources, spec |
| Confirm existing behavior externally | `SOURCES.md` | Implementation map if assurance changes; gap if the open set changes; plan if the persisted handoff action changes | Spec |
| Retain or change a replayed observation | `EVIDENCE.md` | Implementation map if calibration changes; gap if the open set changes; plan if the persisted handoff action changes | Sources, spec |
| Correct behavior | `spec/` plus the applicable synchronization owner | Sources for inbound provenance; implementation map, gap, or plan only when their facts change | Unrelated owners |
| Implement without new external evidence | Implementation map | Gap if an obligation closes or its route changes; plan if the persisted handoff action changes | Sources, spec |
| Change the resumable next action, blocker, or probe trigger | `PLAN.md` | None | Every other owner |

This table is a trigger contract, not a document-count quota. A unit that genuinely changes several distinct facts changes each canonical owner, but every edit remains record-local.

## Intentional historical records

[`LEAN-FINDINGS.md`](LEAN-FINDINGS.md) retains stable IDs and visible corrections. [`A12-DMKITS-SPEC-SYNC-LEDGER.md`](A12-DMKITS-SPEC-SYNC-LEDGER.md) retains open reconciliation entries and their stable IDs; terminal receipts may be retired after unique live facts reach their canonical owners and every incoming citation reaches its exact Git receipt or a current provenance owner. The ledger names the Git revisions holding retired receipts, including the earlier deleted archives. Neither record may absorb routine status, source-review narrative, or a second copy of the spec.

Capability implementation kits may repeat the minimum semantics and procedure required to remain self-contained for their external audience. That exception does not authorize copied live counts, roadmaps, or provenance histories. A deleted record is read at its Git revision and never restored; correct its live owner instead.

## Scale and consolidation

Document size is a symptom, not the ownership test. Consolidate before extending a live non-ledger document when it has acquired a second lifecycle, repeats another owner's detailed inventory, contains completed chronology in a current-state section, or requires readers to reconcile several descriptions of the same fact.

**Live-map usability invariant:** after consolidation, a new agent must be able to answer “what exists, where is its primary owner, how certain is it, and what remains?” from the current documentation without Git archaeology. [`IMPLEMENTATION-MAP.md`](IMPLEMENTATION-MAP.md) therefore keeps stable compatibility entries that route to capability-level shard records with the implemented boundary, narrowest useful owner, internal and external assurance, and a link to the live remainder. Git history may replace chronology and superseded reasoning; it may not replace a current capability, assurance distinction, source route, or open obligation. A smaller file that forces broad repository search or historical reconstruction is a failed consolidation.

The safe consolidation order is harvest, redirect, delete:

1. move every unique live fact to its canonical owner;
2. replace legitimate secondary uses with a local consequence and link;
3. delete copied status, source history, and completed narrative;
4. preserve stable anchors or migrate every incoming link in the same change.

Query contracts and stable headings improve navigation; they do not justify accumulation. Do not create a second index, summary document, metrics file, or governance report to compensate for an overgrown owner.

## Markdown and links

For human-facing Markdown, write natural paragraphs and do not wrap them at a cosmetic fixed column. For agent-facing operational owners, rendered readability and paragraph shape are irrelevant: choose physical lines solely for bounded retrieval, precise mutation, and unambiguous diffs. Reference Markdown files with regular relative links and prefer stable semantic, finding, mechanism, and public-contract anchors over copied prose.

### Bounded detailed records

Detailed capability, gap, plan, and provenance records use keyed bullets instead of wide table rows or omnibus prose. Compact summary tables remain allowed when every cell is a short status or link and owns no detailed prose.

- Every repeatable detailed record has one stable explicit anchor and one searchable local identifier. Its descriptive heading must not generate the same anchor.
- Singleton records such as the active plan use one fixed explicit anchor with a distinct heading slug.
- Record identifiers use the local prefixes `cap-`, `gap-`, and `src-`; they are anchors, not entries in a global registry.
- Every bullet carries one semantic claim. Keys are short, lower-case, and backtick-delimited; a key may repeat for independent claims of the same class.
- A claim line has a soft ceiling of 500 characters. Split by semantic claim, never by visual width.
- Write inside that soft ceiling rather than discovering the hard one. The guard's rejection is cheap to fix but never free: each retry costs a rewrite, and a row split *after* the guard fires tends to break where the character count fell rather than where the claim did. A row that wants more than 500 characters is usually two claims that have not been separated yet, so separating them first is both the faster path and the better record.
- One record must be understandable in a window of at most 80 physical lines including its anchor and heading.
- One detailed capability, source, or gap record must stay below 24,000 bytes. Aim at 12,000; that is the soft target to write inside, the same soft/hard pair the 500- and 1000-character claim line uses. Split at a semantic sub-capability before crossing the hard bound.
- The gap bound was 12,000 until 2026-09-08. It held an open obligation to half the budget of a closed capability with no recorded reason, and inverted, because a gap carries discriminators, prerequisites, and remaining rows that a finished capability does not. Measured when it was raised: the largest gap record was 10,981 prose bytes against 19,428 for the largest capability and 19,726 for the largest checkpoint. The 80-line bound is the one that keeps a record readable in one window and is unchanged.
- A genuinely hard topic grows by adding a named `gap-` sub-record inside its own block, not by acquiring a new `SG<n>`. The sub-record is separately addressable and separately linkable, so it costs no renumbering, no hub churn, and no cross-file reference. Reach for a new `SG<n>` only when the obligation genuinely has its own prerequisites and route. The three splits this repository has made so far were all triggered by the byte bound rather than by a seam — `SG17` out of `SG13` after it hit the ceiling three times, `SG20` out of `SG17` at its second, `SG24` out of `SG22` — which is the pressure the raised bound is meant to remove.
- The record measure counts a record's prose and not its link targets, so a bound means the same thing wherever its shard sits. Moving the gap records one directory deeper on 2026-09-07 added three bytes per link and would otherwise have pushed two of them over a bound they had passed unchanged that morning, with five more within a hundred bytes.
- One operational hub or shard must stay below 200,000 bytes. Create a family shard and retain its navigation entry in the hub before crossing the bound. Source-family links go directly to the detailed owner; capability and gap hubs retain their record-level compatibility entries.
- A size bound has hysteresis. A change that would cross a hard bound, or finds a file already past one, restores the file well below it, never just under: a record splits toward its 12,000-byte target, a hub or shard drops to 170,000 bytes and `PLAN.md` to 50,000. Trimming a few bytes re-arms the bound within the next edits, each re-arm costing another unplanned compaction (owner direction of 2026-12-04).
- Links target the narrowest stable owner or record anchor. Record text states current truth only; Git owns chronology unless an intentional historical owner applies.
- A link labelled “source checkpoint” targets a specific `src-` anchor. Use “source registry” for an intentional hub-level link when no narrower reusable checkpoint exists.

`PLAN.md` is stricter than the other operational owners: its state and verified baseline describe only the current resumable position. The baseline names the current committed Lean state and its applicable gate, never an exact commit identifier, branch distance, repository count, or sibling revision. Git and the source owner already answer those exact-identity questions; embedding them forces a redundant post-commit refresh.

Do not retain how the position was reached, completed route-discovery narrative, prior capsule inventories, or obsolete reopening triggers.

`PLAN.md` retains the owner's numbered, risk-ranked checklist; deferred work lives only in [`DEFERRED.md`](DEFERRED.md) and returns to the plan when the owner names it. An open item holds only its scope, next step, blocker or awaited handback, dependencies and the dated owner decisions still in force, and links its contract, controls and evidence to their owners. Update task completion, priority changes and consumer-probe checkpoints there; keep detailed semantics in their existing owners. It is not a mirror of tool calls or intermediate gate progress. The change that closes an item collapses it to one line: its identifier, closing date and a link to its acceptance record; a closed section keeps only its anchor in Historical navigation, pointing to the last revision that held it. Git owns everything else. `PLAN.md` stays below 60,000 bytes. A change that would cross it first applies the closure rule and moves contract text to its owner until the file is at most 50,000 bytes, the low-water mark of the hysteresis rule above; if open items alone exceed 60,000, stop and ask the owner.

Do not patch and later revert `PLAN.md` around an uninterrupted capsule. At a clean generic route-discovery checkpoint, leave it unchanged. Commit a changed plan with the capsule or blocker that creates the handoff state; use a separate planning commit only when route discovery independently corrects durable facts or the handoff itself is the completed unit.

When handed-off selected work relies on an external source, the selected gap's evidence field and the plan's oracle link to one keyed `src-` checkpoint. During uninterrupted work, the selected gap and working context carry that route without a Plan edit. Exact revisions, source routes, measured claims, and claim limits remain only in the source record. If the selected legacy checkpoint has no stable keyed record, convert only that checkpoint during route discovery before semantic edits.

The 500-character threshold is an agent-efficiency guard, not a readability target. Review an over-limit line for multiple claims and choose the representation that makes retrieval and mutation cheapest. Prefer a semantic split; an indivisible claim may stay on one line or use a structured continuation when that is more efficient for agents.

The executable [`documentation-hygiene guard`](../scripts/check-doc-hygiene.sh) applies these limits to the implementation, source, and gap hubs and every one of their shards. It also rejects records above 80 physical lines, semicolon-packed omnibus claims, exact revision/hash identities outside provenance owners, completed or correction chronology introduced as an open-gap bullet, generic hub links labelled as source checkpoints, wide legacy capability tables, duplicate detailed anchors, and a capability/gap shard anchor missing or unlinked from its hub. Source records are reached directly through the hub’s family-file links; every source family must be linked, and detailed source anchors remain unique. There are no path or line exceptions: split or consolidate the record at its semantic boundary. `PLAN.md`, [`MODEL-ANALYSIS-CONTRACT.md`](MODEL-ANALYSIS-CONTRACT.md) and a temporary `*-UPSTREAM-PROPOSAL.md` meet the 1000-character ceiling as a ratchet: a line already longer may only shrink, and a new or changed line must fit, so a checklist item that gains a refusal, constraint or count becomes keyed sub-bullets rather than a longer sentence.

### `limit` bounds a positive claim; `denominator` names the surface searched for a negative one

The two keys answer different questions and neither replaces the other. A **`limit`** row bounds what a positive claim covers — the kinds, arms, locales, or topologies a measurement reached. A **`denominator`** row names the surface actually *searched* when a record asserts an **absence**: which subcommands, input modes, formats, or document shapes were enumerated, and which were not. `limit` keeps its existing meaning on all 283 rows that carry it and is never rekeyed.

A record whose `claim` row asserts an absence carries a `denominator` row, and the hygiene guard requires one on records a commit range adds or modifies. The trigger is the phrasing the root [`CLAUDE.md`](../CLAUDE.md) **mandates** — `no witness known as of <rev>`, `unmeasured`, `not measured`, `untested`, `never` — and deliberately not the spellings it forbids: no existing `limit` row contains a forbidden spelling, because a compliant author does not write one, so a guard keyed to `unauthorable` or `no legal model` would fire on nothing. Scoping to changed records is not laxity: a denominator can only be written by someone who knows which surface was searched, so backfilling one for an older record would invent the very thing the row exists to record.

**Known limit of the guard, and it is the important one.** The trigger reaches an absence phrased as a *negative existential*. It does **not** reach an absence stated without such a phrase. A claim of the form "an over-limit row receives no outcome at all" contains no trigger word, so the guard passes it silently, and that shape is exactly the one that once nearly removed a proved clause — the discriminator there was a document whose target cell was left empty, which no phrasing rule can detect. Read this guard as covering the *stated-negative* class only. The guard for the other class is a load-bearing citation: a clause cites the checkpoint that settles it, so removing the claim forces reading its basis.

### Verified implementation routes

An open gap may own a verified implementation route for that obligation. The implementation map remains the sole owner of implemented boundaries and stable code ownership. `PLAN.md` remains the sole owner of persisted handoff selection and resumption state and links to the gap instead of copying route fields.

A route block uses the closed state `verified | discovery-required` and these exact cardinalities:

| Key | Cardinality | Owned navigation fact |
|---|---:|---|
| `route-state` | exactly one when the block is present | Whether current code and history establish the route |
| `red-locus` | exactly one for `verified`, absent otherwise | Existing conformance or proof file for the first failing guard |
| `green-locus` | exactly one for `verified`, absent otherwise | Narrowest current source file owning the primary change |
| `supporting-locus` | zero to two for `verified`, absent otherwise | Existing files required by a known vocabulary, proof, or assembly consequence |
| `route-limit` | zero or one for `verified`, absent for `discovery-required` | Concrete boundary excluding a plausible wider change until the red case proves it necessary |

Every locus is a regular relative Markdown link to an existing file plus one short local role. Routes name files rather than line numbers or private symbols. They are current navigation facts, not semantic or architectural claims: they neither promise a complete diagnosis nor confine the final diff, and they do not replace the required pre-edit inventory of current definitions, tests, proofs, history, and overlapping work.

A gap may receive a verified route when current code and history establish it; otherwise use only `route-state: discovery-required` or omit the block until selection. Before semantic edits begin, a selected gap must have a verified route. When a not-yet-verified selection is handed off, `PLAN.md` records read-only route discovery instead of implementation; no speculative locus may accompany `discovery-required`.

Update only the affected gap when a linked file moves, its stated role changes, or a red result changes the entry route or establishes a supporting locus. Update the implementation map separately only when the stable implemented mechanism changes. Delete the route with its completed gap; Git owns route history. If more than two supporting loci seem necessary before the red case, the route is not understood well enough to mark `verified`.

The same-context capsule closure assessment checks three routing invariants when the selected gap carries a route block: `route-state` was `verified` before semantic edits, every locus resolves and still has its stated role, and neither Plan nor the implementation map duplicates the route. It also rejects an embedded baseline revision, transient task or gate progress, and a Plan edit made only to mirror uninterrupted in-session selection.

An already-triggered cold review checks the same finite invariants. This contract adds no executable gate, registry, schema, parser, generator, linter, or dependency.

Implementation records answer what exists, primary owner, executable/proof/external assurance, and live remainder. Gap records contain only open obligations, prerequisites, discriminators, consumer consequences, evidence needs, blockers, verified change routes, route limits, and reopening triggers. `PLAN.md` is a compact cross-session resumption packet, and source records own exact revisions, source drill routes, claims, and claim limits without reverse consumer inventories.

Query converted records directly:

```sh
rg -n '^<a id="cap-' docs/IMPLEMENTATION-MAP.md
rg -n '^<a id="gap-' docs/SEMANTICS-GAPS.md
rg -n '^<a id="src-' docs/sources/
rg -n '^<a id="cap-' docs/implementation
rg -n '^<a id="src-' docs/sources
rg -n '^- `state`:|^- `blocked-on`:|^- `reopen-when`:' docs/SEMANTICS-GAPS.md
rg -n '^- `route-state`:|^- `(red|green|supporting)-locus`:|^- `route-limit`:' docs/gaps
rg -n '^- `assurance`:|^- `remains`:' docs/implementation
```

The hubs are compatibility and navigation owners, not generated copies of their shards. A new capability adds one stable hub entry and one detailed shard record in the same change. A source checkpoint adds its detailed record to the existing family owner; the source hub changes only when a family file or drill route changes. Link citations directly to the detailed source record. Existing work updates only its detailed record unless the navigation changes.
