# Kernel upgrade playbook

This playbook owns the routine for moving the theory from one A12 kernel release to the next. It was worked once, from kernel 30.8.1 to 31.1.1 between 2026-11-02 and 2026-11-04; that upgrade's decisions, batches and close are the worked example to read beside this routine, reached through [its Historical navigation entry](PLAN.md#kernel-31-migration) in the plan. A later upgrade gets its own section in [`PLAN.md`](PLAN.md) for its sequencing; this document owns only the steps and the traps that recur.

## Rules that hold throughout

- **The owner decides the target and the floor.** The default is a single floor: one theory targets one kernel version, and the previous account stays buildable from a tag. Dual support is a separate owner decision, and the release selector it needs is introduced at the first measured divergence, never in advance ([`ARCHITECTURE.md`](ARCHITECTURE.md#one-kernel-version-per-theory)).
- **A clause moves only on a measured row:** a verdict-delta row from a12-dmkits (input, observed on the old kernel, observed on the new one, oracle) or this project's own measurement. A changelog or a source reading moves no clause by itself.
- **Retained evidence is never rewritten.** Bundles keep their bytes and their kernel stamp; observations on the new kernel go into a new `evidence/kernel-<version>/` root ([`EVIDENCE.md`](EVIDENCE.md#evolution)).
- **A version adds observations, not copies.** The frozen requests, models, documents and rule-check operations stay the inputs of every later re-capture. A new version's root commits only what `lake test` reads (the rule-check observations and the few runtime artifacts a projection replays), `RECAPTURE.sha256` with the digest of every runtime artifact, and its population-replay divergence table: about 2 MB for 31.1.1. The full artifacts, about 70 MB, and the restamped input copies stay in `evidence/kernel-<version>/local/`, which Git ignores and [the re-capture script](../scripts/recapture-kernel-evidence.py) regenerates.
- **A code's name is not its meaning.** Check every static diagnostic code the theory emits against its meaning on the new kernel, because a code can keep its name and change its trigger. Kernel 31.1.1 moved `MVK_WILDCARD_AT_LOWEST_LEVEL_REQUIRED` from `SumOfProducts` to `SumOfTerms`.
- **a12-dmkits measures; this project adopts.** A correction from a committed, reviewed peer revision is an inbound change with no ledger entry. Only a correction this project originates becomes a `SPEC-` entry (the `spec/` hard rule in [`CLAUDE.md`](../CLAUDE.md)).

## 0. Check readiness before the decision

Run these on the current kernel's root before an upgrade starts, so the new re-capture is compared against a complete and current baseline. Each must hold; a failure is fixed on the current kernel first.

1. **Every runtime request has its artifact.** `python3 -I scripts/recapture-kernel-evidence.py runtime --to <current> --checkout ../a12-rulekit-measure` prints `every request has its artifact`, or lists only the requests the [re-capture record](sources/kernel-31-calibration-probes.md#src-kernel-31-recapture) names as building no model (five on 31.1.1).
2. **The manifest is current.** `manifest --to <current>` leaves `RECAPTURE.sha256` unchanged in `git diff`. A changed digest means a local artifact is stale or newer: move it aside, re-run it with `runtime`, and keep whichever digest the fresh run reproduces.
3. **One request population.** `requests --to <current> | wc -l` equals the request count the [coverage report](CONFORMANCE-COVERAGE.md#axis-r--population-replay) states, and the manifest lists that count less the requests that build no model.
4. **The packet assembles.** `python3 -I scripts/assemble-evaluator-packet.py "$PWD" HEAD check <scratch-dir>` ships every manifest artifact with its request, model and documents.
5. **The gates are green:** `lake test`, the trust audit and a regenerated coverage report with no tier-1 divergence.

### Version touchpoints

Each place below names a kernel version; the steps that change it are in sections 1, 4 and 5. Search the old version with `git grep -n '<old>' -- scripts A12Kernel/Basic.lean 'A12Kernel/*Main.lean' A12Kernel/Evidence` afterwards for any place this list misses.

| Place | What it names | Changed at |
|---|---|---|
| [`Basic.lean`](../A12Kernel/Basic.lean) `kernelVersion`, `retainedEvidenceKernelVersion` | the theory's kernel and the frozen bundles' | close, step 1 |
| [`EvidenceMain.lean`](../A12Kernel/EvidenceMain.lean) `root`, `observed` | the frozen input root and the observed root | first calibration |
| [the coverage report](../scripts/report-conformance-coverage.sh) `observed_kernel` | the re-capture the population replay reads | first calibration |
| [the evaluator packet](../scripts/assemble-evaluator-packet.py) `FROZEN`, `OBSERVED` | the inputs' kernel and the shipped artifacts' | the next packet, close step 9 |
| [`ReferenceProcessTestMain.lean`](../A12Kernel/ReferenceProcessTestMain.lean) | the accepted version and the wrong-kernel control | close, step 2 |
| [`SOURCES.md`](SOURCES.md) kernel pin | the `../a12-kernel` revision the coverage report checks | decide and freeze, step 4 |
| [`CLAUDE.md`](../CLAUDE.md) goal line, [`spec/SEMANTICS-MAP.md`](../spec/SEMANTICS-MAP.md) §0, [`EVIDENCE.md`](EVIDENCE.md#evolution) | the stated target and evidence scope | freeze, step 3; close, step 4 |
| [the re-capture script](../scripts/recapture-kernel-evidence.py) | nothing: `--from`, `--to` and `--stamp` are arguments | — |

## 1. Decide and freeze

1. Record the owner's decision in a new [`PLAN.md`](PLAN.md) section with the keys the 31.1.1 section uses: `decision`, `frozen`, `method`, the old-kernel measurement route, `owed`, `models`, one checkbox per batch, `next` and `close`.
2. Tag the last commit that targets the old kernel locally as `kernel-<old>-final`, and name the tag in the plan section.
3. Change the goal line of [`CLAUDE.md`](../CLAUDE.md) to the new version.
4. Repoint the kernel source routes in [`SOURCES.md`](SOURCES.md) at the new `../a12-kernel` revision, keeping the sentence "at revision `<rev>` of the `../a12-kernel` checkout": the [coverage report](../scripts/report-conformance-coverage.sh) reads the pin from it and refuses a checkout at another revision. Readings taken on the old kernel stay cited at the old revision.

## 2. Collect the deltas

1. **Re-capture first.** As soon as a12-dmkits' measurement checkout builds against the new kernel, re-pin it and run [the re-capture script](../scripts/recapture-kernel-evidence.py)'s `prepare`, `runtime`, `static`, `declarations`, `keep` and `manifest` steps, then replay the new root (section 5). The model-check captures whose locks transcribe their rows have no script step: rebuild each model from its retained rows, re-run `model check` and diff the verdicts against the frozen observations, as the [31.1.1 re-capture](sources/kernel-31-calibration-probes.md#src-kernel-31-recapture) did. The disagreeing rows are the measured worklist; each agreeing row moves its clause onto new-kernel evidence with no further measurement. On a minor version, an artifact whose digest equals the previous `RECAPTURE.sha256` row needs no review. 31.1.1 re-captured last, after its batches had adopted rows that the re-capture would have measured.
2. Ask a12-dmkits for its change inventory. It is changelog and source reading and schedules work only. Before every further request, search the peer's [`KERNEL-FINDINGS.md`](../../a12-rulekit/docs/KERNEL-FINDINGS.md) heading-first for an existing measurement.
3. Settle the retained probe models. a12-dmkits migrates them through the new kernel's model migrator; re-check every migrated model against its original on an exact-decimal parse here, and record what changed in the plan's `models` key. For 31.1.1 only the version stamp changed.
4. Receive the verdict-delta letters. Give each one an inbound record in [the inbound handbacks](sources/inbound-handbacks.md) with its file hash, peer revision, oracle, and what was and was not adopted. Classify each claim by the claim-discharge table before adopting it: a letter that supplies an outcome has not discharged its mechanism, and a peer row that contradicts the letter's prose wins (31.1.1's `SumOfTerms` empty-read rule was corrected this way).

## 3. Adopt in batches

1. Group the letter rows into batches that share one mechanism and order them risk-first. The 31.1.1 order started with temporal behaviour, because that kernel replaced its calendar backend.
2. For each batch, follow the ordinary family routine in [`TESTING.md`](TESTING.md): adopt the rows into `spec/` as an inbound change with its [`SOURCES.md`](SOURCES.md) update, implement them in Lean red/green, run one integrated gate and one cold review at the batch boundary, and write the batch's adoption record in [the inbound handbacks](sources/inbound-handbacks.md). Record each row the letters leave unmeasured as a gap bullet in its family shard.
3. Keep the frozen replay honest. A retained row whose code the new kernel renamed is compared under the new name through the rename map in [`RuleCheckProjection.lean`](../A12Kernel/Evidence/RuleCheckProjection.lean). A row whose outcome the new kernel changed is deferred there with a named reason. Neither is re-expected. The map is pairwise, so a second upgrade over the same frozen bundle composes it with the next one.
4. Replay the frozen population at each batch boundary, not only at the close, and attribute every new divergence to the batch's adopted rows. `lake test` replays the retained rule-check, declaration and compact observations but none of the retained runtime requests, so the population replay is the only check that runs those against the theory; after one batch its new divergences are still few enough to attribute. A new operator the peer catalog gains also gets its row in [the construct inventory](CONFORMANCE-CONSTRUCTS.tsv) in its own batch, or the coverage report refuses to run.
5. Collect every high-blast edit of the upgrade behind one rebuild, as [`CLAUDE.md`](../CLAUDE.md#building--running) directs.
6. A measured clause adopted into `spec/` before its Lean batch is listed in the plan's `owed` key until that batch lands.

## 4. Close

Each step names the surface it changes; together they are the close commit set.

1. **Version stamp.** Set `kernelVersion` in [`Basic.lean`](../A12Kernel/Basic.lean) to the new version and leave `retainedEvidenceKernelVersion` at the version of the frozen bundles. If a bundle of the new kernel already exists by then, the bundle reader must accept each retained version, which is a decision for that close.
2. **Protocol.** Keep `protocolVersion` while the wire format is unchanged: the request's `kernelBehaviorVersion` follows `kernelVersion`, and a client asserting the old version is refused with `kernelBehaviorVersionMismatch`, an explicit error. Update every request and response under [`examples/reference-cli/`](../examples/reference-cli/), the suites under [`reference/`](../reference/), [`PROTOCOL.md`](PROTOCOL.md), the top-level [`README.md`](../README.md) and the implementer kits. The process test's wrong-kernel control then uses the old version. Mark the commit as a breaking change.
3. **Frozen requests.** Retained protocol requests are replayed and matched to suite cases under the current version through `currentRequest` in [`ValidationProjection.lean`](../A12Kernel/Evidence/ValidationProjection.lean); confirm it still covers every retained request family.
4. **Scope statements.** State the new version in [`spec/SEMANTICS-MAP.md`](../spec/SEMANTICS-MAP.md) §0, keeping its sentence that a clause the upgrade did not revisit rests on the old kernel's evidence. Update the frozen-bundle paragraph of [`EVIDENCE.md`](EVIDENCE.md#evolution). Neither states new kernel behaviour, so neither needs a ledger entry.
5. **Records.** Bring the `state` and `sync` lines of the upgrade's inbound records up to date: a line saying Lean does not yet implement an adopted clause goes stale at the close.
6. **Gates.** Run the public-process command list in [`TESTING.md`](TESTING.md#command-ladder) and the trust audit, then regenerate [`CONFORMANCE-COVERAGE.md`](CONFORMANCE-COVERAGE.md) with its population replay. Every divergence, fault and refused row it shows must trace to an adopted delta, recorded in the plan section with the method of attribution; the committed divergence table is then the baseline whose diff shows a later regression.
7. **Measurement checkout.** Re-pin the [measurement checkout](sources/cross-layer-routes.md#src-measurement-checkout-route) when the first measurement on the new kernel runs, not before, and say in its record meanwhile that the pinned launcher measures the old kernel.
8. **Peer reply.** Send a12-dmkits a pointer-based reply: record anchors, the closing revision and pending ledger entries, not a fresh account.
9. **Consumers.** Move consumer handovers, such as the evaluator kit's packet, to the new version when their next packet is assembled. Frozen packets keep the version they were built on.
10. **Retire.** Delete upgrade-specific proposals once their items have graduated to their owners, and collapse the plan section to its anchor and a pointer to the revision that last held it.

## 5. First calibration on the new kernel

The re-capture of section 2 opens `evidence/kernel-<new>/`. Point [`EvidenceMain.lean`](../A12Kernel/EvidenceMain.lean)'s observed root and the population replay at it, keeping the frozen root as their input root, and delete the rename map and deferrals the frozen replay needed. The rows the batches recorded as unmeasured gap bullets, and every derived row the re-capture does not cover, form the first calibration batch, which authors fresh models at the new DM version and settles each row by the route the row's claim needs; a capture that cannot be re-run unchanged (one classified from rendered message text, or a compact bundle of a retired producer) stays on the old kernel's evidence and is listed as such in [`EVIDENCE.md`](EVIDENCE.md#evolution).

## Traps seen in the 31.1.1 upgrade

- The sibling kernel names its runtime package after the release (`_30_8`, `_31_1`). The coverage report finds the package instead of naming it; any new script that reads kernel sources must do the same.
- The theory's evidence loader, the candidate-conformance check and the replay of retained requests all compared against the single version constant. Changing it alone breaks retained evidence, which is why the retained version is a separate constant.
- A letter's prose and its locked rows can disagree; adopt the rows.
- Unmeasured rows are easy to lose between letters and batches. Record each as a gap bullet when its batch lands, not at the close.
- The 31.1.1 batches skipped the population replay, and the close found 1604 divergences to attribute at once. Nearly all read temporal values, many through daylight-saving-gap constants that probes outside the temporal families used as poison discriminators, so one temporal delta reached captures about traversal and membership.
- A retained model keeps the model format of the kernel it was captured on, which the new kernel's launcher refuses (`RK_MODEL_VERSION_INCOMPATIBLE` on 31.1.1 for a 30.8.1 model), and a rule check against it can still return refusal codes beside that diagnostic. The first 31.1.1 batch re-authored its models with the structured verbs; read the model-check verdict before any row of a reused model.
- `:adapter:kernelProbe` through Gradle cost about 40 s per request, so 611 requests would have taken seven hours; the direct JVM with Gradle's own command line takes about 11 s and writes byte-identical artifacts, which is why the script reads that command line once.
- The rule-check batches must run from their own capture directory with bare file names, as the retained ones did. `batch --observations` writes nothing for a dry-run `rule add` or an `apply`, so the script's `static` step takes those codes from the envelope, choosing the route by the retained file's shape.
- A request whose model the Kernel cannot build writes no artifact, and the script lists it as failed. Read each failure's log before treating it as an instrument fault: the model-frame check-route requests fail on 31.1.1 because the Kernel builds no model, and the frozen capture retained no artifact for them either.
- A runtime artifact and a model-check envelope carry the Kernel's rendered message text. Only redacted copies may be committed (`keep` redacts them, and the evaluator packet redacts what it ships); the prose guard fails on a missed one.
- A staged input directory can hold the frozen observation file itself. A runner that skips an existing output then reports a copy as a measurement; the script removes the staged copy before each run, and a byte comparison of every committed file against its frozen twin catches the rest.
- A registry entry that names its observations as its requests compares nothing unless its rows carry their own condition. Point it at its operations.
- A codeless notification is classed by pairing it with the frozen label at the same element of the same row, never by matching its text in committed code, so the classifier carries no Kernel prose. A bound written in the sentence belongs to its class.
- A float round-trip rewrites a number token such as `1.00000000000000001`; rebuild models with their number tokens kept as written.
- A replay fault is not always a defect: Lean models kernel 31.1.1's whole-call assembly failure for a leap-day target as a refusal, which the frozen 30.8.1 rows record as a stored value.
- The 31.1.1 re-capture re-ran the registered rule-check batches and missed 13 frozen `static*.json` results outside them, two of which had changed. List every frozen observation file and match it to a re-run output before declaring the re-capture complete.
- Name a rendered runtime message's key by matching its text against the new kernel's own runtime catalog, extracted to an ignored scratch location from the kernel jar in the Gradle cache and never committed, since key selection itself can change between kernels (two Date rows did on 31.1.1).
- dmtool's version precheck (`RK_MODEL_VERSION_*`) answers before the Kernel's version verdict, so the version law is measured through `:adapter:kernelProbe`'s model check, not `dmtool model check`.
- `dmtool batch --observations` accepts rule checks only; model checks run through the plain `batch` envelope, and an unparsable member returns the instrument's `RK_MODEL_INPUT_INVALID` with no Kernel verdict.
- dmtool and the probe check a model after the Kernel's expand copy, which drops an empty member (peer KF658), while the spec's declaration rules describe the model as checked before it. Record which route a row was measured on before reading an empty-member result as a change.
- A construct may change its admitted operand kinds: `AddMonths` and `AddYears` refuse a DateTime on 31.1.1, which turned two planned runtime rows into static rows with no runtime witness. Run the static check on a new probe model before spending a runtime row on it.
- A frozen observation file no projection registry names was never compared against Lean on either kernel: registering 26 such files on 31.1.1 found ten Lean disagreements its 30.8.1 rows would have shown too. Register every re-run observation file a projection can read, not only the ones it already lists.
- A directory can retain several models beside one verdict file. Pair a hand-edited variant with its verdict by name; trying each candidate until the codes match reported the wrong model's deserialization failure as a change for `out-i-badindex.json`.
- A request named with a prefix, `rel-request-24.json`, needs the re-capture script's whole-word rename to find its artifact. Before 2026-11-05 the script's `runtime` and `manifest`, the evaluator packet and the coverage report each held their own copy of the rule; the copies drifted, and nine prefixed artifacts were measured but left out of `RECAPTURE.sha256`. All four now pair through the script's `artifact_name` and its `requests` step, and the packet resolves a model stored under another name through the script's `retained`; a new tool that reads the requests must call them too.
- A local re-capture root can hold artifacts older than its manifest: four `handback-rows-2026-10-23` artifacts differed from their digests on 2026-11-05, and a fresh run reproduced the committed digests. Check readiness (section 0) before trusting a local root.
