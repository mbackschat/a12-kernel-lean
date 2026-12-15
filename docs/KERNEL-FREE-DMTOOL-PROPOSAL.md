# Kernel-free dmtool: planning record

> **Status:** planning record, nothing settled. It keeps the findings of the owner discussion of 2026-12-12 so planning can resume; it adopts no programme, contract, shipment or request. [`PLAN.md`](PLAN.md#q1-screen-then-transform) owns the sequence, and its `T1` and `T1-a12-dmkits` items are the first candidate work under this goal.

## Goal and its standing

The owner of this project is also the product owner of a12-dmkits. The goal stated on 2026-12-12 is a dmtool that does not depend on the A12 Kernel, with this project helping to replace each Kernel dependency by a Lean-backed contract and oracle cases, the way the Lean theory served a12-dmkits' clean-room interpreter.

This reverses the end state of a12-dmkits' own [Kernel decoupling proposal](../../a12-rulekit/docs/KERNEL-DECOUPLING-PROPOSAL.md) of 2026-07-11, which keeps the Kernel backend bundled in dmtool and calls the consistency gate not re-implementable. Revising that document is a12-dmkits' work once the owner settles the goal there.

## Basis

- a12-dmkits revision `b47ea6a88ec7ddac79382a1da7551f3565a35032`, read only, on 2026-12-12.
- Two reports by the a12-dmkits agent on 2026-12-12, the second correcting the first after this project named seven missing areas. Rows marked *reported* below come from that report and were not rechecked here.
- Rows marked *checked* were read in a12-dmkits source by this project on 2026-12-12.

## Where dmtool uses the Kernel today

| Function | Kernel required | Mechanism | Basis |
|---|---|---|---|
| `model check`, default engine | yes | Kernel consistency oracle | reported |
| `model check --engine=portable`, `rule check --engine=portable` | no | the portable checker `a12-consistency`, which answers `INVALID` or `INCONCLUSIVE`, never `VALID`, and never falls back to the Kernel | checked: `cli/…/CheckEngine.java`, `CommandContracts.java` |
| `rule check`, default engine | yes | Kernel validation | reported |
| `model read`, `rule read` | yes | `KernelAdapter` read-back | reported |
| `rule format`, `rule explain` | yes | Kernel parser and canonical printer | reported |
| `where-used` | yes | Kernel reference analysis | reported |
| field and group rename and move | yes | `adapter.ReferenceRewriter` calls the Kernel's internal `MoveSupportDM` | checked: called from the CLI's refactor commands |
| refactoring safety gates | yes | reference analysis and dependency checks | reported |
| add and modify | yes | Kernel validation before persistence | reported |
| `apply` | yes | terminal Kernel validation, dry runs included | reported |
| group and typedef extraction | yes | Kernel validation of the resulting models | reported |
| `model diff`, `model report` | yes | the review engine in `adapter.review` | reported |
| schema export | yes | Kernel read-back and consistency gate | reported |
| schema import | only when rules are synthesized | Kernel binding during rule synthesis; a purely structural import returns no verification receipt | reported, from two runs |
| mandatory information, dynamic enumerations, uniqueness criteria, rule-driven model-change diagnostics | yes | Kernel model services | reported |
| custom conditions implemented for the Kernel | yes | `KernelCustomConditions.fromCore` | reported |
| custom conditions in JavaScript | no | interpreter and a Node worker | reported |
| Q1, Q2 and Q3 model analysis | yes | admission requires a Kernel backend of exactly the profile's version and a `KERNEL_CONFIRMED` model check before solving | checked for the test-data profile: `GeneratorModel.kernelAdmission`; the other analysis commands **unverified** |
| `model expand` | no | the kernel-free `dm.core.ModelReader` | checked in the decoupling proposal |
| `model eval`, `model compute`, `rule eval` | no | the interpreter; Kernel evaluation was retired | checked in the decoupling proposal |

Distribution, reported: the JVM distribution carries 52 A12 jars, and the native binary also embeds the Kernel, without Groovy, so no dmtool distribution is kernel-free today. The four kits (`core`, `rulekit`, `modelkit`, `edit`) already compile without any Kernel type, which a12-dmkits enforces with `verifyKitPurity`; only `:adapter` reaches the Kernel. a12-dmkits' source is MIT and every artifact bundling Kernel bytecode is EUPL-1.2 ([licensing](../../a12-rulekit/docs/LICENSING.md)).

## Six underlying capabilities

The rows above depend on six Kernel capabilities. The Lean column counts files that mention a term on 2026-12-12; a mention is not coverage, so every Lean entry is **unverified** until a capability's own inventory.

| # | Capability | Functions depending on it | Kernel-free today | Lean and spec starting points |
|---|---|---|---|---|
| 1 | Parsing and printing conditions | reads, `rule format`, `rule explain`, `model diff`, `model report`, schema export, schema import synthesis | partly: the `:interpreter-bridge` read-back provider covers a subset | `parseText` (English only, 91 files), `printText` (5 files), [concrete syntax](../spec/12-concrete-syntax.md); whether `printText` matches the Kernel's canonical text is **unverified** |
| 2 | Reference analysis | `where-used`, safety gates, rename and move preconditions | no | read footprints and reference sets (18 files), [repetition and iteration](../spec/07-repetition-and-iteration.md), [paths and references](../spec/08-paths-and-references.md) |
| 3 | Reference rewriting | rename, move | no | none yet; new proof work |
| 4 | Acceptance gate | `model check`, `rule check`, add, modify, `apply`, extraction, schema conversion, Q1 to Q3 admission | partly: the portable checker | static legality is in the theory's scope; Lean source names 296 distinct `MVK_` codes, the portable checker 250, 239 in both |
| 5 | Model services | mandatory information, dynamic enumerations, uniqueness criteria, rule-driven model changes | no | uniqueness criteria (5 files), dynamic enumerations (6 files), nothing found for rule-driven model changes |
| 6 | Custom-condition bridge | custom conditions implemented for the Kernel | only the JavaScript route | none: custom conditions are opaque to the theory, so this is an integration question |

## The acceptance gate answers two questions

Today one test, "the Kernel accepted it", serves two questions.

1. **Would A12 accept this model when deployed?** Only the Kernel answers this completely, and no proof here establishes Kernel equivalence. Kernel-free, the honest answer is the portable checker's `INVALID`, `INCONCLUSIVE` or "all implemented checks passed", with the Kernel kept as the oracle in a12-dmkits' tests and CI. A model dmtool accepts may still be rejected at deployment; that residual risk is the cost.
2. **Is this model well-formed enough for this feature's meaning to be defined?** Each Lean theorem names the preconditions it uses as hypotheses over a checked model, so this question can be answered per feature without the Kernel and is narrower than full acceptance. Which preconditions each analysis question needs is **unverified** and is the key feasibility question for decoupling model analysis.

Whether writes (add, modify, `apply`) may proceed on "all implemented checks passed" is an owner decision.

## Effects to weigh

- **Licensing:** a kernel-free dmtool could ship wholly under MIT and run natively and in JavaScript, as the interpreter does.
- **Kernel upgrades:** the cost moves rather than disappears; each Kernel version is absorbed through the spec, the Lean theory and a12-dmkits under the [upgrade playbook](KERNEL-UPGRADE-PLAYBOOK.md) instead of a jar bump.
- **Diagnostic texts:** the Kernel's message sentences are protected expression, so a kernel-free dmtool words its diagnostics itself, keyed by code, as this project already does.

## First candidates from T1

**A. Rule negation.** The Kernel has no negation service, so this adds a kernel-free capability rather than replacing one. The Lean side is complete: the [use case](USE-CASES.md#cross-category-use-case-negation), the [capability](implementation/validation-messages-and-custom.md#cap-rule-negation) and a green [cold probe](consumer-probes/TRANSFORM.md#run-transform-rule-negation-05). In a12-dmkits it meets the operator catalog's `opposite` pairing, which its finding [AF29](../../a12-rulekit/docs/API-FINDINGS.md#af29) states is no strict complement, and the polarity trap its skill teaches. rulekit's typed condition tree renders English and German, so a contract over operator identities, not surface text, closes the theory's English-only limit.

Candidate product shapes:

- a `rule negate` command that also repairs inverted polarity;
- a `complement` entry in the operator catalog, marked exact or not;
- `Non<Operation>` authoring sugar lowered before writing, whose read-back shows the lowered form, so the sugar does not round-trip.

Gaps for A:

| Gap | Why it matters | Candidate answer |
|---|---|---|
| three-valued logic | the negation fires exactly where the original is decided false; where a field is absent or invalid neither may fire | state the promise precisely in help and catalog |
| message, code and severity | a negated rule with its old message says the opposite of what it checks | require a new message and code, or create a new rule |
| error field | the Kernel requires the error field to be referenced; kept for simple pairs, **unverified** for the four compound complements | check in Lean while writing the contract |
| Kernel version | the negation grids were measured on 2026-10-02, before the 31.x migrations; a replay on 31.3.1 is **unverified** | replay through the pinned measurement checkout before handover |
| computations | negating computation preconditions is uncovered | out of scope |

**B. Meaning preservation for rename and move.** Lean would state that rename preserves every rule's evaluation once paths are mapped, and that move preserves it under stated preconditions. Unchanged group-operand coverage is one of them but not enough: a [measured move](sources/cross-layer-routes.md#src-field-move-probe) keeps every coverage and loses a parent-present requirement. A complete precondition set would also complete the advisory of a12-dmkits' gap `CG18`, which names only readers a move loses, and would let a12-dmkits build its own rewriter with Lean cases as the oracle instead of `MoveSupportDM`. The rewriter must cover the whole reference grammar: absolute and relative paths, starred repetition references, error texts, the possible-cause filter, a group's index and sort-field references, and group operands. Whether the theory models paths and group expansion well enough is **unverified** and decides the cost.

## Transfer pattern

The interpreter precedent, applied per capability: this project owns a contract stating the relation, its preconditions, its refusals and what lies outside it; Lean computes the cases, input with result or refusal, that a12-dmkits locks as its own law tests; a12-dmkits implements the capability in its own code. Linking Lean into a12-dmkits is excluded as a dependency change. For a small case set the cheapest carrier is a committed table guarded by a Lean lock; an exporter would be new tooling needing approval.

## Candidate order

Nothing here is settled.

1. Rule negation (A).
2. Parsing and printing, German included.
3. Reference analysis.
4. Per-feature preconditions for the acceptance gate, starting with Q1 to Q3 admission.
5. Reference rewriting (B).
6. Model services, after an inventory of what each computes.
7. The owner's decision on write acceptance.
8. Custom conditions, depending on a12-dmkits' answer below.

## Open questions

- **For a12-dmkits:**
  - Which of the six capabilities does the kernel-free interpreter already reimplement internally to evaluate? It must parse conditions and resolve references, so capabilities 1 and 2 may be closer than the matrix shows.
  - Can the interpreter host existing custom conditions by binding only the Kernel's interface, without the Kernel jars?
  - Do `detect-dead-rules`, `detect-contradictions` and `analyze-computations` pass through the same Kernel admission as test-data generation?
- **For the owner:** the goal's standing against a12-dmkits' decoupling proposal; write acceptance without the Kernel; for negation, which product shapes; whether `T1`'s internal probe is skipped for negation.
- **For this project:** per capability, what the theory and spec cover, and which preconditions each analysis question needs.

## Next step

A shared inventory with one row per Kernel-backed function and five columns: the Kernel call; whether a kernel-free version exists; whether the function needs full acceptance or narrower preconditions; what the Lean theory and spec cover; what serves as the test oracle. a12-dmkits fills the first, second and fifth columns, this project the third and fourth; the result ranks the programme.
