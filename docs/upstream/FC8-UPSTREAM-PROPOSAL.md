# FC8: patterns in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC8 of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, retires the `patterns` refusal of the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, for every pattern whose source lies in the regular Java fragment below, under a new profile `test-data-v8`: `test-data-v7`, FC7's profile, with those patterns admitted. A pattern is a String field's declared `pattern` or the right operand of `PatternMatched` and `PatternViolated`. A source outside the fragment stays refused under a narrower token, `patternOutsideFragment` (FC8b).

The work builds on FC7's request, sent as `a12-kernel-lean-agent-20261114T192841Z-fc7-operator-shapes`; it starts from the revision that lands it, or rebases on it if it starts earlier. Everything that request leaves unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world, the index checks and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| A declared pattern as a clause of the formal check, after the line-break check and CR LF normalization, before the length bounds; empty input bypassing it | [spec/06 §7](../../spec/06-strings-and-enumerations.md#stored-value-checking-and-normalization)'s declared-format table | [`PatternControlLocks`](../../A12Kernel/Reference/Dm/PatternControlLocks.lean) |
| Whole-value matching under Java's default flags | [spec/06 §7 pattern execution](../../spec/06-strings-and-enumerations.md#pattern-admission-and-execution) | the sweep lock of `PatternControlLocks` |
| `PatternMatched` and `PatternViolated`, the empty read, and an empty authored pattern failing when reached | the same section; [spec/14](../../spec/14-operator-reference.md)'s two rows | the control locks |
| The fragment's grammar and meaning | [`JavaPatternParse`](../../A12Kernel/Elaboration/JavaPatternParse.lean)'s module comment, [`JavaPattern`](../../A12Kernel/Semantics/JavaPattern.lean) | the built-in compiler cases in [`StringPatternElaboration`](../../A12Kernel/Conformance/StringPatternElaboration.lean), the JDK 21 cases in [`JavaPattern`](../../A12Kernel/Conformance/JavaPattern.lean) for constructs the sweep leaves out, and the class laws in [`Proofs/JavaPattern`](../../A12Kernel/Proofs/JavaPattern.lean) |
| A supplementary character in a declared pattern | [spec/01 §1.1](../../spec/01-data-model.md#the-models-own-texts-meet-the-default-charset) | the admission lock of `PatternControlLocks` |
| `FieldValueAsNumber` over a String declared `[0-9]+` | [spec/04 §4.5](../../spec/04-numbers-and-decimals.md#45-number-valued-sources) | `PatFvn` |
| Separating controls | [pattern sweep](../sources/kernel-31-calibration-probes.md#src-fc8-pattern-sweep), [pattern control](../sources/kernel-31-calibration-probes.md#src-fc8-pattern-controls), [pattern review](../sources/kernel-31-calibration-probes.md#src-fc8-pattern-review) and [pattern composition](../sources/kernel-31-calibration-probes.md#src-fc8-pattern-compositions) checkpoints | `PatternControlLocks` |

In short:
- A nonempty value of a value-validating String field with a declared pattern is formally valid only when its normalized text, every CR LF read as LF, matches the whole pattern. A raw-type String has no pattern, which the model check enforces.
- The fragment is regular: within it, whole-value matching is membership in the pattern's language, and quantifier reluctance changes nothing. The dot excludes LF, CR, NEL, LS and PS; `\d`, `\s` and `\w` are ASCII-only, `\s` holding space, tab, LF, VT, FF and CR; no canonical equivalence applies.
- On the measured pairs one value reports one formal finding: the charset finding preempts a pattern and a declared maximum-length finding, and a pattern finding preempts a declared maximum-length finding; other pairs follow spec/06's step order. Under the default charset a supplementary value within the technical length draws the charset finding alone, so every value a pattern decides holds only BMP characters and a UTF-16 unit is a code point there.
- `PatternMatched` holds when the field's normalized read matches the whole pattern, `PatternViolated` when it does not; an empty or absent read makes neither fire, and a formally invalid read is unknown in validation and poison in computation, as for every scalar read. An empty authored condition pattern fails its rule whenever the call is reached, so the rule fires its error; a false guard before it hides the call.

The pointers decide where this summary is shorter.

### The fragment

A source lies in the fragment when it parses completely by this grammar; every other source, legal Java or not, lies outside it:
- a literal is any character other than `\ ^ $ . | ? * + ( ) [ ] { }`;
- an escape outside a class is `\t`, `\n`, `\r`, `\f`, `\d`, `\D`, `\s`, `\S`, `\w`, `\W`, `\xhh`, `\x{h…h}` with one to six hex digits or `\uhhhh`, each naming a non-surrogate code point at most U+10FFFF, or a backslash before ASCII punctuation;
- a class is `[`, an optional `^`, then at least one member, then `]`: a character other than `[`, `]`, `&` and `\`, an escape as above, or a range `x-y` of two such single characters with `x ≤ y`; a `^` directly after `[` negates and elsewhere is a member; a `-` first or directly before `]` is literal and elsewhere only a range's, so `[--/]` lies outside;
- groups are `(…)` and `(?:…)`, possibly empty, and alternatives may be empty;
- a quantifier is `?`, `*`, `+`, `{n}`, `{n,}` or `{n,m}`, each bound at most 1000 and written in one to four decimal digits, with `n ≤ m`, optionally followed by `?`; no further quantifier character may follow it directly;
- `^` may open and `$` may close a top-level alternative, nowhere else.

## Responsibilities

- **a12-dmkits** encodes each admitted pattern's language exactly, so that the solver's model agrees with the interpreter's evaluation; how it represents them is its choice. Where its interpreter's account differs from the captures below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.**
  - `patterns` retires. A model it refused is admitted when it passes the 31.3.1 model check, every pattern it carries lies in the fragment, and the profile's other checks admit it. The model check runs first, so a pattern the Kernel refuses keeps the Kernel's refusal.
  - `patternOutsideFragment`: a model carrying a pattern outside the fragment is refused under it, with a detail naming the first such field or rule by its full name in the admission's iteration order, or `computation <path>` for a computation's precondition, in the place `patterns` held. Q3's admission keeps `patterns` (FC7d).
  - A `FieldValueAsNumber` over a String source declared `[0-9]+`, which FC7 left refused under `patterns`, is admitted.
  - `interpreterSupport`: a construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct.
- **Carriers.** Patterns are admitted in declarations, authored rules, `Having` filters and the validation the generator generates from a computation, a pattern condition in a computation's precondition included. Q3's `model analyze-computations` keeps refusing them with the tokens `test-data-v7` gives them (FC7d).
- **Contradiction member.** A declared pattern becomes a removable kind, `pattern` with the String field's path. Removing it drops the field's `pattern` and its pattern message together, since a nonblank pattern message without a pattern draws `MVK_ERROR_MESSAGE_AND_NO_PATTERN`; the field's other declarations stay. A type definition's pattern becomes one member per expanded field, as its bounds do. A removal the admission refuses joins `fixedByAdmission` as every refused removal does; the review capture's `PatFvn-noPattern` is one, refused `MVK_NO_CONVERT_IN_NUMBER` because `FieldValueAsNumber` reads its String only under `[0-9]+`.
- **Reach.** The captures measure one root, one repeatable group of capacity three, the default charset and the zone `Europe/Berlin`. Other compositions the admission reaches rest on the pointers' general clauses.
- **Profile and bytes.** `test-data-v8` replaces `test-data-v7`, which retires.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v8`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, which read the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals;
    - the token table of a12-dmkits' model-analysis specification, which replaces `patterns` by `patternOutsideFragment` for the generator, and its member table, which gains `pattern`;
    - the contradiction result schema's member `kind` enumeration and the CLI specification's constraint-identity sentence, which gain `pattern`.

    Q2-P10's and Q2-P11's own contract-revision fields keep their pins, as does Q3's `computationContractRevision`. CLI help, the option list and schema descriptions follow.
  - `unchanged`: for every input `test-data-v7` answers or refuses other than under `patterns`, every byte stays, apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version) and apart from an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction. A model `test-data-v7` refused under `patterns` is answered, or refused under `patternOutsideFragment` or the first token it still draws in v7's order.
  - `spec-delta`: [SPEC-2026-11-14-17](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-17) is this request's semantic basis. Gate 3 requires the interpreter's agreement on its rows; the handback states whether the interpreter agreed or was corrected.
  - `fail-closed fixture`: Q2's fail-closed gate-4 fixture for `patterns` keeps its place under `patternOutsideFragment`, its source replaced by one outside the fragment that the 31.3.1 model check admits, such as `a(?=b)`, where its own lies inside; the handback names it and its admission.
- **This repository** owns the semantics in `spec/` and the contract in FC8, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run the models of the [pattern-control capture](../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14) and of the [composition capture](../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15) the table names, at the clock `2026-11-14T23:30:00.700Z`, through the table's two operations under both acceptance relations:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `PatSat`, `PatDotNl`, `PatDotU`, `PatViolEmpty`, `PatHaving`, `PatComp`, `PatCompV`, `PatFvn`, `PatCrlfU` | `verifiedSat`, its witness judged by gate 2 | no contradiction |
   | `PatU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqV`, `/P/Even` and `/P/Odd` |
   | `PatDeclU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqV` and `/P/NeedLetter` and the pattern of `/P/V` |
   | `PatAsciiU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqV` and `/P/ForbidAscii` and the pattern of `/P/V` |
   | `PatEmptyU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqW` and `/P/EmptyPat` |

   Each single-removal model of the pattern-control capture answers `verifiedSat` under `model generate-test-data` under both relations, and each explanation's irreducibility is verified on the generator's own reduced models. `PatDotU`'s witness holds NEL, LS or PS between `a` and `b`; `PatCompV`'s holds a `V` outside `x.*` and a `Flag` other than 1; `PatFvn`'s `S` is `012`; `PatCrlfU`'s `V` is exactly `a` CR CR LF `b`, the one stored text that one normalization pass turns into `a` CR LF `b`. The generator runs no computation, so `PatComp`'s witness is judged by validation alone.

2. **Witness agreement.** Every witness gate 1 returns is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1 at the same clock, both strategies agreeing, by `validateFull` alone. This includes the single-removal models' witnesses.
3. **Evaluation.** Read the captures from this repository at the pinned revision. On every row of the [pattern sweep](../../evidence/kernel-31.3.1/captures/fc8-pattern-sweep-2026-11-14) (10, compared per field) of the pattern-control capture (86 control rows, plus the admitted `PAdm-AEmojiEsc` row) and of the composition capture (11), the interpreter's message codes and multiplicity equal the Kernel's, and on `PatComp` its computed outcomes too. On every row of the [pattern review](../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15) (24), the same holds, `PRevOrder` compared per field. The admission models' notifications are not gated here: the generator admits a model only through the Kernel's model check, and the portable checker's account of them is [SPEC-2026-11-14-17](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-17)'s, where a per-row difference may be recorded.
4. **Encoding.** For each of the sweep's 48 fields and each candidate its rows store there that the default charset admits (147 cells), the generator's encoding of the field's declared-pattern clause, asked whether that stored value satisfies it after CR LF normalization, answers the Kernel's verdict, a `stringZuLang` cell counting as a match.
5. **Fragment.** The generator's classification places every pattern of the sweep, of gate 1's models and of their removal models inside the fragment and each of `a(?=b)`, `(a)\1`, `\bA`, `(?i)a`, `\P{L}`, `[a-z&&b]`, `a{1001}`, `a$b` and `(^a)` outside it.
6. **Seeded mutations** (this request's gate 6, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding, is killed by a control answer. A kill is any answer other than the expected one, a changed witness value and `replayRejected` included.
   - The dot matching NEL, LS and PS: killed by `PatDotU`.
   - `\d` matching non-ASCII decimal digits: killed by `PatAsciiU`.
   - The declared pattern reading the text before CR LF normalization: killed by `PatCrlfU`, its witness rejected on replay.
   - CR LF normalization repeated until no CR LF remains: killed by `PatCrlfU`, which it makes unsatisfiable.
   - A declared pattern matching any substring instead of the whole value: killed by `PatDeclU`.
   - An empty authored condition pattern evaluated as an ordinary match: killed by `PatEmptyU`.
   - `PatternViolated` firing on an empty value: killed by `PatViolEmpty`.
   - A pattern condition inside a `Having` filter read as true: killed by `PatHaving`.
   - A pattern condition in a computation's precondition read as true: killed by `PatCompV`, which it makes unsatisfiable.
   - `FieldValueAsNumber` over a `[0-9]+` String reading a leading zero as 0: killed by `PatFvn`.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's acceptance gates 1 to 6. At that revision the test data generator's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1, FC2, FC3, FC4, FC5, FC6, FC7 and Q3. It reports:
- per control, each answer and its witness or explanation;
- the mutation kill table;
- the list of constructs refused under `interpreterSupport`;
- the inputs an interpreter correction changed from their `test-data-v7` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Patterns outside the fragment (FC8b), custom conditions and validators (FC9), Q3's analysis of pattern conditions (FC7d), every other refusal `test-data-v7` keeps, partial validation (FC10), the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); certified UNSAT.
