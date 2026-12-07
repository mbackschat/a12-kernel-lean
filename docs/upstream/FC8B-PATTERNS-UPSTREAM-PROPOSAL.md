# FC8b patterns outside FC8's fragment in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, item FC8b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [FC15 request](FC15-ROOT-ITERATION-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a pattern holding the constructs FC8's fragment leaves to FC8b, in every carrier FC8 admits a pattern, and reads it as Java does. A callback declaration's field-type pattern and Q3 keep FC8's fragment, although they share the pattern parser. It does so under a new profile `test-data-v42`, defined by [FC8b patterns outside FC8's fragment](../MODEL-ANALYSIS-CONTRACT.md#fc8b-patterns): `test-data-v41` with the `patternOutsideFragment` refusal lifted for exactly a model that `test-data-v42`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing a pattern outside FC8's fragment.

The work builds on the newest profile the requests before it land, at least FC15's `test-data-v41`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How each construct reads | [spec/06 §7](../../spec/06-strings-and-enumerations.md#pattern-admission-and-execution) and the [FC8b checkpoints](../sources/fc8b-pattern-probes.md), unchanged | [`PatternControlLocks`](../../A12Kernel/Reference/Dm/PatternControlLocks.lean) |
| What is admitted and what stays refused | [FC8b patterns outside FC8's fragment](../MODEL-ANALYSIS-CONTRACT.md#fc8b-patterns) | gate 1 |
| Contradiction controls | the six controls of the [control](../sources/fc8b-pattern-probes.md#src-fc8b-pattern-controls) checkpoint, with their removal models | [`PatternControlLocks`](../../A12Kernel/Reference/Dm/PatternControlLocks.lean) for codes and acceptance; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- A declared pattern or a pattern condition may hold `\h`, `\H`, `\v`, `\V`, `\R`, class intersections, the inline flags `i`, `s`, `d`, `m` and `x` with their scopes, lookahead and anchors inside a pattern, quantified or not, a repeated group whose body can match no text, and a backreference to a group outside every repetition and lookahead: exactly the fragment this repository's reader reads.
- Each reads as Java's `Pattern` does, as the checkpoints measure: case folding ASCII only, `\R` splitting a CR LF pair only outside a quantifier applied directly to it, as the [line-break checkpoint](../sources/fc8b-pattern-probes.md#src-fc8b-pattern-line-breaks) measures, a quantified zero-width item holding as it holds once or freely under a zero minimum, a repeated group ending its loop at an iteration matching no text, and an unset group's backreference matching nothing.
- Measured: declared patterns throughout, condition literals in `PbCondU` and `PbClassU` only. For every other newly admitted model every claim is assumed alike, **unverified**. Unicode properties, `\b`, `\B`, the flags `c`, `u` and `U`, a backreference into a repetition or a lookahead, a named reference and Q3 stay refused.
- Feasibility: a backreference is not a regular construct, and a lookahead needs the encoding to intersect languages at a position. Where the generator's encoding cannot represent one within its bounds, the handback says so per construct, rather than admitting it with a weaker reading, and this repository splits the request; such a construct keeps `patternOutsideFragment`, as `changed`'s last bullet states for a construct still refused, and the gates over it leave this request.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/06 §7 or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v42` replaces `test-data-v41`, which retires, and `test-data-v42-with-smt2` replaces `test-data-v41-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v41` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v42` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v42`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result, a partial call's included, that `test-data-v41` answers with `patternOutsideFragment` for a model holding a pattern `test-data-v42`'s `profile` admits, now the answer `test-data-v41`'s admission check gives when run in its existing order with this request's admissions applied: an answer, the first refusal later in that order, or the same refusal written as that check already writes it for the first construct it still refuses, its detail included; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v41` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; spec/06 §7 and the FC8b checkpoints already state these readings, which the captures measure. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC8b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [control capture](../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the members the table names.

   | Model | Explanation members |
   |---|---|
   | `PbClassU` | `ReqV`, `NeedNonSpace`, the declared pattern `a\hb` |
   | `PbFlagU` | `ReqV`, `NeedUpperA`, the declared pattern `a(?i)b` |
   | `PbLookU` | `ReqV`, `NeedLetters`, the declared pattern `(?=.*\d).{2}` |
   | `PbLoopU` | `ReqV`, `NeedOneA`, the declared pattern `(?:^|a){2}` |
   | `PbBackU` | `ReqV`, `NeedMixed`, the declared pattern `(a|b)\1` |
   | `PbCondU` | `ReqV`, `NeedDouble`, `NeedA`, `NoA` |

   Each model holds a root `P` with one String `V`, which `ReqV` requires. `NeedNonSpace` fires unless `V` matches `a\Hb`, `NeedUpperA` unless it matches `A.*`, `NeedLetters` unless `[a-z]+`, `NeedOneA` unless `a` and `NeedMixed` unless `ab|ba`; in `PbCondU`, `NeedDouble` fires unless `V` matches `(\w)\1`, `NeedA` unless `[aA].`, and `NoA` when it matches `(?i)a(?=a).`. Each single removal, the declared pattern removed with its message, accepts a document, as the capture's `-without-` models measure, so each member is necessary, and every removal passes the model check, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 135 rows from this repository at the pinned revision, each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
   - the [control capture](../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/): every request, 105 rows;
   - the [classes capture](../../evidence/kernel-31.3.1/captures/fc8b-pattern-classes-2026-11-30/): `PClasses`, 10 rows;
   - the [flags capture](../../evidence/kernel-31.3.1/captures/fc8b-pattern-flags-2026-11-30/): `PFlags`, 9 rows;
   - the [assertions capture](../../evidence/kernel-31.3.1/captures/fc8b-pattern-assertions-2026-11-30/): `PAssert`, 3 rows;
   - the [quantified capture](../../evidence/kernel-31.3.1/captures/fc8b-pattern-quantified-2026-12-01/): `PQuant`, 3 rows;
   - the [loops capture](../../evidence/kernel-31.3.1/captures/fc8b-pattern-loops-2026-12-01/): `PLoop`, 2 rows;
   - the [backreferences capture](../../evidence/kernel-31.3.1/captures/fc8b-pattern-backreferences-2026-12-01/): `PBackref`, 3 rows.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding or its admission and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a pattern holding these constructs still refused: killed by the six controls.
   - Encoding: `\h` read as any character: killed by `PbClassU`, `aXb` then meeting both.
   - Encoding: an inline flag applied to the whole pattern: killed by `PbFlagU`, `AB` then matching `a(?i)b`.
   - Encoding: a lookahead dropped: killed by `PbLookU`, `ab` then matching.
   - Encoding: a repeated group's body iterated freely below its minimum: killed by `PbLoopU`, `a` then matching `(?:^|a){2}`.
   - Encoding: a backreference read as its group's pattern rather than its text: killed by `PbBackU`, `ab` then matching `(a|b)\1`, and by `PbCondU`.
   - Encoding: a flag or lookahead inside a condition literal dropped: killed by `PbCondU`.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - `\R`, an intersection, the flags `s`, `d`, `m` and `x` and an anchor inside a pattern, which no control holds; gate 3's rows over the earlier captures separate them for the interpreter;
   - every model the contract's `measured` leaves assumed;
   - the refusals `refused` keeps: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v42` admits, or answers with a refusal later in the order than `patternOutsideFragment`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v41` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Unicode properties, `\b`, `\B` and the flags `c`, `u` and `U` (a host boundary until a Unicode data source is approved); a backreference into a repetition or a lookahead and a named reference (a host boundary); Q3 over a pattern outside FC8's fragment (FC7d `patterns`); the retained corpus's closure (FC12) and certified UNSAT.
