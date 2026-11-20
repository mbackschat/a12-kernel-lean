# FC3c index-key checkpoints

Measurements this repository takes on kernel 31.3.1 through the [measurement checkout](cross-layer-routes.md#src-measurement-checkout-route) for [FC3c](../PLAN.md#q2-full-coverage-programme)'s index-composition requests, one checkpoint per capture. The key capture FC3 took is in the [kernel 31 calibration checkpoints](kernel-31-calibration-probes.md#src-fc3-index-keys).

<a id="src-fc3c-keyed-nonrep"></a>
#### On kernel 31.3.1 a keyed read over an absent or empty non-repeatable group is a clean no-match, measured 2026-11-19

- `producer`: a12-dmkits `505683610a0c57711fe59fb6ca70d315e6a2f2a1`, the [measurement checkout](cross-layer-routes.md#src-measurement-checkout-route), clean before and after, run offline; dmtool `0.15.0`, Kernel `31.3.1` built and runtime; four `:adapter:kernelProbe` requests observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, 11 rows each for `NKey` and `NKeyG` and 5 each for `KR1` and `KR3`, both engines agreeing on every row, `source.state: CLEAN`; all four models pass `dmtool model check`, recorded in the capture's `model-check.json`, added the same day.
- `models`: in `NKey` and `NKeyG` a non-repeatable root `P` holds the Strings `Q` and `Z` and a non-repeatable `N` nominating a String `K`, beside a Number `V` and a repeatable `S` of a String `W`. `NKey`'s root rules report on `N`'s `V`: `[/P/N/V For "a"] != 7` (`NLit`), `FieldNotFilled(/P/N/V For "a")` (`NNF`) and `[/P/N/V For /P/Q] != 7` (`NQ`). `NKeyG`'s report on `N`: `GroupNotFilled(/P/N For "a")` (`NGNF`) and `GroupFilled(/P/N For "a")` (`NGF`). In `KR1` and `KR3` the root holds a repeatable `R` indexed by a String `K`, beside a Number `V` and a fixed group `T` of a String `X`, and the root rule `GroupFilled(/P/R For "a")` reports on `R` (`RGF`) and on `R/T` (`TGF`). Every model passes the model check.
- `runtime`: with `N` absent, present and empty, or keyed `b`, `NLit`, `NNF` and `NQ` each fire once at `N[-5]`, and `NGNF` fires. Keyed `a` selects `N`, firing `NLit` and `NQ` on `V` 3 and all three on no `V`, while `NGF` fires on every selected `N`, its key alone included. `NQ` with an empty `Q` fires at `N[-5]` while `NLit` and `NNF` read the selected `N`. `N` holding a `S` row with no key draws only `K`'s `mandatoryField`, no keyed rule firing. A root that is absent, or present and empty, fires only `NNF` and `NGNF`. `RGF` and `TGF` fire, at the bare path `P/R` and `P/R/T`, exactly where some row is keyed `a`, whatever row precedes it, each such row holding content beside its key.
- `local`: [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) agrees with every `NKey` and `NKeyG` row's codes, `NKeyG` after Lean's keyed group presence references a group target outside every repeatable level. Lean refuses `KR1` and `KR3`, which the [paths and groups gap](../gaps/paths-and-groups.md#gap-sg29) records.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/MANIFEST.sha256) SHA-256 `2eefc97b8af47d12cf8e03c72f5b956557b50db1e69c943140f0879b10c852e0`.
- `limits`: validation only; String keys; one index level; a keyed group operand of a group-list quantifier or a count, and a keyed group below a repeatable level, are unmeasured.

<a id="src-fc3c-keyed-force"></a>
#### On kernel 31.3.1 a keyed selection beside a root field forces that field empty, each rule and the index necessary, measured 2026-11-19

- `producer`: a12-dmkits `505683610a0c57711fe59fb6ca70d315e6a2f2a1`, the [measurement checkout](cross-layer-routes.md#src-measurement-checkout-route), clean before and after, run offline; dmtool `0.15.0`, Kernel `31.3.1` built and runtime; twelve `:adapter:kernelProbe` requests observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, 8 rows each and 9 for the repeatable models, both engines agreeing on every row, `source.state: CLEAN`; `dmtool model check` on all fifteen models, recorded in the capture's `model-check.json`.
- `models`: a non-repeatable root `P` holds a String `Z` and a group keyed by a String `K` beside a Number `V`: a non-repeatable `N` in `KForce` and `KForceG`, a repeatable `R` in `KForceRep`. `KSel` is `[/P/N/V For "a"] != 7` reporting on `N/V`, `[/P/R/V For "a"] != 7` declared in `R` reporting on `V`, and `GroupNotFilled(/P/N For "a")` reporting on `N` respectively; `KZ` is `FieldFilled(Z) And` the negation of `KSel`'s read, reporting on `Z`. Each family's `Goal` adds the root rule `GZ`, `FieldNotFilled(Z)`, as [field fillability](../MODEL-ANALYSIS-CONTRACT.md#q2-field-fillability) states it; `GoalNoSel` and `GoalNoZ` remove `KSel` or `KZ` from it, and `GoalNoIdx` removes the index declaration.
- `runtime`: every `Goal` model rejects all its rows. `GoalNoSel` accepts a filled `Z` beside no group or a `b`-keyed one, and in the value forms also beside an `a`-keyed group holding no `V`. `GoalNoZ` accepts a filled `Z` beside an `a`-keyed group holding `V` 7, in `KForceRep` also after a `b` row, and in `KForceG` beside an `a`-keyed group with or without `V`. The base value models accept a root holding nothing and an `a`-keyed group holding `V` 7; `KForceG` accepts exactly its documents holding an `a`-keyed `N`. The three `GoalNoIdx` models fail the model check with `MVK_NO_INDEX_FIELD`; the other twelve pass.
- `local`: [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) agrees with every row's codes and acceptance.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/MANIFEST.sha256) SHA-256 `d2d2c94704c16807d5e108730cd024cd164e700026062b2f76d5a2dc16615b51`.
- `limits`: validation only; String keys and a literal key; one index level; a keyed read with a field key, and a keyed repeatable group's presence, are not among these models.

<a id="src-fc3c-keyed-loci"></a>
#### On kernel 31.3.1 a keyed level adds nothing to a reading rule's declared product, and a fixed group's rule reads keys as a root rule, measured 2026-11-19

- `producer`: a12-dmkits `505683610a0c57711fe59fb6ca70d315e6a2f2a1`, the [measurement checkout](cross-layer-routes.md#src-measurement-checkout-route), clean before and after, run offline; dmtool `0.15.0`, Kernel `31.3.1` built and runtime; six `:adapter:kernelProbe` requests of 35 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all six models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: a non-repeatable root `P` holds a repeatable `R` of two slots indexed by a String `K` beside a Number `V`. `KL6` and `KL3` add a repeatable `L` of six and three slots holding a String `C` and a Number `X`, with `[/P/R/V For C] != 7` declared in `L` reporting on `C` (`LFld`). `KM` adds a root String `Q` and a fixed `M` holding a String `Y`, with `[/P/R/V For "a"] != 7` (`MSel`) and `[/P/R/V For /P/Q] != 7` (`MFld`) declared in `M` reporting on `R`'s `V`. `KNIn` holds instead a String `Z` and a fixed `N` nominating a String `K` beside a Number `V`, with `[/P/N/V For "a"] != 7` (`NIn`) and `FieldNotFilled(/P/N/V For "a")` (`NInNF`) declared in `N` reporting on its `V`.
  - `KEnum` and `KFF`: `KEnum`'s `R` is indexed by an Enumeration of `a` and `b`, with the root rules `[/P/R/V For "a"] != 7` (`ESel`) and `FieldNotFilled(/P/R/V For "b")` (`ENF`). `KFF` holds a root String `Z` beside `R` and a fixed `N` nominating a String `K` beside a Number `V`, with the root rules `FieldFilled(/P/R/V For "a")` (`RFF`) and `FieldFilled(/P/N/V For "a")` (`NFF`), each reporting on its group's `V`.
- `runtime`: in `KL3` `LFld` fires at each of `L`'s three slots whose `C` is empty or names no row holding `V` 7, `L` absent included, so `R`'s level adds nothing to the declared product; in `KL6` it fires at `L`'s first slot when `L` is absent and `R` holds a row, and at each `L` row whose key names no such row. `KM`'s and `KNIn`'s rules behave as root rules: over a root holding nothing only `NInNF` fires, `M` absent does not stop `MSel` or `MFld`, and an empty `Q` is a no-match at `R[-5]`. `N` holding `V` without its key draws only the key's `mandatoryField`. `KEnum` selects by the stored Enumeration value as a String key does, a no-match firing at `R[-5]` and a selected row at its own coordinate. `RFF` and `NFF` fire exactly where the group keyed `a` holds `V`, at the selected row's coordinate, whatever row precedes it.
- `local`: [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/MANIFEST.sha256) SHA-256 `c6ec3315a70d761e284c7f4c78e9b0b962bdd0341053b04bdef730d256a2e975`.
- `limits`: validation only; one index level; the declared product of a reading rule holding a second, unkeyed repeatable operand is not among these models.

<a id="src-fc3c-keyed-separators"></a>
#### On kernel 31.3.1 a root field fillable only beside a group keyed other than the literal is filled, measured 2026-11-19

- `producer`: a12-dmkits `505683610a0c57711fe59fb6ca70d315e6a2f2a1`, the [measurement checkout](cross-layer-routes.md#src-measurement-checkout-route), clean before and after, run offline; dmtool `0.15.0`, Kernel `31.3.1` built and runtime; seven `:adapter:kernelProbe` requests of 48 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all seven models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: a non-repeatable root `P` holds a String `Z` and a group keyed by a String `K` beside a Number `V`, a repeatable `R` of two slots in `KSep` and a fixed `N` in `KSepN` and `KSepG`; `KSep` and `KSepN` add a root String `Q`. The root rules, each reporting on `Z`, are `KA`, `FieldFilled(Z) And [/P/R/V For "a"] == 7` (`KSep`), `FieldFilled(Z) And [/P/N/V For "a"] == 7` (`KSepN`) and `FieldFilled(Z) And GroupFilled(/P/N For "a")` (`KSepG`), and `KB`, `FieldFilled(Z) And` `[/P/R/V For /P/Q] != 7`, `[/P/N/V For /P/Q] != 7` and `GroupNotFilled(/P/N)` respectively. Each `Goal` model adds the root rule `GZ`, `FieldNotFilled(Z)`, as [field fillability](../MODEL-ANALYSIS-CONTRACT.md#q2-field-fillability) states it. `KRF` holds `Z` beside a repeatable `R` of two slots keyed by a String `K` beside a Number `V`, with the root rules `FieldFilled(Z) And GroupFilled(/P/R For "a")` (`RGF`) and `FieldFilled(Z) And GroupNotFilled(/P/R For "b")` (`RGNF`), each reporting on `Z`.
- `runtime`: a filled `Z` is accepted beside `Q` `b` and a group keyed `b` holding `V` 7, in `KSep` also after a row keyed `a` holding `V` 3, and in `KSepG` beside `N` keyed `b`, with or without `V`; the goal models accept the same documents. `KA` fires beside a group keyed `a` holding `V` 7 or, in `KSepG`, existing; `KB` fires on an empty or unmatched `Q`, on an absent `N` and on `N` present and holding nothing. In `KRF` a filled `Z` is accepted beside rows keyed `b`, with or without `V` and after a row keyed `c`; `RGF` fires wherever some row is keyed `a`, and `RGNF` wherever none is keyed `b`, `R` absent included.
- `local`: [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/MANIFEST.sha256) SHA-256 `ce4faec56174e0a45bf3099f77517dba793423b1a482b44830683473ee322b5d`.
- `limits`: validation only; String keys; one index level.

<a id="src-fc3c-placements"></a>
#### On kernel 31.3.1 every index placement draws its own group kind's generated checks, and a nomination may be spelled as a relative path, measured 2026-11-19

- `producer`: a12-dmkits `505683610a0c57711fe59fb6ca70d315e6a2f2a1`, the [measurement checkout](cross-layer-routes.md#src-measurement-checkout-route), clean before and after, run offline; dmtool `0.15.0`, Kernel `31.3.1` built and runtime; nine `:adapter:kernelProbe` requests of 46 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; `dmtool model check` on ten models, recorded in the capture's `model-check.json`.
- `models`: each nominates a String `K` beside a Number `V`, with no rule:
  - `PRoot` on a repeatable root `P` of three instances, and `PSelf` on the non-repeatable root `P` itself, beside a fixed `S` holding a String `W`;
  - `PDeepR` and `PDeepN` on a repeatable `R` of three slots and on a fixed `N`, each inside a fixed `F` below the root;
  - `PTwoNest` on a repeatable `R` and on a fixed `N` inside it, `PTwoSib` on two fixed groups `N1` and `N2` inside one unindexed repeatable `U`, and `PTwoR` on two repeatable siblings `R1` and `R2`;
  - `PPathRel` and `PPathUp` on a repeatable `R` by the spellings `./K` and `../R/K`, and `PPath` on `R` by `S/K`, `K` lying in a fixed `S` inside `R`.
- `runtime`: a repeatable nomination, the repeatable root's included, draws `mandatoryField` at each instance holding content or created empty and `uniqueIndex` at each instance sharing a key; a fixed nomination, the root's own included, draws `mandatoryField` only where its group holds content, nothing over a group present and holding nothing. Each nomination of the two-nomination models draws its own checks independently. The two path spellings behave as `K`.
- `static`: `PPath` fails the model check with `MVK_INVALID_INDEX_FIELD`; the other nine pass. An absolute spelling `/P/R/K` was refused by the instrument's model loader, before any Kernel gate, and is not retained.
- `local`: [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/MANIFEST.sha256) SHA-256 `d66117e0cefde78486ed1ce3b0a48501f747f67058ec1b8e5303df0299ed1409`.
- `limits`: validation only; String keys; no rule reads these keys; a repeatable group inside a repeatable one is FC4b's.

<a id="src-fc3c-placement-controls"></a>
#### On kernel 31.3.1 each new placement's generated checks are necessary to a contradiction, measured 2026-11-19

- `producer`: as [the placement capture](#src-fc3c-placements)'s; 25 `:adapter:kernelProbe` requests of 101 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row; all 25 models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: each base model but `CSelfM` holds a root String `Z`, and each `-without-` model removes one rule or the index declaration:
  - `CDeepU`, `CPathU` and `CTwoU` ask, by the root rule `Two` reporting on `Z`, two rows of a repeatable group of two slots indexed by a one-value Enumeration: inside a fixed `F`, nominated as `./K`, and beside a String-indexed repeatable `R1`.
  - `CDeepM` asks content of a fixed nomination `N` inside a fixed `F` by `NeedN`, `GroupNotFilled(/P/F/N) Or FieldFilled(Z)`, while `N`'s rule `KFill`, `FieldFilled(K)`, forbids its key; `CSelfM` nominates `K` on the root itself and asks `V` by `NeedV`, `FieldNotFilled(V)`; `CTwoNestM` and `CTwoSibM` ask a filled `W` of a fixed nomination inside the String-indexed repeatable `R` or beside a sibling nomination `N1` inside an unindexed `U`, by `NeedW`, a filled-field count below 1 `Or FieldFilled(Z)`.
- `runtime`: every base model rejects each of its rows. Removing the index accepts the documents the generated checks alone rejected, removing `Two` an empty root or one row, removing `KFill` a filled key beside the content, and removing the content rule an empty root.
- `local`: [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/MANIFEST.sha256) SHA-256 `8eb9c08147fa15b11615c7890e1fb499829503fc7c2e57fe87fbde1bd3fdb329`.
- `limits`: validation only; that no document satisfies a base model is the rules' consequence, its rows sampling it.

<a id="src-fc3c-placement-content"></a>
#### On kernel 31.3.1 a nested group's content arms the root's own and an inner fixed nomination's check, and a Number key arms an inner repeatable one's, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; four `:adapter:kernelProbe` requests of 18 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all four models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: `PSelfQ` nominates `K` on the non-repeatable root `P` beside a Number `V` and a repeatable `Q` of three slots holding a String `W`; `PDeepNQ` and `PDeepNS` nominate `K` on a fixed `N` inside a fixed `F` below the root, `N` holding `V` and a repeatable `Q` or a fixed `S`, each holding `W`; `PDeepRNum` nominates a Number `K` of two fraction digits on a repeatable `R` of three slots inside a fixed `F` below the root.
- `runtime`: a row of `Q`, an empty one included, and an `S` holding `W` draw `mandatoryField` at the empty key, while `Q` written with no row and an `S` holding nothing draw nothing, as [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) states for FC3's placements; a filled key draws nothing. In `PDeepRNum` each pair of rows keyed `5` and `5`, `5.5` and `5.5`, `5` and `5.00`, or `5.5` and `5.50` draws `uniqueIndex` on both, `5` beside `6` or `5.01` nothing, and a row without a key `mandatoryField`.
- `local`: [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/MANIFEST.sha256) SHA-256 `9d208aec0b8a787921d116a63b5bcc24ccf6a328b4e2451c25ad6f7d73993c72`.
- `limits`: validation only; String keys but `PDeepRNum`'s; no rule; a key's scale reaches the Kernel through the instrument's reading of the request's JSON number, which keeps the written scale, as its `KernelProbeDocumentFidelityTest` checks at `5.00`.

<a id="src-fc3c-spellings"></a>
#### On kernel 31.3.1 a path-spelled nomination arms the checks of its group's own field its last segment names, wherever the path lands, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; 19 `:adapter:kernelProbe` requests of 77 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all 19 models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`:
  - `PPathN` nominates `../N/K` on a fixed `N` below the root, `PPathUN` `./K` on a fixed `N` inside an unindexed repeatable `U`, `PSpellOut` `../K` on a repeatable `R` below a root that holds a String `K` too, `PSpellDown` `R/K` written in `R` itself, and `PSpellInner` `./K` on a repeatable `R` inside a fixed `F`.
  - `CPathUpU` asks, by the root rule `Two`, two rows of a repeatable group of two slots nominating `../R/K`, a one-value Enumeration; `CSpellOutU` asks the same of a group nominating `../K` beside a root String `K`; `CSpellOutM` asks, by `NeedR`, a filled row of a repeatable group of two slots nominating `../K` beside a root String `K`, while its rule `KFill` forbids the key; `CPathM` asks content of a fixed `N` below the root nominating `./K`, by `NeedN`, while `KFill` forbids the key. Each `-without-` model removes one rule or the index declaration.
- `runtime`: every spelling draws the checks of its group's own direct field named by its last segment, as a repeatable or a fixed group's at its placement: `../K` and `R/K` arm `R/K`, a filled root `K` changing nothing, `CSpellOutM`'s row holding only `V` beside it included, and `PSpellInner` arms `F/R/K` as `PDeepR` arms its unspelled key. Every base control model rejects each row, and each single removal accepts one.
- `local`: [`IndexSpellingLocks`](../../A12Kernel/Reference/Dm/IndexSpellingLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/MANIFEST.sha256) SHA-256 `7dc6e1dedcf22f47271eaf6743f1263b239fa654ca52120e23cf4d1c0fe3cb96`.
- `limits`: validation only; String and Enumeration keys; each model nominates once; the spellings measured are `./K`, `../K`, `../N/K`, `../R/K` and `R/K`.

<a id="src-fc3c-second"></a>
#### On kernel 31.3.1 each of two index nominations keeps its own scope, and two keyed siblings join on a shared key name, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; fourteen `:adapter:kernelProbe` requests of 48 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all twenty models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`:
  - `CTwoNestS` asks, by `NeedTwo`, two filled keys of a fixed `N` nominating a one-value Enumeration inside a repeatable `R` of two slots nominating a String; `CTwoSibS` asks the same of a fixed `N1` inside an unindexed repeatable `U`, beside a fixed `N2` nominating too; `CTwoRS` asks, by `NeedBoth`, a filled key in each of two repeatable siblings `R1` and `R2`, each nominating a one-value Enumeration `K`.
  - `PJoin0` declares in a repeatable `R1` nominating a String `K` the rule `J`, `FieldFilled(V) And FieldFilled(/P/R2/V)`, reporting on `V`, beside a repeatable `R2` nominating a String `K`.
  - `CTwoU1` asks, by `Two`, two rows of a repeatable `R1` nominating a one-value Enumeration beside a repeatable `R2` nominating a String; `CTwoNestU` asks, by `Two`, two rows of a repeatable `R` nominating a one-value Enumeration and holding a fixed `N` nominating a String; `CTwoSibM1` asks, by `NeedW`, a filled `W` of a fixed `N1` whose key `KFill` forbids, beside a fixed `N2` nominating, both inside an unindexed repeatable `U`. Each comes with one model per removal of `Two`, `KFill`, `NeedW` or the explained index; the removal of the pair's other index is checked only.
  - `CTwoU-without-R1Idx`, `CTwoNestM-without-RIdx` and `CTwoSibM-without-N1Idx` remove from [the placement controls](#src-fc3c-placement-controls) the index declaration their explanations do not need, checked only.
- `runtime`: each control accepts its document holding the same key in two rows of the outer group or in both siblings, so neither a fixed nomination's uniqueness check nor two siblings' checks reach across those scopes; `J` fires where the two rows' keys match and not where they differ. `CTwoU1`, `CTwoNestU` and `CTwoSibM1` reject every row, the pair's first nomination drawing the uniqueness or mandatory finding, and each removal of a member accepts a row.
- `local`: [`IndexSecondLocks`](../../A12Kernel/Reference/Dm/IndexSecondLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/MANIFEST.sha256) SHA-256 `e0c78e33adbe90dfd4037860f7c5e210b6b777679f2525381aa8ad66d80e4624`.
- `limits`: validation only; String and Enumeration keys; the join is measured on one rule shape only.

<a id="src-fc3c-joins"></a>
#### On kernel 31.3.1 a rule reading two indexed repeatable siblings joins them by key as an outer join, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; eleven `:adapter:kernelProbe` requests of 41 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all seventeen models are checked by `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: two repeatable siblings `R1` and `R2` of two slots below a non-repeatable root `P`, each holding a key `K` it nominates and a String `V`, with a rule `J` declared in `R1` and reporting on its `V`, and root rules reading the siblings starred and reporting on the root's `Z`.
  - `JMatchS`: `J` is `FieldFilled(V) And FieldNotFilled(/P/R2/V)`, with `NeedV` asking a filled `R1` `V`.
  - `JOuterU`: the same `J` and `NeedV`, with `NoR2` forbidding a filled `R2` row.
  - `JPartnerU`: `J` is `FieldNotFilled(V) And FieldFilled(/P/R2/V)`, with `NeedR2V` asking a filled `R2` `V` and `NoR1` forbidding a filled `R1` row.
  - `JApartS`: `J` is `FieldFilled(V) And FieldFilled(/P/R2/V)`, `R1` keyed by a one-value Enumeration `A` and `R2` by a one-value Enumeration `B`, with `NeedV` and `NeedR2V`.
  - `PJoin1`: `J` is `[V] == [/P/R2/V]`, both keys Strings, each sibling of three slots, without root rules.
  - each contradiction control comes with one model per removal of a rule, run, and per removal of either index declaration, checked only; `JApartS`'s index removals are checked too.
- `runtime`: the rule is visited once per key either sibling holds. A key on both sides binds both rows; a key on one side binds that row and reads the other side's fields as empty, an unmatched error side at its `-5` address, as `JPartnerU`'s row `w` fires `J` at `/P[1]/R1[-5]/V`; and the disjoint Enumeration keys of `JApartS` never pair. So `JOuterU` and `JPartnerU` reject every row, each removal of a rule accepts a row, `JMatchS` rejects `R1` and `R2` rows keyed apart, and `JApartS` accepts its document.
- `static`: every base model and every rule removal passes the model check, while removing either joined group's index declaration fails it, `MVK_ERROR_FIELD_NO_INDEX` for the error side's and `MVK_NO_WILDCARD` for the partner's.
- `local`: [`IndexJoinLocks`](../../A12Kernel/Reference/Dm/IndexJoinLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-joins-2026-11-20/MANIFEST.sha256) SHA-256 `df9778c660abbece4df9fac4539c69b8b6ee33e292075a880d8d37e2b226cebb`.
- `limits`: validation only; String and Enumeration keys; presence leaves and one value comparison; a rule declared in the first sibling only.

<a id="src-fc3c-root"></a>
#### On kernel 31.3.1 a repeatable root's index checks every instance, beside rules of a second root counting its instances, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; eight `:adapter:kernelProbe` requests of 31 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all nine models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: a repeatable root `P` of two instances nominating `K` beside a String `V`, and a non-repeatable root `Q` holding a String `Z`, whose rules read `P` starred and report on `Z`.
  - `CRootU`: `K` a one-value Enumeration, with `Two`, `NumberOfFilledGroups(/P*) < 2 Or FieldFilled(Z)`.
  - `CRootM`: `K` a String, with `NeedV`, `NumberOfFilledFields(/P*/V) < 1 Or FieldFilled(Z)`, and `KFill`, `FieldFilled(K)` declared in `P` and reporting on `K`.
  - `CRootS`: `K` a two-value Enumeration, with `Two`.
  - each of `CRootU` and `CRootM` comes with one model per removal of a rule or of `P`'s index declaration.
  - `PRootN`: `CRootS`' roots without rules, `Q` holding a fixed `N` nominating a String `K2`, checked only.
- `runtime`: every instance of `P` holding content draws `mandatoryField` without a key and `uniqueIndex` beside an instance of the same key, so `CRootU` and `CRootM` reject every row, each removal accepts a row, and `CRootS` accepts two instances keyed `A` and `B`.
- `local`: [`IndexRootLocks`](../../A12Kernel/Reference/Dm/IndexRootLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/MANIFEST.sha256) SHA-256 `0c2c4f9bbf1bc77f1e4942c20c09b13b96d95c191a695d8ed6057ab8fbb6270c`.
- `limits`: validation only; String and Enumeration keys; a sole nomination; rules reading the root from a second root or from inside it.

<a id="src-fc3c-depth"></a>
#### On kernel 31.3.1 every index nomination arms its own group kind's checks at any depth and beside any others, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; fifteen `:adapter:kernelProbe` requests of 56 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all eighteen models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: a non-repeatable root `P` holding a String `Z`, the root rules reporting on `Z`.
  - `CD3M`: `P/F/G/N`, fixed groups throughout, `N` nominating a String `K` beside a String `W`, with `KFill`, `FieldFilled(K)` in `N`, and `NeedW`, `FieldNotFilled(/P/F/G/N/W) Or FieldFilled(Z)`.
  - `CDUS`: an unindexed repeatable `U` of two slots holding a fixed `F` holding a fixed `N` nominating a one-value Enumeration `K`, with `NeedTwo`, `NumberOfFilledFields(/P/U*/F/N/K) < 2 Or FieldFilled(Z)`.
  - `CDRU`: a repeatable `R` of two slots inside fixed `F` and `G`, nominating a one-value Enumeration `K`, with `Two`, `NumberOfFilledGroups(/P/F/G/R*) < 2 Or FieldFilled(Z)`.
  - `CThreeU`: `P` nominating its String `K0`, a fixed `N` its String `K1` and a repeatable `R` of two slots its one-value Enumeration `K2`, with `Two` over `R`.
  - `CSpellPairU`: repeatable siblings `R1` and `R2` of two slots, `R1` nominating its one-value Enumeration `K` spelled `./K` and `R2` its String `K`, with `Two` over `R1`.
  - `PJoinDeep`: a repeatable `R1` of three slots inside a fixed `F` and a repeatable `R2` of three slots beside `F`, each nominating a String `K` beside a String `V`, with `J`, `FieldFilled(V) And FieldFilled(/P/R2/V)`, declared in `R1` and reporting on its `V`.
  - each contradiction control comes with one model per removal of a rule or of the explained index, run, and per removal of another index, checked only.
- `runtime`: each nomination draws its own group kind's findings: a fixed one `mandatoryField` where its group holds content, never compared across its parent's rows, and a repeatable one `mandatoryField` at each row holding content without a key and `uniqueIndex` at rows sharing a key. So `CD3M`, `CDRU`, `CThreeU` and `CSpellPairU` reject every row, each run removal accepts a row, and `CDUS` accepts two `U` rows keyed alike. `PJoinDeep`'s `J` joins through the fixed `F`, firing where the two keys match and not where they differ.
- `local`: [`IndexDepthLocks`](../../A12Kernel/Reference/Dm/IndexDepthLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/MANIFEST.sha256) SHA-256 `904e124bd4e412e2c432505a2403401dd02f692d019ae47df1b453268791d25d`.
- `limits`: validation only; String and Enumeration keys; one repeatable level.

<a id="src-fc3c-kinds"></a>
#### On kernel 31.3.1 an index key of every kind meets the uniqueness check by its stored text, a Number by its value, and a rejected key not at all, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; twelve `:adapter:kernelProbe` requests of 37 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`, runtime 31.3.1; all twelve models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: a non-repeatable root `P` holding a repeatable `R` of three slots nominating its `K` beside a String `V`, each row writing two rows of `R`.
  - `K` is a Date at `yyyy-MM-dd` (`KDate`) and at `dd.MM.yyyy` (`KDateDots`), a Time at `HH:mm:ss`, a DateTime, a date range at `yyyy-MM-dd` with separator `/`, a date fragment at `yyyy-MM`, a Boolean, a Confirm, and a Number allowing leading zeros at `maxFractionalDigits` `0` (`KNumLZ`) and `2` (`KNumLZ2`).
  - `KCustom`: a custom type `Code` of `minLength` 3 whose request registers the pattern `[A-Z]{2}[0-9]`; `KCustomRead` drops the length and adds `Readable`, `FieldFilled(K)`, in `R`, reporting on `K`.
- `runtime`: equal keys draw `uniqueIndex` on both rows and distinct keys nothing.
  - Temporal, Boolean and Confirm keys compare by their text: a Boolean `"true"` beside a JSON `true` collides, and `false` twice does too, while a Confirm `false` draws only `feldJaFalsch` and a Confirm beside an empty row `mandatoryField`.
  - A leading-zero Number compares by value: `007` beside `7`, `007` beside `07`, `0` beside `00`, `7` beside `7.00`, `07` beside `7.00` and `07.5` beside `7.50` collide.
  - A formally invalid key meets no uniqueness check: a Date `2020-13-45` twice draws `datumFormatFalsch` alone, and equal custom keys the validator rejects draw `customFieldType.pattern` alone, read by `Readable` or not, while `Readable` is suppressed on a duplicated or rejected key and fires on the accepted one beside a rejection.
- `local`: [`IndexKindLocks`](../../A12Kernel/Reference/Dm/IndexKindLocks.lean) agrees with every row's codes and acceptance after Lean's custom-rejection branch, which kept a rejected key in the uniqueness check, was removed.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/MANIFEST.sha256) SHA-256 `eebec64e3c422a136275ebbd9f321888742455ed4db1eca1111b62974fe04f2f`.
- `limits`: validation only; one text per value in each non-Number kind, so whether two texts of one value collide there is unmeasured; one rejection code.

<a id="src-fc3c-kind-controls"></a>
#### On kernel 31.3.1 an index of each excluded kind alone rejects every document a pinning rule and a row count allow, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; thirty-four `:adapter:kernelProbe` requests of 99 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all thirty-four models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: a non-repeatable root `P` holding a String `Z` and a repeatable `R` nominating its `K` beside a String `V`.
  - Each control's root rule asks `R`'s rows and forbids `Z`: `Two`, `NumberOfFilledGroups(/P/R*) < 2 Or FieldFilled(Z)`, over two slots, and `Three`, its `< 3` twin, over `CKBool`'s three.
  - A rule `Pin` in `R`, reporting on `K`, holds the key at one value through component extractors: `CKDate` at `2020-01-02`, `CKTime` at `10:00:00`, `CKDateTime` at both through `DateFromDateTime` and `TimeFromDateTime`, `CKRange` with both ends on that day, `CKFrag` at `2020-01`, and `CKLz`, a Number allowing leading zeros at scale `0`, by `[K] != 7`.
  - `CKBool` and `CKConfirm` carry no `Pin`; `CKCustom`'s custom type `Code` is registered with the pattern `A`.
  - `CKBoolS` is `CKBool` over two slots under `Two`; each other model comes with one model per removal of its rules or its index.
- `runtime`: each control rejects every row, by `Two` or `Three` without rows, by `Pin` or the validator at another value, and by `uniqueIndex` at equal keys; `CKLz`'s `007` beside `7` satisfies `Pin` and draws `uniqueIndex`. Each removal accepts a row: `empty` without the row count, `same` or `three` without the index and `other` without `Pin`. `CKBoolS` accepts `true` beside `false`.
- `local`: [`IndexKindLocks`](../../A12Kernel/Reference/Dm/IndexKindLocks.lean) agrees with every row's codes and acceptance.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/MANIFEST.sha256) SHA-256 `f92114df5616690ef072f9d9e1113d421d5677e8c9647be4112d74f27f85acb9`.
- `limits`: validation only; one format per temporal kind.

<a id="src-fc3c-join-leaves"></a>
#### On kernel 31.3.1 a joined row's unmatched side reads empty to every comparison, and join keys pair by their declared kind's identity, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; six `:adapter:kernelProbe` requests of 16 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all six models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: indexed repeatable siblings `R1` and `R2` of three slots below a non-repeatable root `P`, each holding a key `K`, a String `V` and a Number `N` at two places, the rules declared in `R1`.
  - `JWLeaf` keys by String and holds `JEq`, `[V] == [/P/R2/V]`, and `JNe`, its `!=` twin, reporting on `V`, and `JGt`, `[N] > [/P/R2/N]`, and `JLt`, its `<` twin, reporting on `N`.
  - `JKNum`, `JKDate`, `JKDateFmt`, `JKBool` and `JKEnum` hold `J`, `FieldFilled(V) And FieldFilled(/P/R2/V)`, under Number keys, Date keys at `yyyy-MM-dd`, Date keys at `yyyy-MM-dd` in `R1` and `dd.MM.yyyy` in `R2`, Boolean keys and Enumeration keys over `A`, `B` and `A`, `C`.
- `runtime`: an unmatched side and an empty matched field read empty: a Number operand reads the fillable `0`, so `5 > empty` fires on the error side and `empty > -2` at the unmatched error side's `-5` address, while `==` and `!=` never fire against an empty String. Number keys `5` and `5.00` pair, as do equal Date, Boolean and Enumeration keys; one day written `2020-01-02` and `02.01.2020` does not pair.
- `local`: [`IndexJoinWideLocks`](../../A12Kernel/Reference/Dm/IndexJoinWideLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/MANIFEST.sha256) SHA-256 `8ba78e88542b1c16ae60c1ca371bd6cf73a74b439e7ccbd31916d495ca48c015`.
- `limits`: validation only; comparisons between fields, not with literals; Date as the only temporal key.

<a id="src-fc3c-join-controls"></a>
#### On kernel 31.3.1 comparison leaves and Number, Date, Boolean and Enumeration keys alone reject every document a few rules allow, measured 2026-11-20

- `producer`: as [the join-leaf capture](#src-fc3c-join-leaves)'s; thirty-six requests of 193 rows, both engines agreeing on every row, `source.state: CLEAN`; all thirty-six models pass `dmtool model check`, while each of the twelve check-only models removing one sibling's index declaration from a contradiction control fails it, `MVK_ERROR_FIELD_NO_INDEX` for `R1` and `MVK_NO_WILDCARD` for `R2`, all recorded in the capture's `model-check.json`.
- `models`: the join-leaf capture's siblings, `P` holding a String `Z` its rules report on, each rule in `P` ending `Or FieldFilled(Z)`.
  - `JCmpOuterU`: `J`, `[N] > [/P/R2/N]`, and `Pos`, `FieldFilled(N) And [N] <= 0`, in `R1`, with `NeedN`, `NumberOfFilledFields(/P/R1*/N) < 1`, and `NoR2`, `NumberOfFilledGroups(/P/R2*) > 0`.
  - `JCmpPartnerU`: `J` in `R1` and `Neg`, `FieldFilled(N) And [N] >= 0`, in `R2`, with `NeedN` over `R2` and `NoR1`.
  - `JStrS`: `J`, `[V] != [/P/R2/V]`, with `NeedV` over `R1` and `NoR2`.
  - `JKNumU`, `JKDateU`, `JKEnumU` and `JKBoolU`: the presence `J` with `Pin1` and `Pin2` holding each side's key at one value (`5`, `2020-01-02`, `A`, `true`), a Number or Date pin guarded by `FieldFilled(K)`, and `NeedV1` and `NeedV2` asking a filled `V` on each side; `JKNumU`'s `R2` key has two fraction digits at least and at most. `JKDateFmtS` is `JKDateU` with `R2` at `dd.MM.yyyy`, with no removals.
  - each contradiction control comes with one model per removal of a rule, and two check-only models, `-without-R1Idx` and `-without-R2Idx`, per removal of a sibling's index declaration.
- `runtime`: each contradiction control rejects every row and each removal accepts one; `JKNumU`'s `5` beside `5.00` fires `J` twice, once per rendered token. `JStrS` accepts an `R1` row with no partner, and `JKDateFmtS` the same day in both formats.
- `local`: [`IndexJoinWideLocks`](../../A12Kernel/Reference/Dm/IndexJoinWideLocks.lean) agrees with every row's codes and acceptance.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/MANIFEST.sha256) SHA-256 `b804b0ae0b1b34828f11b0a100802b38d0234224e3c7d278cf34bb2b2b543e46`.
- `limits`: validation only.

<a id="src-fc3c-keyed-kinds"></a>
#### On kernel 31.3.1 a keyed read selects a temporal, Boolean, Confirm or custom key by its stored text and a leading-zero Number key by value, measured 2026-11-20

- `producer`: as [the placement capture](#src-fc3c-placements)'s; ten `:adapter:kernelProbe` requests of 22 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all ten models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: a non-repeatable root `P` holding a String `Z` its rules report on, a field `Q` of the index's kind and a repeatable `R` of three slots indexed by `K` beside a String `V`; each rule in `P` is a keyed read `FieldFilled(/P/R/V For key) And FieldNotFilled(Z)`, `L1` onward by literal keys and `FQ` by the field key `Q`.
  - `KRDate` and `KRDateDots` key by Date at `yyyy-MM-dd` and at `dd.MM.yyyy`, each with a second field key `QD` in the other format, `FQD`.
  - `KRTime`, `KRDateTime`, `KRRange` and `KRFrag` key by Time at `HH:mm:ss`, DateTime, a date range at `yyyy-MM-dd` around `/` and a date fragment at `yyyy-MM`.
  - `KRBool` and `KRConfirm` key by Boolean, read by `"true"` and `"false"`, and by Confirm, read by `"true"`.
  - `KRNumLZ` keys by a Number allowing leading zeros at most two fraction digits, read by `"7"`, `"007"` and `"7.00"`.
  - `KRCustom` keys by a custom type `Code` of minimum length 3 registered with the pattern `[A-Z]{2}[0-9]`, read by `"AB1"` and `"xx1"`.
- `runtime`: a key spelled as the index stores selects its row and another value selects nothing; a Date field key in the other format selects nothing in either direction; over the leading-zero Number index each literal key selects each of the rows stored `7`, `007` and `7.00`, and the field keys `007`, `7` and `07` select the rows stored `7`, `007` and `7.00` respectively; a Boolean key selects each value; a stored custom key the validator rejects draws its pattern finding and is selected by no key.
- `local`: [`IndexKeyedKindLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/MANIFEST.sha256) SHA-256 `fc1d84af083e34bb8a0c1e50cc6e1c1761f4cf10d34bd023132dc4173facfbde`.
- `limits`: validation only; `FieldFilled` as the only keyed leaf; one format per temporal kind but Date.

<a id="src-fc3c-keyed-kind-controls"></a>
#### On kernel 31.3.1 a keyed read over each key kind rejects every document a few rules allow, measured 2026-11-20

- `producer`: as [the keyed-kind capture](#src-fc3c-keyed-kinds)'s; thirty-five requests of 107 rows, both engines agreeing on every row, `source.state: CLEAN`; all thirty-five models pass `dmtool model check`, while each of the nine check-only models removing a contradiction control's index declaration fails it with `MVK_NO_INDEX_FIELD`, all recorded in the capture's `model-check.json`.
- `models`: the keyed-kind capture's `P`, `Z` and `R`, without `Q` but in `KRDateFmtS`.
  - `KRDateU`, `KRTimeU`, `KRDateTimeU`, `KRRangeU`, `KRFragU`, `KRBoolU`, `KRConfirmU`, `KRLzU` and `KRCustomU`: `L`, `FieldFilled(/P/R/V For key) And FieldNotFilled(Z)`, and `NeedV`, `NumberOfFilledFields(/P/R*/V) < 1 Or FieldFilled(Z)`, in `P`, and in `R` a `Pin` holding every filled key at the literal key's value, guarded by `FieldFilled(K)`. `KRConfirmU` needs no pin, a Confirm key being `true` or formally invalid, and `KRCustomU` none, its registered pattern `A` admitting only the key `A`. `KRLzU`'s index allows leading zeros and its key is `"7"`.
  - `KRDateFmtS`: `R` at `yyyy-MM-dd` and `Q` at `dd.MM.yyyy`, `J`, `FieldFilled(/P/R/V For Q) And FieldNotFilled(Z)`, `NeedV`, `NeedQ` asking a filled `Q` and `PinQ` and `Pin` holding `Q` and every filled key at 2 January 2020, with no removals.
  - each contradiction control comes with one model per removal of a rule and a check-only model removing the index declaration.
- `runtime`: each contradiction control rejects every row, `KRLzU`'s `007` included, and each removal accepts one; `KRDateFmtS` accepts `Q` at `02.01.2020` beside a row keyed `2020-01-02`.
- `local`: [`IndexKeyedKindLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLocks.lean) agrees with every row's codes and acceptance.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/MANIFEST.sha256) SHA-256 `3439eceb94ebc523159d9c3bc26f4ec3a055d49b5362e2b85f33d60e991236ad`.
- `limits`: validation only.

<a id="src-fc3c-keyed-kind-leaves"></a>
#### On kernel 31.3.1 keyed value comparisons and presences select a temporal, Boolean, Confirm, leading-zero Number or custom key as `FieldFilled` does, and coinciding spellings pair by text, measured 2026-11-20

- `producer`: as [the keyed-kind capture](#src-fc3c-keyed-kinds)'s; twelve `:adapter:kernelProbe` requests of 74 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; all twelve models pass `dmtool model check`, recorded in the capture's `model-check.json`.
- `models`: a non-repeatable root `P` holding a String `Z` its rules report on, a field key `Q` and a repeatable `R` of three slots indexed by `K` beside a String `V` and a Number `N`; each rule in `P` ends `And FieldNotFilled(Z)`.
  - `KLDate`, `KLDateDots`, `KLTime`, `KLDateTime`, `KLRange`, `KLFrag`, `KLBool`, `KLConfirm`, `KLNumLZ` and `KLCustom` key `R` by the [keyed-kind capture](#src-fc3c-keyed-kinds)'s kinds, `Q` of the index field's type. Their rules read one literal key, `KLNumLZ`'s `"007"`: `VEq` and `VNe`, `[/P/R/N For k] == 5` and `!= 5`; `NNot`, `FieldNotFilled(/P/R/V For k)`; `NNum` and `NNumNot`, `FieldFilled` and `FieldNotFilled(/P/R/N For k)`; `GF` and `GN`, `GroupFilled` and `GroupNotFilled(/P/R For k)`; and, by the field key, `VFq`, `GFq` and `GNq`, `[/P/R/N For Q] == 5` and `GroupFilled` and `GroupNotFilled(/P/R For Q)`.
  - `KLCoDate` keys `R` by a Date at `MMdd` and `Q` is a Date at `ddMM`; `KLCoKind` keys `R` by a Time at `HH:mm:ss` and `Q` is a Date at `HH:mm:ss`. Their rules are `VFq`, `GFq`, `GNq` and `FFq`, `FieldFilled(/P/R/V For Q)`.
- `runtime`:
  - each kind model: a row keyed as the read selects reads its cells, so `VEq` fires at `N` 5 and `VNe` at `N` 7 or empty, and a row holding only its key is a filled group; a literal key no row carries and no `R` read as a clean no-match, so `VNe`, `NNot`, `NNumNot`, `GN` and `GNq` fire there and the other rules do not; an empty or unmatched `Q` beside a row keyed `k` is a clean no-match for the field-key rules alone, so `GNq` fires and `VFq` and `GFq` do not; `KLNumLZ`'s `"007"` and field key `07` select the row stored `7`.
  - `KLCustom`: a stored key its registered validator rejects, as `R`'s only row, draws its pattern finding and silences every rule, the negations included, both beside a `Q` the validator rejects too and beside a sound `Q` matching no row (`rejectedKey`), as spec/08 §4.1 reads a no-match over a compromised column; a clean match beside a rejected row is unmeasured here.
  - `KLCoDate`: `Q` `0102`, the first of February, selects the row `0102`, the second of January, and `Q` `0201`, the same day as the row, selects nothing; `KLCoKind`: `Q` `10:00:00` selects the row `10:00:00`.
- `local`: [`IndexKeyedKindLeafLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafLocks.lean) agrees with every row's codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/MANIFEST.sha256) SHA-256 `83a45060e5db547f872f44174ba1d2f5b983dc2853894c450c1d8477de626d81`.
- `limits`: validation only; every rule declared in `P` and reporting on `Z`; one literal key per model; one format per temporal kind but Date; one coinciding pair per crossing.

<a id="src-fc3c-keyed-kind-leaf-controls"></a>
#### On kernel 31.3.1 a keyed value comparison and group presence over each key kind rejects every document a few rules allow, measured 2026-11-20

- `producer`: as [the keyed-kind leaf capture](#src-fc3c-keyed-kind-leaves)'s; ninety-five requests of 485 rows, both engines agreeing on every row, `source.state: CLEAN`; all ninety-five models pass `dmtool model check`, while each of the nineteen check-only models removing a control's index declaration fails it with `MVK_NO_INDEX_FIELD`, all recorded in the capture's `model-check.json`.
- `models`: the leaf capture's `P`, `Z`, `Q` and `R`, `Q` of the index field's type; every rule of `P` ends `And FieldNotFilled(Z)` but `ZOff`, `FieldFilled(Z)`; `k` is the [keyed-kind control capture](#src-fc3c-keyed-kind-controls)' literal of each kind, its `KRLzU` index and `KRCustomU` registry included.
  - `KLDateA`, `KLTimeA`, `KLDateTimeA`, `KLRangeA`, `KLFragA`, `KLBoolA`, `KLConfirmA`, `KLLzA` and `KLCustomA`: `A`, `[/P/R/N For k] == 5`, `C`, `FieldNotFilled(/P/R/N For k)`, `ZOff`, and in `R` `PinN`, `FieldFilled(N) And [N] != 5`.
  - their `B` twins: `B`, `[/P/R/N For k] != 5`, `D`, `GroupFilled(/P/R For Q)`, `ZOff`, and `PinQ`, `(FieldNotFilled(Q) Or …) And FieldNotFilled(Z)`, asking `Q` filled and holding it at `k`'s value by the keyed-kind controls' pins or, for Confirm and custom keys, only asking it filled.
  - `KLCoU`: `R` keyed by a Date at `MMdd` and `Q` a Date at `ddMM`; `J`, `GroupFilled(/P/R For Q)`, `NeedR`, `GroupNotFilled(/P/R For "0102")`, `PinQ`, `Q` asked filled on the first of February, and `ZOff`.
  - each control comes with one model per removal of a rule and a check-only model removing the index declaration.
- `runtime`: each control rejects every row: an `A` control's row keyed `k` at `N` 5 draws `A`; a `B` control fires `B` beside a `Q` but no row keyed `k`, `D` beside the row `Q` keys, `KLLzB`'s `Q` `007` beside the row `7` included; `KLCoU`'s `Q` `0102` beside the row `0102` draws `J`. Each removal accepts a row.
- `local`: [`IndexKeyedKindLeafControlLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafControlLocks.lean) agrees with every row's codes and acceptance.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/MANIFEST.sha256) SHA-256 `6c75f045bbac27ab59c64c52cf40f534f54685b039bf370e946c1647cda97fdf`.
- `limits`: validation only.

<a id="src-fc3c-keyed-coinciding"></a>
#### On kernel 31.3.1 an `MMdd` field key over a `ddMM` Date index selects by text as the converse pair does, measured 2026-11-20

- `producer`: as [the keyed-kind leaf capture](#src-fc3c-keyed-kind-leaves)'s; one `:adapter:kernelProbe` request of 2 rows observing `validateFull` at the clock `2026-11-14T23:30:00.700Z`, both engines agreeing on every row, `source.state: CLEAN`; the model passes `dmtool model check`, recorded in the capture's `model-check.json`.
- `model`: `KLCoDateRev`, the leaf capture's `KLCoDate` with its two formats swapped: `R` keyed by a Date at `ddMM`, `Q` a Date at `MMdd`, and the rules `VFq`, `GFq`, `GNq` and `FFq`.
- `runtime`: `Q` `0102`, the second of January, selects the row `0102`, the first of February, so `VFq`, `GFq` and `FFq` fire; `Q` `0201`, the same day as the row, selects nothing, so only `GNq` fires.
- `local`: [`IndexKeyedKindLeafLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafLocks.lean) agrees with both rows' codes and acceptance, with no Lean change.
- `bytes`: [capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-coinciding-2026-11-20/), rendered message text redacted, [manifest](../../evidence/kernel-31.3.1/captures/fc3c-keyed-coinciding-2026-11-20/MANIFEST.sha256) SHA-256 `e456e0a98c8f2ff277ac15a2ee4a239eea0cdc3ec8075513a6685bb623ab07d1`.
- `limits`: validation only; no control.
