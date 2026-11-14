module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.SampleAcceptanceCapture
public meta import A12Kernel.Reference.Dm.SampleAcceptanceCapture

@[expose] public section

/-! # The rule-firing reachability controls (Q1) against retained Kernel rows

[Q1](../../../docs/PLAN.md#q2-preparation-checklist) asks of one rule of a model whether some document
makes it fire under full validation: its message is present, whatever its severity and whatever the
model's other rules report. Firing is not acceptance, so unlike Q2 the other rules constrain nothing. A
rule no document fires is dead; that says nothing about whether the model accepts documents.

The [capture](../../../evidence/kernel-31.3.1/captures/q1-controls-2026-11-13/MANIFEST.sha256) holds one
model, `QReach`, over every cell state of its fields: the bounded Number `N` (0 to 5, scale 0) absent,
empty, malformed, fractional, below and above its range and at each value in it; the unbounded Number
`M` absent, empty and 6; the absolute-required Boolean `R` in its own root, absent, empty, `true`,
`false` and malformed; and each root missing. Its rules each pose one question:

| Rule | Condition | Fires |
|---|---|---|
| `Dead` | `[N] > 5 And [N] < 3` | never |
| `Live`, `LiveWarning` | `[N] > 1 And [N] < 4`, ERROR and WARNING | at 2 and 3 |
| `BoundDead` | `[N] > 5` | never: a value above 5 draws a formal finding and reads UNKNOWN |
| `BoundLive` | `[N] >= 5` | at 5 only |
| `Unbounded` | `[M] > 5` | at `M` 6 |
| `EmptyLive` | `FieldNotFilled(N) And FieldNotFilled(M)` | with `N` and `M` unfilled, the document blank included |
| `GateDead` | `[N] < 1 And FieldNotFilled(N) And FieldNotFilled(M)` | never |
| `RequiredDead` | `FieldNotFilled(R)` | never: a required empty `R` is not-check-relevant |
| `RequiredLive` | `[R] == False` | at `R` `false` |

`EmptyLive` fires on a blank document because both its leaves can fire on empty, while `GateDead` adds a
content-only comparison ([spec/03](../../../spec/03-empty-and-required.md#the-structural-predicate)); its
other leaves leave it only a `Probe` root with `N` and `M` unfilled. The capture establishes that it never
fires, not which of the gate or the empty comparison silences it. Every answer depends only on the listed
cell classes: a filled `N` other than the integers 0 to 5 draws a formal finding, a filled `M`
falsifies `FieldNotFilled(M)`, and a Boolean's states are all listed, so the answers hold beyond the
listed values. The rows agree with the Kernel's firings on both strategies, and each rule's answer is
then judged by Lean alone. -/

namespace A12Kernel.Dm.RuleReachabilityControlLocks

open Lean SampleAcceptanceCapture

private def world : World := { now := { epochMillis := 0 } }

/-- The names of the authored rules `doc` fires under full validation, in declaration order; `none` when the
model or document is not represented. -/
@[no_expose] def leanFirings (dm : DmModel) (doc : Json) (locale : String := "en_US") : Option (List String) := do
  if !dm.refusals.isEmpty then none
  let language ← Language.ofCode? dm.conditionLanguage
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let locale ← (localeKey locale).toOption
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let checked ← (checkDocument prepared locale input.data).toOption
  let validated ← checked.fullValidationDocument.toOption
  dm.rules.filterMapM fun rule => do
    let checkedRule ← (checkValidationRule dm language rule world).toOption
    let messages ← (runValidationRule world validated checkedRule).toOption
    pure (if messages.isEmpty then none else some rule.name)

/-- The authored rules one artifact row fires, as the codes of its messages that name a rule of `dm`, in
declaration order; `none` when the engines disagree. Each control's code is its rule's name. -/
def kernelFirings (dm : DmModel) (row : Json) : Option (List String) := do
  if (row.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engines ← (row.getObjValAs? (Array Json) "engines").toOption
  let engine ← engines[0]?
  let messages ← (engine.getObjValAs? (Array Json) "messages").toOption
  let codes := messages.toList.filterMap fun message => (message.getObjValAs? String "code").toOption
  pure (dm.rules.filterMap fun rule => if codes.contains rule.errorCode then some rule.name else none)

/-- The firings of every request row when Lean and the Kernel agree on each, in request order; `none` otherwise. -/
def agreedFirings (modelText requestText artifactText : String) : Option (List (List String)) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let document ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let lean ← leanFirings dm document
    let kernel ← kernelFirings dm kernelRow
    if lean != kernel then none
    pure lean

/-- Whether some listed document fires `rule`, judged by Lean alone. -/
def reachable (modelText requestText rule : String) : Option Bool := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let documents ← requestDocuments requestText
  let firings ← documents.mapM (leanFirings dm)
  pure (firings.any (·.contains rule))

/-- `QReach.json` agrees with the Kernel's firings on every row. -/
example :
    (agreedFirings (include_str "../../../evidence/kernel-31.3.1/captures/q1-controls-2026-11-13/QReach.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/q1-controls-2026-11-13/request-QReach.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/q1-controls-2026-11-13/artifact-QReach.json")).isSome := by
  native_decide

/-- Each control's answer, judged by Lean alone over the listed documents: the four dead rules fire on none,
the six live ones on some. -/
example :
    ["Dead", "Live", "LiveWarning", "BoundDead", "BoundLive", "Unbounded", "EmptyLive", "GateDead",
      "RequiredDead", "RequiredLive"].mapM
      (reachable (include_str "../../../evidence/kernel-31.3.1/captures/q1-controls-2026-11-13/QReach.json")
        (include_str "../../../evidence/kernel-31.3.1/captures/q1-controls-2026-11-13/request-QReach.json")) ==
    some [false, true, true, false, true, true, true, false, false, true] := by
  native_decide

end A12Kernel.Dm.RuleReachabilityControlLocks
