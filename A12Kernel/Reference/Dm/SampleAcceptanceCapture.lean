module

public import Lean.Data.Json
public import A12Kernel.Reference.Dm.SampleAcceptance
public import A12Kernel.Reference.Dm.LoneSurrogate
public import A12Kernel.Semantics.ModelZone
public import A12Kernel.Reference.Dm.DeclaredCallbacks

@[expose] public section

/-! # Sample acceptance against a retained Kernel capture

A retained `:adapter:kernelProbe` capture holds a model, a request whose rows carry inline documents, and an
artifact with each row's messages per engine. These readers compare each row's
[`sampleAcceptance`](SampleAcceptance.lean) with the acceptance the Kernel's messages imply: message-free
when a row has none, error-free when none reports ERROR. The model and documents are the captured bytes,
not transcriptions, and the artifact's severities are the oracle. -/

namespace A12Kernel.Dm.SampleAcceptanceCapture

open Lean

/-- `2026-10-02T00:00:00Z`, or with a three-digit fraction `2026-10-02T00:00:00.700Z`, as epoch milliseconds; any
other spelling is not a clock. The year may carry a sign, as Java's `Instant` spells one before year 0 or past
year 9999 (`-292275055-05-16T16:47:04.192Z`, `+10000-01-01T00:00:00Z`); splitting the signed date on `-`
would otherwise refuse the earliest instants a12-dmkits captures. -/
def clockMillis? (text : String) : Option Int := do
  let [date, time] := text.splitOn "T" | none
  let (sign, unsigned) :=
    if date.startsWith "-" then ((-1 : Int), (date.drop 1).toString)
    else if date.startsWith "+" then (1, (date.drop 1).toString) else (1, date)
  let [yearDigits, month, day] := unsigned.splitOn "-" | none
  let [hour, minute, secondText] := (time.dropEndWhile (· == 'Z')).toString.splitOn ":" | none
  let (second, millis) ← match secondText.splitOn "." with
    | [second] => pure (second, "000")
    | [second, fraction] => if fraction.length == 3 then pure (second, fraction) else none
    | _ => none
  let (y, m, d) := (sign * (← yearDigits.toNat?), ← month.toInt?, ← day.toInt?)
  -- Days from the civil date by the proleptic Gregorian era formula.
  let y' := if m ≤ 2 then y - 1 else y
  -- Lean's `Int` division floors, so the era needs no adjustment for a negative year.
  let era := y' / 400
  let yoe := y' - era * 400
  let doy := (153 * (if m > 2 then m - 3 else m + 9) + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  let days := era * 146097 + doe - 719468
  pure ((days * 86400 + (← hour.toInt?) * 3600 + (← minute.toInt?) * 60 + (← second.toInt?)) * 1000 +
    (← millis.toNat?))

/-- The fixed world a request names: its clock, epoch 0 when it names none, and the measured model-zone
rules, so `Today`, `Now` and every zone-dependent temporal reading match the run that produced the
artifact, and the custom field validators the request declares; a request whose declaration the reader
refuses registers none, and [`rows`](#rows) refuses it. `none` when the request names a clock this reader
cannot parse, rather than reading it as the epoch and comparing a capture against another instant. -/
def requestWorld (request : Json) : Option World := do
  let epochMillis ← match request.getObjValAs? String "clock" with
    | .ok text => clockMillis? text
    | .error _ => if (request.getObjVal? "clock").toOption.isSome then none else pure 0
  pure { now := { epochMillis }
         modelZoneRules := ModelZone.concreteRules
         customFieldValidator? := (DeclaredCallbacks.fieldTypes request).toOption.getD fun _ => none }

/-- The acceptance the Kernel's messages on `channel` imply for one artifact row, `messages` for full
validation and `partialMessages` for the row's partial call, `none` when the engines disagree. A full
validation that raised leaves no message set and accepts the row under neither relation, as does a partial
call that raised (`partialFault`); a partial call the artifact does not record is `none`. -/
def kernelAcceptance (row : Json) (channel : String := "messages") : Option SampleAcceptance := do
  if (row.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engines ← (row.getObjValAs? (Array Json) "engines").toOption
  let engine ← engines[0]?
  if let .ok fault := engine.getObjVal? "fault" then
    if channel == "messages" && (fault.getObjValAs? String "observation").toOption == some "validateFull" then
      return { messageFree := false, errorFree := false }
  if channel == "partialMessages" && (engine.getObjVal? "partialFault").isOk then
    return { messageFree := false, errorFree := false }
  let messages ← (engine.getObjValAs? (Array Json) channel).toOption
  let severities := messages.toList.map fun message => (message.getObjValAs? String "severity").toOption
  pure { messageFree := messages.isEmpty, errorFree := severities.all (· != some "ERROR") }

/-- A request row's `relevant` coverage as patterns: each entry's `path`, with `reps` one coordinate per
path part, `0` the wildcard, or every part wildcarded when `reps` is omitted, as the probe reads it; `none`
when the row has no coverage or an entry is malformed. -/
def relevantSet (row : Json) : Option (List RelevantEntityPattern) := do
  let entries ← (row.getObjValAs? (Array Json) "relevant").toOption
  entries.toList.mapM fun entry => do
    let path := ((← (entry.getObjValAs? String "path").toOption).splitOn "/").filter (· != "")
    match (entry.getObjValAs? (Array Nat) "reps").toOption with
    | none => pure (RelevantEntityPattern.allInstances path)
    | some reps =>
        if reps.size != path.length then none
        else pure { path, indices := reps.toList.map fun n => if n == 0 then .all else .concrete n }

/-- The inline documents of a request's rows, in request order. -/
def requestDocuments (requestText : String) : Option (List Json) := do
  let request ← (Json.parse requestText).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  requested.toList.mapM fun row => (row.getObjVal? "documentInline").toOption

/-- Each request row's Lean and Kernel acceptance, in request order. -/
def rows (modelText requestText artifactText : String) :
    Option (List (Option SampleAcceptance × Option SampleAcceptance)) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
  let locale := (request.getObjValAs? String "locale").toOption.getD "en_US"
  let registry ← (DeclaredCallbacks.conditions dm.flat request).toOption
  let _ ← (DeclaredCallbacks.fieldTypes request).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let acceptance := prepareAcceptance (← requestWorld request) dm locale registry
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let document ← (row.getObjVal? "documentInline").toOption
    let kernel := (observed.find? fun o => (o.getObjValAs? String "name").toOption == some name).bind
      kernelAcceptance
    pure (acceptance.bind (·.full document), kernel)

/-- `(message-free, error-free)` per row when every row is decided on both sides and Lean agrees with the
Kernel; `none` otherwise. -/
def agreed (modelText requestText artifactText : String) : Option (List (Bool × Bool)) := do
  let rows ← rows modelText requestText artifactText
  rows.mapM fun (lean, kernel) => do
    let lean ← lean
    let kernel ← kernel
    if lean != kernel then none
    pure (lean.messageFree, lean.errorFree)

/-- Each request row's Lean and Kernel acceptance under the row's partial call, in request order. -/
def rowsPartial (modelText requestText artifactText : String) :
    Option (List (Option SampleAcceptance × Option SampleAcceptance)) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
  let locale := (request.getObjValAs? String "locale").toOption.getD "en_US"
  let registry ← (DeclaredCallbacks.conditions dm.flat request).toOption
  let _ ← (DeclaredCallbacks.fieldTypes request).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let acceptance := prepareAcceptance (← requestWorld request) dm locale registry
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let document ← (row.getObjVal? "documentInline").toOption
    let relevant ← relevantSet row
    let kernel := (observed.find? fun o => (o.getObjValAs? String "name").toOption == some name).bind
      (kernelAcceptance · "partialMessages")
    pure (acceptance.bind (·.partialCall document relevant), kernel)

/-- `(message-free, error-free)` per row under its partial call when every row is decided on both sides and
Lean agrees with the Kernel; `none` otherwise. -/
def agreedPartial (modelText requestText artifactText : String) : Option (List (Bool × Bool)) := do
  let rows ← rowsPartial modelText requestText artifactText
  rows.mapM fun (lean, kernel) => do
    let lean ← lean
    let kernel ← kernel
    if lean != kernel then none
    pure (lean.messageFree, lean.errorFree)

end A12Kernel.Dm.SampleAcceptanceCapture
