module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.FieldTypeDeclarationRead
public meta import A12Kernel.Reference.Dm.FieldTypeDeclarationRead
public import A12Kernel.Reference.Dm.SampleAcceptanceCapture
public meta import A12Kernel.Reference.Dm.SampleAcceptanceCapture

@[expose] public section

/-! # Stored-text `RepetitionNotUnique` keys and the partial-precision declaration law (FC2)

**Keys.** The [key-kind capture](../../../evidence/kernel-31.3.1/captures/fc2-rnu-key-kinds-2026-11-14/MANIFEST.sha256)
declares one root `RepetitionNotUnique` rule per key over a repeatable group of four: a Date in three
formats, a partially known Date, a yearless `MM` Date, a Time, a DateTime, a DateFragment, a DateRange,
a Boolean and a Confirm. Per key it lists two equal values, two different ones, a value beside an empty
row, two empty rows, two malformed values, two equal values around a malformed one, and blank text
beside blank text and beside a value. The Kernel fires on the two equal stored texts alone, so only
`same` and `same-bad-same` carry the rule's message, `bad-bad` its formal one, and every other row
none. [`RepetitionNotUnique`](../../Elaboration/RepetitionNotUnique.lean) compares these kinds by stored
text; until this capture it refused them as keys, which the Kernel admits.

**Precision.** The [declaration projection](../../../evidence/kernel-31.3.1/captures/fc2-temporal-operand-gates-2026-11-14/precision-codes.json)
records the Kernel's model check of one Date field under each of the thirteen vocabulary formats and
each precision. A partial precision is admitted on `yyyy-MM-dd`, `dd.MM.yyyy` and `yyyyMMdd` alone; on
every other format it draws `MVK_OPTIONAL_DATE_TYPE_INVALID`, and `FULL` is admitted on all thirteen.
Lean's declaration notifications agree on every row. -/

namespace A12Kernel.Dm.TemporalKeyAndPrecisionLocks

open Lean SampleAcceptanceCapture

private def keyModel : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc2-rnu-key-kinds-2026-11-14/Rnu.json"
private def keyRequest : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc2-rnu-key-kinds-2026-11-14/request-Rnu.json"
private def keyArtifact : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc2-rnu-key-kinds-2026-11-14/artifact-Rnu.json"

/-- The request's row names, in request order. -/
private def rowNames (requestText : String) : Option (List String) := do
  let request ← (Json.parse requestText).toOption
  let rows ← (request.getObjValAs? (Array Json) "rows").toOption
  rows.toList.mapM fun row => (row.getObjValAs? String "name").toOption

/-- Every row agrees with the Kernel on both relations, and exactly the equal-text, malformed-pair and
equal-around-malformed rows carry a message, for each of the ten key kinds. -/
example : (do
    let rows ← agreed keyModel keyRequest keyArtifact
    let names ← rowNames keyRequest
    pure ((rows.zip names).filterMap fun ((messageFree, _), name) =>
      if messageFree then none else some name)) ==
    some (["KD", "KDot", "KP", "KM", "KT", "KDT", "KF", "KR", "KB", "KC"].flatMap fun key =>
      [s!"{key}.same", s!"{key}.bad-bad", s!"{key}.same-bad-same"]) := by
  native_decide

/-- A one-field DM 29.8.0 model: root `Kf` holding the Date `F` with the given format and precision. -/
private def precisionModel (format precision : String) : Json :=
  let field := Json.mkObj [("type", "Field"), ("id", "/Kf/F"), ("name", "F"),
    ("Field", Json.mkObj [("fieldType", Json.mkObj [("type", "DateType"),
      ("DateType", Json.mkObj [("format", format), ("datePrecision", precision)])])])]
  let root := Json.mkObj [("type", "Group"), ("id", "/Kf"), ("name", "Kf"),
    ("Group", Json.mkObj [("repeatability", (1 : Nat)), ("elements", Json.arr #[field])])]
  Json.mkObj [
    ("header", Json.mkObj [("id", "P_DM"), ("modelType", "document"), ("modelVersion", "29.8.0"),
      ("locales", Json.arr #[Json.mkObj [("code", "en_US")]]), ("labels", Json.arr #[]),
      ("annotations", Json.arr #[]), ("modelReferences", Json.arr #[])]),
    ("content", Json.mkObj [
      ("modelInfo", Json.mkObj [("name", "P_DM"), ("variant", "cockpit"), ("revision", "Arbeitsversion"),
        ("immutable", false)]),
      ("modelConfig", Json.mkObj [("decimalSeparator", "."), ("timeZone", "Europe/Berlin"),
        ("conditionLanguage", Json.mkObj [("code", "en_US")]), ("fieldRefByShortNameAllowed", true)]),
      ("modelRoot", Json.mkObj [("rootGroups", Json.arr #[root])])])]

/-- Each captured row's format, precision and Kernel codes. -/
private def precisionRows : Option (List (String × String × List String)) := do
  let json ← (Json.parse (include_str
    "../../../evidence/kernel-31.3.1/captures/fc2-temporal-operand-gates-2026-11-14/precision-codes.json")).toOption
  let rows ← (json.getObjValAs? (Array Json) "rows").toOption
  rows.toList.mapM fun row => do
    pure ((← (row.getObjValAs? String "format").toOption),
      (← (row.getObjValAs? String "datePrecision").toOption),
      (← (row.getObjValAs? (Array String) "codes").toOption).toList)

/-- The codes Lean's declaration notifications raise for the same declaration. -/
private def leanCodes (format precision : String) : Option (List String) :=
  match fieldTypeDeclarationNotifications (precisionModel format precision) fun _ => .compiled fun _ => true with
  | .ok notifications => some (notifications.map (·.1)).eraseDups
  | .error _ => none

/-- Lean agrees with every one of the 52 captured declarations, and the admitted ones are exactly the
`FULL` declarations and the partial ones on the three complete-date formats. -/
example : (precisionRows.map fun rows =>
    rows.length == 52 &&
    rows.all (fun (format, precision, codes) => leanCodes format precision == some codes) &&
    rows.all (fun (format, precision, codes) =>
      codes.isEmpty == (precision == "FULL" || ["yyyy-MM-dd", "dd.MM.yyyy", "yyyyMMdd"].contains format))) ==
    some true := by
  native_decide

end A12Kernel.Dm.TemporalKeyAndPrecisionLocks
