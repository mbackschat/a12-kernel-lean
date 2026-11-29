module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ParallelValidation
public meta import A12Kernel.Reference.Dm.ParallelValidation
public import A12Kernel.Reference.Dm.EntryFrameFixture
public meta import A12Kernel.Reference.Dm.EntryFrameFixture

@[expose] public section

/-! # Admission past a pair of two index kinds

Model-check locks for a key-joined parallel rule whose two index fields share a name and differ in a pair of
kinds the walk admits: a Date beside a Time, a DateTime or a date fragment, and a String beside a Custom. Past
such a pair the prohibited combination still answers: `RepetitionNotUnique` beside the join draws the
parallel-iteration class, as past a pair of one kind, while a `FieldsNotCollectivelyFilled` across the two
groups is admitted, with the partner's nomination written `Code` or `Code//..`. A Date beside a Date and a
String beside a String are the same-kind controls.

The expectations are a12-dmkits' kernel 31.3.1 model checks of 36 models at
`9ba09733223e11e1fd8786cc72c949d316066e25`, which this fixture rebuilds
([record](../../../docs/sources/inbound-test-data-generator.md#src-inbound-2026-11-29f)); the reader agreed
with every row before this module was written.
-/

namespace A12Kernel.Dm.ParallelIndexKindLocks

open Lean A12Kernel

private def element (kind id name : String) (body : List (String × Json)) : Json :=
  Json.mkObj [("type", .str kind), ("id", .str id), ("name", .str name), (kind, Json.mkObj body)]

private def typed (kind : String) (body : List (String × Json) := []) : Json :=
  Json.mkObj ([("type", .str kind)] ++ if body.isEmpty then [] else [(kind, Json.mkObj body)])

private def field (group name : String) (fieldType : Json) : Json :=
  element "Field" s!"{group}/{name}" name [("fieldType", fieldType)]

private def string : Json := typed "StringType"

private def number : Json := typed "NumberType" [("maxFractionalDigits", toJson (0 : Nat))]

private def date : Json := typed "DateType" [("format", "yyyy-MM-dd")]

private def rule (group name errorField condition : String) : Json :=
  element "Rule" s!"{group}/{name}" name [("errorEntityRelPath", .str errorField), ("errorCode", "JOIN"),
    ("errorCondition", .str condition), ("severity", "ERROR"),
    ("errorMessage", Json.arr #[Json.mkObj [("locale", "en_US"), ("text", "m")]])]

/-- `Shipment` holding the repeatable `Lines`, keyed by its `Code` of `linesKey`, and `Picks`, keyed by its
`Code` of `picksKey` nominated as `spelling`, with `rules` in `Shipment` and `lineRules` in `Lines`. -/
private def model (linesKey picksKey : Json) (spelling : String) (rules lineRules : List Json) :
    Option DmModel :=
  let lines := element "Group" "/Shipment/Lines" "Lines" [("repeatability", toJson (50 : Nat)),
    ("indexFieldName", "Code"), ("elements", Json.arr (#[field "/Shipment/Lines" "LineRef" string,
      field "/Shipment/Lines" "OrderedQty" number, field "/Shipment/Lines" "Code" linesKey] ++
      lineRules.toArray))]
  let picks := element "Group" "/Shipment/Picks" "Picks" [("repeatability", toJson (50 : Nat)),
    ("indexFieldName", .str spelling), ("elements", Json.arr #[field "/Shipment/Picks" "LineRef" string,
      field "/Shipment/Picks" "PickedQty" number, field "/Shipment/Picks" "AltKey" string,
      field "/Shipment/Picks" "Code" picksKey])]
  (readModel (checkedEntryFrame <| Json.mkObj [("content", Json.mkObj [
    ("modelConfig", Json.mkObj [("conditionLanguage", Json.mkObj [("code", "en_US")]),
      ("fieldRefByShortNameAllowed", true)]),
    ("modelRoot", Json.mkObj [("rootGroups", Json.arr #[element "Group" "/Shipment" "Shipment"
      [("repeatability", toJson (1 : Nat)), ("elements", Json.arr (#[field "/Shipment" "ShipmentRef" string,
        lines, picks] ++ rules.toArray))]])])])])).toOption

/-- The model's refusals, then each rule's admission as `admitted` or its class; none when no model is
read. -/
private def verdict (dm : Option DmModel) : Option (List String) :=
  dm.map fun dm => dm.refusals.map (·.2) ++ dm.rules.map fun source =>
    match checkValidationRule dm .english source with
    | .ok _ => "admitted"
    | .error refusal => refusal.detail

private def pairs : List (String × Json × Json) := [
  ("Date/Time", date, typed "TimeType" [("format", "HH:mm:ss")]),
  ("Date/DateTime", date, typed "DateTimeType" [("format", "yyyy-MM-dd'T'HH:mm:ss")]),
  ("Date/fragment", date, typed "DateFragmentType" [("formatOfFragment", "MMdd")]),
  ("String/Custom", string, typed "CustomFieldType" [("name", "CarrierCode")]),
  ("Date/Date", date, date),
  ("String/String", string, string)]

/-- The pairs and spellings whose plain model, ordinary rule or uniqueness rule is not answered as
measured. -/
private def failures : List String := pairs.flatMap fun (label, linesKey, picksKey) =>
  ["Code", "Code//.."].flatMap fun spelling =>
    let plain := verdict (model linesKey picksKey spelling [] [])
    let ordinary := verdict (model linesKey picksKey spelling []
      [rule "/Shipment/Lines" "DeclarationCheck" "../OrderedQty"
        "FieldsNotCollectivelyFilled(/Shipment/Lines/OrderedQty, /Shipment/Picks/PickedQty)"])
    let uniqueness := verdict (model linesKey picksKey spelling
      [rule "/Shipment" "DeclarationCheck" "../Lines/LineRef"
        "RepetitionNotUnique(Lines/LineRef) And FieldFilled(/Shipment/Picks/PickedQty)"] [])
    if plain == some [] && ordinary == some ["admitted"] &&
        uniqueness == some ["MVK_PARALLEL_ITERATION_NOT_ALLOWED"] then []
    else [s!"{label} {spelling}"]

example : failures = [] := by native_decide

end A12Kernel.Dm.ParallelIndexKindLocks
