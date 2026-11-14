module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Elaboration.ModelConsistency
public meta import A12Kernel.Elaboration.ModelConsistency
public import A12Kernel.Reference.Dm.ModelConsistencyRead
public meta import A12Kernel.Reference.Dm.ModelConsistencyRead

@[expose] public section

/-! # Reader integration for the model consistency check

Each row mirrors one model of the retained real-Kernel captures of the model consistency check
(`evidence/kernel-30.8.1/captures/model-consistency-2026-10-13/` and
`evidence/kernel-30.8.1/captures/model-consistency-bound-order-2026-10-13/`): a base model with one root
group `Form`, to whose elements a row appends its own, and which it may give type definitions or another
condition language. The assertion is the retained observation: the ordered notification labels the check
reports, or the one unbuilt-model label. A capture also records codes other owners carry
(`MVK_*`, rule and Enumeration declarations); only the labels of `ModelConsistencyClass` are compared, and
the unbuilt-model label. Row `b-localized-null` is not replayed: the capture recorded an instrument
fault (`admitted: null`), not an observation of the Kernel. Peer KF646 has since measured that shape,
which the [text-binding locks](LocalizedTextBindingLocks.lean) fix for this reader too. Row `b-index-name-empty`
is not replayed either: the capture saw no model, where kernel 31.1.1 builds one and draws a class
(see the paths section).

Two parts replay other measurements: `conversionFailureRows`, a peer measurement of kernel 31.1.1 on the
declarations its validation-model converter drops or repairs, and the type-definition section at the end,
peer and local rows of 2026-10-29. The captures' own rows that carried a `variantFilter` are not replayed,
since that member is retired (DM 29.1) and read past, and the three capture rows whose declaration the
converter now drops or repairs, an empty field name, an empty computed-field path and an empty
type-definition reference, state kernel 31.1.1's account in `conversionFailureRows` instead of the
capture's. Kernel 31.1.0 also deleted the value-limit rule the captures measured (peer KF582), so the capture
rows that observed its classes are restated under kernel 31.1.1 or not replayed, as `numberLimitRows`,
`boundOrderRows` and `derivedOrderRows` state.

The captures record labels, not payloads, so the paths the check attaches are checked only by the
examples at the end. Those pin this module's choice and no observation, except in the type-definition
section, whose oracles compare which definition each notification names.
-/

namespace A12Kernel.Dm.ModelConsistencyLocks

open Lean A12Kernel

/-- The capture's base model (`Wh_DM.json`), compacted. -/
private def baseModel : Json := (Json.parse r#"
{"header":{"id":"Wh_DM","modelType":"document","modelVersion":"28.4.0","locales":[{"code":"en_US"}],"labels":[],"annotations":[],"modelReferences":[]},"content":{"modelInfo":{"name":"Wh_DM","variant":"cockpit","revision":"Arbeitsversion","immutable":false},"modelConfig":{"decimalSeparator":".","timeZone":"Europe/Berlin","conditionLanguage":{"code":"en_US"},"fieldRefByShortNameAllowed":true},"modelRoot":{"rootGroups":[
{"type":"Group","id":"/Form","name":"Form","Group":{"repeatability":1,"elements":[
{"type":"Field","id":"/Form/Value","name":"Value","Field":{"fieldType":{"type":"StringType"}}},
{"type":"Field","id":"/Form/Other","name":"Other","Field":{"fieldType":{"type":"StringType"}}},
{"type":"Field","id":"/Form/Total","name":"Total","Field":{"fieldType":{"type":"NumberType","NumberType":{"maxFractionalDigits":0}}}},
{"type":"Group","id":"/Form/Items","name":"Items","Group":{"repeatability":4,"elements":[
{"type":"Field","id":"/Form/Items/K","name":"K","Field":{"fieldType":{"type":"StringType"}}},
{"type":"Field","id":"/Form/Items/V","name":"V","Field":{"fieldType":{"type":"StringType"}}},
{"type":"Field","id":"/Form/Items/NVV","name":"NVV","Field":{"fieldType":{"type":"StringType","StringType":{"lineBreaksPermitted":true,"noValueValidation":true}}}},
{"type":"Field","id":"/Form/Items/NVV2","name":"NVV2","Field":{"fieldType":{"type":"StringType","StringType":{"lineBreaksPermitted":true,"noValueValidation":true}}}}]}}]}}]}}}
"#).toOption.getD .null

/-! ## Building a row's model -/

/-- An authored decimal, kept as written so its exact digits reach the reader. -/
private def decimal (written : String) : Json := (Json.parse written).toOption.getD .null

private def typeOf (name : String) (body : Option (List (String × Json)) := none) : Json :=
  Json.mkObj ([("type", .str name)] ++ (body.map fun members => [(name, Json.mkObj members)]).getD [])

/-- A String type; a body appears only when a flag is authored. -/
private def stringType (flags : List (String × Bool) := []) : Json :=
  typeOf "StringType" (if flags.isEmpty then none else
    some (flags.map fun (key, value) => (key, Json.bool value)))

private def bothFlags : List (String × Bool) := [("noValueValidation", true), ("lineBreaksPermitted", true)]

/-- A Number type whose body holds exactly the authored members; `numberType` alone is an empty body. -/
private def numberType (maxFractional minFractional minValue maxValue : Option String := none) : Json :=
  typeOf "NumberType" (some ([("maxFractionalDigits", maxFractional), ("minFractionalDigits", minFractional),
    ("minValue", minValue), ("maxValue", maxValue)].filterMap fun (key, written) =>
      written.map fun text => (key, decimal text)))

private def enumerationType (values : List String) (categories : List (String × List String) := []) : Json :=
  typeOf "EnumerationType" (some ([("values", Json.arr (values.map fun value =>
      Json.mkObj [("value", .str value)]).toArray)] ++
    if categories.isEmpty then [] else
      [("categories", Json.arr (categories.map fun (name, names) =>
        Json.mkObj [("name", .str name), ("values", toJson names)]).toArray)]))

private def typedefType (id : String) : Json :=
  typeOf "TypeDefType" (some [("typeDefinitionId", .str id)])

/-- A type-definition reference whose body authors no `typeDefinitionId`. -/
private def typedefTypeWithoutId : Json := typeOf "TypeDefType" (some [])

private def required : String × Json :=
  ("requirednessConfig", Json.mkObj [("mode", "relativeToParent")])

private def element (kind id name : String) (body : List (String × Json)) : Json :=
  Json.mkObj [("type", .str kind), ("id", .str id), ("name", .str name), (kind, Json.mkObj body)]

private def fieldEl (id name : String) (fieldType : Json) (extra : List (String × Json) := []) : Json :=
  element "Field" id name (("fieldType", fieldType) :: extra)

private def ruleEl (id name errorEntityRelPath errorCondition : String)
    (extra : List (String × Json) := []) : Json :=
  element "Rule" id name (([("errorEntityRelPath", .str errorEntityRelPath), ("errorCode", "C"),
    ("errorCondition", .str errorCondition), ("severity", "ERROR"),
    ("errorMessage", Json.arr #[Json.mkObj [("locale", "en_US"), ("text", "m")]])] :
      List (String × Json)) ++ extra)

private def computationEl (id name computedFieldRelPath : String) (operations : List String)
    (extra : List (String × Json) := []) : Json :=
  element "Computation" id name ([("computedFieldRelPath", .str computedFieldRelPath),
    ("computationAlternatives", Json.arr (operations.map fun operation =>
      Json.mkObj [("operation", .str operation)]).toArray),
    ("errorMessage", Json.arr #[Json.mkObj [("locale", "en_US"), ("text", "m")]])] ++ extra)

private def groupEl (id name : String) (repeatability : Nat) (children : List Json)
    (usageType indexFieldName : Option String := none) (sortFieldNames : Option (List String) := none) :
    Json :=
  element "Group" id name ([("repeatability", toJson repeatability),
    ("elements", Json.arr children.toArray)] ++
    (usageType.map fun value => [("usageType", Json.str value)]).getD [] ++
    (indexFieldName.map fun value => [("indexFieldName", Json.str value)]).getD [] ++
    (sortFieldNames.map fun names => [("sortFields", Json.arr (names.map fun sortName =>
      Json.mkObj [("name", .str sortName), ("order", "ASC")]).toArray)]).getD [])

private def typedefEl (id name : String) (fieldType : Json) : Json :=
  Json.mkObj [("id", .str id), ("name", .str name), ("fieldType", fieldType)]

/-- The four conditions an attachment group carries under each condition language, as the captures
author them (`a-ok`, `a-de-ok`). -/
private def english : List String := [
  "GroupFilled(RuleGroup) and NotExactlyOneFieldFilled(attachment_id, content)",
  "FieldFilled(content) and FieldNotFilled(size)",
  "GroupFilled(RuleGroup) and FieldNotFilled(internal_filename)",
  "GroupFilled(RuleGroup) and FieldNotFilled(mime_type)"]

private def german : List String := [
  "KontextAngegeben(RegelKontext) und NichtGenauEinFeldAngegeben(attachment_id, content)",
  "FeldAngegeben(content) und FeldNichtAngegeben(size)",
  "KontextAngegeben(RegelKontext) und FeldNichtAngegeben(internal_filename)",
  "KontextAngegeben(RegelKontext) und FeldNichtAngegeben(mime_type)"]

private def attachmentEntities : List String :=
  ["../attachment_id", "../size", "../internal_filename", "../mime_type"]

/-- The capture's attachment group `Att`: the eight fields in the order `a-ok` authors them, minus
`without`, then one rule per condition, then any extras. -/
private def attachmentGroup (without : List String := [])
    (content : Json := stringType bothFlags)
    (conditions : List String := english) (extraElements : List Json := []) : Json :=
  let fields : List (String × Json) := [("original_filename", stringType), ("internal_filename", stringType),
    ("content", content), ("attachment_id", stringType), ("size", numberType (maxFractional := "0")),
    ("mime_type", stringType), ("category", stringType), ("description", stringType)]
  let rules := (conditions.zip attachmentEntities).mapIdx fun index (condition, entity) =>
    ruleEl s!"/Form/Att/AttRule{index}" s!"AttRule{index}" entity condition
  groupEl "/Form/Att" "Att" 3
    ((fields.filter (fun (name, _) => !without.contains name)).map (fun (name, fieldType) =>
      fieldEl s!"/Form/Att/{name}" name fieldType) ++
      rules ++ extraElements)
    (usageType := "attachment")

/-- One retained model: what it appends to `Form`, the type definitions that replace the base model's,
its condition language, and the labels the capture observed in order. -/
private structure Row where
  append : List Json := []
  typeDefinitions : Option (List Json) := none
  language : Option String := none
  /-- Whether the header names a model to import, which the host would expand before the check. -/
  imports : Bool := false
  observed : List String

private def withMember (json : Json) (key : String) (change : Json → Json) : Json :=
  json.setObjVal! key (change (json.getObjValD key))

private def modelOf (row : Row) : Json :=
  let model := withMember baseModel "content" fun content =>
    let content := withMember content "modelRoot" fun root =>
      withMember root "rootGroups" fun
        | .arr groups => .arr (groups.modify 0 fun form =>
            withMember form "Group" fun body => withMember body "elements" fun
              | .arr elements => .arr (elements ++ row.append.toArray)
              | other => other)
        | other => other
    let content := match row.typeDefinitions with
      | some definitions => content.setObjVal! "typeDefinitions" (Json.arr definitions.toArray)
      | none => content
    match row.language with
    | some code => withMember content "modelConfig" fun config =>
        config.setObjVal! "conditionLanguage" (Json.mkObj [("code", .str code)])
    | none => content
  if row.imports then
    withMember model "header" fun header => header.setObjVal! "modelReferences"
      (Json.arr #[Json.mkObj [("purpose", "typeDefinitions"), ("reference", "library")]])
  else model

/-! ## Comparing with the observation -/

private def notBuilt : String := "codeless:model-not-built"

/-- The labels of the check's classes, as the captures spell them. -/
private def idNotUnique : String := "codeless:id-not-unique"
private def missingField : String := "codeless:attachment-missing-field"
private def requiredRules : String := "codeless:attachment-required-rules"
private def contentConfig : String := "codeless:attachment-content-config"
private def repeatableGroup : String := "codeless:multi-select-repeatable-group"
private def requiredField : String := "codeless:multi-select-required-field"
private def requiredFlag : String := "codeless:multi-select-required-flag"
private def indexField : String := "codeless:multi-select-index-field"
private def wrongFieldType : String := "codeless:multi-select-fieldtype"
private def otherElements : String := "codeless:multi-select-other-elements"
private def tooLong : String := "codeless:metamodel-formal:STELLIGKEIT_ZU_LANG"
private def signedZero : String := "codeless:metamodel-formal:ZAHL_NULL_ENTHAELT_VORZEICHEN"
private def idEmpty : String := "codeless:id-empty"
private def conditionEmpty : String := "codeless:error-condition-empty"
private def entityNotSet : String := "codeless:error-entity-not-set"
private def operationEmpty : String := "codeless:computation-operation-empty"
private def typedefNameEmpty : String := "codeless:typedef-name-empty"
private def nameEmpty : String := "codeless:element-name-empty"
private def typedefReferenceEmpty : String := "codeless:typedef-reference-empty"
private def computedFieldEmpty : String := "codeless:computed-field-empty"

/-- The capture's labels this check owns: codes other owners carry are dropped. -/
private def projected (observed : List String) : List String :=
  observed.filter fun label =>
    label == notBuilt || ModelConsistencyClass.all.any (·.observedLabel == label)

private def agrees (row : Row) : Bool :=
  match checkModelConsistency (modelOf row) with
  | .ok outcome => outcome.observedLabels == projected row.observed
  | .error _ => false

private def disagreeing (rows : List (String × Row)) : List String :=
  (rows.filter fun (_, row) => !agrees row).map (·.1)

/-- Every class has a capture label, so a class added without one cannot escape the projection. -/
example (kind : ModelConsistencyClass) : kind ∈ ModelConsistencyClass.all := by
  cases kind <;> simp [ModelConsistencyClass.all]

/-- Kernel 31.1.0 deleted the rule that judged a bound by the magnitude its fractional digits allow (peer
KF582), so a bound past that limit draws only the printed-bound class, and only when it also prints past the
stored digit limit. The rows `v0-max`, `v0-min-neg`, `v0-min-pos`, `v0-both`, `v14-over` and `v-typedef` restate
the capture's input under kernel 31.1.1, whose peer measurement is the same input: the 30.8.1 observation of
each carried a magnitude class (Locked: a12-dmkits `CheckerNumberBoundMagnitudeAgreementTest` at 1124b523f;
[the declaration-shape locks](DeclarationShapeLocks.lean) hold the whole class set of the three readers). The
capture rows `v2-over`, `v2-fine-over` and `v14-fine-over` observed a magnitude class on an input the peer
test does not measure, so they are not replayed. A type definition's bounds are judged through the field that
uses it, not on their own. -/
private def numberLimitRows : List (String × Row) := [
  ("v0-ok", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "0") (maxValue := "999999999999999"))], observed := [] }),
  ("v0-max", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "0") (maxValue := "1000000000000000"))], observed := [tooLong] }),
  ("v0-min-neg", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "0") (minValue := "-1000000000000000"))], observed := [tooLong] }),
  ("v0-min-pos", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "0") (minValue := "1000000000000000"))], observed := [tooLong] }),
  ("v0-both", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "0") (minValue := "-1000000000000000") (maxValue := "1000000000000000"))], observed := [tooLong] }),
  ("v2-ok", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (maxValue := "9999999999999.99"))], observed := [] }),
  ("v2-fine", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (maxValue := "9999999999999.991"))], observed := [] }),
  ("v14-ok", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "14") (maxValue := "9.99999999999999"))], observed := [] }),
  ("v14-over", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "14") (maxValue := "10"))], observed := [] }),
  ("v-typedef", { append := [fieldEl "/Form/N" "N" (typedefType "BigTd")], typeDefinitions := [typedefEl "BigTd" "BigTd" (numberType (maxFractional := "0") (maxValue := "1000000000000000"))], observed := [tooLong] }),
  ("v-typedef-unused", { typeDefinitions := [typedefEl "BigTd" "BigTd" (numberType (maxFractional := "0") (maxValue := "1000000000000000"))], observed := [] }),
  ("v-neg-fine", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minValue := "-9999999999999.991"))], observed := [] })]

example : disagreeing numberLimitRows = [] := by native_decide

/-- The formal class follows the printed bound, not the authored one: a bound that prints within the
stored digit limit is clean however many digits were authored, and only a declaration fixing its
fraction digits prints a negative zero. -/
private def printedBoundRows : List (String × Row) := [
  ("bp-short-min", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minValue := "1.00000000000000001"))], observed := [] }),
  ("bp-16sig", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "14") (maxValue := "1.000000000000001"))], observed := [tooLong] }),
  ("bp-var-wide", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (maxValue := "5.555"))], observed := [] }),
  ("bp-fixed-round", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minFractional := "2") (maxValue := "5.555"))], observed := [] }),
  ("bp-fixed-half", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minFractional := "2") (maxValue := "0.125"))], observed := [] }),
  ("bp-fixed-int", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "0") (minFractional := "0") (maxValue := "12.5"))], observed := [] }),
  ("bp-negzero-fixed", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minFractional := "2") (minValue := "-0.0001"))], observed := [signedZero] }),
  ("bp-negzero-var", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minValue := "-0.0001"))], observed := [] }),
  ("bp-frac14", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "14") (maxValue := "0.00000000000001"))], observed := [] }),
  ("bp-frac15", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "14") (maxValue := "0.000000000000001"))], observed := [tooLong] }),
  ("bp-tiny", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "14") (maxValue := "0.0000000000000000001"))], observed := [tooLong] })]

example : disagreeing printedBoundRows = [] := by native_decide

/-- Fraction-digit declarations draw codes this check does not own and no class of its own, a negative
declared maximum included. -/
private def declaredDigitsRows : List (String × Row) := [
  ("s-min-1", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minFractional := "-1"))], observed := [] }),
  ("s-max-1", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "-1"))], observed := [] }),
  ("s-both-1", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "-1") (minFractional := "-1"))], observed := ["MVK_FRACT_DIGITS_MISSING"] }),
  ("s-max-1-bound", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "-1") (maxValue := "1000"))], observed := [] }),
  ("s-min-1-fixed2", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minFractional := "-1") (maxValue := "5.555"))], observed := [] }),
  ("s-max-absent", { append := [fieldEl "/Form/N" "N" (numberType)], observed := [] }),
  ("s-max-absent-min2", { append := [fieldEl "/Form/N" "N" (numberType (minFractional := "2"))], observed := ["MVK_FRACT_DIGITS_INVALID"] })]

example : disagreeing declaredDigitsRows = [] := by native_decide

/-- A class both bounds of one field raise is reported once, but once per field across fields; a bound that
prints a negative zero draws its own class beside the other bound's. The capture rows `d1`, `d3` and `d4`
observed a magnitude class and are not replayed as captures: `d4`'s remaining class is `v0-both`'s, and `d1`
and `d3` are restated as `derivedOrderRows`. -/
private def boundOrderRows : List (String × Row) := [
  ("d2-two-fields-long", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "14") (maxValue := "1.000000000000001")), fieldEl "/Form/M" "M" (numberType (maxFractional := "14") (maxValue := "2.000000000000001"))], observed := [tooLong, tooLong] }),
  ("d3a-min-fifteen-max-negzero", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minFractional := "2") (minValue := "1000000000000.001") (maxValue := "-0.0001"))], observed := [signedZero] })]

example : disagreeing boundOrderRows = [] := by native_decide

/-- Unmeasured on kernel 31.1.1. The maximum's formal class precedes the minimum's within a field, whichever
bound is long and whichever a negative zero: that order was observed on kernel 30.8.1 in the capture rows
`d1` and `d3`, each with a magnitude class that 31.1.1 deleted. The sequences below are those rows' remaining
classes, derived from the unchanged printed-bound check, with no 31.1.1 measurement of the two together. -/
private def derivedOrderRows : List (String × Row) := [
  ("d1-min-negzero-max-long", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "14") (minFractional := "14") (minValue := "-0.000000000000001") (maxValue := "10.00000000000001"))], observed := [tooLong, signedZero] }),
  ("d3-min-long-max-negzero", { append := [fieldEl "/Form/N" "N" (numberType (maxFractional := "2") (minFractional := "2") (minValue := "-10000000000000.12") (maxValue := "-0.0001"))], observed := [signedZero, tooLong] })]

example : disagreeing derivedOrderRows = [] := by native_decide

/-- Each occurrence of a shared identifier is reported, the empty identifier included; a field, a rule, a
group and a computation share the namespace, the root group's identifier too. -/
private def identifierRows : List (String × Row) := [
  ("i-empty-id2", { append := [fieldEl "" "A1" (stringType), fieldEl "" "A2" (stringType)], observed := [idNotUnique, idNotUnique, idEmpty, idEmpty] }),
  ("i-empty-id1", { append := [fieldEl "" "A1" (stringType)], observed := [idEmpty] }),
  ("i-root-id", { append := [fieldEl "/Form" "A1" (stringType)], observed := [idNotUnique, idNotUnique] }),
  ("i-dup2", { append := [fieldEl "/Form/Value" "N" (stringType)], observed := [idNotUnique, idNotUnique] }),
  ("i-dup3", { append := [fieldEl "/Form/Value" "N" (stringType), fieldEl "/Form/Value" "M" (stringType)], observed := [idNotUnique, idNotUnique, idNotUnique] }),
  ("i-dup-rule", { append := [ruleEl "/Form/Value" "R" "../Value" "FieldFilled(Value)"], observed := [idNotUnique, idNotUnique] }),
  ("i-dup-group", { append := [groupEl "/Form/Value" "G" 1 [fieldEl "/Form/G/X" "X" (stringType)]], observed := [idNotUnique, idNotUnique] }),
  ("i-dup-comp", { append := [computationEl "/Form/Value" "C" "../Total" ["1"]], observed := [idNotUnique, idNotUnique] }),
  ("i-dup-two-ids", { append := [fieldEl "/Form/Value" "N" (stringType), fieldEl "/Form/Other" "M" (stringType)], observed := [idNotUnique, idNotUnique, idNotUnique, idNotUnique] })]

example : disagreeing identifierRows = [] := by native_decide

/-- A defect that stops the build leaves no class; an empty identifier, condition, error entity,
operation or type definition name is a class of its own. -/
private def emptinessRows : List (String × Row) := [
  ("b-error-entity-empty", { append := [ruleEl "/Form/R" "R" "" "FieldFilled(Value)"], observed := ["MVK_ERROR_FIELD_MISSING", "MVK_MISSING_ERROR_FIELD", entityNotSet] }),
  ("b-error-condition-empty", { append := [ruleEl "/Form/R" "R" "../Value" ""], observed := ["MVK_CONDITION_MISSING", "MVK_INCOMPLETE_INPUT", conditionEmpty] }),
  ("b-operation-empty", { append := [computationEl "/Form/C" "C" "../Total" [""]], observed := ["MVK_INCOMPLETE_INPUT", operationEmpty] }),
  ("b-enum-dup-categories", { append := [fieldEl "/Form/E" "E" (enumerationType ["a", "b"] [("K", ["a"]), ("K", ["b"])])], observed := [notBuilt] }),
  -- Kernel 31.3.1 builds this model and draws the sort role's classes, which the declaration walk owns (KF680).
  ("b-sort-name-empty", { append := [groupEl "/Form/G" "G" 3 [fieldEl "/Form/G/K" "K" (stringType)] (sortFieldNames := [""])], observed := ["MVK_INVALID_SORT_FIELD", "codeless:sort-name-unset"] }),
  ("b-typedef-id-empty", { typeDefinitions := [typedefEl "" "Td" (stringType)], observed := [idEmpty] }),
  ("b-typedef-name-empty", { typeDefinitions := [typedefEl "Td" "" (stringType)], observed := [typedefNameEmpty] })]

example : disagreeing emptinessRows = [] := by native_decide

/-- A declaration the validation-model converter drops or repairs no longer leaves the basic check without a
model: it still walks the authored model, which draws an empty element name, an empty or absent
type-definition reference and an empty computed-field path as classes of their own, while a blank name that
is not empty draws none (the converter states its own sentence for it). An Enumeration declaring two
categories of one name leaves no model, whether their values are equal or differ, and the distinct
categories, the resolved reference and a computed-field path that is set build and draw nothing. The rows
are not capture rows. The empty element-name and computed-field rows that a12-dmkits
`CheckerConverterSentenceAgreementTest` at `1124b523f` (kernel 31.1.1) measures replay it; the empty
type-definition reference, the computation and group name rows and the bare rule-name rows, on this
carrier, are derived from that test's account and unmeasured. The enumeration rows keep the
a12-dmkits `fecf8552` measurement, `CheckerBasicSentenceAgreementTest` (kernel 30.8.1), recorded at
`docs/sources/inbound-handbacks.md#src-inbound-2026-10-27`: kernel 31.1.1 builds no model from them either
(Locked: a12-dmkits `EnumDeclarationShapeLawsTest` at `1124b523f`; [the declaration-shape
locks](DeclarationShapeLocks.lean) hold their whole class set). The rows that vary a declaration's `variantFilter` are not replayed, since
that member is retired. -/
private def conversionFailureRows : List (String × Row) := [
  ("cf-computed-field-set", { append := [computationEl "/Form/C" "C" "../Total" ["1"]], observed := [] }),
  ("cf-computed-field-empty", { append := [computationEl "/Form/C" "C" "" ["1"]], observed := [computedFieldEmpty] }),
  ("cf-enum-dup-equal", { append := [fieldEl "/Form/E" "E" (enumerationType ["a", "b"] [("K", ["a"]), ("K", ["a"])])], observed := [notBuilt] }),
  ("cf-enum-distinct", { append := [fieldEl "/Form/E" "E" (enumerationType ["a", "b"] [("K", ["a"]), ("L", ["b"])])], observed := [] }),
  ("cf-typedef-ref-absent", { append := [fieldEl "/Form/T" "T" typedefTypeWithoutId], typeDefinitions := [typedefEl "Td" "Td" (stringType)], observed := [typedefReferenceEmpty] }),
  ("cf-typedef-ref-empty", { append := [fieldEl "/Form/T" "T" (typedefType "")], typeDefinitions := [typedefEl "Td" "Td" (stringType)], observed := [typedefReferenceEmpty] }),
  ("cf-typedef-ref-resolved", { append := [fieldEl "/Form/T" "T" (typedefType "Td")], typeDefinitions := [typedefEl "Td" "Td" (stringType)], observed := [] }),
  ("cf-field-name-empty", { append := [fieldEl "/Form/Nameless" "" (stringType)], observed := [nameEmpty] }),
  ("cf-field-name-blank", { append := [fieldEl "/Form/N" " " (stringType)], observed := [] }),
  ("cf-rule-name-empty", { append := [ruleEl "/Form/R" "" "../Value" "FieldFilled(Value)"], observed := [nameEmpty] }),
  ("cf-rule-name-blank", { append := [ruleEl "/Form/R" " " "../Value" "FieldFilled(Value)"], observed := [] }),
  ("cf-computation-name-empty", { append := [computationEl "/Form/C" "" "../Total" ["1"]], observed := [nameEmpty] }),
  ("cf-computation-name-blank", { append := [computationEl "/Form/C" " " "../Total" ["1"]], observed := [] }),
  ("cf-group-name-empty", { append := [groupEl "/Form/G" "" 1 [fieldEl "/Form/G/K" "K" (stringType)]], observed := [nameEmpty] }),
  ("cf-group-name-blank", { append := [groupEl "/Form/G" " " 1 [fieldEl "/Form/G/K" "K" (stringType)]], observed := [] })]

example : disagreeing conversionFailureRows = [] := by native_decide

/-- A multi-select group needs repeatability above one, exactly one direct field that is an Enumeration
or String, is required and is not the group's index field, and no nested group. -/
private def multiSelectRows : List (String × Row) := [
  ("ms-ok", { append := [groupEl "/Form/MS" "MS" 3 [fieldEl "/Form/MS/Choice" "Choice" (enumerationType ["a", "b"]) [required]] (usageType := "multi-select")], observed := [] }),
  ("ms-string", { append := [groupEl "/Form/MS" "MS" 3 [fieldEl "/Form/MS/Choice" "Choice" (stringType) [required]] (usageType := "multi-select")], observed := [] }),
  ("ms-rule", { append := [groupEl "/Form/MS" "MS" 3 [fieldEl "/Form/MS/Choice" "Choice" (enumerationType ["a", "b"]) [required], ruleEl "/Form/MS/R" "R" "../Choice" "FieldFilled(Choice)"] (usageType := "multi-select")], observed := [] }),
  ("ms-fixed", { append := [groupEl "/Form/MS" "MS" 1 [fieldEl "/Form/MS/Choice" "Choice" (enumerationType ["a", "b"]) [required]] (usageType := "multi-select")], observed := [repeatableGroup] }),
  ("ms-no-field", { append := [groupEl "/Form/MS" "MS" 3 [] (usageType := "multi-select")], observed := [requiredField] }),
  ("ms-two-fields", { append := [groupEl "/Form/MS" "MS" 3 [fieldEl "/Form/MS/Choice" "Choice" (enumerationType ["a", "b"]) [required], fieldEl "/Form/MS/Other2" "Other2" (enumerationType ["a", "b"]) [required]] (usageType := "multi-select")], observed := [requiredField] }),
  ("ms-number", { append := [groupEl "/Form/MS" "MS" 3 [fieldEl "/Form/MS/Choice" "Choice" (numberType (maxFractional := "0")) [required]] (usageType := "multi-select")], observed := [wrongFieldType] }),
  ("ms-no-req", { append := [groupEl "/Form/MS" "MS" 3 [fieldEl "/Form/MS/Choice" "Choice" (enumerationType ["a", "b"])] (usageType := "multi-select")], observed := [requiredFlag] }),
  ("ms-index", { append := [groupEl "/Form/MS" "MS" 3 [fieldEl "/Form/MS/Choice" "Choice" (enumerationType ["a", "b"]) [required]] (usageType := "multi-select") (indexFieldName := "Choice")], observed := [indexField] }),
  ("ms-subgroup", { append := [groupEl "/Form/MS" "MS" 3 [fieldEl "/Form/MS/Choice" "Choice" (enumerationType ["a", "b"]) [required], groupEl "/Form/MS/Sub" "Sub" 1 [fieldEl "/Form/MS/Sub/Y" "Y" (stringType)]] (usageType := "multi-select")], observed := [otherElements] }),
  ("ms-all", { append := [groupEl "/Form/MS" "MS" 1 [fieldEl "/Form/MS/Choice" "Choice" (numberType (maxFractional := "0")), groupEl "/Form/MS/Sub" "Sub" 1 [fieldEl "/Form/MS/Sub/Y" "Y" (stringType)]] (usageType := "multi-select")], observed := [repeatableGroup, requiredFlag, wrongFieldType, otherElements] }),
  ("ms-typedef-enum", { append := [groupEl "/Form/MS" "MS" 3 [fieldEl "/Form/MS/Choice" "Choice" (typedefType "EnTd") [required]] (usageType := "multi-select")], typeDefinitions := [typedefEl "EnTd" "EnTd" (enumerationType ["a", "b"])], observed := [] })]

example : disagreeing multiSelectRows = [] := by native_decide

/-- An attachment group needs its eight fields, four rules compared as exact text under the model's
condition language, and a String `content` allowing both line breaks and unvalidated values. -/
private def attachmentRows : List (String × Row) := [
  ("a-content-typedef", { append := [attachmentGroup (content := typedefType "StrTd")], typeDefinitions := [typedefEl "StrTd" "StrTd" (stringType)], observed := [] }),
  ("a-ok", { append := [attachmentGroup], observed := [] }),
  ("a-missing-field", { append := [attachmentGroup (without := ["description"])], observed := [missingField] }),
  ("a-missing-two", { append := [attachmentGroup (without := ["category", "description"])], observed := [missingField] }),
  ("a-content-config", { append := [attachmentGroup (content := stringType [("noValueValidation", true)])], observed := [contentConfig, "MVK_STRING_TYPE_NO_VAL_AND_NO_LINE_BREAK"] }),
  ("a-content-string", { append := [attachmentGroup (content := stringType)], observed := [contentConfig] }),
  ("a-missing-rule", { append := [attachmentGroup (conditions := (english.take 3))], observed := [requiredRules] }),
  ("a-rule-spacing", { append := [attachmentGroup (conditions := (english.set 3 "GroupFilled(RuleGroup)  and FieldNotFilled(mime_type)"))], observed := [requiredRules] }),
  ("a-content-number", { append := [attachmentGroup (content := numberType (maxFractional := "0"))], observed := [] }),
  ("a-rule-case", { append := [attachmentGroup (conditions := (english.set 3 "GroupFilled(RuleGroup) And FieldNotFilled(mime_type)"))], observed := [requiredRules] }),
  ("a-extra", { append := [attachmentGroup (extraElements := [fieldEl "/Form/Att/extra" "extra" (stringType)])], observed := [] }),
  ("a-de-ok", { append := [attachmentGroup (conditions := german)], language := "de_DE", observed := [] }),
  ("a-de-en-order", { append := [attachmentGroup (conditions := (german.take 3))], language := "de_DE", observed := [requiredRules] }),
  ("a-all", { append := [attachmentGroup (without := ["description"]) (content := stringType) (conditions := (english.take 3))], observed := [missingField, requiredRules, contentConfig] })]

example : disagreeing attachmentRows = [] := by native_decide

/-! ## Paths

The captures observe no paths; these pin the element paths the check attaches. -/

private def rowNamed (id : String) : Option Row :=
  ((numberLimitRows ++ boundOrderRows ++ derivedOrderRows ++ identifierRows ++ emptinessRows ++ conversionFailureRows ++
      multiSelectRows).find?
    (·.1 == id)).map (·.2)

private def outcomeOf (id : String) : Option ModelConsistencyOutcome :=
  (rowNamed id).bind fun row => (checkModelConsistency (modelOf row)).toOption

example : outcomeOf "i-root-id" = some (.checked [
    { path := ["Form"], kind := .idNotUnique }, { path := ["Form", "A1"], kind := .idNotUnique }]) := by
  native_decide

/-- `G`, a repeatable group holding the field `K` and the group `Sub`, whose index field is written as given. -/
private def indexed (spelled : String) : Row :=
  { append := [groupEl "/Form/G" "G" 3 [fieldEl "/Form/G/K" "K" (stringType), groupEl "/Form/G/Sub" "Sub" 1 [fieldEl "/Form/G/Sub/X" "X" (stringType)]] (indexFieldName := spelled)], observed := [] }

private def indexedOutcome (spelled : String) : Option ModelConsistencyOutcome :=
  (checkModelConsistency (modelOf (indexed spelled))).toOption

/-- Kernel 30.8.1 built no model for a group whose index field was written empty (capture row
`b-index-name-empty`, not replayed). Kernel 31.1.1 keeps the group's own name, builds the model and draws
a class of its own at the group in check 6 (Locked: a12-dmkits CheckerOrderingNameSentenceAgreementTest at
1124b523f, kernel 31.1.1; [the ordering locks](OrderingMemberLocks.lean) hold the whole class set of the
three readers). A blank index spelling that is not empty draws none. -/
example :
    indexedOutcome "" = some (.checked [{ path := ["Form", "G"], kind := .indexFieldNameEmpty }]) ∧
      indexedOutcome "  " = some (.checked []) := by
  native_decide

/-- The spellings that leave no model stop the check ahead of every class, at the group naming them: an
absolute one and one climbing past the root. A spelling landing on a group, the parent, a child or a sibling of
the base model, builds on kernel 31.3.1 as one landing on nothing does, its class the declaration walk's
(KF680). -/
example :
    (["/Form/G/K", "../../../K", "..", "Sub", "../Items", "../Missing", "../../K"].map indexedOutcome) =
      [some (.notBuilt ["Form", "G"] (.nomination .absolute)),
        some (.notBuilt ["Form", "G"] (.nomination .climbsAboveRoot)),
        some (.checked []), some (.checked []), some (.checked []),
        some (.checked []), some (.checked [])] := by
  native_decide

example : outcomeOf "d3-min-long-max-negzero" = some (.checked [
    { path := ["Form", "N"], kind := .boundSignedZero },
    { path := ["Form", "N"], kind := .boundTotalDigitsTooLong }]) := by
  native_decide

example : outcomeOf "b-typedef-id-empty" = some (.checked [
    { path := ["Td"], kind := .idEmpty }]) := by
  native_decide

/-! ## Type definitions in declared or id order, and a repeated id

Peer KF647 (a12-dmkits `ceabf655`, `CheckerBasicSentenceOrderAgreementTest`) and a local `model check`
probe of 2026-10-29 ([inbound 2026-10-29](../../../docs/sources/inbound-handbacks.md#src-inbound-2026-10-29)),
both kernel 30.8.1, which always sorted, compare the Kernel's sentences in order, each naming its definition.
Kernel 31.1.1 states them as declared unless the model has something to expand (the same peer test at
`1124b523f`, Letter E §3a; [the declaration-shape locks](DeclarationShapeLocks.lean) hold the whole cluster),
and an `imports` row stands for a model whose header names a library the host would expand. -/

/-- The definitions each name-empty notification names, in order, for definitions with empty names. -/
private def namedDefinitions (ids : List String) (imports : Bool := false) : Option (List String) :=
  let definitions := ids.map fun id => typedefEl id "" stringType
  (checkModelConsistency (modelOf { typeDefinitions := some definitions, imports := imports, observed := [] })).toOption.bind
    fun | .checked notifications => some (notifications.filterMap fun notification =>
            if notification.kind == .typeDefinitionNameEmpty then notification.path.head? else none)
        | .notBuilt _ _ => none

/-- Declared `Beta`, `""` named `Alpha` and `Gamma`, nothing to expand: the sentences in declaration order,
`Beta`'s name sentence, then the id-empty sentence of `Alpha`, then `Gamma`'s name sentence (peer row, whose
model also held a field with an empty name that the retired variant filter deleted; kernel 30.8.1 stated
`Alpha`'s sentence first). -/
private def peerDefinitionRow : Row where
  typeDefinitions := [typedefEl "Beta" "" stringType, typedefEl "" "Alpha" stringType, typedefEl "Gamma" "" stringType]
  observed := []

example : (checkModelConsistency (modelOf peerDefinitionRow)).toOption = some (.checked [
      { path := ["Beta"], kind := .typeDefinitionNameEmpty }, { path := ["Alpha"], kind := .idEmpty },
      { path := ["Gamma"], kind := .typeDefinitionNameEmpty }]) := by
  native_decide

/-- A model that imports a library has its definitions sorted by UTF-16 code unit (local probe: `Beta`,
`Zeta`, `alpha` from `Zeta`, `alpha`, `Beta`; peer KF647's lock: a Latin-1 capital after every ASCII letter;
Letter E: `Beta`, `Delta`, `Gamma` from `Gamma`, `Beta`, `Delta`), whatever the declaration order (peer
probes). Those probes measured a model with nothing to expand on kernel 30.8.1, so the first three rows are
restated with an import; only the last two inputs are 31.1.1 measurements. -/
example :
    namedDefinitions ["Zeta", "alpha", "Beta"] (imports := true) = some ["Beta", "Zeta", "alpha"] ∧
    namedDefinitions ["Beta", "Gamma", "Alpha"] (imports := true) = some ["Alpha", "Beta", "Gamma"] ∧
    namedDefinitions ["Gamma", "Alpha", "Beta"] (imports := true) = some ["Alpha", "Beta", "Gamma"] ∧
    namedDefinitions ["Gamma", "Beta", "Delta"] (imports := true) = some ["Beta", "Delta", "Gamma"] ∧
    namedDefinitions ["deductible", "Prämie", "Coverage", "Überschuss"] (imports := true) =
      some ["Coverage", "Prämie", "deductible", "Überschuss"] := by
  native_decide

/-- Without anything to expand the same four definitions are stated as declared (Letter E §3a). -/
example :
    namedDefinitions ["deductible", "Prämie", "Coverage", "Überschuss"] =
      some ["deductible", "Prämie", "Coverage", "Überschuss"] := by
  native_decide

/-- Two definitions sharing an id, the empty one or `Beta`, leave no model in both readers (peer rows). -/
example :
    ["", "Beta"].all fun id =>
      let json := modelOf { typeDefinitions := some [typedefEl id "A" stringType, typedefEl id "B" stringType], observed := [] }
      (checkModelConsistency json).toOption == some (.notBuilt [id] .typeDefinitionIdRepeated) &&
        (readModel json).toOption.isNone := by
  native_decide

end A12Kernel.Dm.ModelConsistencyLocks
