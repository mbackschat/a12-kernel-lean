module

public import Lean.Data.Json
public import A12Kernel.Elaboration.Flat.Types
public import A12Kernel.Elaboration.Enumeration
public import A12Kernel.Elaboration.EnumerationDeclarationNotification
public import A12Kernel.Elaboration.FieldTypeDeclarationNotification
public import A12Kernel.Elaboration.DeclarationAdmission
public import A12Kernel.Elaboration.LegalCharset
public import A12Kernel.Elaboration.IndexAndSortDeclaration
public import A12Kernel.Elaboration.ModelConsistency
public import A12Kernel.Semantics.NumberBound
public import A12Kernel.Reference.Dm.MemberBinding
public import A12Kernel.Reference.Dm.LocalizedTextBinding
public import A12Kernel.Reference.Dm.ModelFrame
public import A12Kernel.Reference.Dm.ElementBinding
public import A12Kernel.Reference.Dm.ModelConversion

@[expose] public section

/-! # Reading a DM-JSON document model

A DM-JSON model is the Kernel's own model file: a tree of groups whose elements are fields, rules and
computations. This reader expands it into the `FlatModel` the elaborators take, keeping each rule's
condition and each computation's alternatives as authored text for the DSL reader.

It is an input adapter, differentially tested by the replay rather than proved. Every declaration it
cannot map, a bound it cannot read and an index spelling that leaves no model included, is kept with its reason in
`DmModel.refusals` and its field left out of the model, and the replay refuses such a model whole
rather than evaluating any rule against a guess. The elements are those of the converted model
(`convertModel`), whose sentences for the declarations it drops are refusals too, so the replay still
refuses a model the Kernel's check refuses while the rules and computations are checked against exactly the
model the Kernel generates from. Field ids
follow depth-first declaration order, which is the order `FlatModel.fields` requires, and repeatable
levels are numbered in the order their groups are reached.
-/

namespace A12Kernel.Dm

/-- The notification as the declaration-report captures label it: its Kernel code, or the class
name of one of the two codeless classes. -/
def _root_.A12Kernel.EnumerationDeclarationNotification.observedLabel : EnumerationDeclarationNotification → String
  | .supplementaryCharacter => "codeless:supplementary-character"
  | .repeatedValue _ | .repeatedTokenless => "codeless:repeated-value"
  | notification => notification.kernelCode?.getD "codeless:unclassified"


open Lean

/-- One validation rule, its condition and error entity kept as authored. -/
structure DmRule where
  /-- The group declaring the rule. -/
  group : GroupPath
  name : String
  errorEntityRelPath : String
  errorCode : String
  condition : String
  severity : String
  /-- The authored message template per locale, in the member's order: a list's as written, an object's
  by key. -/
  messages : List (String × String) := []
  /-- The possible-cause filter, `none` when the rule declares none (`readPossibleCauseFilter`). -/
  possibleCauses : Option CustomErrorEntityDeclaration := none
  deriving Repr, Inhabited

/-- One computation alternative: an optional precondition and the operation. -/
structure DmAlternative where
  precondition : Option String
  operation : String
  toleranceRangeOp : Option String := none
  deriving Repr, Inhabited

/-- One computation, its target and alternatives kept as authored. -/
structure DmComputation where
  group : GroupPath
  name : String
  targetRelPath : String
  commonPrecondition : Option String
  alternatives : List DmAlternative
  /-- The legacy suppression list, read only when `parserInformation` is blank (`DmComputation.preambleText`). -/
  errorCodesToSuppress : List String
  /-- The declared code of the generated validation; absent or `null`, the computation's name codes it. -/
  errorCode : Option String := none
  /-- The authored `additionalParserInformation`, a preamble text read alone. -/
  parserInformation : Option String := none
  roundingMode : String := "Exact"
  /-- The authored message per locale, kept for the model build's read of an undeclared locale's text. A
  member the reader cannot bind is left out, which no row measures for a computation. -/
  messages : List (String × String) := []
  deriving Repr, Inhabited

structure DmModel where
  flat : FlatModel
  rules : List DmRule
  computations : List DmComputation
  /-- The model's condition language code, such as en_US or de_DE. -/
  conditionLanguage : String
  /-- Each declaration this reader could not map, by its path, with the reason. -/
  refusals : List (List String × String)
  /-- The notifications each refused ordinary Enumeration declaration raised under the model's supported characters, by field path in field order. A declaration raising none has no entry. -/
  enumerationNotifications : List (List String × List EnumerationDeclarationNotification) := []
  deriving Repr

def DmRule.declaration (rule : DmRule) : ExecutableDeclaration :=
  { group := rule.group, name := rule.name, kind := .rule (.text rule.errorCode) }

def DmComputation.declaration (computation : DmComputation) : ExecutableDeclaration :=
  { group := computation.group, name := computation.name, kind := .computation computation.errorCode }

def DmModel.declarations (model : DmModel) : List ExecutableDeclaration :=
  model.rules.map (·.declaration) ++ model.computations.map (·.declaration)

private def str? (json : Json) (key : String) : Option String :=
  (json.getObjValAs? String key).toOption

/-- A length or digit count as a boxed `Integer` member binds it; a negative one is no length. -/
private def length? (json : Json) (key : String) : Except String (Option Nat) := do
  pure ((← intMember? json key).bind fun value => if 0 ≤ value then some value.toNat else none)

/-- A Number bound written as text, read by the decimal grammar the Kernel's DM-JSON binding applies:
surrounding spaces trimmed, an optional sign, digits with an optional point and an optional exponent
(rows `sb-str`, `sb-str-exp`, `sb-str-plus`, `sb-str-space`, `sb-str-frac`, while `sb-str-abc` is
unreadable). Among the trimmed characters only a leading space is measured. An exponent beyond ±400 is
refused as outside this reader's range, which is no Kernel class. The text's length limit is
`decimalMember?`'s. -/
private def boundText? (text : String) : Option Rat := do
  let trim (characters : List Char) := characters.dropWhile (·.toNat ≤ 0x20)
  let trimmed := (trim (trim text.toList).reverse).reverse
  let (negative, unsigned) := match trimmed with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | rest => (false, rest)
  let (significand, exponentPart) := match unsigned.span (fun c => c != 'e' && c != 'E') with
    | (significand, []) => (significand, none)
    | (significand, _ :: exponent) => (significand, some exponent)
  let (whole, fraction) := match significand.span (· != '.') with
    | (whole, []) => (whole, [])
    | (whole, _ :: fraction) => (whole, fraction)
  let digits (part : List Char) : Bool := part.all Char.isDigit
  if (whole.isEmpty && fraction.isEmpty) || !digits whole || !digits fraction then none
  let exponent : Int ← match exponentPart with
    | none => some 0
    | some ('-' :: written) => if !written.isEmpty && digits written then some (-((String.ofList written).toNat! : Int)) else none
    | some ('+' :: written) => if !written.isEmpty && digits written then some ((String.ofList written).toNat! : Int) else none
    | some written => if !written.isEmpty && digits written then some ((String.ofList written).toNat! : Int) else none
  if 400 < exponent.natAbs then none
  let mantissa : Rat := ((String.ofList (whole ++ fraction)).toNat?.getD 0 : Nat)
  let shift := exponent - fraction.length
  let magnitude := if 0 ≤ shift then mantissa * ((10 ^ shift.toNat : Nat) : Rat)
    else mantissa / ((10 ^ (-shift).toNat : Nat) : Rat)
  pure (if negative then -magnitude else magnitude)

/-- A DM decimal bound, written as a JSON number or as text `boundText?` reads; absent is `none`, and
any other value refuses the declaration rather than dropping the bound. Text of more than
`modelNumberLengthLimit` characters is refused as text no decimal reading takes (a12-dmkits
`ModelTextReadingDiffTest` at `1124b523f`, kernel 31.1.1; the length of the text as written, not trimmed, is
the unmeasured choice). -/
@[no_expose] def decimalMember? (json : Json) (key : String) : Except String (Option Rat) :=
  match json.getObjVal? key with
  | .ok (.num number) => pure (some (Rat.ofScientific number.mantissa.natAbs true number.exponent *
      (if number.mantissa < 0 then -1 else 1)))
  | .ok (.str text) =>
      -- The text `null` binds as no bound (2026-10-21 §2.22).
      if javaTrim text == "null" then pure none else
      if modelNumberLengthLimit < text.length then throw s!"{key} text of {text.length} characters" else
      match boundText? text with
      | some value => pure (some value)
      | none => throw s!"{key} {text}"
  | .ok .null | .error _ => pure none
  | .ok other => throw s!"{key} {other.compress}"

/-- The partial precision a `datePrecision` member declares; an absent member is the full date. -/
def partialMode? : Option String → Except String TemporalPartialMode
  | none | some "FULL" => pure .full
  | some "DAY_OPTIONAL" => pure .dayOptional
  | some "MONTH_OPTIONAL" => pure .monthOptional
  | some "YEAR_OPTIONAL" => pure .yearOptional
  | some other => throw s!"datePrecision {other}"

/-- The token of one entry of an Enumeration's `values`: absent when its `value` member is, which kernel 31.1.1
reads as a value with no token that keeps its place (a12-dmkits `CheckerReaderBindingAgreementTest` at
`1124b523f`, KF654/KF655). An entry that is no object, or whose `value` is present and no string, `null` included,
leaves no model, as it did before; neither shape is measured on 31.1.1. -/
def valueEntryToken (entry : Json) : Except String (Option String) := do
  let .obj _ := entry | throw s!"value entry {entry.compress} is no object"
  match entry.getObjVal? "value" with
  | .error _ => pure none
  | .ok token => some <$> token.getStr?

/-- One `values` entry's token and labels. -/
def enumerationValueEntry (entry : Json) : Except String EnumerationValueDeclaration := do
  pure { token := ← valueEntryToken entry
         labels := (← localizedTextMember entry "label").map fun (locale, text) => { locale, text } }

/-- The ordinary Enumeration declaration of a DM `EnumerationType` body. It decides whether the body is
readable for the field's declaration, its notification pass and the declaration-generation reader, which
reads the members this declaration does not keep only from a body this parse admits. -/
def readEnumerationDeclaration (body : Json)
    (token : EnumerationValueDeclaration → Option String := (·.storedToken?)) :
    Except String EnumerationDeclaration := do
  let defaultStoredToken ← match (body.getObjVal? "sValue").toOption with
    | none | some .null => pure none
    | some (.str value) => pure (if value.isEmpty then none else some value)
    | some _ => throw "EnumerationType sValue must be a string"
  let entries := (← body.getObjValAs? (Array Json) "values").toList
  -- Labels stay attached to their stored token: messages render them and the declaration checks read
  -- them, although no comparison, copy or concatenation does (kernel 31.1.1). The labels of an entry with
  -- no token have no stored token to attach to; the declaration walk reads them from the entry itself.
  let values ← entries.mapM enumerationValueEntry
  -- A blank token past the entries is no token (peer KF660), so it never counts toward the arity the
  -- declaration is validated for; one inside the entries is the notification's to report.
  let categories := (← boundCategories body).map fun category =>
    { category with
      tokens := category.tokens.take entries.length ++
        (category.tokens.drop entries.length).filter fun token => !ExecutableDeclaration.blank token
      absentPositions := category.absentPositions.filter (· < entries.length) }
  -- Kernel 31.1.1's model copy reads a declared `""` as no token, so it is no condition literal, while a
  -- stored `""` stays the empty cell (a12-dmkits KF566 as corrected at `fe4d26e14`, KF658; the retained
  -- 31.1.1 `empty-enumeration-token` rows). It keeps no place in the stored domain, only its entry's
  -- position, which the declaration check pairs with categories as it pairs an absent token's (a12-dmkits
  -- `071o` rows `build/empty-empty-category` and `build/empty-empty-surplus`, kernel 31.3.1).
  pure (EnumerationDeclaration.ofValues values categories defaultStoredToken token)

/-- A field's `EnumerationType` body when its type is an Enumeration, an absent body read as empty. -/
private def enumerationBody? (fieldJson : Json) : Option Json := do
  let fieldType ← (fieldJson.getObjVal? "fieldType").toOption
  guard ((fieldType.getObjValAs? String "type").toOption == some "EnumerationType")
  pure ((fieldType.getObjVal? "EnumerationType").toOption.getD (Json.mkObj []))

/-- An `EnumerationType` body's value entries with their tokens and labels, an absent or `null` `values` read
as none and any other non-list refused. -/
def enumerationValueEntries (body : Json) : Except String (List EnumerationValueDeclaration) := do
  (← frameMembers body "values").mapM enumerationValueEntry

/-- The notifications the Kernel raises for a field's ordinary Enumeration declaration, empty for any other field type and for a body this reader cannot parse (`readFieldType` reports that failure). -/
private def fieldEnumerationNotifications (charset : LegalCharset) (fieldJson : Json) :
    List EnumerationDeclarationNotification :=
  match (enumerationBody? fieldJson).map fun body => (readEnumerationDeclaration body, enumerationValueEntries body) with
  | some (.ok declaration, .ok values) =>
      -- The character scan and the repeated-value block read the written tokens, a nonempty Java-blank one
      -- included, and the repertoire block every entry's texts, as the declaration walk does (a12-dmkits
      -- `071o`; `0bim` rows `numeric/s2-2` and `sign/sign-text-and-blank`).
      let written := values.map (·.writtenToken?)
      (EnumerationDeclaration.invalidCharacterNotificationsOf charset (written.filterMap id) ++
        enumerationSupplementaryNotifications values declaration ++
        (declaration.notifications .defaultBmp).filter (fun
          | .supplementaryCharacter | .repeatedValue _ | .repeatedTokenless => false
          | _ => true) ++
        EnumerationDeclaration.repeatedEntryNotifications written).eraseDups
  | _ => []

/-- Whether code generation refuses an entry of an `EnumerationType` body (`generationRefuses`); an
unreadable `values` is left to the reader that refuses it. -/
def enumerationGenerationRefuses (declaredLocales : List String) (body : Json) : Bool :=
  ((enumerationValueEntries body).toOption.getD []).any (·.generationRefuses declaredLocales)

/-- Kernel 31.1.1's label classes over a field's Enumeration and the model's declared locales, empty for any
other field type and for a body this reader cannot parse (`readFieldType` reports that failure). -/
private def enumerationLabelClasses (declaredLocales : List String) (fieldJson : Json) : List String :=
  let values := ((enumerationBody? fieldJson).bind (enumerationValueEntries · |>.toOption)).getD []
  ((enumerationCountNotifications declaredLocales values ++ enumerationLabelNotifications declaredLocales values).map
    (·.label)).eraseDups

/-- The field with every Enumeration label of an undeclared locale removed: kernel 31.1.1 judges labels by the
declared locales only beyond the label classes above, so the locale-blind declaration checks read the declared
locales' labels (a12-dmkits `CheckerDeclarationAdmissionAgreementTest` at 1124b523f). -/
private def declaredLocaleLabels (declaredLocales : List String) (fieldJson : Json) : Json :=
  let keep (label : Json) : Bool := match label.getObjValAs? String "locale" with
    | .ok locale => declaredLocales.contains locale
    | .error _ => true
  match fieldJson.getObjVal? "fieldType" with
  | .error _ => fieldJson
  | .ok fieldType =>
      match fieldType.getObjVal? "EnumerationType", (fieldType.getObjValAs? String "type").toOption with
      | .ok body, some "EnumerationType" =>
          match body.getObjValAs? (Array Json) "values" with
          | .ok entries =>
              let filtered := entries.map fun entry => match entry.getObjValAs? (Array Json) "label" with
                | .ok labels => entry.setObjVal! "label" (.arr (labels.filter keep))
                | .error _ => entry
              fieldJson.setObjVal! "fieldType"
                (fieldType.setObjVal! "EnumerationType" (body.setObjVal! "values" (.arr filtered)))
          | .error _ => fieldJson
      | _, _ => fieldJson

/-- The defect of a field's Enumeration that leaves no model, read on the field after its type definition is
resolved as the declaration walk reads it: no value to enumerate, or two categories keyed by one name (kernel
31.1.1, a12-dmkits `EnumDeclarationShapeLawsTest` and `CheckerEmptyMemberAgreementTest` at `1124b523f`), or an
entry with no written token under a restricted charset, on which the check's character scan fails (a12-dmkits
`071o`, kernel 31.3.1). -/
private def enumerationBuildFailure? (charset : LegalCharset) (fieldJson : Json) :
    Except String (Option String) := do
  let some body := enumerationBody? fieldJson | pure none
  if enumerationDeclaresNoValues body then
    return some "an Enumeration declaring no values leaves no model"
  if categoryNamesCollide (← boundCategories body) then
    return some "an Enumeration whose categories share a name leaves no model"
  let entries := (enumerationValueEntries body).toOption.getD []
  if !(charset matches .defaultBmp) && entries.any (·.writtenToken?.isNone) then
    return some "an Enumeration entry with no token under a restricted charset leaves no model"
  pure none

/-- The declaration of one field from its DM field type, before its check memo is rebuilt. With `findings`, the
model's consistency check reports the field's Enumeration declaration, which is then kept unvalidated for the
rules' checks (`EnumerationDeclaration.consistencyFindings`). -/
private def readFieldTypeParts (id : FieldId) (groupPath : GroupPath) (name : String)
    (scope : List RepeatableLevel) (fieldJson : Json) (findings : Bool := false) : Except String FlatFieldDecl := do
  let fieldType ← fieldJson.getObjVal? "fieldType"
  let typeName ← fieldType.getObjValAs? String "type"
  let body := (fieldType.getObjVal? typeName).toOption.getD (Json.mkObj [])
  let base : FlatFieldDecl := { id, groupPath, name, policy := { kind := .string }, repeatableScope := scope
                                isGlobal := ← booleanMember? fieldJson "global" }
  let requiredness ← match (fieldJson.getObjVal? "requirednessConfig").toOption.bind (str? · "mode") with
    | none => pure none
    | some "relativeToParent" => pure (some RequirednessMode.relativeToParent)
    | some "absoluteOrRelativeToNextRepAncestor" => pure (some .absoluteOrNearestRepeatableAncestor)
    | some other => throw s!"requiredness mode {other}"
  let base := { base with requiredness }
  match typeName with
  | "StringType" =>
      let lineBreaksPermitted ← booleanMember? body "lineBreaksPermitted"
      let noValueValidation ← booleanMember? body "noValueValidation"
      pure { base with
        stringPolicy := { lineBreaksPermitted
                          minLength := ← length? body "minLength", maxLength := ← length? body "maxLength" }
        stringSignedMaxLength := (← intMember? body "maxLength").filter (· < -1)
        stringPatternSource := str? body "pattern"
        stringValueMode := if noValueValidation then .raw else .evaluated }
  | "NumberType" =>
      -- An absent fractional member reads as `0` and `-1` is the no-bound sentinel (spec/04 §4): the
      -- declared pair becomes an ordinary one, except that `-1` beside a zero maximum leaves stored
      -- text's separator and fractional count unchecked. Both written `-1` is a declaration refusal.
      -- A `-1` maximum also leaves the static scale unknown, which only static scale checks read
      -- (`NumField.staticScaleUnknown`); the stored values' scale stays the minimum computed below.
      let fractional (key : String) : Except String Int := do
        match ← primitiveIntMember? body key with
        | some value => if value < -1 then throw s!"NumberType {key} {value}" else pure value
        | none => pure 0
      let minimumDigits ← fractional "minFractionalDigits"
      let maximumDigits ← fractional "maxFractionalDigits"
      if minimumDigits = -1 && maximumDigits = -1 then throw "MVK_FRACT_DIGITS_MISSING"
      let minFractionalDigits := minimumDigits.toNat
      let scale := if maximumDigits = -1 then minFractionalDigits else maximumDigits.toNat
      -- The amount trait caps integer digits at `15 - scale` behind an explicit `maxIntegerDigits`,
      -- reported as the same cause (spec §4 digit table, §9 fit order), and on stored input turns a
      -- signed zero into the zero class on an unsigned, zero-forbidding field (peer kf276).
      let traitCap ← match str? body "trait" with
        | none => pure none
        | some "amount" => pure (some (15 - scale))
        | some other => throw s!"NumberType trait {other}"
      -- The runtime bound is the text generated code receives, printed from the authored bound's
      -- nearest double, not the authored decimal (spec/04 §4).
      let printedBound (key : String) : Except String (Option Rat) := do
        match ← decimalMember? body key with
        | none => pure none
        | some authored => match NumberBound.printedValue? authored minimumDigits maximumDigits with
          | some value => pure (some value)
          | none => throw s!"NumberType {key} lies outside the normal double range"
      pure { base with
        policy := { kind := .number { scale, signed := !(← booleanMember? body "positivesOnly"),
                                      staticScaleUnknown := maximumDigits == -1 } }
        numericTargetConstraints := {
          minFractionalDigits
          maxIntegerDigits := (← length? body "maxIntegerDigits").orElse fun _ => traitCap
          zeroAllowed := !(← booleanMember? body "zeroNotAllowed")
          leadingZerosAllowed := ← booleanMember? body "leadingZerosAllowed"
          amount := traitCap.isSome
          minStoredLength := ← length? body "minLength", maxStoredLength := ← length? body "maxLength"
          minimum := ← printedBound "minValue", maximum := ← printedBound "maxValue"
          fractionalDigitsChecked := !(minimumDigits = -1 && maximumDigits = 0) } }
  | "BooleanType" => pure { base with policy := { kind := .boolean } }
  | "ConfirmType" => pure { base with policy := { kind := .confirm } }
  | "EnumerationType" =>
      -- The runtime stores every written token, a tab or an em space included, which the declaration
      -- check reads as no token (a12-dmkits `071o` §3, kernel 31.3.1).
      let enumeration ← readEnumerationDeclaration body (·.writtenToken?)
      -- How the runtime reads categories beside an empty token is unmeasured; a declaration kept only for the
      -- rules' checks never reaches the runtime.
      if !findings && (← enumerationValueEntries body).any (·.token == some "") && !enumeration.categories.isEmpty then
        throw "an empty Enumeration token beside categories is outside the represented profile"
      if !findings then
        let _ ← enumeration.validate.mapError (fun error => s!"EnumerationType {repr error}")
      pure { base with
        policy := { kind := .enumeration }
        enumeration := some { enumeration with consistencyFindings := findings } }
  | "DateType" | "TimeType" | "DateTimeType" | "DateFragmentType" =>
      -- A body that is missing is the empty body, as on every type (kernel 31.1.1); one that is present
      -- and no object stays refused.
      if (fieldType.getObjVal? typeName).isOk then discard body.getObj?
      -- The model is read as the Kernel's expand copy writes it, which drops an empty member, so an empty
      -- `format` is the kind's default as an absent one is (derived-row capture of 2026-11-04, rows
      -- `date-empty`, `dt-empty` and `time-empty`; peer KF658). The fragment's format has no default.
      let format ← if typeName == "DateFragmentType" then
          body.getObjValAs? String "formatOfFragment"
        else match body.getObjVal? "format" with
          | .ok (.str "") | .error _ => pure (match typeName with
            | "TimeType" => "HH:mm:ss"
            | "DateTimeType" => "yyyy-MM-dd'T'HH:mm:ss"
            | _ => "yyyy-MM-dd")
          | .ok value => value.getStr?
      -- The Date constructor the three kinds share refuses a Java-blank format, and a fragment an
      -- empty one; a blank but nonempty fragment format is unmeasured (2026-10-21 §2.12).
      if (typeName == "DateFragmentType" && format.isEmpty) ||
          (typeName != "DateFragmentType" && ExecutableDeclaration.blank format) then
        throw s!"{typeName} format is blank"
      let kind : TemporalKind := match typeName with
        | "TimeType" => .time
        | "DateTimeType" => .dateTime
        | _ => .date
      -- Only a Date declares a precision, and a Time or DateTime no pre-1900 check: the reader reads past a
      -- member the type body does not declare (spec/01 §1.1; kernel 31.1.1 rows `pp-*` of the declaration
      -- capture and `Y1850` of the derived-row capture, whose check stays inert).
      let partialSource ← if typeName == "DateType" then datePrecisionName? body else pure none
      if typeName != "TimeType" && typeName != "DateTimeType" then bindInertYearCheck body
      pure { base with
        policy := { kind := .temporal kind (TemporalComponents.ofFormat format) }
        temporalTargetPolicy := some {
          format, partialMode := ← partialMode? partialSource } }
  | "DateRangeType" =>
      let interpretationOfYear ← match str? body "interpretationOfYear" with
        | none => pure none
        | some "FROM" => pure (some DateRangeYearInterpretation.anchorStart)
        | some "TO" => pure (some .anchorFinish)
        | some other => throw s!"interpretationOfYear {other}"
      let format ← body.getObjValAs? String "format"
      -- An absent or empty separator reads as `/` (spec/05 §8.1): the model is read as the Kernel's
      -- expansion copies it, so a format whose allowlisted pair uses `/` is admitted without one
      -- (capture row `tb-range-fmtonly`), and the pair allowlist refuses any other. An absent format
      -- stays refused. The declaration walk's own read of the member stays literal.
      let separator ← match body.getObjVal? "rangeSeparator" with
        | .error _ | .ok .null | .ok (.str "") => pure "/"
        | .ok (.str value) => pure value
        | .ok other => throw s!"rangeSeparator {other.compress}"
      bindInertYearCheck body
      pure { base with
        policy := { kind := .dateRange }
        dateRangePolicy := some {
          format := format
          separator := separator
          interpretationOfYear := interpretationOfYear } }
  | "CustomFieldType" =>
      let customName ← body.getObjValAs? String "name"
      pure { base with customType := some {
        name := customName, minLength := ← length? body "minLength", maxLength := ← length? body "maxLength" } }
  | other => throw s!"field type {other}"

/-- The declaration of one field from its DM field type. It is finished by structure updates, so its check
memo is rebuilt from its final parts here, once per model (`FlatFieldDecl.withFreshCheck`). -/
@[no_expose] def readFieldType (id : FieldId) (groupPath : GroupPath) (name : String)
    (scope : List RepeatableLevel) (fieldJson : Json) (findings : Bool := false) : Except String FlatFieldDecl :=
  (readFieldTypeParts id groupPath name scope fieldJson findings).map (·.withFreshCheck)

private structure ReadState where
  fields : Array FlatFieldDecl := #[]
  groups : Array RepeatableGroupDecl := #[]
  rules : Array DmRule := #[]
  computations : Array DmComputation := #[]
  refusals : Array (List String × String) := #[]
  declarations : Array ExecutableDeclaration := #[]
  /-- Index-field names to resolve once every field id is known, by repeatable level. -/
  indexFields : Array (RepeatableLevel × GroupPath × String) := #[]
  /-- A non-repeatable group's index-field name, resolved the same way. -/
  nonrepeatableIndexFields : Array (GroupPath × String) := #[]
  /-- The model's supported characters, read before the walk because an Enumeration declaration's notifications depend on them. -/
  legalCharset : LegalCharset := .defaultBmp
  /-- The model's declared locales, read before the walk because an Enumeration's label classes depend on them. -/
  declaredLocales : List String := []
  enumerationNotifications : Array (List String × List EnumerationDeclarationNotification) := #[]
  /-- The model's inline type definitions, by id. -/
  typeDefinitions : List (String × Json) := []
  /-- Each group's sort nominations as written. -/
  sortNominations : Array (GroupPath × List String) := #[]
  /-- How many field elements the walk has met, counting a field whose type is refused: a group has no
  field in its subtree exactly when this did not move across it. -/
  fieldsSeen : Nat := 0
  /-- Each nonrepeatable group the walk left without meeting a field in its subtree. -/
  emptyNonrepeatableGroups : Array GroupPath := #[]

/-- KF297's optional computation members default only on absence/null; scalar coercion must
still reach closed-set admission, while containers are reader errors. -/
def computationString? (json : Json) (key : String) : Except String (Option String) :=
  match (json.getObjVal? key).toOption with
  | none | some .null => pure none
  | some (.str value) => pure (some value)
  | some (.num value) => pure (some value.toString)
  | some (.bool value) => pure (some (if value then "true" else "false"))
  | some _ => throw s!"expected scalar computation member: {key}"

/-- The legacy `errorCodesToSuppress` list: absent or `null` is empty and a scalar entry is its text, coerced
like a scalar member (a12-dmkits KF298 at kernel 31.3.1). A non-list member is a reader refusal, measured for a
bare string and an object; so is a container or `null` entry, which no row measures, and a non-integer
number, outside the represented profile (`scalarText?`). -/
private def suppressionList (json : Json) : Except String (List String) := do
  (← frameMembers json "errorCodesToSuppress").mapM fun entry => do
    let some text ← scalarText? entry | throw "expected scalar entries: errorCodesToSuppress"
    pure text

private def readAlternative (json : Json) : Except String DmAlternative := do
  pure {
    precondition := str? json "precondition"
    operation := ← json.getObjValAs? String "operation"
    toleranceRangeOp := ← computationString? json "toleranceRangeOp" }

/-- A rule's error code as the file writes it: a string, number or Boolean its text, and anything else
unreadable. An absent or `null` code has left no model by then (`bindModelMembers`). -/
def ruleCode (body : Json) : DeclarationStringValue :=
  match (body.getObjVal? "errorCode").toOption with
  | some (.str value) => .text value
  | some (.num value) => .text value.toString
  | some (.bool value) => .text (if value then "true" else "false")
  | none | some .null | some (.arr _) | some (.obj _) => .unreadable

/-- A field's body with a `TypeDefType` replaced by the inline definition it names, so every check
reads the base kind, as the Kernel's effective type does (typedef base-kind checkpoint). A reference with
no id, or naming a definition this model does not hold, an imported one included, is refused here: the
converter has already replaced such a field by a String, so only the consistency reader, which reads the
authored model, meets the refusal and reads it as an unresolved reference. -/
@[no_expose] def resolveTypeDefinition (definitions : List (String × Json)) (fieldJson : Json) :
    Except String Json := do
  let fieldType ← fieldJson.getObjVal? "fieldType"
  if (fieldType.getObjValAs? String "type").toOption != some "TypeDefType" then return fieldJson
  let reference := (fieldType.getObjVal? "TypeDefType").toOption.getD (Json.mkObj [])
  let some id := str? reference "typeDefinitionId"
    | throw "TypeDefType without a typeDefinitionId"
  let some definition := definitions.lookup id
    | throw s!"typeDefinitionId {id} names no type definition of this model"
  let base ← definition.getObjVal? "fieldType"
  if (base.getObjValAs? String "type").toOption == some "TypeDefType" then
    throw s!"type definition {id} is itself a TypeDefType"
  pure (fieldJson.setObjVal! "fieldType" base)

/-- Walk one group element and its descendants depth-first. -/
private partial def readElement (path : GroupPath) (scope : List RepeatableLevel) (element : Json) :
    StateT ReadState (Except String) Unit := do
  let kind ← element.getObjValAs? String "type"
  let name := elementName element
  let body ← StateT.lift (elementBody element kind)
  match kind with
  | "Group" =>
      let groupPath := path ++ [name]
      -- An absent count is a single group, and one below one is `MVK_MAX_VALUES_INVALID`, read on as a
      -- single group (2026-10-21 §2.17); a `null` count binds no value and leaves no model on kernel 31.1.1.
      let count? ← StateT.lift (primitiveIntMember? body "repeatability")
      let invalid : Bool := match count? with
        | some count => decide (count < 1)
        | none => false
      if invalid then
        modify fun state => { state with refusals := state.refusals.push (groupPath, "MVK_MAX_VALUES_INVALID") }
      let repeatability : Nat := if invalid then 1 else (count?.map Int.toNat).getD 1
      -- An index name binds as its text whatever scalar is written, an array or object leaving no model.
      let index? ← StateT.lift (frameText body "indexFieldName")
      let scope ← if repeatability > 1 then do
          let level := (← get).groups.size + 1
          modify fun state => { state with
            groups := state.groups.push { level, path := groupPath, repeatability := some repeatability } }
          if let some index := index? then
            modify fun state => { state with indexFields := state.indexFields.push (level, groupPath, index) }
          pure (scope ++ [level])
        else do
          if let some index := index? then
            modify fun state => { state with
              nonrepeatableIndexFields := state.nonrepeatableIndexFields.push (groupPath, index) }
          pure scope
      if let .ok (sorts : Array Json) := body.getObjValAs? (Array Json) "sortFields" then
        let names ← StateT.lift (sorts.toList.mapM fun entry => do pure ((← frameText entry "name").getD ""))
        modify fun state => { state with sortNominations := state.sortNominations.push (groupPath, names) }
      let fieldsBefore := (← get).fieldsSeen
      for child in (← StateT.lift (groupElements body)) do
        readElement groupPath scope child
      if repeatability ≤ 1 && (← get).fieldsSeen == fieldsBefore then
        modify fun state => { state with
          emptyNonrepeatableGroups := state.emptyNonrepeatableGroups.push groupPath }
  | "Field" =>
      let state ← get
      modify fun state => { state with fieldsSeen := state.fieldsSeen + 1 }
      let body ← match resolveTypeDefinition state.typeDefinitions body with
        | .ok resolved => pure resolved
        | .error reason => do
            modify fun state => { state with refusals := state.refusals.push (path ++ [name], reason) }
            return
      let failure ← StateT.lift (enumerationBuildFailure? state.legalCharset body)
      if let some reason := failure then throw reason
      let id := state.fields.size
      let labelClasses := enumerationLabelClasses state.declaredLocales body
      -- Code generation refuses an entry once the check reported nothing; a class the field draws is
      -- refused as such first (a12-dmkits `071o`, kernel 31.3.1; KF321).
      let generationRefuses := (enumerationBody? body).any (enumerationGenerationRefuses state.declaredLocales)
      let body := declaredLocaleLabels state.declaredLocales body
      let notifications := fieldEnumerationNotifications state.legalCharset body
      -- A field its declaration classes refuse stays in the model for the rules' checks, which kernel 31.3.1
      -- runs against the declared values beside those classes; its refusal keeps the model from evaluation.
      let keepForChecks : StateT ReadState (Except String) Unit := do
        if let .ok declaration := readFieldType id path name scope body (findings := true) then
          modify fun state => { state with fields := state.fields.push declaration }
      if !labelClasses.isEmpty then
        let refusal := (path ++ [name], s!"EnumerationType notifications {String.intercalate ", " labelClasses}")
        modify fun state => { state with refusals := state.refusals.push refusal }
        keepForChecks
      else if notifications.isEmpty then
        if generationRefuses then throw "code generation refuses an Enumeration entry, which leaves no model"
        match readFieldType id path name scope body with
        | .ok declaration => modify fun state => { state with fields := state.fields.push declaration }
        | .error reason => modify fun state => { state with refusals := state.refusals.push (path ++ [name], reason) }
      else
        let codes := (notifications.map (·.observedLabel)).eraseDups
        modify fun state => { state with
          refusals := state.refusals.push
            (path ++ [name], s!"EnumerationType notifications {String.intercalate ", " codes}")
          enumerationNotifications := state.enumerationNotifications.push (path ++ [name], notifications) }
        keepForChecks
  | "Rule" =>
      let code := ruleCode body
      let messages ← StateT.lift (localizedTextMember body "errorMessage")
      let possibleCauses ← StateT.lift (readPossibleCauseFilter path.length body)
      modify fun state => { state with
        declarations := state.declarations.push { group := path, name, kind := .rule code }
        rules := state.rules.push {
        group := path, name
        errorEntityRelPath := (str? body "errorEntityRelPath").getD ""
        errorCode := match code with | .text value => value | .unreadable => ""
        condition := (str? body "errorCondition").getD ""
        severity := (str? body "severity").getD "ERROR"
        messages, possibleCauses } }
  | "Computation" =>
      let roundingMode ← StateT.lift (computationString? body "roundingMode")
      let errorCode ← StateT.lift (computationString? body "errorCode")
      let parserInformation ← StateT.lift (computationString? body "additionalParserInformation")
      let errorCodesToSuppress ← StateT.lift (suppressionList body)
      let alternatives ← StateT.lift do
        (← body.getObjValAs? (Array Json) "computationAlternatives").toList.mapM readAlternative
      modify fun state => { state with
        declarations := state.declarations.push { group := path, name, kind := .computation errorCode }
        computations := state.computations.push {
        group := path, name, alternatives, errorCode, parserInformation, errorCodesToSuppress
        targetRelPath := (str? body "computedFieldRelPath").getD ""
        commonPrecondition := str? body "commonPrecondition"
        roundingMode := roundingMode.getD "Exact"
        messages := (localizedTextMember body "errorMessage").toOption.getD [] } }
  | other => modify fun state => { state with refusals := state.refusals.push (path ++ [name], s!"element {other}") }

private def readSupportedCharacters (entries : List String)
    (graphemeClusters? : Option (String → List String)) : Except String LegalCharset := do
  let clustersOf ← match graphemeClusters? with
    | some clustersOf => pure clustersOf
    | none =>
        let requiresPreparation := entries.any fun entry =>
          if !(entry.toList.all isBmpScalar) then false
          else match entry.toList with
            | [_, _] => true
            | [_, middle, _] => middle != '-'
            | _ => false
        if requiresPreparation then
          throw "supportedCharacters requires Java-compatible grapheme preparation"
        -- Spec/06 §A.2 singles, ranges, and bounded failures never consult clustering.
        -- The shape guard above ensures this callback is never invoked.
        pure (fun _ => [])
  (admitSupportedCharacters clustersOf entries).mapError
    (fun error => s!"supportedCharacters definition: {repr error}")

/-- The first entry whose key is `key`, as `List.find?` on the key answers it, read from a table built once:
the reader resolves every group's nominations by path, level and name, and scanning its lists per group
made reading a model grow with its size squared (scaling guard, 2026-11-16). -/
private structure FirstTable (α κ : Type) where
  keyOf : α → κ
  slots : Nat
  table : Array (List α)

/-- Build the table once. A structure rather than a returned closure, because the compiler would give a
closure the key as one more argument and build the table on every lookup. -/
private def FirstTable.of [Hashable κ] (xs : List α) (keyOf : α → κ) : FirstTable α κ :=
  let slots := xs.length + 1
  { keyOf, slots, table := slotted slots (fun x => (hash (keyOf x)).toNat) xs }

private def FirstTable.find? [BEq κ] [Hashable κ] (table : FirstTable α κ) (key : κ) : Option α :=
  (table.table.getD ((hash key).toNat % table.slots) []).find? (table.keyOf · == key)

/-- `List.eraseDups` through a `FirstTable`: each key at its first position, in order. -/
private def firstOccurrences [BEq κ] [Hashable κ] (xs : List κ) : List κ :=
  let first := FirstTable.of xs.zipIdx (·.1)
  xs.zipIdx.filterMap fun (x, position) => if (first.find? x).map (·.2) == some position then some x else none

/-- The row-key refusals of every nominating group, each labelled by its Kernel code or, for the
codeless list-capacity notice, its observed label. A spelling that leaves no model is a refusal
with its reason, which is how this reader reports a model the Kernel does not build; a nomination on a
model the flat validation refuses is not judged (spec/03 §B4). -/
private def nominationRefusals (flat : FlatModel) (state : ReadState) : List (List String × String) :=
  let validity := flat.checkValidity
  have : FlatModel.Validity flat := ⟨.pure validity, rfl⟩
  let groupAtPath := FirstTable.of state.groups.toList (·.path)
  let groupAtLevel := FirstTable.of state.groups.toList (·.level)
  let indexAtLevel := FirstTable.of state.indexFields.toList (·.1)
  let nonrepeatableIndexAt := FirstTable.of state.nonrepeatableIndexFields.toList (·.1)
  let sortsAt := FirstTable.of state.sortNominations.toList (·.1)
  let indexOf (path : GroupPath) : Option String :=
    match groupAtPath.find? path with
    | some group => (indexAtLevel.find? group.level).map (·.2.2)
    | none => (nonrepeatableIndexAt.find? path).map (·.2)
  let paths := firstOccurrences ((state.indexFields.toList.filterMap fun (level, _, _) =>
      (groupAtLevel.find? level).map (·.path)) ++
    state.nonrepeatableIndexFields.toList.map (·.1) ++ state.sortNominations.toList.map (·.1))
  paths.flatMap fun path =>
    let judged (role : RowFieldRole) (written : String) : Except String NominatedTarget :=
      match flat.nominatedTarget role path written with
      | .ok target => .ok target
      | .error (.invalidModel _) => .error s!"nomination {written} is not judged on an invalid model"
      | .error _ => .error s!"nomination {written} leaves no model"
    let sorts := ((sortsAt.find? path).map (·.2)).getD []
    let failures := ((indexOf path).toList.map (RowFieldRole.indexField, ·) ++
        sorts.map (RowFieldRole.sortField, ·)).filterMap fun (role, written) =>
      match judged role written with | .error reason => some (path, reason) | .ok _ => none
    if !failures.isEmpty then failures else
    let declarations : RowFieldDeclarations := {
      group := path
      index := (indexOf path).bind fun written => (judged .indexField written).toOption
      sort := sorts.filterMap fun written => ((judged .sortField written).toOption.map (written, ·)) }
    (rowFieldDeclarationRefusals declarations).map fun refusal =>
      (path, refusal.label)

/-- Read a DM-JSON model. A structural fault in the file fails the whole read; an unmappable
declaration is refused alone. -/
private def readModelCore (json : Json)
    (graphemeClusters? : Option (String → List String)) :
    Except String (DmModel × List ExecutableDeclaration) := do
  let frame ← bindModelFrame json
  let content := frame.content
  bindLocalizedTextMembers content
  bindModelMembers frame
  let declaredLocales := (← builtHeaderLocales json).map (·.key)
  if let some key := jdkTaggedLabel? content then
    throw s!"label locale {key} is tagged specially and leaves no model"
  -- A check-only frame shape builds a model whose check fails, and the runtime route refuses such a
  -- model before evaluating it (model frame check route checkpoint, 2026-10-29; for an unsupported
  -- condition language, the peer letter of 2026-10-30a).
  if let some failure := frame.checkFailure? then throw s!"model frame {repr failure} fails the consistency check"
  let converted := convertModel frame
  if converted.unbuilt then throw "the converter builds no validation model"
  let config := frame.config
  let info := frame.info
  let roots := converted.roots
  let legalCharset ← readSupportedCharacters (frame.supportedCharacters.filterMap id) graphemeClusters?
  let typeDefinitions ← frame.typeDefinitions.toList.mapM
    fun definition => do pure (← definition.getObjValAs? String "id", definition)
  -- The Kernel refuses a repeated type-definition id while expanding the definitions (peer KF647).
  if let some id := ModelConsistency.repeatedTypeDefinitionId? (typeDefinitions.map (·.1)) then
    throw s!"type definition id {id} is repeated"
  let ((), state) ← (roots.toList.forM (readElement [] [])).run { legalCharset, typeDefinitions, declaredLocales }
  -- Kernel 31.1.1's code generation reads an undeclared locale's message text after the check has passed
  -- (a12-dmkits `ErrorTextLocaleScopeLawsTest` at `1124b523f`, KF659), so such a text can leave no model.
  if (state.rules.toList.map (·.messages) ++ state.computations.toList.map (·.messages)).any
      (undeclaredLocaleBuildFailure declaredLocales) then
    throw "the model build refuses an undeclared locale's message text that no declared text spells"
  let fieldAt := FirstTable.of state.fields.toList fun field => (field.groupPath, field.name)
  let fieldId (group : GroupPath) (name : String) : Option FieldId := (fieldAt.find? (group, name)).map (·.id)
  let indexAtLevel := FirstTable.of state.indexFields.toList (·.1)
  let baseYear ← intMember? info "baseYear"
  -- An empty id reads as an absent one, which is UTC (spec/05 §5); a blank non-empty id is not empty.
  let timeZoneId := match frame.timeZone with | some "" | none => "UTC" | some zone => zone
  if let some year := baseYear then
    if (ModelZone.ConcreteProfile.ofId? timeZoneId).any (baseYearLoadFails · year) then
      throw s!"the model's runtime fails to load Base Year {year}, whose 1 January lies outside the millisecond Date"
  let mut refusals := converted.sentences.map (fun (sentence, path) => (path, sentence.label)) ++
    state.refusals.toList
  let groups := state.groups.toList.map fun group =>
    let index := (indexAtLevel.find? group.level).bind fun (_, path, nomination) =>
      fieldId path (nominationShortName path nomination)
    { group with indexField := index }
  let nonrepeatableIndexFields := state.nonrepeatableIndexFields.toList.filterMap fun (path, nomination) =>
    (fieldId path (nominationShortName path nomination)).map (path, ·)
  -- A nomination naming no direct child field is still a declared index (a12-dmkits
  -- `GroupIndexAndSortReferenceLawsTest` at `1124b523f`, kernel 31.1.1), which a semantic index over its group
  -- meets as an invalid one, so the flat model keeps it apart from the groups that declare none.
  let unresolvedIndexGroups := (state.indexFields.toList.map (·.2) ++
      state.nonrepeatableIndexFields.toList).filterMap fun (path, nomination) =>
    if (fieldId path (nominationShortName path nomination)).isNone then some path else none
  let flat : FlatModel := {
    fields := state.fields.toList
    repeatableGroups := groups
    nonrepeatableIndexFields
    emptyNonrepeatableGroups := state.emptyNonrepeatableGroups.toList
    unresolvedIndexGroups
    legalCharset
    fieldRefByShortNameAllowed := ← booleanMember? config "fieldRefByShortNameAllowed"
    baseYear
    timeZoneId }
  refusals := refusals ++ nominationRefusals flat state
  pure ({
    flat
    rules := state.rules.toList
    computations := state.computations.toList
    conditionLanguage := frame.conditionLanguage.getD "en_US"
    refusals
    enumerationNotifications := state.enumerationNotifications.toList }, state.declarations.toList)

/-- An adapter limitation is not evidence of a Kernel reader failure. Only the established
declaration checks attach the semantic phase or actual notification classes. -/
inductive ModelReadFailure where
  | input (reason : String)
  | declaration (failure : DeclarationAdmissionFailure)
  deriving Repr, BEq, DecidableEq

/-- Read a model with structured declaration admission. Other model checks remain the
responsibility of their checked carriers; success is not a complete consistency certificate.
Combined supported-character entries require a caller-supplied Java-compatible grapheme classifier;
its absence is a host-preparation failure rather than a malformed-definition verdict. -/
@[no_expose] def readModelWithAdmission (json : Json)
    (graphemeClusters? : Option (String → List String) := none) :
    Except ModelReadFailure DmModel := do
  let (model, declarations) ← (readModelCore json graphemeClusters?).mapError .input
  (ExecutableDeclaration.admitAll declarations).mapError .declaration
  pure model

/-- Compatibility projection for replay callers. Consumers explaining a refusal use
`readModelWithAdmission` to retain its phase and codeless notifications. -/
def readModel (json : Json) (graphemeClusters? : Option (String → List String) := none) :
    Except String DmModel :=
  (readModelWithAdmission json graphemeClusters?).mapError fun
    | .input reason => reason
    | .declaration failure => s!"declaration admission: {repr failure}"

end A12Kernel.Dm
