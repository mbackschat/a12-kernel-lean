module

public import Lean.Data.Json
public import A12Kernel.Elaboration.ValidationMessageTypes
public import A12Kernel.Reference.Dm.LocaleSpelling
public import A12Kernel.Reference.Dm.ModelFrame

@[expose] public section

/-! # How the Kernel's DM-JSON reader binds a localized-text member

A label, helper text, description or message is a localized-text member: entries of a `locale` and a
`text`. A member the Kernel cannot bind leaves no model, a read failure here and never a Kernel class
(peer KF646, measured 2026-10-29 on twelve carriers, `docs/sources/inbound-handbacks.md#src-inbound-2026-10-29`;
one of them, a rule's `variantErrorMessages`, is retired and no longer read, so eleven remain):

* The member's own value is iterated as a JSON node: a list yields its elements, an object its values,
  and any other scalar nothing, so `"x"`, `5` and `[]` bind with no text. `null` is unbindable.
* Each entry must carry a string `locale` that parses as a locale and a string `text`; an entry that is
  not an object, or lacks either key, or holds another kind there, is unbindable.

An entry's locale is kept as its parsed `ParsedLocale.key`, so `en-US` and "en_US" are one locale. Peer
KF290 measured that identity on a rule's message and spec/01's no-model table on a hint list; the other
carriers are assumed to compare as they do, since one parser reads them all.

Lean's JSON objects keep their keys sorted, so an object-valued member yields its entries in key order
rather than as written; which of two entries for one locale wins is not stated for that shape. -/

namespace A12Kernel.Dm

open Lean

/-- A locale spelling keyed by its parsed form, or kept as written where the parser refuses it, for a
request's locale, which no model reader judges. A spelling outside the represented profile stays an error. -/
def localeKey (spelling : String) : Except String String := do
  return match ← parseLocale? spelling with
    | some locale => locale.key
    | none => spelling

/-- A model's locale spelling keyed by its parsed form; a spelling the parser refuses leaves no model, as the
Kernel's DM-JSON binding refuses it on a message and on a hint list
([capture](../../../evidence/kernel-31.3.1/captures/fc13-hint-locale-refusal-2026-11-25/)). -/
def modelLocaleKey (spelling : String) (admitTagged : Bool := false) : Except String String := do
  let some parsed ← parseLocale? spelling admitTagged | throw s!"locale {spelling} does not parse"
  pure parsed.key

private def localizedTextEntry (admitTagged : Bool) (entry : Json) : Except String (String × String) := do
  let .ok (.str locale) := entry.getObjVal? "locale"
    | throw s!"localized text {entry.compress} has no string locale"
  let .ok (.str text) := entry.getObjVal? "text"
    | throw s!"localized text {entry.compress} has no string text"
  pure (← modelLocaleKey locale admitTagged, text)

/-- The entries of a localized-text member's value, as `(locale, text)` pairs, each locale its parsed
`ParsedLocale.key`. A label admits the locales the JDK tags specially, which `jdkTaggedLabel?` then
reports as leaving no model. -/
@[no_expose] def localizedTextValue (value : Json) (admitTagged : Bool := false) : Except String (List (String × String)) :=
  match value with
  | .null => throw "a localized-text member is null"
  | .arr entries => entries.toList.mapM (localizedTextEntry admitTagged)
  | .obj entries => entries.toList.mapM (localizedTextEntry admitTagged ·.2)
  | _ => pure []

/-- The localized-text member `key` of `json`; an absent member, or a `json` that is no object, has no
entries. -/
def localizedTextMember (json : Json) (key : String) : Except String (List (String × String)) :=
  match json.getObjVal? key with
  | .error _ => pure []
  | .ok value => localizedTextValue value (admitTagged := key == "label")

private def bindMembers (json : Json) (keys : List String) : Except String Unit :=
  keys.forM fun key => discard <| localizedTextMember json key

private def member (json : Json) (key : String) : Json :=
  (json.getObjVal? key).toOption.getD .null

/-- Bind the localized-text members of a `fieldType` object: the message of the String or Enumeration body its
type names and each Enumeration value's label. -/
private def bindFieldTypeTexts (fieldType : Json) : Except String Unit :=
  match (fieldType.getObjValAs? String "type").toOption with
  | some "StringType" => bindMembers (member fieldType "StringType") ["errorMessage"]
  | some "EnumerationType" => do
      let enumeration := member fieldType "EnumerationType"
      bindMembers enumeration ["errorMessage"]
      for value in (enumeration.getObjValAs? (Array Json) "values").toOption.getD #[] do
        bindMembers value ["label"]
  | _ => pure ()

/-- Bind every localized-text member of an element and of the elements below it: the descriptions on every
element, a field's label, helper text and requiredness message, its `fieldType`'s texts, a group's label, and
a rule's message. -/
private partial def bindElement (element : Json) : Except String Unit := do
  bindMembers element ["externalDescription", "internalDescription"]
  match (element.getObjValAs? String "type").toOption with
  | some "Field" =>
      let body := member element "Field"
      bindMembers body ["label", "helperText"]
      bindMembers (member body "requirednessConfig") ["errorMessage"]
      bindFieldTypeTexts (member body "fieldType")
  | some "Group" =>
      let body := member element "Group"
      bindMembers body ["label"]
      for child in (body.getObjValAs? (Array Json) "elements").toOption.getD #[] do bindElement child
  | some "Rule" =>
      let body := member element "Rule"
      bindMembers body ["errorMessage"]
  | _ => pure ()

/-- The label locales of an element and the elements below it: a field's, each Enumeration value's and a
group's, the carriers `bindElement` binds a label on. -/
private partial def labelLocales (element : Json) : List String :=
  let keys (json : Json) := ((localizedTextMember json "label").toOption.getD []).map (·.1)
  match (element.getObjValAs? String "type").toOption with
  | some "Field" =>
      let body := member element "Field"
      let fieldType := member body "fieldType"
      let values := ((member fieldType "EnumerationType").getObjValAs? (Array Json) "values").toOption.getD #[]
      keys body ++ values.toList.flatMap keys
  | some "Group" =>
      let body := member element "Group"
      keys body ++ ((body.getObjValAs? (Array Json) "elements").toOption.getD #[]).toList.flatMap labelLocales
  | _ => []

/-- A label locale the JDK tags specially, which leaves no model on kernel 31.1.1 (spec/01 §1.1, a12-dmkits
`CheckerLocaleSpellingAgreementTest` at 1124b523f, measured on a label entry's "ja_JP_JP" and "th_TH_TH"). -/
@[no_expose] def jdkTaggedLabel? (content : Json) : Option String :=
  let roots := ((member content "modelRoot").getObjValAs? (Array Json) "rootGroups").toOption.getD #[]
  (roots.toList.flatMap labelLocales).find? ParsedLocale.jdkTaggedKeys.contains

/-- Bind every localized-text member of a model's `content` the Kernel's reader binds, failing on the
first that cannot bind: each element's under every root group, and each type definition's description and
`fieldType` texts, whether or not a field uses the definition, as the Kernel's reader binds every localized
text it meets (a12-dmkits `6lk2` row `unused/message-locale`, kernel 31.3.1). -/
@[no_expose] def bindLocalizedTextMembers (content : Json) : Except String Unit := do
  for definition in (content.getObjValAs? (Array Json) "typeDefinitions").toOption.getD #[] do
    bindMembers definition ["internalDescription"]
    bindFieldTypeTexts (member definition "fieldType")
  let roots := ((member content "modelRoot").getObjValAs? (Array Json) "rootGroups").toOption.getD #[]
  roots.forM bindElement

/-- Whether a rule's or computation's message entries leave the model unbuilt: an entry of a locale the model
does not declare whose text `undeclaredLocaleMessageBuilds` refuses against the declared locales' texts, each
read as the last entry written for its locale as the error-text check reads it. `declared` are parsed locale
keys, as the entries' are. A defective declared text is refused first, with its own class, because the check
runs before the build; that precedence belongs to the callers, which see the check's other findings. -/
def undeclaredLocaleBuildFailure (declared : List String) (entries : List (String × String)) : Bool :=
  let judged := declared.filterMap fun locale => (entries.filter (·.1 == locale)).getLast?.map (·.2)
  entries.any fun (locale, text) => !declared.contains locale && !undeclaredLocaleMessageBuilds judged text

/-- The locales a model's header declares, in declaration order: each `locales` entry an object's string
`code` or a bare text, judged alike (header locale codes checkpoint,
`docs/sources/model-structure-and-declaration-probes.md#src-header-locale-codes`). A code the parser
refuses leaves the model unreadable; `declaredLocaleFailure?` judges what the build then refuses. A
`locales` member that is no list leaves no model, while an absent or `null` one declares nothing, which
the check refuses with its missing-language class on kernel 31.3.1 (`bindModelFrame`, peer KF650). An entry that is neither a text nor an
object with a string `code` is outside the represented profile, since no row measures it. -/
def headerLocales (json : Json) : Except String (List ParsedLocale) := do
  let header := (json.getObjVal? "header").toOption.getD (Json.mkObj [])
  let entries := ((← frameList header "locales").getD #[]).toList
  let codes ← entries.mapM fun entry => match entry with
    | .str code => pure code
    | _ => match entry.getObjVal? "code" with
      | .ok (.str code) => pure code
      | _ => throw s!"header locale {entry.compress} carries no string code, outside the represented profile"
  codes.mapM fun code => do
    let some locale ← parseLocale? code (admitTagged := true) | throw s!"header locale {code} does not parse"
    pure locale

/-- The header's declared locales as the Kernel builds them: unreadable as `headerLocales` states, and
failing the build as `declaredLocaleFailure?` states. -/
def builtHeaderLocales (json : Json) : Except String (List ParsedLocale) := do
  let locales ← headerLocales json
  match declaredLocaleFailure? locales with
  | some (.languageEmpty key) => throw s!"header locale {key} has no language"
  | some (.repeated key) => throw s!"header locale {key} is declared twice"
  | some (.jdkTagged key) => throw s!"header locale {key} is tagged specially and leaves no model"
  | none => pure locales

end A12Kernel.Dm
