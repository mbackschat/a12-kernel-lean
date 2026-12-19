module

public import A12Kernel.Reference.Dm.Model
public meta import A12Kernel.Reference.Dm.Model
public import A12Kernel.Reference.Dm.ModelConsistencyRead
public meta import A12Kernel.Reference.Dm.ModelConsistencyRead
public import A12Kernel.Reference.Dm.FieldTypeDeclarationRead
public meta import A12Kernel.Reference.Dm.FieldTypeDeclarationRead
public import A12Kernel.Elaboration.DeclarationReport
public meta import A12Kernel.Elaboration.DeclarationReport
public import A12Kernel.Reference.Dm.EntryFrameFixture
public meta import A12Kernel.Reference.Dm.EntryFrameFixture

@[expose] public section

/-! # How the DM-JSON readers read a header's declared locales

Each expectation is a Kernel row of the
[header locale codes](../../../docs/sources/model-structure-and-declaration-probes.md#src-header-locale-codes)
probe (`dmtool model check`, Kernel 30.8.1, 2026-10-29), declared beside "en_US" as the probe declares
it, or of peer KF290's message rows, except the `null` member, a kernel 31.1.1 row. -/

namespace A12Kernel.Dm.HeaderLocaleLocks

open Lean A12Kernel

private def model (locales : Json) (elements : List Json := []) : Json :=
  checkedEntryFrame <| Json.mkObj [("header", Json.mkObj [("locales", locales)]),
    ("content", Json.mkObj [("modelRoot", Json.mkObj [("rootGroups", Json.arr #[Json.mkObj [("type", "Group"),
      ("id", "/P"), ("name", "P"), ("Group", Json.mkObj [("elements", Json.arr elements.toArray)])]])])])]

private def declaring (codes : List String) (elements : List Json := []) : Json :=
  model (Json.arr (("en_US" :: codes).map fun code => Json.mkObj [("code", Json.str code)]).toArray) elements

private def bare (codes : List String) : Json := model (Json.arr (codes.map Json.str).toArray)

/-- What a reader makes of the model. -/
private inductive Verdict where
  | builds | notBuilt | unreadable | outsideProfile
  deriving DecidableEq

private def failed (message : String) : Verdict :=
  if (message.splitOn "outside the represented profile").length > 1 then .outsideProfile else .unreadable

/-- The verdict all three readers agree on, `none` when they disagree: the model reader's failure covers
both an unreadable and an unbuilt model, the consistency and declaration readers' outcomes separate them. -/
private def verdict (json : Json) : Option Verdict :=
  let consistency := match checkModelConsistency json with
    | .error message => failed message
    | .ok (.notBuilt _ _) => .notBuilt
    | .ok (.checked _) => .builds
  let declaration := match fieldTypeDeclarationNotifications json fun _ => .compiled fun _ => true with
    | .error message => failed message
    | .ok labels => if labels.any (·.1 == modelNotBuiltLabel) then .notBuilt else .builds
  let model := match readModel json with
    | .error message => failed message
    | .ok _ => .builds
  let modelAgrees := match consistency with
    | .builds => model == .builds
    | .outsideProfile => model == .outsideProfile
    | .notBuilt | .unreadable => model == .unreadable
  if consistency == declaration && modelAgrees then some consistency else none

/-- A tag-refused code, a private-use tail and a case variant build, as do `iw` beside `de` and a bare
text the dmtool index never parses (rows `s00`, `s13`, `s10`, `s20`, `s21`, `s26`, `s49`, `s42`, `p05`, `p08`,
`t03`). -/
example :
    [["de"], ["und"], ["DE_419"], ["de__1996"], ["de_CH_x"], ["1_419"], ["de_CH_x_abc"], ["en_US_POSIX_x"],
      ["iw", "de"], ["de_CH_POSIX", "de_CH_posix"]].all (fun codes => verdict (declaring codes) == some .builds) ∧
    verdict (bare ["en_US", "de__1996"]) = some .builds := by
  native_decide

/-- A code the parser refuses leaves the model unreadable, bare or not (rows `s31`, `s32`, `s43`, `s48`). -/
example :
    [["en_us"], ["zh_Hans_CN"], ["de_CH-x"], ["en_US-POSIX"]].all (fun codes => verdict (declaring codes) == some .unreadable) ∧
    verdict (bare ["en_US", "en_us"]) = some .unreadable := by
  native_decide

/-- An empty language and two codes naming one locale fail the build, bare or not (rows `s14`, `s46`,
`s47`, `p00`–`p04`, `p06`, `t01`). -/
example :
    [["_CH"], ["_US_x"], [""], ["iw", "he"], ["ji", "yi"], ["in", "id"], ["de_CH", "de-CH"], ["DE_419", "de_419"],
      ["en_US"]].all (fun codes => verdict (declaring codes) == some .notBuilt) ∧
    verdict (bare ["en_US", "de_CH", "de-CH"]) = some .notBuilt := by
  native_decide

/-- A bare uppercase pair and a non-ASCII code are outside the represented profile; the Kernel fails the build
on `US` and `CH` and admits `ée`. -/
example :
    [["US"], ["CH"], ["ée"]].all (fun codes => verdict (declaring codes) == some .outsideProfile) := by
  native_decide

/-- A field labelled in `locale`. -/
private def labelledField (locale : String) : Json :=
  Json.mkObj [("type", "Field"), ("id", "/P/L"), ("name", "L"), ("Field", Json.mkObj [
    ("label", Json.arr #[Json.mkObj [("locale", Json.str locale), ("text", "L")]]),
    ("fieldType", Json.mkObj [("type", "StringType"), ("StringType", Json.mkObj [])])])]

/-- Locked: a12-dmkits `CheckerLocaleSpellingAgreementTest` at 1124b523f, kernel 31.1.1. The two locales the
JDK tags specially leave no model as a header code, in either separator, and as a label's locale, while a
lowercase variant and the plain pair build; kernel 30.8.1 built all of them. -/
example :
    [["ja_JP_JP"], ["ja-JP-JP"], ["th_TH_TH"]].all (fun codes => verdict (declaring codes) == some .notBuilt) ∧
    [["ja_JP"], ["ja_JP_jp"]].all (fun codes => verdict (declaring codes) == some .builds) ∧
    ["ja_JP_JP", "th_TH_TH"].all (fun locale => verdict (declaring [] [labelledField locale]) == some .notBuilt) ∧
    verdict (declaring [] [labelledField "ja_JP"]) = some .builds := by
  native_decide

/-- The model-level classes the consistency check draws beside a built model. -/
private def modelClasses (json : Json) : Option (List String) :=
  (checkModelConsistency json).toOption.map (·.observedLabels)

/-- Two distinct locales sharing one JDK language tag draw `MVK_SUPP_LANGUAGES_DUPLICATE`, once for three
codes on one tag, and an empty list draws `MVK_SUPP_LANGUAGES_MISSING`; the tags of the other pairs differ
(rows `s36`, `g02` and the tag pairs of the checkpoint). The model is still built. -/
example :
    [["en_US_abcdefghi"], ["de_CH", "de_CH_abcdefghi"], ["und_419", "1_419"], ["und_419", "abcdefghi_419"],
      ["1_419", "d_419"], ["en_US_1996", "en_US_1996_abcdefghi"], ["en_US_abcdefghi", "en_US_abcdefghi_x"]].all
      (fun codes => verdict (declaring codes) == some .builds &&
        modelClasses (declaring codes) == some ["MVK_SUPP_LANGUAGES_DUPLICATE"]) ∧
    [["en_US_abcd"], ["en_US_x"], ["de", "de__1996"], ["und", "de_CH"], ["de_CH_POSIX", "de_CH_posix"]].all
      (fun codes => modelClasses (declaring codes) == some []) ∧
    modelClasses (model (Json.arr #[])) = some ["MVK_SUPP_LANGUAGES_MISSING"] := by
  native_decide

/-- A `locales` member that is no list leaves no model, while an entry with no string code is outside the
represented profile. A `null` member is the empty list on kernel 31.3.1 and draws its missing-language class
(31.3.1 Letter J §8, peer KF650), where 31.1.1 read the model and could not build it (the derived-row
capture's `header-slots.json` and `mc-loc-null`) and 30.8.1 built it and failed its check. -/
example :
    verdict (model (Json.str "en_US")) = some .unreadable ∧
    verdict (model (Json.arr #[Json.mkObj [("code", toJson (5 : Nat))]])) = some .outsideProfile ∧
    verdict (model (Json.arr #[Json.mkObj []])) = some .outsideProfile ∧
    verdict (model Json.null) = some .builds ∧
    modelClasses (model Json.null) = some ["MVK_SUPP_LANGUAGES_MISSING"] := by
  native_decide

/-- A rule's message answers the declared locale its parsed locale equals: "en_US" answers a declared
`en-US` and the reverse, while it does not answer a declared `en` (peer KF290 and KF158). -/
example :
    let presence (code locale : String) :=
      messagePresence (((builtHeaderLocales (model (Json.arr #[Json.mkObj [("code", Json.str code)]]))).toOption.getD []).map (·.key))
        ((localizedTextValue (Json.arr #[Json.mkObj [("locale", Json.str locale), ("text", "t")]])).toOption.getD [])
    (presence "en-US" "en_US").prefixed = [] ∧ (presence "en_US" "en-US").prefixed = [] ∧
    (presence "en" "en_US").prefixed = [.errorMessageMissing] := by
  native_decide

private def hintField (locales : List String) : Json :=
  Json.mkObj [("type", "Field"), ("id", "/P/H"), ("name", "H"), ("Field", Json.mkObj [("fieldType", Json.mkObj [
    ("type", "StringType"), ("StringType", Json.mkObj [("hintList", Json.arr (locales.map fun locale =>
      Json.mkObj [("locale", Json.str locale), ("values", Json.arr #["a"])]).toArray)])])])]

/-- Two hint-list entries for one locale fail the build, "en_US" beside `en-US` included (spec/01 §1.2),
while entries for two locales do not; a hint-list locale outside the represented profile is an error. -/
example :
    let read (locales : List String) :=
      fieldTypeDeclarationNotifications (declaring [] [hintField locales]) fun _ => .compiled fun _ => true
    let labels (locales : List String) := ((read locales).toOption.getD []).map (·.1)
    labels ["en_US", "en-US"] = [modelNotBuiltLabel] ∧ !(labels ["en_US", "de_DE"]).contains modelNotBuiltLabel ∧
    (read ["US", "_US"]).isOk = false := by
  native_decide

private def unreadableField : Json :=
  Json.mkObj [("type", "Field"), ("id", "/P/S"), ("name", "S"), ("Field", Json.mkObj [("fieldType", Json.mkObj [
    ("type", "StringType"), ("StringType", Json.mkObj [("minLength", "x")])])])]

/-- A read error answers ahead of a declared locale's build failure, the Kernel reading a model before it
builds one (spec/01 §1.2): the declaration reader refuses a repeated declared locale beside an unreadable
member as it refuses the member alone, while the repeat alone is an unbuilt model. -/
example :
    let read (codes : List String) (elements : List Json) :=
      fieldTypeDeclarationNotifications (declaring codes elements) fun _ => .compiled fun _ => true
    (read ["en_US"] [unreadableField]).isOk = false ∧ (read [] [unreadableField]).isOk = false ∧
    ((read ["en_US"] []).toOption.getD []).map (·.1) = [modelNotBuiltLabel] := by
  native_decide

/-- The
[locale identity capture](../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/MANIFEST.sha256)'s
models, checked by `dmtool model check` on kernel 31.3.1 beside a declared "en_US" (and "de_DE" in the spelling rows). -/
private def localeIdentity : List (String × String) := [
  ("LcHintHyph", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcHintHyph.json"),
  ("LcHintDecl", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcHintDecl.json"),
  ("LcHintUnd", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcHintUnd.json"),
  ("LcEnumSplit", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcEnumSplit.json"),
  ("LcEnumDup", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcEnumDup.json"),
  ("LcEnumCtl", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcEnumCtl.json"),
  ("LcSpellFirst", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcSpellFirst.json"),
  ("LcSpellSecond", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcSpellSecond.json"),
  ("LcSpellBoth", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcSpellBoth.json"),
  ("LcSpellNone", include_str "../../../evidence/kernel-31.3.1/captures/fc13-locale-identity-2026-11-25/LcSpellNone.json")]

private def declarationLabels (text : String) : Option (List String) :=
  match Json.parse text with
  | .ok json => (fieldTypeDeclarationNotifications json fun _ => .compiled fun _ => true).toOption.map
      (·.map Prod.fst)
  | .error _ => none

/-- The parsed locale identity holds on a hint list's value laws and on Enumeration label counting: an
`en-US` hint value past the maximum length is judged under the declared "en_US", and labels split between
`en-US` and "en_US" count as one locale, a shared text drawing the duplicate class. An undeclared locale's
message parameter needs its spelling in one declared text only, the first or the second, while no declared
spelling leaves no model (spec/11 §A.1). -/
example : localeIdentity.map (fun (name, text) => (name, declarationLabels text)) = [
    ("LcHintHyph", some ["MVK_VALUE_TOO_LONG"]), ("LcHintDecl", some ["MVK_VALUE_TOO_LONG"]),
    ("LcHintUnd", some []), ("LcEnumSplit", some []), ("LcEnumDup", some ["MVK_DISPLAY_VALUES_DUPLICATE"]),
    ("LcEnumCtl", some ["MVK_INTERNAL_VALUES_AND_DISPLAY_VALUES"]),
    ("LcSpellFirst", some []), ("LcSpellSecond", some []),
    ("LcSpellBoth", some []), ("LcSpellNone", some [modelNotBuiltLabel])] := by
  native_decide

/-- A hint list's locale is read by the same parser as a message's: a spelling it refuses, "en_us", "EN_US",
"english" or "en_US#x", leaves no model, as the Kernel's DM-JSON binding refuses each, while "en_US" and the
undeclared "de_DE" are read ([capture](../../../evidence/kernel-31.3.1/captures/fc13-hint-locale-refusal-2026-11-25/)). -/
example : [include_str "../../../evidence/kernel-31.3.1/captures/fc13-hint-locale-refusal-2026-11-25/LhLowerCountry.json", include_str "../../../evidence/kernel-31.3.1/captures/fc13-hint-locale-refusal-2026-11-25/LhUpperLanguage.json", include_str "../../../evidence/kernel-31.3.1/captures/fc13-hint-locale-refusal-2026-11-25/LhWord.json", include_str "../../../evidence/kernel-31.3.1/captures/fc13-hint-locale-refusal-2026-11-25/LhHash.json", include_str "../../../evidence/kernel-31.3.1/captures/fc13-hint-locale-refusal-2026-11-25/LhDecl.json", include_str "../../../evidence/kernel-31.3.1/captures/fc13-hint-locale-refusal-2026-11-25/LhUnd.json"].map declarationLabels =
    [none, none, none, none, some ["MVK_VALUE_TOO_LONG"], some []] := by
  native_decide

/-- A model declaring an unused local String type whose one hint entry has `locale` and `values`. -/
private def unusedHintDefinition (locale : String) (values : List Json) : Json :=
  let content := (declaring []).getObjValD "content"
  (declaring []).setObjVal! "content" <| content.setObjVal! "typeDefinitions" <| Json.arr #[Json.mkObj [
    ("id", "DockCode"), ("name", "DockCode"), ("fieldType", Json.mkObj [("type", "StringType"),
      ("StringType", Json.mkObj [("hintList", Json.arr #[Json.mkObj [
        ("locale", Json.str locale), ("values", Json.arr values.toArray)]])])])]]

/-- An unused local type definition's hint locale is read as a used one's: "en_us" leaves no model and a
spelling outside the represented profile is refused by name, retained values or none, while "en_US" builds
(a12-dmkits `mfz2` `type-local-false` rows; on kernel 31.3.1 a JDK-tagged spelling fails only with values,
the profile refusing it either way). -/
example : [("en_US", ["AB"]), ("en_US", []), ("en_us", ["AB"]), ("en_us", []), ("ÉÉ", ["AB"]),
      ("ja_JP_JP", ["AB"]), ("ja_JP_JP", []), ("th_TH_TH", ["AB"])].map
      (fun (locale, values) => verdict (unusedHintDefinition locale (values.map Json.str))) =
    [some .builds, some .builds, some .unreadable, some .unreadable, some .outsideProfile,
      some .outsideProfile, some .outsideProfile, some .outsideProfile] := by
  native_decide

/-- An unused local type definition's pattern message is bound as a used one's: "en_us" leaves no model while
"en_US" builds (a12-dmkits `6lk2` row `unused/message-locale`, kernel 31.3.1). -/
example : ["en_US", "en_us"].map (fun locale =>
      let content := (declaring []).getObjValD "content"
      verdict <| (declaring []).setObjVal! "content" <| content.setObjVal! "typeDefinitions" <| Json.arr #[Json.mkObj [
        ("id", "DockCode"), ("name", "DockCode"), ("fieldType", Json.mkObj [("type", "StringType"),
          ("StringType", Json.mkObj [("pattern", "QZ"), ("errorMessage", Json.arr #[Json.mkObj [
            ("locale", Json.str locale), ("text", "Use capitals.")]])])])]]) =
    [some .builds, some .unreadable] := by
  native_decide

/-- A field message under a three-letter language beside another language is refused as outside the represented
profile, the Kernel merging its complaints by the languages' display names (a12-dmkits `yojg` §1), while two
two-letter languages, two regions of one, or the same declaration without a message are read. -/
example :
    let field (messages : List (String × String)) := Json.mkObj [("type", "Field"), ("id", "/P/D"), ("name", "D"),
      ("Field", Json.mkObj [("fieldType", Json.mkObj [("type", "StringType"), ("StringType", Json.mkObj [
        ("pattern", "QZ"), ("errorMessage", Json.arr (messages.map fun (locale, text) =>
          Json.mkObj [("locale", Json.str locale), ("text", Json.str text)]).toArray)])])])]
    let read (codes : List String) (messages : List (String × String)) :=
      fieldTypeDeclarationNotifications (declaring codes [field messages]) fun _ => .compiled fun _ => true
    let refused (result : Except String (List (String × String))) := match result with
      | .error message => failed message == .outsideProfile
      | .ok _ => false
    (refused (read ["eng"] [("en_US", "A\tB"), ("eng", "C\tD")]) &&
      refused (read ["deu"] [("en_US", "Use capitals.")]) &&
      (read ["eng"] []).isOk && (read ["de_DE"] [("en_US", "A\tB"), ("de_DE", "C\tD")]).isOk &&
      (read ["en_GB"] [("en_US", "A\tB"), ("en_GB", "C\tD")]).isOk) = true := by
  native_decide

end A12Kernel.Dm.HeaderLocaleLocks
