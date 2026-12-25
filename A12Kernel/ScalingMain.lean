import Lean.Data.Json
import A12Kernel.Reference.Dm.ComputeCapture
import A12Kernel.Reference.Dm.SampleAcceptance

/-! # The scaling guard

Owner direction of 2026-11-15 made performance and scalability the top priority, after the 407-field capture
model `QStarOps` cost over a minute per document in the native reference while the 119-field `QSeams` cost
about two seconds ([PLAN](../docs/PLAN.md#performance-and-scalability)). A capture model's size grows with
the controls it carries, so a cost superlinear in the model's size turns a larger model into a lock that never
finishes.

This guard builds one model per size from `size` copies of a fixed block: a three-slot repeatable group of two
Numbers and a row computation, a root `Sum` over its star, a root table whose alternatives read the star
unfiltered and filtered, a root chain step reading the previous block's, a root chain authored backwards, a root computation guarded by a group's presence, a root Date copy guarded by a Date comparison, one by a String first filled value's and one by a keyed group's presence, a filtered root Date maximum, Number first filled value plus one, a day difference plus one, a filtered shift's year plus one, a filtered `SumOfTerms`, a `SumOfProducts` and a starred group count each plus one, one filtered by a keyed group's subgroup presence, Number sum, String, Enumeration and Date first filled value and Date shifted by a filtered sum, token count, Boolean count or distinct Date count, a Number and a Date root computation reading a keyed group's value, a String row step, a row `Time(...)`, a row Date maximum over its own group filtered by a root field, an Enumeration copy, validation rules over a root field, a
starred group list, a nonrepeatable group's presence, a row's repetition and uniqueness and two fields' `Sum`, row rules reading a group's presence, a `FirstFilledValue` token, an `@From` uniqueness, a value uniqueness, a filtered `SumOfTerms`, a starred group count and a filtered Date maximum, which list their reads only by their own families, and two keyed sibling groups joined by one parallel rule and one
computation, beside
one fixed nonrepeatable group nominating an index. Only the size
varies, so a phase's time ratio between two sizes is its growth: about 2 when the size doubles for a linear
phase, 4 for a quadratic one. Each phase runs through the reader's real route: per model, reading it, lowering
and planning its computations and checking its rules; per document, the computations with their formal-error
channel and full validation's acceptance. A separate model, `selectedModel`, grows a document's rows
under one rule whose error placement resolves an index key per firing, and `columnModel` grows the indexed
rows under one parent, each reading a key through their column, `keyedRowsModel` grows the rows a Number, a String, an
Enumeration and a Date computation read a key from and the rows two computations copy a joined row into, `starModel` grows the parents a rule reads
the rows below through a star, `nestedModel` grows the outer rows and the inner rows each declares under
a rule over the inner rows, `joinedModel` grows the parallel rules over one pair of keyed groups with the
model's fields, and `domainModel` grows one Enumeration's stored tokens under a fixed number of rows. A ratio is judged only when the larger time is long enough to measure, so a fast phase cannot fail
on timer noise. Ratios, not absolute times, are judged, so the verdict does not depend on the machine. -/

namespace A12Kernel.Scaling

open Lean A12Kernel A12Kernel.Dm ComputeCapture

private def number (maximum : Nat) : Json :=
  Json.mkObj [("fieldType", Json.mkObj [("type", "NumberType"), ("NumberType", Json.mkObj [
    ("maxFractionalDigits", (0 : Nat)), ("minValue", (0 : Nat)), ("maxValue", maximum)])])]

private def field (group name : String) (maximum : Nat := 9999) : Json :=
  Json.mkObj [("type", "Field"), ("id", s!"{group}/{name}"), ("name", name), ("Field", number maximum)]

private def stringField (group name : String) : Json :=
  Json.mkObj [("type", "Field"), ("id", s!"{group}/{name}"), ("name", name), ("Field", Json.mkObj [
    ("fieldType", Json.mkObj [("type", "StringType"), ("StringType", Json.mkObj [("maxLength", (50 : Nat))])])])]

private def typedField (group name : String) (fieldType : Json) : Json :=
  Json.mkObj [("type", "Field"), ("id", s!"{group}/{name}"), ("name", name), ("Field", Json.mkObj [("fieldType", fieldType)])]

private def enumerationType : Json :=
  Json.mkObj [("type", "EnumerationType"), ("EnumerationType", Json.mkObj [("values", Json.arr #[
    Json.mkObj [("value", "A")], Json.mkObj [("value", "B")]])])]

private def dateType : Json := Json.mkObj [("type", "DateType"), ("DateType", Json.mkObj [("format", "yyyy-MM-dd")])]

private def computation (group name target : String) (alternatives : List (Option String × String)) : Json :=
  Json.mkObj [("type", "Computation"), ("id", s!"{group}/{name}"), ("name", name), ("Computation", Json.mkObj [
    ("computedFieldRelPath", s!"../{target}"),
    ("computationAlternatives", Json.arr (alternatives.map fun (guard, operation) =>
      Json.mkObj ((guard.map fun text => [("precondition", Json.str text)]).getD [] ++
        [("operation", Json.str operation)])).toArray),
    ("errorMessage", Json.arr #[Json.mkObj [("locale", "en_US"), ("text", name)]])])]

private def rule (group name target condition : String) : Json :=
  Json.mkObj [("type", "Rule"), ("id", s!"{group}/{name}"), ("name", name), ("Rule", Json.mkObj [
    ("errorEntityRelPath", s!"../{target}"), ("errorCode", name), ("errorCondition", condition),
    ("severity", "ERROR"), ("errorMessage", Json.arr #[Json.mkObj [("locale", "en_US"), ("text", name)]])])]

/-- A repeatable group `/P/{name}` indexed by its field `K`, which a parallel rule joins on, holding a Date a
root computation copies and a root extremum and rule read by key, and a nonrepeatable group `G` whose presence a
parallel rule reads, beside the fields `extra` adds. -/
private def keyed (name : String) (extra : List Json := []) : Json :=
  Json.mkObj [("type", "Group"), ("id", s!"/P/{name}"), ("name", name), ("Group", Json.mkObj [
    ("repeatability", (3 : Nat)), ("indexFieldName", "K"),
    ("elements", Json.arr <| (extra ++ [field s!"/P/{name}" "K" 99, field s!"/P/{name}" "V", typedField s!"/P/{name}" "D" dateType,
      Json.mkObj [("type", "Group"), ("id", s!"/P/{name}/G"), ("name", "G"), ("Group", Json.mkObj [
        ("elements", Json.arr #[field s!"/P/{name}/G" "W"])])]]).toArray)])]

/-- Block `i`'s elements in the root group `/P`. -/
private def block (i : Nat) : List Json :=
  let r := s!"R{i}"
  let previous := if i == 1 then "[A]" else s!"[C{i - 1}]"
  [Json.mkObj [("type", "Group"), ("id", s!"/P/{r}"), ("name", r), ("Group", Json.mkObj [
      ("repeatability", (3 : Nat)), ("elements", Json.arr #[field s!"/P/{r}" "X" 99, field s!"/P/{r}" "K" 99,
        field s!"/P/{r}" "Z", computation s!"/P/{r}" "ZComp" "Z" [(none, "[X] + 1")],
        typedField s!"/P/{r}" "W" dateType, computation s!"/P/{r}" "WComp" "W" [(none, s!"[../E{i}]")],
        typedField s!"/P/{r}" "En" enumerationType,
        typedField s!"/P/{r}" "Bo" (Json.mkObj [("type", "BooleanType")]),
        stringField s!"/P/{r}" "XS", computation s!"/P/{r}" "XSComp" "XS" [(none, "FieldValueAsString(X)")],
        typedField s!"/P/{r}" "Hr" (Json.mkObj [("type", "StringType"), ("StringType", Json.mkObj [("maxLength", (2 : Nat)), ("pattern", "[0-9]+")])]),
        typedField s!"/P/{r}" "Tm" (Json.mkObj [("type", "TimeType"), ("TimeType", Json.mkObj [("format", "HH:mm:ss")])]),
        computation s!"/P/{r}" "TmComp" "Tm" [(none, "Time(Hr,Hr)")],
        typedField s!"/P/{r}" "Wx" dateType, computation s!"/P/{r}" "WxComp" "Wx" [(none, s!"MaxValue(/P/{r}*/W Having [/P/{r}/K] > [K])")]])])],
    rule "/P" s!"cr{i}" s!"{r}/X" s!"CurrentRepetition({r}) > 2 And FieldFilled({r}/X)",
    rule "/P" s!"u{i}" s!"{r}/K" s!"RepetitionNotUnique({r}/K)",
    rule "/P" s!"p{i}" s!"{r}/X" s!"GroupFilled(F{i}) And [{r}/X] > 1000",
    rule "/P" s!"t{i}" s!"{r}/X" s!"FirstFilledValue({r}/XS, O{i}) == \"x\" And [{r}/X] > 1000",
    rule "/P" s!"q{i}" s!"{r}/K" s!"RepetitionNotUnique({r}/K, {r}/X @From {r})",
    rule "/P" s!"w{i}" s!"{r}/X" s!"FieldValuesNotUnique({r}/X, {r}/K)",
    rule "/P" s!"a{i}" s!"S{i}" s!"Sum(S{i}, M{i}) > 9000",
    rule "/P" s!"ot{i}" s!"{r}/X" s!"SumOfTerms(L{i}* Having [L{i}/V] > 4, [L{i}/V]) > 5 And [{r}/X] > 1000",
    rule "/P" s!"og{i}" s!"{r}/X" s!"NumberOfFilledGroups(F{i}, L{i}*) > 5 And [{r}/X] > 1000",
    rule "/P" s!"oy{i}" s!"{r}/X" s!"MaxValue(L{i}*/D Having [L{i}/V] > 4) > [Fx{i}] And [{r}/X] > 1000",
    typedField "/P" s!"Ea{i}" enumerationType, typedField "/P" s!"Eb{i}" enumerationType,
    computation "/P" s!"Eb{i}Comp" s!"Eb{i}" [(none, s!"[Ea{i}]")],
    field "/P" s!"S{i}", field "/P" s!"M{i}", field "/P" s!"C{i}",
    computation "/P" s!"S{i}Comp" s!"S{i}" [(none, s!"Sum({r}*/X)")],
    computation "/P" s!"M{i}Comp" s!"M{i}" [(some s!"NoFieldFilled({r}*/X)", "0"),
      (some s!"MaxValue({r}*/X Having [{r}/K] > 4) > 4", "1")],
    computation "/P" s!"C{i}Comp" s!"C{i}" [(none, s!"{previous} + 1")],
    field "/P" s!"G{i}", computation "/P" s!"G{i}Comp" s!"G{i}" [(some s!"GroupFilled(F{i})", s!"[S{i}] + 1")],
    typedField "/P" s!"Fx{i}" dateType, computation "/P" s!"Fx{i}Comp" s!"Fx{i}" [(none, s!"MaxValue({r}*/W Having [{r}/K] > 4)")],
    field "/P" s!"Fs{i}", computation "/P" s!"Fs{i}Comp" s!"Fs{i}" [(none, s!"Sum({r}*/X Having [{r}/K] > 4)")],
    stringField "/P" s!"Ff{i}", computation "/P" s!"Ff{i}Comp" s!"Ff{i}" [(none, s!"FirstFilledValue({r}*/XS Having [{r}/K] > 4)")],
    typedField "/P" s!"Fe{i}" enumerationType, computation "/P" s!"Fe{i}Comp" s!"Fe{i}" [(none, s!"FirstFilledValue({r}*/En Having [{r}/K] > 4)")],
    typedField "/P" s!"Fd{i}" dateType, computation "/P" s!"Fd{i}Comp" s!"Fd{i}" [(none, s!"FirstFilledValue({r}*/W Having [{r}/K] > 4)")],
    typedField "/P" s!"Ft{i}" dateType, computation "/P" s!"Ft{i}Comp" s!"Ft{i}" [(none, s!"AddDays(Fx{i}, NumberOfValueInFields(\"x\" In {r}*/XS Having [{r}/K] > 4))")],
    typedField "/P" s!"Fb{i}" dateType, computation "/P" s!"Fb{i}Comp" s!"Fb{i}" [(none, s!"AddDays(Fx{i}, NumberOfValueInFields(True In {r}*/Bo Having [{r}/K] > 4))")],
    typedField "/P" s!"Fn{i}" dateType, computation "/P" s!"Fn{i}Comp" s!"Fn{i}" [(none, s!"AddDays(Fx{i}, NumberOfDifferentValues({r}*/W Having [{r}/K] > 4))")],
    typedField "/P" s!"Fg{i}" dateType, computation "/P" s!"Fg{i}Comp" s!"Fg{i}" [(none, s!"MaxValue(L{i}*/D Having GroupFilled(L{i}/G))")],
    typedField "/P" s!"Gs{i}" dateType, computation "/P" s!"Gs{i}Comp" s!"Gs{i}" [(some s!"[Fx{i}] > [E{i}]", s!"[E{i}]")],
    typedField "/P" s!"Kg{i}" dateType, computation "/P" s!"Kg{i}Comp" s!"Kg{i}" [(some s!"GroupFilled(L{i}/G For A)", s!"[E{i}]")],
    typedField "/P" s!"Gt{i}" dateType, computation "/P" s!"Gt{i}Comp" s!"Gt{i}" [(some s!"FirstFilledValue(O{i}, N{i}) == \"x\"", s!"[E{i}]")],
    field "/P" s!"Dd{i}", computation "/P" s!"Dd{i}Comp" s!"Dd{i}" [(none, s!"DifferenceInDays(Fx{i}, Fd{i}) + 1")],
    field "/P" s!"Dy{i}", computation "/P" s!"Dy{i}Comp" s!"Dy{i}" [(none, s!"YearFromDate(AddDays(Fx{i}, Sum({r}*/X Having [{r}/K] > 4))) + 1")],
    field "/P" s!"St{i}", computation "/P" s!"St{i}Comp" s!"St{i}" [(none, s!"SumOfTerms({r}* Having [{r}/K] > 4, [{r}/X]) + 1")],
    field "/P" s!"Sp{i}", computation "/P" s!"Sp{i}Comp" s!"Sp{i}" [(none, s!"SumOfProducts({r}*/X, {r}*/K) + 1")],
    field "/P" s!"Ng{i}", computation "/P" s!"Ng{i}Comp" s!"Ng{i}" [(none, s!"NumberOfFilledGroups(F{i}, {r}*) + 1")],
    field "/P" s!"Fv{i}", computation "/P" s!"Fv{i}Comp" s!"Fv{i}" [(none, s!"FirstFilledValue({r}*/X Having [{r}/K] > 4) + 1")],
    typedField "/P" s!"Fa{i}" dateType, computation "/P" s!"Fa{i}Comp" s!"Fa{i}" [(none, s!"AddDays(Fx{i}, Sum({r}*/X Having [{r}/K] > 4))")],
    field "/P" s!"T{i}", computation "/P" s!"T{i}Comp" s!"T{i}" [(none, s!"[L{i}/V For A] + 1")],
    typedField "/P" s!"E{i}" dateType, computation "/P" s!"E{i}Comp" s!"E{i}" [(none, s!"[L{i}/D For A]")],
    stringField "/P" s!"O{i}", stringField "/P" s!"N{i}",
    computation "/P" s!"N{i}Comp" s!"N{i}" [(none, s!"[O{i}] + [O{i}]")],
    rule "/P" s!"v{i}" s!"S{i}" s!"FieldFilled(S{i}) And [S{i}] > 250",
    rule "/P" s!"g{i}" s!"S{i}" s!"AtLeastOneGroupFilled({r}*) And [S{i}] > 250",
    Json.mkObj [("type", "Group"), ("id", s!"/P/F{i}"), ("name", s!"F{i}"), ("Group", Json.mkObj [
      ("elements", Json.arr #[field s!"/P/F{i}" "Y"])])],
    rule "/P" s!"f{i}" s!"S{i}" s!"GroupFilled(F{i}) And [S{i}] > 250",
    -- A Number computation joining its sibling by key: listing the joined groups and building their view per
    -- step planned one per block in 4.0 and 15.4G instructions beyond the model without it at 256 and 512
    -- blocks, then in 0.65 and 1.57G, shared per joined set (`JoinedViews`, 2026-11-29).
    keyed s!"L{i}" [field s!"/P/L{i}" "N", computation s!"/P/L{i}" "NComp" "N" [(none, s!"[/P/Q{i}/V] + [V]")]],
    keyed s!"Q{i}",
    rule "/P" s!"j{i}" s!"L{i}/V" s!"FieldFilled(L{i}/V) And FieldNotFilled(Q{i}/V)",
    rule "/P" s!"k{i}" s!"L{i}/V" s!"FieldFilled(L{i}/V) And GroupFilled(L{i}/G) And FieldNotFilled(Q{i}/V)",
    rule "/P" s!"n{i}" s!"S{i}" s!"[L{i}/V For A] > 2 And [S{i}] > 250",
    typedField "/P" s!"H{i}" dateType, computation "/P" s!"H{i}Comp" s!"H{i}" [(none, s!"MinValue(L{i}/D For A, Q{i}/D For A)")],
    rule "/P" s!"x{i}" s!"E{i}" s!"MinValue(L{i}/D For A, Q{i}/D For A) == [E{i}]",
    stringField "/P" s!"FF{i}", computation "/P" s!"FF{i}Comp" s!"FF{i}" [(none, s!"FirstFilledValue(O{i}, N{i})")],
    typedField "/P" s!"Ec{i}" enumerationType, computation "/P" s!"Ec{i}Comp" s!"Ec{i}" [(none, s!"FirstFilledValue(Ea{i}, Eb{i})")]]

/-- A model whose root group `/P` holds `elements`, as model JSON text. -/
private def modelOf (elements : List Json) : String :=
  (Json.mkObj [
    ("header", Json.mkObj [("id", "Scaling_DM"), ("modelType", "document"), ("modelVersion", "29.8.0"),
      ("locales", Json.arr #[Json.mkObj [("code", "en_US")]]), ("labels", Json.arr #[]),
      ("annotations", Json.arr #[]), ("modelReferences", Json.arr #[])]),
    ("content", Json.mkObj [
      ("modelInfo", Json.mkObj [("name", "Scaling_DM"), ("variant", "cockpit"), ("revision", "Arbeitsversion"),
        ("immutable", false)]),
      ("modelConfig", Json.mkObj [("decimalSeparator", "."), ("timeZone", "Europe/Berlin"),
        ("conditionLanguage", Json.mkObj [("code", "en_US")])]),
      ("modelRoot", Json.mkObj [("rootGroups", Json.arr #[Json.mkObj [("type", "Group"), ("id", "/P"),
        ("name", "P"), ("Group", Json.mkObj [("repeatability", (1 : Nat)),
          ("elements", Json.arr elements.toArray)])]])])])]).compress

/-- A root chain authored backwards, each step before the step it reads: an order-dependent pass would take
one round per step. -/
private def backwardChain (size : Nat) : List Json :=
  (List.range size).reverse.flatMap fun i =>
    let previous := if i == 0 then "[A]" else s!"[D{i}]"
    [field "/P" s!"D{i + 1}", computation "/P" s!"D{i + 1}Comp" s!"D{i + 1}" [(none, s!"{previous} + 1")]]

/-- A nonrepeatable group nominating an index and holding a computed field. Its generated check reads the
group's content, so a run that read every block's keys through the input's preliminaries only when the model
nominated no such index computed in 37.4 and 146.4G instructions beyond its planning at 128 and 256 blocks;
sharing all but this nomination's selections, in 1.64, 3.27 and 6.71G at 128, 256 and 512 (2026-11-29). -/
private def nominatedGroup : Json :=
  Json.mkObj [("type", "Group"), ("id", "/P/NX"), ("name", "NX"), ("Group", Json.mkObj [
    ("indexFieldName", "K"), ("elements", Json.arr #[field "/P/NX" "K" 99, field "/P/NX" "V",
      computation "/P/NX" "VComp" "V" [(none, "[/P/A] + 1")]])])]

/-- The model of `size` blocks, as model JSON text. -/
def modelText (size : Nat) : String :=
  modelOf (field "/P" "A" :: nominatedGroup :: (List.range size).flatMap (block ·.succ) ++ backwardChain size)

/-- A document filling every block's repeatable groups with two rows: the filter keeps one of the first group's,
and the parallel rule fires on one of the keyed pairs. -/
def document (size : Nat) : Json :=
  let block (i : Nat) : List (String × Json) := [
    (s!"R{i + 1}", Json.arr #[Json.mkObj [("X", (i % 50 : Nat)), ("K", (5 : Nat))],
      Json.mkObj [("X", (7 : Nat)), ("K", (2 : Nat))]]),
    (s!"L{i + 1}", Json.arr #[Json.mkObj [("K", (1 : Nat)), ("V", (3 : Nat)), ("D", "2020-01-02"),
      ("G", Json.mkObj [("W", (5 : Nat))])],
      Json.mkObj [("K", (2 : Nat))]]),
    (s!"Q{i + 1}", Json.arr #[Json.mkObj [("K", (1 : Nat))], Json.mkObj [("K", (2 : Nat)), ("V", (4 : Nat))]])]
  Json.mkObj [("P", Json.mkObj (("A", (1 : Nat)) :: (List.range size).flatMap block))]

/-- The `selected` phase's model: `parents` rows, each holding a key and an indexed group of rows. A rule
over the parents places its error on the indexed row its key names, so every firing resolves that key
through the document's message cache. -/
def selectedModel (parents : Nat) : FlatModel := {
  fields := [
    { id := 1, name := "Key", groupPath := ["Form", "Parents"], repeatableScope := [1],
      policy := { kind := .enumeration }, enumeration := some { storedTokens := ["a", "b"] } },
    { id := 2, name := "Anchor", groupPath := ["Form", "Parents"], repeatableScope := [1],
      policy := { kind := .number { scale := 0, signed := true } } },
    { id := 3, name := "Id", groupPath := ["Form", "Parents", "Rows"], repeatableScope := [1, 10],
      policy := { kind := .enumeration }, enumeration := some { storedTokens := ["a", "b"], defaultStoredToken := some "a" } },
    { id := 4, name := "N", groupPath := ["Form", "Parents", "Rows"], repeatableScope := [1, 10],
      policy := { kind := .number { scale := 0, signed := true } } }]
  repeatableGroups := [
    { level := 1, path := ["Form", "Parents"], repeatability := some parents },
    { level := 10, path := ["Form", "Parents", "Rows"], repeatability := some 3, indexField := some 3 }] }

/-- Full validation of the key-selected rule over `parents` firing rows, from the document's JSON: the
number of messages it fires. Building the message cache per firing, and resolving each key by scanning
the cache's whole population, made it grow with the document's size cubed; reading each staged default
and preliminary finding by scanning their lists made it quadratic (2026-11-16). -/
def selectedRun (parents : Nat) : Option Nat := do
  let flat := selectedModel parents
  let dm : DmModel := { flat, rules := [], computations := [], conditionLanguage := "en_US", refusals := [] }
  let row (key : String) : Json := Json.mkObj [("Id", Json.str key), ("N", Json.str "5")]
  -- An empty key under several rows is a mandatory finding; a lone row's empty key stages the default.
  let parent (i : Nat) : Json :=
    if i % 2 == 0 then Json.mkObj [("Key", Json.str "b"), ("Anchor", Json.str "1"),
      ("Rows", Json.arr #[row "a", row "b", row ""])]
    else Json.mkObj [("Key", Json.str "a"), ("Anchor", Json.str "1"), ("Rows", Json.arr #[row ""])]
  let raw ← (readDocument dm (Json.mkObj [("Form", Json.mkObj [("Parents",
    Json.arr ((List.range parents).map parent).toArray)])])).toOption
  let prepared ← (prepareFlatStringContext fixedWorld builtinStringPatternCompiler flat).toOption
  let document ← (checkDocument prepared "en_US" raw.data).toOption
  let rule ← (checkRule dm .english {
    group := ["Form", "Parents"], name := "Selected", errorCode := "SELECTED",
    severity := "ERROR", errorEntityRelPath := "../Rows/N",
    condition := "FieldFilled(Anchor) Or [Rows/N For Key] > 0" } fixedWorld).toOption
  let input := FullValidationInput.ofPreliminary (← document.applyFullIndexPreliminary.toOption)
  (runRuleWith fixedWorld input rule).toOption.map (·.length)


/-- The `column` phase's model: one parent holding `rows` rows indexed by a Number field, and a key beside
them. -/
def columnModel (rows : Nat) : FlatModel := {
  fields := [
    { id := 1, name := "Key", groupPath := ["Form", "Parents"], repeatableScope := [1],
      policy := { kind := .number { scale := 0, signed := true } } },
    { id := 3, name := "Id", groupPath := ["Form", "Parents", "Rows"], repeatableScope := [1, 10],
      policy := { kind := .number { scale := 0, signed := true } } },
    { id := 4, name := "N", groupPath := ["Form", "Parents", "Rows"], repeatableScope := [1, 10],
      policy := { kind := .number { scale := 0, signed := true } } }]
  repeatableGroups := [
    { level := 1, path := ["Form", "Parents"], repeatability := some 1 },
    { level := 10, path := ["Form", "Parents", "Rows"], repeatability := some rows, indexField := some 3 }] }

/-- Full validation of a rule reading the parent's key through the indexed column from each of `rows` rows,
as a field and as a keyed group's field list: the number of messages it fires. Each read rebuilt and
projected the column, appending each row's entry to the end of it, and the index field's uniqueness tested
every pair of rows, so the run grew with the rows cubed (2026-11-17); the list rebuilt it per read after the
field no longer did, so it grew with the rows squared (2026-11-27). -/
def columnRun (rows : Nat) : Option Nat := do
  let flat := columnModel rows
  let dm : DmModel := { flat, rules := [], computations := [], conditionLanguage := "en_US", refusals := [] }
  let row (i : Nat) : Json := Json.mkObj [("Id", Json.str (toString (i + 1))), ("N", Json.str "5")]
  let raw ← (readDocument dm (Json.mkObj [("Form", Json.mkObj [("Parents",
    Json.arr #[Json.mkObj [("Key", Json.str "1"), ("Rows", Json.arr ((List.range rows).map row).toArray)]])])])).toOption
  let prepared ← (prepareFlatStringContext fixedWorld builtinStringPatternCompiler flat).toOption
  let document ← (checkDocument prepared "en_US" raw.data).toOption
  let rule ← (checkRule dm .english {
    group := ["Form", "Parents"], name := "Column", errorCode := "COLUMN",
    severity := "ERROR", errorEntityRelPath := "../Rows/N",
    condition := "[Rows/N] > 0 And [Rows/N For Key] > 0 And AllFieldsFilled(Rows For Key)" } fixedWorld).toOption
  let input := FullValidationInput.ofPreliminary (← document.applyFullIndexPreliminary.toOption)
  (runRuleWith fixedWorld input rule).toOption.map (·.length)

/-- The `nested` phase's model: `rows` rows of `/Form/Bins`, indexed by `Code`, each declaring room for
`rows` rows of `/Form/Bins/Slots`. -/
def nestedModel (rows : Nat) : FlatModel := {
  fields := [
    { id := 1, name := "Code", groupPath := ["Form", "Bins"], repeatableScope := [1], policy := { kind := .string } },
    { id := 3, name := "Qty", groupPath := ["Form", "Bins", "Slots"], repeatableScope := [1, 10],
      policy := { kind := .number { scale := 0, signed := true } } }]
  repeatableGroups := [
    { level := 1, path := ["Form", "Bins"], repeatability := some rows, indexField := some 1 },
    { level := 10, path := ["Form", "Bins", "Slots"], repeatability := some rows }] }

/-- Full validation of a rule over the inner rows of `rows` outer rows, each holding two: whether it fires. The rule's row domain tested every declared inner slot
under each outer row, so the run grew with the rows times the inner capacity: 6.5, 24.6 and 94.9G
instructions beyond the binary's start at 1024, 2048 and 4096 rows, and 21.5G for four rows declaring room
for 1000000 (2026-11-29). -/
def nestedRun (rows : Nat) : Bool := Option.isSome do
  let flat := nestedModel rows
  let dm : DmModel := { flat, rules := [], computations := [], conditionLanguage := "en_US", refusals := [] }
  let slot : Json := Json.mkObj [("Qty", Json.str "5")]
  let bin (i : Nat) : Json := Json.mkObj [("Code", Json.str s!"k{i}"), ("Slots", Json.arr #[slot, slot])]
  let raw ← (readDocument dm (Json.mkObj [("Form", Json.mkObj [("Bins",
    Json.arr ((List.range rows).map bin).toArray)])])).toOption
  let prepared ← (prepareFlatStringContext fixedWorld builtinStringPatternCompiler flat).toOption
  let document ← (checkDocument prepared "en_US" raw.data).toOption
  let rule ← (checkRule dm .english {
    group := ["Form", "Bins", "Slots"], name := "Nested", errorCode := "NESTED",
    severity := "ERROR", errorEntityRelPath := "../Qty", condition := "[Qty] > 0" } fixedWorld).toOption
  let input := FullValidationInput.ofPreliminary (← document.applyFullIndexPreliminary.toOption)
  let fired ← (runRuleWith fixedWorld input rule).toOption
  if fired.isEmpty then none else pure ()

/-- The `rows` phase's model: `rows` rows of `/P/R`, each computing its `Z` from the `V` its own `X` selects
in `/P/L`, `rows` rows indexed by `K`. -/
def keyedRowsModel (rows : Nat) : String :=
  let group (name : String) (members : List (String × Json)) (elements : List Json) : Json :=
    Json.mkObj [("type", "Group"), ("id", s!"/P/{name}"), ("name", name),
      ("Group", Json.mkObj ([("repeatability", toJson rows)] ++ members ++ [("elements", Json.arr elements.toArray)]))]
  modelOf [group "L" [("indexFieldName", "K")] [field "/P/L" "K", field "/P/L" "V", stringField "/P/L" "W",
      typedField "/P/L" "E" enumerationType, typedField "/P/L" "D" dateType],
    group "R" [] [field "/P/R" "X", field "/P/R" "Z", computation "/P/R" "ZComp" "Z" [(none, "[../L/V For X] + 1")],
      stringField "/P/R" "S", computation "/P/R" "SComp" "S" [(none, "[../L/W For X]")],
      typedField "/P/R" "F" enumerationType, computation "/P/R" "FComp" "F" [(none, "[../L/E For X]")],
      typedField "/P/R" "T" dateType, computation "/P/R" "TComp" "T" [(none, "[../L/D For X]")]],
    group "D" [("indexFieldName", "J")] [field "/P/D" "J", stringField "/P/D" "Label", field "/P/D" "N"],
    group "Q" [("indexFieldName", "J")] [field "/P/Q" "J", stringField "/P/Q" "T",
      computation "/P/Q" "TComp" "T" [(none, "[/P/D/Label]")], field "/P/Q" "U",
      computation "/P/Q" "UComp" "U" [(none, "[/P/D/N] + 1")]]]

/-- A Number, a String, an Enumeration and a Date row computation, each reading a key through the indexed
column from each of `rows` rows, and a String and a Number computation in each of `rows` rows copying the row
of a parallel group their key joins: whether they plan and run. Each keyed read derived the index preliminary
and built the column, so the run grew with the rows squared (2026-11-27); the String one runs as a row step,
which projected the column per read (98 to 5343 ms from 25 to 200 rows, 2026-11-27); each joined target
resolved its join columns again (71 to 3634 and 93 to 5612 ms, 2026-11-27). An Enumeration or Date copy
evaluated its keyed read without the run's preliminaries, so root copies of one keyed read grew with the
computations times the rows (83 to 4773 and 85 to 5530 ms from 25 to 200 of each, 2026-11-27). -/
def keyedRowsRun (rows : Nat) : Bool :=
  let document := Json.mkObj [("P", Json.mkObj [
    ("L", Json.arr ((List.range rows).map fun i =>
      Json.mkObj [("K", (i + 1 : Nat)), ("V", (i : Nat)), ("W", s!"w{i}"), ("E", "A"), ("D", "2020-01-02")]).toArray),
    ("R", Json.arr ((List.range rows).map fun i => Json.mkObj [("X", (i + 1 : Nat))]).toArray),
    ("D", Json.arr ((List.range rows).map fun i => Json.mkObj [("J", (i + 1 : Nat)), ("Label", s!"d{i}"), ("N", (i : Nat))]).toArray),
    ("Q", Json.arr ((List.range rows).map fun i => Json.mkObj [("J", (i + 1 : Nat))]).toArray)])]
  match (parseModelJson (keyedRowsModel rows)).bind (readModel ·) with
  | .ok dm => ((planned? dm fixedWorld).bind fun planned => leanOutcomesPlanned dm planned document).isSome
  | .error _ => false

/-- A repeatable group of `parents` rows, each holding a repeatable group of two rows below it. -/
def starModel (parents : Nat) : FlatModel := {
  fields := [
    { id := 1, name := "Anchor", groupPath := ["Form", "Parents"], repeatableScope := [1],
      policy := { kind := .number { scale := 0, signed := true } } },
    { id := 4, name := "N", groupPath := ["Form", "Parents", "Rows"], repeatableScope := [1, 10],
      policy := { kind := .number { scale := 0, signed := true } } }]
  repeatableGroups := [
    { level := 1, path := ["Form", "Parents"], repeatability := some parents },
    { level := 10, path := ["Form", "Parents", "Rows"], repeatability := some 3 }] }

/-- The firings of a rule in the parent group whose `condition` reads the rows under its parent through a
star, over a document of `parents` parents. Each read validated, listed and numbered the rows of the whole
level rather than its parent's, so the reads grew with the parents squared (`validateAxisRows`,
`coordinatesAtFast`, 2026-11-17). -/
def starRun (parents : Nat) (condition : String) : Option Nat := do
  let flat := starModel parents
  let dm : DmModel := { flat, rules := [], computations := [], conditionLanguage := "en_US", refusals := [] }
  let row (filled : Bool) : Json := Json.mkObj [("N", Json.str (if filled then "5" else ""))]
  let parent (i : Nat) : Json := Json.mkObj [("Anchor", Json.str "1"),
    ("Rows", Json.arr #[row (i % 2 == 1), row (i % 2 == 1)])]
  let raw ← (readDocument dm (Json.mkObj [("Form", Json.mkObj [("Parents",
    Json.arr ((List.range parents).map parent).toArray)])])).toOption
  let prepared ← (prepareFlatStringContext fixedWorld builtinStringPatternCompiler flat).toOption
  let document ← (checkDocument prepared "en_US" raw.data).toOption
  let rule ← (checkRule dm .english {
    group := ["Form", "Parents"], name := "Star", errorCode := "STAR",
    severity := "ERROR", errorEntityRelPath := "../Anchor", condition } fixedWorld).toOption
  let input := FullValidationInput.ofPreliminary (← document.applyFullIndexPreliminary.toOption)
  (runRuleWith fixedWorld input rule).toOption.map (·.length)

/-- Both star reads over `parents` parents: a field list, firing on the half whose rows hold empty fields, and
a group list, firing on every parent, as each holds two rows. -/
def starRuns (parents : Nat) : Bool :=
  starRun parents "NoFieldFilled(Rows*/N) And [Anchor] > 0" == some (parents / 2) &&
    starRun parents "AtLeastOneGroupFilled(Rows*) And [Anchor] > 0" == some parents

/-- The rows of the `domain` phase's group: fixed, so the phase grows only the declaration a cell read
checks against. -/
def domainRows : Nat := 32

/-- The `domain` phase's model: one Enumeration field declaring `values` stored tokens, in each of
`domainRows` rows. -/
def domainModel (values : Nat) : String :=
  modelOf [Json.mkObj [("type", "Group"), ("id", "/P/R"), ("name", "R"), ("Group", Json.mkObj [
    ("repeatability", toJson domainRows), ("elements", Json.arr #[typedField "/P/R" "E" (Json.mkObj [
      ("type", "EnumerationType"), ("EnumerationType", Json.mkObj [("values", Json.arr
        ((List.range values).map fun i => Json.mkObj [("value", Json.str s!"V{i}")]).toArray)])])])])]]

/-- Reading, checking and fully validating `domainRows` rows filled with the last of `values` stored tokens.
Each cell read checked its Enumeration declaration afresh, pairwise over its stored tokens, so a read grew
with the domain squared (3 to 132 ms per check from 250 to 2000 values, interpreted, 2026-12-01); checking it
once stayed pairwise, and reading it indexed its tokens by position, each also squared in the domain. -/
def domainRun (values : Nat) : Bool := Option.isSome do
  let dm ← ((parseModelJson (domainModel values)).bind (readModel ·)).toOption
  let acceptance ← prepareAcceptance fixedWorld dm
  acceptance.full (Json.mkObj [("P", Json.mkObj [("R", Json.arr
    ((List.range domainRows).map fun _ => Json.mkObj [("E", Json.str s!"V{values - 1}")]).toArray)])])

/-- The fields beside the joined groups per rule of `joinedModel`, enough for copying them per rule to outweigh
the rest of a rule's check at the guard's sizes. -/
def joinedFieldsPerRule : Nat := 32

/-- The `joined` phase's model, as model JSON text: `size` parallel rules over one pair of keyed groups, each
comparing the pair's Dates, a leaf only the pair's instance view fixes, beside a number of root fields growing
with the rules. Each rule built that view for itself, copying every field of the model. -/
def joinedModel (size : Nat) : String :=
  modelOf (keyed "L" :: keyed "Q" ::
    (List.range (joinedFieldsPerRule * size)).map (fun i => field "/P" s!"A{i}") ++
    (List.range size).map fun i => rule "/P" s!"j{i}" "L/V" "FieldFilled(L/V) And [Q/D] > [L/D]")

/-- Check every rule of a model, as `prepareAcceptance` does for a reader. -/
def checksRules (dm : DmModel) : Bool := ((prepareAcceptance fixedWorld dm).bind (·.rules)).isSome

/-- One phase's time at each size, in milliseconds, the fastest of `repeats` runs. -/
structure Sample where
  phase : String
  millis : List Float

/-- The run takes its input as an argument, so the compiler cannot hoist the pure work out of the loop. -/
private def fastest (repeats : Nat) (input : α) (run : α → IO Bool) : IO Float := do
  let mut best : Option Nat := none
  for _ in [0:repeats] do
    let start ← IO.monoNanosNow
    if !(← run input) then throw (IO.userError "a phase did not produce a result")
    let elapsed := (← IO.monoNanosNow) - start
    best := some (best.elim elapsed (min elapsed))
  pure ((best.getD 0).toFloat / 1000000)

/-- Each phase's time at `size`: per model, reading, lowering and planning the computations, and checking
the rules; per document, the computations, full validation, the key-selected rule over `size` rows, the
column read from each of `size / 4` rows under one parent, a row computation's keyed read from each of
`size / 4` rows, the star reads below `size` parents, and an Enumeration of `8 * size` stored tokens read in
a fixed number of rows, enough for its linear time to reach `measurableMillis`. -/
def measure (size repeats : Nat) : IO (List (String × Float)) := do
  let text := modelText size
  let doc := document size
  let read ← fastest repeats text fun text =>
    pure ((parseModelJson text).bind (readModel ·)).toBool
  let .ok dm := (parseModelJson text).bind (readModel ·) | throw (IO.userError "the model does not read")
  let plan ← fastest repeats dm fun dm => pure (planned? dm fixedWorld).isSome
  let some planned := planned? dm fixedWorld | throw (IO.userError "the model does not plan")
  let check ← fastest repeats dm fun dm => pure ((prepareAcceptance fixedWorld dm).bind (·.rules)).isSome
  let some acceptance := prepareAcceptance fixedWorld dm | throw (IO.userError "the rules do not check")
  let compute ← fastest repeats doc fun doc => pure (leanOutcomesPlanned dm planned doc).isSome
  let validate ← fastest repeats doc fun doc => pure (acceptance.full doc).isSome
  let selected ← fastest repeats size fun size => pure (selectedRun size == some size)
  let column ← fastest repeats (size / 4) fun rows => pure (columnRun rows == some rows)
  let keyedRows ← fastest repeats (size / 4) fun rows => pure (keyedRowsRun rows)
  let star ← fastest repeats size fun size => pure (starRuns size)
  let nested ← fastest repeats size fun rows => pure (nestedRun rows)
  let domain ← fastest repeats (8 * size) fun values => pure (domainRun values)
  let .ok joinedDm := (parseModelJson (joinedModel size)).bind (readModel ·)
    | throw (IO.userError "the joined model does not read")
  let joined ← fastest repeats joinedDm fun dm => pure (checksRules dm)
  pure [("read", read), ("plan", plan), ("check", check), ("compute", compute), ("validate", validate),
    ("selected", selected), ("column", column), ("rows", keyedRows), ("star", star), ("nested", nested),
    ("domain", domain), ("joined", joined)]

/-- The growth bound when the size doubles: linear is 2, quadratic 4. -/
def ratioBound : Float := 2.5

/-- The time below which a ratio is not judged, in milliseconds. -/
def measurableMillis : Float := 20

/-- The sizes the guard runs without arguments. A ratio is judged only above `measurableMillis`, and once
the per-document phases became linear every phase of the earlier default sizes 8 to 32 ran below it, so they
passed whatever the growth; from 256 on each phase is measurable (2026-11-16). -/
def defaultSizes : List Nat := [256, 512, 1024]

/-- The characters of the one text the guard reads to bound the reader's stack depth. A pre-parse pass of
the model reader recursed once per character without a tail call, so it held a stack frame per character and
overflowed the compiled replay's 8 MB main-thread stack on the 47 MB artifact of `QStarOps` (2026-11-16).
Growth ratios cannot show a stack's depth; in a run-mode probe at the default stack, that pass overflowed on
4,000,000 characters and its tail-recursive replacement did not. -/
def stackDepthChars : Nat := 4000000

/-- The rounds the guard measures every size in. -/
def rounds : Nat := 5

/-- Whether the model reader reads a string member of `stackDepthChars` characters back whole. -/
def readsLongText : Bool :=
  match parseModelJson ("\"" ++ String.ofList (List.replicate stackDepthChars 'a') ++ "\"") with
  | .ok (.str text) => text.length == stackDepthChars
  | _ => false

/-- Run one phase once at `size`, for counting the instructions it retires (`/usr/bin/time -l` on macOS), which
machine load does not change: under load the guard's wall-clock ratios failed even for linear reading
(2026-11-16). A per-model phase reads the model first, so its count includes reading; a per-document phase
also plans or checks first; `domain` reads only its own model, of `size` stored tokens, and `joined` its own, which
`joinedRead` reads without checking. `none` names no phase. -/
def phaseOnce (phase : String) (size : Nat) : Option Bool :=
  if phase == "domain" then some (domainRun size) else
  if phase == "joined" || phase == "joinedRead" then
    some (((parseModelJson (joinedModel size)).bind (readModel ·)).toOption.any fun dm => phase == "joinedRead" || checksRules dm) else
  match (parseModelJson (modelText size)).bind (readModel ·) with
  | .error _ => some false
  | .ok dm => match phase with
    | "read" => some true
    | "plan" => some (planned? dm fixedWorld).isSome
    -- A refused rule leaves the preparation's rules `none` and ends checking at it, so the phase demands them.
    | "check" => some ((prepareAcceptance fixedWorld dm).bind (·.rules)).isSome
    | "compute" => some ((planned? dm fixedWorld).bind fun planned => leanOutcomesPlanned dm planned (document size)).isSome
    | "validate" => some ((prepareAcceptance fixedWorld dm).bind fun acceptance =>
        acceptance.full (document size)).isSome
    | "selected" => some (selectedRun size == some size)
    | "column" => some (columnRun (size / 4) == some (size / 4))
    | "rows" => some (keyedRowsRun (size / 4))
    | "star" => some (starRuns size)
    | "nested" => some (nestedRun size)
    | _ => none

end A12Kernel.Scaling

open A12Kernel.Scaling in
def main (arguments : List String) : IO UInt32 := do
  if let [phase, size] := arguments then
    if let (some size, some ran) := (size.toNat?, size.toNat?.bind (phaseOnce phase)) then
      IO.println s!"{phase} {size} {ran}"
      return if ran then 0 else 1
  let sizes := match arguments.filterMap String.toNat? with
    | [] => defaultSizes
    | given => given
  -- A ratio is judged between consecutive sizes, so fewer than two sizes, or sizes that do not grow, would
  -- judge nothing and pass.
  if sizes.length < 2 || !(sizes.zip sizes.tail).all fun (small, large) => small < large then
    IO.println s!"FAIL sizes: {sizes} must name at least two sizes, each larger than the one before"
    return 1
  if !readsLongText then
    IO.println s!"FAIL read: a string member of {stackDepthChars} characters does not read back whole"
    return 1
  -- Each round measures every size once, and a size keeps its fastest phase times over the rounds. Measuring
  -- one size's repeats before the next put the sizes in different stretches of the machine's load, and with
  -- other builds running a ratio moved by up to 1.8 times between runs of one binary (2026-11-16).
  let mut rows : List (Nat × List (String × Float)) := sizes.map ((·, []))
  for _ in [0:rounds] do
    let mut next := []
    for (size, best) in rows do
      let phases ← measure size 1
      next := next ++ [(size, if best.isEmpty then phases else
        best.zipWith (fun (name, kept) (_, ms) => (name, min kept ms)) phases)]
    rows := next
  for (size, phases) in rows do
    IO.println s!"size {size}: {", ".intercalate (phases.map fun (name, ms) => s!"{name} {ms.toString} ms")}"
  let mut failed := false
  for ((small, smallPhases), (large, largePhases)) in rows.zip rows.tail do
    for ((name, smallMs), (_, largeMs)) in smallPhases.zip largePhases do
      let bound := ratioBound * (large.toFloat / small.toFloat) / 2
      let ratio := largeMs / (max smallMs 0.001)
      if largeMs >= measurableMillis && ratio > bound then
        failed := true
        IO.println s!"FAIL {name}: {small} -> {large} grows {ratio.toString}x, bound {bound.toString}x"
  if failed then return 1
  IO.println "scaling: every phase within its growth bound"
  return 0
