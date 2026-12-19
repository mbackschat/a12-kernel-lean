module

public import A12Kernel.Elaboration.DeclarationAdmission
public import A12Kernel.Elaboration.EnumerationDeclarationNotification
public import A12Kernel.Elaboration.FieldMessageCheck
public import A12Kernel.Elaboration.ModelConsistency
public import A12Kernel.Semantics.NumberBound
public import A12Kernel.Semantics.StringPattern
public import A12Kernel.Semantics.TemporalDeclarationFormat
public import A12Kernel.Semantics.TemporalFormat

@[expose] public section

/-! # A12Kernel.Elaboration.FieldTypeDeclarationNotification — notifications a field's type declaration raises

The Kernel's whole-model check reports a field-type declaration's defects as a **multiset** of notifications: the order carries no claim (two authored orders gave the same report, and the order is not the authored one), and identical notifications on one element collapse to one, so a notification is keyed by its element, its class and its parameters. This module is the per-field collection, measured against kernel 30.8.1 over a retained capture (`evidence/kernel-30.8.1/captures/field-declaration-notifications-2026-10-13/`; rows are cited by id).

The input is a small read-model of the field's body after type-definition resolution, with raw `Int` members, so a member the Kernel refuses to read is still visible here. The model's declared locales, its condition language's message tokens, the model charset and the host's Java pattern compilation arrive as context.

**A member out of range binds nothing.** Each range-checked member is read as unbounded, admitted or refused. A refused member draws its own codeless range notification and every law that reads the member is silent (`r-silence`, `ml-unknown`, `mm-c-oor`, `h-oor`), so a defect that is already named is never named a second time under another class.

**A model with a field the Kernel cannot build has no other notification.** Two hint-list entries holding values for one locale, declared or not, an Enumeration declaring no values (an absent or empty `values`), an Enumeration whose categories share a name (`categoryNamesCollide`) and, under a restricted charset, an Enumeration entry with no written token each give `FieldTypeJudgement.modelNotBuilt`, which replaces every notification of every field.

**Kernel 31.1.1 changes two Enumeration laws** (a12-dmkits `CheckerDeclarationAdmissionAgreementTest` and `CheckerReaderBindingAgreementTest` at 1124b523f, KF655). A label in any locale, declared or not, makes a value carry labels, where 30.8.1 counted a declared locale's label only, so the retained capture's `ec-undecl`, `ed-undecl` and `ed-tab-undecl` rows predate the law. A value entry with no `value` member is a value with no token, which the count, display and missing-token classes still judge as a value; the stored-token classes read the entries that declare one.

Choices no row separates, recorded where they are made: a declared but refused integer count is not replaced by the amount-derived one; two label entries for one value and locale are both counted; the label texts of every declared locale are pooled for the tab, pipe and line-break classes, and a text shared by two locales is one notification.

Not claimed: element-name, group, rule, computation and annotation classes ([`ElementNameNotification`](ElementNameNotification.lean) owns them), notification order, and the Enumeration invalid-character class under a restricted charset beyond what `EnumerationDeclaration.notifications` already answers.
-/

namespace A12Kernel

/-- A class a field-type declaration raises, with the Kernel code when it has one and its own class label otherwise (`label`). The Enumeration classes that `EnumerationDeclaration.notifications` already owns and a field's own message classes arrive through `FieldTypeNotification` instead. -/
inductive FieldTypeNotificationKind where
  | memberNotPositive
  | memberSigned
  | memberAbove99999
  | memberAbove15
  | memberAbove14
  | stringNoValueNoLineBreak
  | stringParamsInconsistent
  | noValueAndHintLists
  | lineBreakAndMaxLengthOne
  | minLengthBiggerMaxLength
  | customMinLengthBiggerMaxLength
  | patternInvalid
  | valueTooLong
  | valueTooShort
  | valuesDuplicate
  | supplementaryCharacter
  | fractDigitsMissing
  | fractDigitsInvalid
  | maxLengthTooBig
  | minLengthTooBig
  | maxLengthTooSmall
  | arityTooBig
  | minValueBiggerThanMaxValue
  | customNameMissing
  | customNameContent
  | optionalDateTypeInvalid
  | countOfValuesInvalid
  | internalValuesAndDisplayValues
  | internalValueMissing
  | displayValuesDuplicate
  /-- A stored value two labelled entries repeat, drawn beside the Enumeration's own duplicate class and
  sharing its code. -/
  | labelledValuesDuplicate
  | internalValueInvalid
  | displayValueInvalid
  | categoryValueInvalid
  | lineBreak
  | sValueInvalid
  | dateFormatInvalid
  | dateRangeFormatInvalid
  | dateRangeFormatMissing
  | dateRangeSeparatorInvalid
  deriving Repr, DecidableEq

namespace FieldTypeNotificationKind

/-- Every class once, in declaration order. -/
def all : List FieldTypeNotificationKind :=
  [memberNotPositive, memberSigned, memberAbove99999, memberAbove15, memberAbove14,
    stringNoValueNoLineBreak, stringParamsInconsistent, noValueAndHintLists,
    lineBreakAndMaxLengthOne, minLengthBiggerMaxLength, customMinLengthBiggerMaxLength,
    patternInvalid, valueTooLong, valueTooShort, valuesDuplicate, supplementaryCharacter,
    fractDigitsMissing, fractDigitsInvalid, maxLengthTooBig, minLengthTooBig, maxLengthTooSmall,
    arityTooBig, minValueBiggerThanMaxValue, customNameMissing, customNameContent,
    optionalDateTypeInvalid, countOfValuesInvalid,
    internalValuesAndDisplayValues, internalValueMissing, displayValuesDuplicate, labelledValuesDuplicate,
    internalValueInvalid, displayValueInvalid, categoryValueInvalid, lineBreak, sValueInvalid, dateFormatInvalid,
    dateRangeFormatInvalid, dateRangeFormatMissing, dateRangeSeparatorInvalid]

/-- The label the capture gives the class: its Kernel code, or `codeless:` and the class name. -/
def label : FieldTypeNotificationKind → String
  | memberNotPositive => "codeless:member-not-positive"
  | memberSigned => "codeless:member-signed"
  | memberAbove99999 => "codeless:member-above-99999"
  | memberAbove15 => "codeless:member-above-15"
  | memberAbove14 => "codeless:member-above-14"
  | stringNoValueNoLineBreak => "MVK_STRING_TYPE_NO_VAL_AND_NO_LINE_BREAK"
  | stringParamsInconsistent => "MVK_STRING_TYPE_PARAMS_INCONSISTENT"
  | noValueAndHintLists => "MVK_NO_VAL_AND_HINT_LISTS"
  | lineBreakAndMaxLengthOne => "MVK_LINE_BREAK_AND_MAX_LENGTH_1_INVALID"
  | minLengthBiggerMaxLength => "MVK_MIN_LENGTH_BIGGER_MAX_LENGTH"
  | customMinLengthBiggerMaxLength => "MIN_LENGTH_BIGGER_MAX_LENGTH"
  | patternInvalid => "MVK_PATTERN_INVALID"
  | valueTooLong => "MVK_VALUE_TOO_LONG"
  | valueTooShort => "MVK_VALUE_TOO_SHORT"
  | valuesDuplicate => "MVK_VALUES_DUPLICATE"
  | supplementaryCharacter => "codeless:supplementary-character"
  | fractDigitsMissing => "MVK_FRACT_DIGITS_MISSING"
  | fractDigitsInvalid => "MVK_FRACT_DIGITS_INVALID"
  | maxLengthTooBig => "MVK_MAX_LENGTH_TOO_BIG"
  | minLengthTooBig => "MVK_MIN_LENGTH_TOO_BIG"
  | maxLengthTooSmall => "MVK_MAX_LENGTH_TOO_SMALL"
  | arityTooBig => "MVK_ARITY_TOO_BIG"
  | minValueBiggerThanMaxValue => "MVK_MIN_VALUE_BIGGER_THAN_MAX_VALUE"
  | customNameMissing => "CUSTOM_FIELD_TYPE_CODENAME_MISSING"
  | customNameContent => "codeless:custom-name-content"
  | optionalDateTypeInvalid => "MVK_OPTIONAL_DATE_TYPE_INVALID"
  | countOfValuesInvalid => "MVK_COUNT_OF_VALUES_INVALID"
  | internalValuesAndDisplayValues => "MVK_INTERNAL_VALUES_AND_DISPLAY_VALUES"
  | internalValueMissing => "MVK_INTERNAL_VALUE_MISSING"
  | displayValuesDuplicate => "MVK_DISPLAY_VALUES_DUPLICATE"
  | labelledValuesDuplicate => "MVK_INTERNAL_VALUES_DUPLICATE"
  | internalValueInvalid => "MVK_INTERNAL_VALUE_INVALID"
  | displayValueInvalid => "MVK_DISPLAY_VALUE_INVALID"
  | categoryValueInvalid => "MVK_CATEGORY_VALUE_INVALID"
  | lineBreak => "codeless:line-break"
  | sValueInvalid => "MVK_S_VALUE_INVALID"
  | dateFormatInvalid => "codeless:date-format-invalid"
  | dateRangeFormatInvalid => "codeless:date-range-format-invalid"
  | dateRangeFormatMissing => "MVK_FORMAT_DATE_RANGE_MISSING"
  | dateRangeSeparatorInvalid => "codeless:date-range-separator-invalid"

end FieldTypeNotificationKind

/-- One notification: the class and the parameters that distinguish its occurrences on one element. -/
inductive FieldTypeNotification where
  | declared (kind : FieldTypeNotificationKind) (parameters : List String := [])
  /-- A class of the field's own messages, owned by `fieldMessageDiagnostics`. -/
  | message (diagnostic : KernelStaticDiagnostic)
  /-- A class of an ordinary Enumeration declaration, owned by `EnumerationDeclaration.notifications`. -/
  | enumerationBlock (notification : EnumerationDeclarationNotification)
  deriving Repr, DecidableEq

/-- What the check says about one field: the model cannot be built, or the notifications the field raises. -/
inductive FieldTypeJudgement where
  | modelNotBuilt
  | notifications (raised : List FieldTypeNotification)
  deriving Repr, DecidableEq

/-- The one label the capture gives a model that cannot be built, which carries no element. -/
def modelNotBuiltLabel : String := "codeless:model-not-built"

/-- One hint-list entry as the model writes it: the values for one locale. -/
structure HintListEntry where
  locale : String
  values : List String
  deriving Repr, DecidableEq

/-- A String body as authored; an absent member is `none`. The pattern is the source, absent or empty meaning no pattern. -/
structure StringTypeDeclaration where
  minLength : Option Int := none
  maxLength : Option Int := none
  noValueValidation : Bool := false
  lineBreaksPermitted : Bool := false
  pattern : Option String := none
  hintList : List HintListEntry := []
  messages : List FieldMessageEntry := []
  deriving Repr, DecidableEq

/-- A Number body as authored, with the members raw so a refused one is still visible. `amount` is the amount trait. -/
structure NumberTypeDeclaration where
  minLength : Option Int := none
  maxLength : Option Int := none
  maxIntegerDigits : Option Int := none
  minFractionalDigits : Option Int := none
  maxFractionalDigits : Option Int := none
  positivesOnly : Bool := false
  amount : Bool := false
  minValue : Option Rat := none
  maxValue : Option Rat := none
  deriving Repr, DecidableEq

/-- A Custom body as authored. -/
structure CustomTypeDeclaration where
  name : Option String := none
  minLength : Option Int := none
  maxLength : Option Int := none
  deriving Repr, DecidableEq

/-- A Date body as authored; the format is absent when the model leaves it out. -/
structure DateTypeDeclaration where
  format : Option String := none
  partialMode : TemporalPartialMode := .full
  deriving Repr, DecidableEq

/-- One display label of an Enumeration value for a locale. -/
structure EnumerationLabel where
  locale : String
  text : String
  deriving Repr, DecidableEq

/-- One Enumeration value entry with the labels authored for it, in any locale. An entry whose `value` member is
absent has no token (`none`); kernel 31.1.1 reads past a misspelled member rather than refusing the body. -/
structure EnumerationValueDeclaration where
  token : Option String
  labels : List EnumerationLabel := []
  deriving Repr, DecidableEq

/-- The token the entry stores: an empty or Java-blank token stores none, so the entry is a token-less one.
Kernel 31.1.1's model copy reads a declared `""` as no token (a12-dmkits KF566 as corrected at `fe4d26e14`),
and both measured empty-token rows draw what a token-less entry draws, nothing when unlabelled and the
missing-token and display classes when labelled (a12-dmkits `EnumValueAndLabelLawsTest` at `65bf78eab`, KF321,
beside the token-less rows of `DeclarationShapeLocks`). Kernel 31.3.1 judges a space, a tab or an em space the
same way in every coded class, the missing-values, surplus, missing-token, count and duplicate classes, while
a no-break space is a token (a12-dmkits `p7ng` and this project's controls). The repeated-value class reads
the tokens as written instead (`writtenToken?`). -/
def EnumerationValueDeclaration.storedToken? (value : EnumerationValueDeclaration) : Option String :=
  value.token.filter (!ExecutableDeclaration.blank ·)

/-- The token the repeated-value class compares: the token as written, an empty one read as absent as the
entry model's reader reads it (a12-dmkits `p7ng`: two empty tokens and an empty beside an absent one repeat
the absent token on a field's own type, kernel 31.3.1). -/
def EnumerationValueDeclaration.writtenToken? (value : EnumerationValueDeclaration) : Option String :=
  value.token.filter (!·.isEmpty)

/-- Whether the Kernel's code generation fails on the entry, which leaves no model once the check reported
nothing else: it carries a label yet stores no written token, being absent or empty, or has no label for a
declared locale (a12-dmkits `071o` rows `build/*-open` and `build/space-other-open`, the retained 31.1.1
empty-token row; a declaration class anywhere in the model withholds it). A token-bearing entry lacking a
declared locale's label draws `MVK_INTERNAL_VALUES_AND_DISPLAY_VALUES` instead, so only a Java-blank token
reaches the second arm. -/
def EnumerationValueDeclaration.generationRefuses (locales : List String) (value : EnumerationValueDeclaration) :
    Bool :=
  !value.labels.isEmpty && (value.writtenToken?.isNone ||
    locales.any fun locale => !value.labels.any (·.locale == locale))

/-- The executable declaration of an Enumeration's value entries: each entry storing no token keeps its position
as a hole, and each label attaches to its entry's stored token. The declaration check reads the tokens with
`storedToken?`; the runtime stores the written ones (`writtenToken?`), a tab or an em space a stored value
like any other (a12-dmkits `071o` §3, kernel 31.3.1 runtime). -/
def EnumerationDeclaration.ofValues (values : List EnumerationValueDeclaration)
    (categories : List EnumerationCategoryDeclaration) (defaultStoredToken : Option String)
    (token : EnumerationValueDeclaration → Option String := (·.storedToken?)) :
    EnumerationDeclaration :=
  let tokens := values.map token
  { storedTokens := tokens.filterMap id
    tokenlessPositions := EnumerationDeclaration.tokenlessPositionsOf tokens
    displayFacts := values.flatMap fun value => ((token value).map fun stored =>
      value.labels.map fun label => { stored, locale := label.locale, display := label.text }).getD []
    categories, defaultStoredToken }

/-- A Time or DateTime body as authored, whose one member is the format. -/
structure TemporalTypeDeclaration where
  format : Option String := none
  deriving Repr, DecidableEq

/-- A DateFragment body as authored: the format is the `formatOfFragment` member. -/
structure DateFragmentTypeDeclaration where
  format : Option String := none
  deriving Repr, DecidableEq

/-- A DateRange body as authored; an absent separator is `/`. -/
structure DateRangeTypeDeclaration where
  format : Option String := none
  separator : Option String := none
  deriving Repr, DecidableEq

/-- An ordinary Enumeration body as authored. `sValue` is the default value token and `messages` the invalid-value text. -/
structure EnumerationTypeDeclaration where
  values : List EnumerationValueDeclaration := []
  categories : List EnumerationCategoryDeclaration := []
  sValue : Option String := none
  messages : List FieldMessageEntry := []
  deriving Repr, DecidableEq

/-- A field's type body after type-definition resolution. -/
inductive FieldTypeDeclaration where
  | string (declaration : StringTypeDeclaration)
  | number (declaration : NumberTypeDeclaration)
  | custom (declaration : CustomTypeDeclaration)
  | date (declaration : DateTypeDeclaration)
  | temporal (declaration : TemporalTypeDeclaration)
  | dateFragment (declaration : DateFragmentTypeDeclaration)
  | dateRange (declaration : DateRangeTypeDeclaration)
  | enumeration (declaration : EnumerationTypeDeclaration)
  /-- A field type none of these classes concerns. -/
  | other
  deriving Repr, DecidableEq

/-- What the laws take from the model and its path besides the field: its declared locales, the field message tokens of its condition language, its charset and whether the path above lets the field's messages be reported. -/
structure FieldTypeContext where
  declaredLocales : List String
  messageTokens : StringPatternMessageTokens
  charset : LegalCharset := .defaultBmp
  /-- Whether the field's own messages are reached. A field whose name carries a path class, or sits
  below a group whose name does, reports none of them (`pa-f-content`, spec/11). -/
  messagesReached : Bool := true
  /-- Whether the field declares its type itself rather than through a type definition. An Enumeration's
  repeated-value class reaches only a field's own type: kernel 31.3.1 draws it through no type definition,
  for a repeated stored value and a repeated absent token alike (a12-dmkits `p7ng` §1 and this project's
  controls, 2026-12-19). -/
  ownType : Bool := true

/-- The capture label of the notification. -/
def FieldTypeNotification.label : FieldTypeNotification → String
  | .declared kind _ => kind.label
  | .message diagnostic => diagnostic.kernelCode
  | .enumerationBlock .supplementaryCharacter => "codeless:supplementary-character"
  | .enumerationBlock (.repeatedValue _) | .enumerationBlock .repeatedTokenless => "codeless:repeated-value"
  | .enumerationBlock notification => notification.kernelCode?.getD "codeless:unclassified"

/-- Every label the field collection can produce: the classes above, the field-message classes, the
Enumeration blocks and the unbuilt-model label. A comparison with an observation restricts it to this
vocabulary because the capture also records classes of other owners. The message codes are the
codomain of `fieldMessageDiagnostics`, listed here rather than derived. -/
def fieldTypeNotificationVocabulary : List String :=
  FieldTypeNotificationKind.all.map (·.label) ++
    ([KernelStaticDiagnostic.invalidMessageLinebreak, .invalidMessageCharacters,
      .wrongNumberOfDollars, .invalidMessageParameter, .errorMessageAndPatternInvalid,
      .errorMessageAndNoPattern, .errorMessageForLanguageMissing].map (·.kernelCode)) ++
    ([.invalidCharacter "" 0, .supplementaryCharacter, .internalValuesMissing, .missingCategoryValue "" "",
      .missingInternalValue "" "", .categoryValueDuplicate "" "", .internalValuesDuplicate "",
      .repeatedValue ""].map fun notification =>
        (FieldTypeNotification.enumerationBlock notification).label) ++
    [modelNotBuiltLabel]

/-! ## Reading a range-checked member -/

/-- How one range-checked member reads: no bound declared, a value inside the range, or a defect that
draws its own codeless notification and binds nothing. -/
inductive MemberReading where
  | unbounded
  | admitted (value : Int)
  | refused (kind : FieldTypeNotificationKind)
  deriving Repr, DecidableEq

namespace MemberReading

/-- The value a dependent law may read, absent for an unbounded or refused member. -/
def value? : MemberReading → Option Int
  | admitted value => some value
  | _ => none

/-- The class a refused member draws. -/
def refusal? : MemberReading → Option FieldTypeNotificationKind
  | refused kind => some kind
  | _ => none

/-- A String, Custom or Number length, `1..99999`. A String or Custom `-1` is no bound; a Number's
`-1` is a signed length (`r-str-neg1`, `r-num-neg1`). -/
def length (minusOneUnbounded : Bool) : Option Int → MemberReading
  | none => unbounded
  | some value =>
      if value == -1 && minusOneUnbounded then unbounded
      else if value < 0 then refused .memberSigned
      else if value == 0 then refused .memberNotPositive
      else if StringFieldPolicy.lengthMemberMaximum < value then refused .memberAbove99999
      else admitted value

/-- A Number's integer digits, `1..15` (`r-int15`, `r-int16`). -/
def integerDigits : Option Int → MemberReading
  | none => unbounded
  | some value =>
      if value < 0 then refused .memberSigned
      else if value == 0 then refused .memberNotPositive
      else if 15 < value then refused .memberAbove15
      else admitted value

/-- A Number's fractional count, `0..14`, where an absent count is `0` and `-1` is admitted as the
suppressed count (`r-frac-neg2`, `r-silence`). -/
def fractionalDigits (declared : Option Int) : MemberReading :=
  let value := declared.getD 0
  if value < -1 then refused .memberSigned
  else if 14 < value then refused .memberAbove14
  else admitted value

end MemberReading

private def raiseIf (condition : Bool) (kind : FieldTypeNotificationKind)
    (parameters : List String := []) : List FieldTypeNotification :=
  if condition then [.declared kind parameters] else []

private def refusals (readings : List MemberReading) : List FieldTypeNotification :=
  readings.filterMap fun reading => reading.refusal?.map (.declared · [])

/-- The texts the metamodel's collector copies: every text but a Java-blank one, which it skips before any
character check (`DataCollectorUtils.addValue`, read in `../a12-kernel/` at checkout
`44e051d564cb32ed1d96585552217804d4450302`; [message copy](../../docs/sources/declaration-locale-and-hint-probes.md#src-message-copy)). -/
private def copiedTexts (texts : List String) : List String :=
  texts.filter fun text => !text.all isJavaWhitespace

/-- A field's own message classes, none when its messages are not reached. A text asked for a declared
locale is also a carrier of the field's codeless notifications, raised once for the field: a lone surrogate
or a supplementary scalar the invalid-character class does not already name draws the repertoire one
(`we-s`, `we-e`, `we-emoji`, [spec/01 §1.1](../../spec/01-data-model.md#the-models-own-texts-meet-the-default-charset)),
while an authored `U+10FFFF` draws the invalid-character class alone (`we-authored`) and an annotation's
does draw it (`ux-annot-max`); and a CR or LF left inside it by the trim draws the line-break one beside
the named class, on a String's and an Enumeration's message alike, whatever `lineBreaksPermitted` says
(a12-dmkits `6lk2` rows `message-A\nB`, `text-4` and `last`, this project's controls L.0 to L.6 and E.2 on
kernel 31.3.1: [checkpoint](../../docs/sources/declaration-locale-and-hint-probes.md#src-message-line-break)).
An overwritten entry and an undeclared locale's message are not asked for and draw neither. That the
repertoire exemption covers every supplementary scalar Java's `\p{C}` matches is this account's extension
of the one measured. -/
private def messageNotifications (context : FieldTypeContext) (carrier : FieldMessageCarrier)
    (entries : List FieldMessageEntry) : List FieldTypeNotification :=
  let asked := if context.messagesReached then
    context.declaredLocales.filterMap (FieldMessageEntry.checkedFor? entries) else []
  -- The metamodel copy skips a Java-blank text, so its characters draw no metamodel class; its own text
  -- check still runs (a12-dmkits `yojg` row `inline/message-1-0`, kernel 31.3.1).
  let copied := copiedTexts asked
  (fieldMessageDiagnostics context.messageTokens context.declaredLocales carrier entries
      context.messagesReached).map .message ++
    raiseIf (copied.any messageRepertoire) .supplementaryCharacter ++
    raiseIf (copied.any textBreaks) .lineBreak

/-- Whether both bounds are in range and the minimum exceeds the maximum. -/
private def minExceedsMax : MemberReading → MemberReading → Bool
  | .admitted lowest, .admitted highest => highest < lowest
  | _, _ => false

/-! ## String -/

/-- The values a declared locale reads from a hint list: its own entry's when one holds a value, otherwise
those of the entry for its language alone when one holds a value. An empty entry is set aside first, so it
neither hides a filled entry for its locale, whichever comes first, nor counts as a repeat
(`hint-empty-2026-12-18` cases 4 to 17 and 24 to 27). A locale key is its parsed form, so its language is
the part before the first separator; a sibling region and an intermediate country key are never read
(`hint-selection-2026-12-18` cases 2, 5 to 7 and 60 to 61). -/
def selectedHintValues (entries : List HintListEntry) (declared : String) : Option (List String) :=
  let filled (locale : String) :=
    (entries.find? fun entry => entry.locale == locale && !entry.values.isEmpty).map (·.values)
  let language := localeKeyLanguage declared
  filled declared <|> if language == declared then none else filled language

/-- The value lists the declared locales select, one per locale that selects one, so a list two locales
fall back to appears twice. -/
def selectedHintLists (context : FieldTypeContext) (entries : List HintListEntry) : List (List String) :=
  context.declaredLocales.filterMap (selectedHintValues entries)

/-- The notifications of a hint list's values, judged over the lists the declared locales select. Each
selected token is judged as Java's `trim` leaves it, so ` A ` repeats `A` and its length is one; a token
that trims to Java whitespace alone is set aside, though its list stays selected (`hint-text-2026-12-18`
tokens and whitespace grids). A token holding a supplementary scalar is one notification for the field, and a
trimmed token still holding a CR or LF is the field's line-break notification, whatever `lineBreaksPermitted`
says; neither meets the three value laws, while its siblings still do. Each remaining value outside an
in-range bound draws its class once for the field however many selected lists hold it, and a value repeated
within one selected list draws the duplicate class once, the same value once in each of two lists drawing
none (`h-twin` to `h-xlocale`, `hint-selection-2026-12-18` cases 15 and 144 to 165). That a fallen-back
list's supplementary scalar draws the repertoire notification is a choice no row separates. -/
private def hintValueNotifications (context : FieldTypeContext) (minLength maxLength : MemberReading)
    (entries : List HintListEntry) : List FieldTypeNotification :=
  let selected := (selectedHintLists context entries).map fun list =>
    (list.map javaTrim).filter fun token => !token.all isJavaWhitespace
  let judged := selected.map (·.filter fun value => !hasSupplementaryScalar value && !hasLineBreak value)
  let values := judged.flatten.eraseDups
  raiseIf (selected.any (·.any hasSupplementaryScalar)) .supplementaryCharacter ++
    (values.filter fun value => maxLength.value?.any (· < (value.length : Int))).map
      (.declared .valueTooLong [·]) ++
    (values.filter fun value => minLength.value?.any ((value.length : Int) < ·)).map
      (.declared .valueTooShort [·]) ++
    (values.filter fun value => judged.any (1 < ·.count value)).map (.declared .valuesDuplicate [·])

/-- Whether the pattern or a selected hint token draws the field's one codeless line-break notification,
whatever `lineBreaksPermitted` says; a reached message draws it in `messageNotifications`, and the field
reports it once however many texts break. -/
private def hintOrPatternBreaks (context : FieldTypeContext) (declaration : StringTypeDeclaration) : Bool :=
  declaration.pattern.any textBreaks || (selectedHintLists context declaration.hintList).any (·.any textBreaks)


/-- A locale listed twice in a hint list with values both times is a model the Kernel cannot build
(`h-twoentries`, `hint-empty-2026-12-18` cases 20 to 23); an empty entry is set aside first, so an empty
entry beside a filled or empty one for the same locale builds (cases 0 to 19). The locale is compared
whether or not the model declares it (cases 18 to 19 and 22). -/
private def hintListLocaleRepeated (entries : List HintListEntry) : Bool :=
  let filled := entries.filter (!·.values.isEmpty)
  (filled.map (·.locale)).eraseDups.length < filled.length

private def stringNotifications (compilePattern : StringPatternCompiler) (context : FieldTypeContext)
    (declaration : StringTypeDeclaration) : List FieldTypeNotification :=
  let minLength := MemberReading.length true declaration.minLength
  let maxLength := MemberReading.length true declaration.maxLength
  -- A source its text check refuses is not judged as a pattern: a supplementary scalar draws the repertoire
  -- notification, `U+10FFFF` included, which a message exempts (`PAdm` of the FC8 admission capture), and
  -- a break left by the trim the line-break notification (a12-dmkits `xm5a` rows 16 to 19, 30 to 33 and
  -- 44 to 47), each withholding the pattern class; the Kernel's pattern gate skips a formally refused text.
  let patternRepertoire := declaration.pattern.any hasSupplementaryScalar
  let patternRefused := !patternRepertoire && !declaration.pattern.any textBreaks &&
    declaration.pattern.any fun pattern =>
      !pattern.isEmpty && classifyStringPattern compilePattern pattern != .admitted
  -- The pairing classes ask the pattern's copy: a blank or trimmed-away pattern is none, and a pattern
  -- drawing the line-break or repertoire notification decides neither class (a12-dmkits `9dnt` rows 2.0,
  -- 2.6 and 4.1, this project's controls M.11 and M.15).
  let patternCopy := declaration.pattern.map (CopiedText.of fun pattern =>
      textBreaks pattern || hasSupplementaryScalar pattern)
  let carrier := match patternCopy with
    | some .kept => FieldMessageCarrier.stringPattern
    | some .refused => .stringPatternRefused
    | _ => .stringNoPattern
  refusals [minLength, maxLength] ++
    raiseIf (declaration.noValueValidation && !declaration.lineBreaksPermitted)
      .stringNoValueNoLineBreak ++
    -- The flag meets the pattern's copy as the pairing classes do: a blank or trimmed-away pattern is none,
    -- and a refused one decides nothing (a12-dmkits `u3x3` rows `noVal-8` to `noVal-10`).
    raiseIf (declaration.noValueValidation && (patternCopy == some .kept || minLength.value?.isSome))
      .stringParamsInconsistent ++
    -- Only a selected list holding a value meets the flag (`hint-selection-2026-12-18` cases 108 to 116).
    raiseIf (declaration.noValueValidation && !(selectedHintLists context declaration.hintList).isEmpty)
      .noValueAndHintLists ++
    raiseIf (declaration.lineBreaksPermitted && maxLength == .admitted 1) .lineBreakAndMaxLengthOne ++
    raiseIf (minExceedsMax minLength maxLength) .minLengthBiggerMaxLength ++
    raiseIf patternRefused .patternInvalid ++
    raiseIf patternRepertoire .supplementaryCharacter ++
    hintValueNotifications context minLength maxLength declaration.hintList ++
    raiseIf (hintOrPatternBreaks context declaration) .lineBreak ++
    messageNotifications context carrier declaration.messages

/-! ## Number -/

/-- Whether the fractional part is declared: decided by a count in range, undecided when a refused
count could still make it true. `-1` is a decided absence. -/
private def fractionalPartDeclared (minimum maximum : MemberReading) : Option Bool :=
  let positive : MemberReading → Option Bool
    | .admitted value => some (0 < value)
    | _ => none
  match positive minimum, positive maximum with
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- The integer count the arity and amount laws read: the declared one, else for an amount the count
its maximum fractional digits leave, `15` less the raw maximum with an absent maximum read as `0`
(`r-amount15`). A declared but refused count is not replaced by the derived one, which no row
separates. -/
private def integerCount (declaration : NumberTypeDeclaration) : MemberReading :=
  match declaration.maxIntegerDigits with
  | some _ => MemberReading.integerDigits declaration.maxIntegerDigits
  | none =>
      if declaration.amount then
        MemberReading.integerDigits (some (15 - declaration.maxFractionalDigits.getD 0))
      else .unbounded

/-- The declared bounds, ordered as the runtime prints them under the raw fractional counts, an absent
count read as `0` as the reader does. A bound outside the printable range is no comparison, and neither
is one whose printed form fails its own formal check (`ModelConsistency.boundFormalClass?`), so `-0.4` printed `-0` at
no fractional digit draws only that check's class
([October 21 letter](../../docs/sources/inbound-handbacks.md#src-inbound-2026-10-21), §2.1). -/
private def boundsMisordered (declaration : NumberTypeDeclaration) : Bool :=
  match declaration.minValue, declaration.maxValue with
  | some lowest, some highest =>
      let minimumDigits := declaration.minFractionalDigits.getD 0
      let maximumDigits := declaration.maxFractionalDigits.getD 0
      let checked := fun bound =>
        ((NumberBound.printed? bound minimumDigits maximumDigits).bind ModelConsistency.boundFormalClass?).isNone
      if !(checked lowest && checked highest) then false else
      match NumberBound.printedValue? lowest minimumDigits maximumDigits,
          NumberBound.printedValue? highest minimumDigits maximumDigits with
      | some printedLowest, some printedHighest => printedHighest < printedLowest
      | _, _ => false
  | _, _ => false

/-- The Number laws. The arity law reads the minimum fractional count as admitted, so a `-1` minimum
reads as `0`. That choice is unmeasured and cannot change an outcome, because an admitted integer
count is at most `15` and `15 + 0` is not above it. -/
private def numberNotifications (declaration : NumberTypeDeclaration) : List FieldTypeNotification :=
  let minLength := MemberReading.length false declaration.minLength
  let maxLength := MemberReading.length false declaration.maxLength
  let integers := integerCount declaration
  let minimum := MemberReading.fractionalDigits declaration.minFractionalDigits
  let maximum := MemberReading.fractionalDigits declaration.maxFractionalDigits
  let tooBig (length : MemberReading) (kind : FieldTypeNotificationKind) :
      List FieldTypeNotification :=
    match length.value?, fractionalPartDeclared minimum maximum with
    | some limit, some fractional =>
        raiseIf ((15 : Int) + (if declaration.positivesOnly then 0 else 1) +
          (if fractional then 1 else 0) < limit) kind
    | _, _ => []
  refusals [minLength, maxLength, integers, minimum, maximum] ++
    raiseIf (declaration.minFractionalDigits == some (-1) &&
      declaration.maxFractionalDigits == some (-1)) .fractDigitsMissing ++
    (match minimum, maximum with
      | .admitted lowest, .admitted highest => raiseIf (0 ≤ highest && highest < lowest) .fractDigitsInvalid
      | _, _ => []) ++
    raiseIf (minExceedsMax minLength maxLength) .minLengthBiggerMaxLength ++
    tooBig maxLength .maxLengthTooBig ++ tooBig minLength .minLengthTooBig ++
    (match maxLength.value?, minimum.value? with
      | some length, some digits => raiseIf (0 < digits && length < digits + 2) .maxLengthTooSmall
      | _, _ => []) ++
    (match integers.value?, minimum.value? with
      | some integer, some digits => raiseIf (15 < integer + max digits 0) .arityTooBig
      | _, _ => []) ++
    raiseIf (boundsMisordered declaration) .minValueBiggerThanMaxValue

/-! ## Custom and Date -/

private def customNameCharacter (character : Char) : Bool :=
  character.isAlphanum || character == '_'

private def customNotifications (declaration : CustomTypeDeclaration) : List FieldTypeNotification :=
  let name := declaration.name.getD ""
  let minLength := MemberReading.length true declaration.minLength
  let maxLength := MemberReading.length true declaration.maxLength
  refusals [minLength, maxLength] ++
    raiseIf (ExecutableDeclaration.blank name) .customNameMissing ++
    raiseIf (!ExecutableDeclaration.blank name && name.toList.any (!customNameCharacter ·))
      .customNameContent ++
    raiseIf (minExceedsMax minLength maxLength) .customMinLengthBiggerMaxLength

/-- Whether a declared format is outside the vocabulary. An absent format is the kind's own default and
is admitted. -/
private def formatRefused (declared : Option String) : Bool :=
  declared.any fun format => !temporalDeclarationFormatAdmitted format

/-- A partial precision needs a complete pure date. -/
private def datePolicyNotifications (policy : TemporalTargetPolicy) : List FieldTypeNotification :=
  let components := TemporalComponents.ofFormat policy.format
  raiseIf (policy.errorFor? .date components == some .partialModeRequiresFullDate)
    .optionalDateTypeInvalid

/-- A Date's format gate, then the laws that read its components. A format outside the vocabulary binds
nothing, as a member out of range does, so the component laws are silent beside it; no row measures the
combination. -/
private def dateNotifications (declaration : DateTypeDeclaration) : List FieldTypeNotification :=
  if formatRefused declaration.format then [.declared .dateFormatInvalid]
  else datePolicyNotifications {
    format := declaration.format.getD "yyyy-MM-dd"
    partialMode := declaration.partialMode }

/-- A Time or DateTime body has the format gate alone (`tb-time-badfmt`, `tb-dt-badfmt`). -/
private def temporalNotifications (declaration : TemporalTypeDeclaration) :
    List FieldTypeNotification :=
  raiseIf (formatRefused declaration.format) .dateFormatInvalid

/-- A DateFragment has the format gate alone: its precision is not read, as no row measures one on a
fragment. `judge` answers an absent or empty format before this runs. -/
private def dateFragmentNotifications (declaration : DateFragmentTypeDeclaration) :
    List FieldTypeNotification :=
  raiseIf (formatRefused declaration.format) .dateFormatInvalid

/-- A DateRange is judged on the format the Kernel composes, `format ++ separator ++ format`, an absent
format composing as the text `null` and an absent separator as `/`, and an empty member as an absent one
(kernel 31.1.1, whose expand copy drops it; peer KF658, `DateRangePairAdmissionLawsTest` at `1124b523f`): a
composite that trims to nothing is `MVK_FORMAT_DATE_RANGE_MISSING` alone, which a blank pair still draws and
the pair of two empty members no longer does; otherwise a `(format, separator)` pair off the allowlist draws
the range-format notification (`tb-range-*`), and a separator that trims to anything but `-` or `/` the
separator notification beside it. The allowlist asks the members as written, so an empty separator beside
`yyyy-MM-dd` is off it on the model as authored, which the peer observes only after the expansion has
dropped it. That a mixed pair of one empty member and one blank one composes the same way is the peer
checker's reading, which no row here separates. A supplementary scalar in either member draws the
repertoire notification alone ([October 21 letter](../../docs/sources/inbound-handbacks.md#src-inbound-2026-10-21),
§2.8, peer KF581). The year interpretation and the 1900 flag are accepted on every admitted pair and add
nothing. -/
private def dateRangeNotifications (declaration : DateRangeTypeDeclaration) :
    List FieldTypeNotification :=
  let separator := declaration.separator.getD "/"
  let format := declaration.format.getD "null"
  let composed (member default : String) := if member.isEmpty then default else member
  let composite := composed format "null" ++ composed separator "/" ++ composed format "null"
  if hasSupplementaryScalar format || hasSupplementaryScalar separator then
    [.declared .supplementaryCharacter]
  else if (javaTrim composite).isEmpty then [.declared .dateRangeFormatMissing]
  else
    raiseIf (!({ format := declaration.format.getD "", separator } :
      DateRangeDeclarationPolicy).admitted) .dateRangeFormatInvalid ++
    raiseIf (!["", "-", "/"].contains (javaTrim separator)) .dateRangeSeparatorInvalid

/-! ## Enumeration -/

/-- Whether the text draws the tab-and-pipe classes: it holds either character and no line break,
which a line break excuses it from (`nl-pre`). -/
private def hasSeparator (text : String) : Bool :=
  !hasLineBreak text && text.toList.any fun character => character == '\t' || character == '|'

/-- The texts of one value's counted labels for a declared locale. -/
private def labelTexts (value : EnumerationValueDeclaration) (locale : String) : List String :=
  (value.labels.filter (·.locale == locale)).map (·.text)

/-- A value carries labels when it has a label in any locale, a declared one or not (kernel 31.1.1, a12-dmkits
`CheckerDeclarationAdmissionAgreementTest` at 1124b523f; kernel 30.8.1 counted a declared locale's label only). -/
private def carriesLabel (value : EnumerationValueDeclaration) : Bool := !value.labels.isEmpty

/-- Whether a label text counts as written: an empty or Java-blank text is none, for the missing-token and
display-duplicate classes and the count (a12-dmkits `071o`, kernel 31.3.1). -/
private def filledText (text : String) : Bool := !ExecutableDeclaration.blank text

/-- A filled text the coded classes read, one holding no supplementary scalar, which draws the repertoire
notification instead (a12-dmkits `0bim` row `sign/sign-text-and-blank`, kernel 31.3.1). -/
private def codedText (text : String) : Bool := filledText text && !hasSupplementaryScalar text

/-- Whether the value draws the display class for a declared locale: a labelled value with a BMP token lacks a
non-blank text for it, or one with no token has a coded one. The second arm follows the peer's reading of the
Kernel's law ("the reverse", KF655); a token-less entry labelled only in an undeclared locale draws nothing
(a12-dmkits `071o` row `build/omit-other-open`), and a supplementary token or text draws the repertoire
notification instead (`0bim` rows `sign/sign-empty-label` and `sign/sign-text-and-blank`). -/
private def displayClassFor (locale : String) (value : EnumerationValueDeclaration) : Bool :=
  let texts := labelTexts value locale
  match value.storedToken? with
  | some token => !hasSupplementaryScalar token && carriesLabel value &&
      (texts.isEmpty || texts.any ExecutableDeclaration.blank)
  | none => texts.any codedText

/-- The count class for one declared locale: some entry carries a label object, an empty text included, no
stored token holds a supplementary scalar, and more entries storing a token carry no label at all than entries
storing none carry a filled text in that locale (a12-dmkits `071o` §1, `counts/*`, and `p7ng`; `0bim` §3,
`sign/*`, where a supplementary token withholds the class beside an unlabelled BMP value while one in a text or a
category does not; kernel 31.3.1). The rule is fitted to the measured rows, one label locale and its absence in
a second declared one; the Kernel's own formulation is not read. -/
private def countInvalidFor (values : List EnumerationValueDeclaration) (locale : String) : Bool :=
  values.any carriesLabel && !(values.any fun value => value.storedToken?.any hasSupplementaryScalar) &&
    (values.filter fun value => value.storedToken?.isSome && !carriesLabel value).length >
      (values.filter fun value => value.storedToken?.isNone && (labelTexts value locale).any filledText).length

/-- Block 2 over the entries as written. The stored declaration keeps no text of a token-less entry, whose
supplementary text still draws the block (a12-dmkits `0bim` row `sign/sign-text-and-blank`, kernel 31.3.1). -/
@[no_expose] def enumerationSupplementaryNotifications (values : List EnumerationValueDeclaration)
    (declaration : EnumerationDeclaration) : List EnumerationDeclarationNotification :=
  if declaration.containsSupplementaryScalar || values.any (·.labels.any (hasSupplementaryScalar ·.text)) then
    [.supplementaryCharacter]
  else []

/-- The count class per declared locale (`countInvalidFor`), which the model reader refuses as it refuses the
label classes below. -/
@[no_expose] def enumerationCountNotifications (locales : List String) (values : List EnumerationValueDeclaration) :
    List FieldTypeNotification :=
  (locales.filter (countInvalidFor values)).map fun locale => .declared .countOfValuesInvalid [locale]

/-- The label classes after the category separator, in kernel 31.3.1's order: the missing-token class for an
entry storing no token beside a filled text in a declared locale; the display class; one labelled duplicate per
stored value, after Java's `trim`, that two or more labelled entries repeat, whatever their locales and texts;
and each text duplicated in a declared locale, once whatever the locales, since the notification names the
text alone (kernel 31.1.1 for the classes; a12-dmkits `p7ng`, `071o`
and this project's controls on 31.3.1 for the order, the blank texts and the labelled duplicate, which three
entries with two labelled draw once). The model reader refuses a field with any of them, so it answers as the
declaration walk does (spec/01 §1.3). -/
@[no_expose] def enumerationLabelNotifications (locales : List String) (values : List EnumerationValueDeclaration) :
    List FieldTypeNotification :=
  let coded := fun (texts : List String) =>
    ((texts.filter filledText).filter (!hasSupplementaryScalar ·)).map javaTrim
  let labelledTokens := (values.filter carriesLabel).filterMap fun value =>
    value.storedToken?.filter (!hasSupplementaryScalar ·) |>.map javaTrim
  raiseIf (values.any fun value => value.storedToken?.isNone &&
      locales.any fun locale => (labelTexts value locale).any codedText) .internalValueMissing ++
    raiseIf (values.any fun value => locales.any (displayClassFor · value)) .internalValuesAndDisplayValues ++
    ((labelledTokens.eraseDups.filter fun token => 1 < labelledTokens.count token).map
      (.declared .labelledValuesDuplicate [·])) ++
    ((locales.flatMap fun locale =>
      let perValue := values.flatMap fun value => (coded (labelTexts value locale)).eraseDups
      perValue.eraseDups.filter fun text => 1 < perValue.count text).eraseDups.map
        (.declared .displayValuesDuplicate [·]))

/-- The text classes read each text after Java's `trim`, and none names a text holding a supplementary
scalar, which draws the repertoire notification instead ([October 21 letter](../../docs/sources/inbound-handbacks.md#src-inbound-2026-10-21),
§2.3, §2.4): a trailing tab or line break is no defect, `Tier` beside `Tier ` is a duplicate. The count,
display and missing-token classes read every value entry, a token-less one included. The duplicate, tab and
pipe classes read the labels of the declared locales only, which kernel 31.1.1 is measured to do for the
duplicate class; whether it reads an undeclared locale's text for the other two is unmeasured. The labels of
an entry with no token are not scanned for supplementary scalars, which `EnumerationDeclaration` holds as
display facts of a stored token. -/
private def enumerationNotifications (context : FieldTypeContext)
    (declaration : EnumerationTypeDeclaration) : List FieldTypeNotification :=
  let locales := context.declaredLocales
  let values := declaration.values
  let coded := fun (texts : List String) =>
    ((copiedTexts texts).filter (!hasSupplementaryScalar ·)).map javaTrim
  let tokens := values.filterMap (·.storedToken?)
  let countedTexts := values.flatMap fun value =>
    (value.labels.filter fun label => locales.contains label.locale).map (·.text)
  let categoryTokens := declaration.categories.flatMap (·.tokens)
  let blockOwner := EnumerationDeclaration.ofValues values declaration.categories declaration.sValue
  -- Both sides are compared after Java's `trim` (inbound 2026-10-18, `checkConsistency` rows). A trimmed
  -- default still holding a CR or LF draws the codeless line-break class instead of `MVK_S_VALUE_INVALID`,
  -- while `A\n` and `\n` trim clean and pass (untypeable-default checkpoint, kernel 31.3.1, 2026-12-04). A
  -- Java-blank text, `U+2003` around a break or a tab included, is not copied and draws nothing
  -- (a12-dmkits `yojg` rows `inline/value-1-0` to `inline/special-5-0`, kernel 31.3.1).
  let unmatchedSValue := (copiedTexts declaration.sValue.toList).filter fun sValue =>
    !hasSupplementaryScalar sValue && !(javaTrim sValue).isEmpty &&
      !(tokens.map javaTrim).contains (javaTrim sValue)
  -- Kernel 31.3.1's order (a12-dmkits `071o` rows `labels/combined-*`, `build/order-all-measured` and
  -- `labels/unassigned`, `p7ng` and this project's controls): the character and repertoire blocks, the value
  -- and display separators, the count, the category separator, the label classes, the category token
  -- classes, the duplicate blocks, the values-missing block, and last the repeated-value notification, which
  -- a12-dmkits reads as the model serializer's refusal (KF494). The places of the category-name block and of
  -- the line-break, default and message classes are unmeasured.
  let blocks := fun (raised : List EnumerationDeclarationNotification) => raised.map .enumerationBlock
  blocks (EnumerationDeclaration.invalidCharacterNotificationsOf context.charset
      (values.filterMap (·.writtenToken?)) ++ enumerationSupplementaryNotifications values blockOwner ++
      blockOwner.categoryNameNotifications) ++
    ((coded tokens).filter hasSeparator).map (.declared .internalValueInvalid [·]) ++
    ((coded countedTexts).filter hasSeparator).map (.declared .displayValueInvalid [·]) ++
    enumerationCountNotifications locales values ++
    ((coded categoryTokens).filter hasSeparator).map (.declared .categoryValueInvalid [·]) ++
    enumerationLabelNotifications locales values ++
    blocks (blockOwner.shortfallNotifications ++ blockOwner.surplusNotifications ++
      blockOwner.categoryDuplicateNotifications ++ blockOwner.internalDuplicateNotifications ++
      blockOwner.valuesMissingNotifications) ++
    raiseIf ((copiedTexts (tokens ++ countedTexts ++ categoryTokens)).any (hasLineBreak ∘ javaTrim) ||
      unmatchedSValue.any (hasLineBreak ∘ javaTrim)) .lineBreak ++
    raiseIf (unmatchedSValue.any fun sValue => !hasLineBreak (javaTrim sValue)) .sValueInvalid ++
    messageNotifications context .enumerationInvalidValue declaration.messages ++
    (if context.ownType then blocks (EnumerationDeclaration.repeatedEntryNotifications
      (values.map (·.writtenToken?))) else [])

/-- The place of a notification's class in `enumerationNotifications`' order, which across Enumeration fields
is the Kernel's order too: each class finishes for every field before the next (a12-dmkits `071o` and `eseb`
two-field rows, kernel 31.3.1). The places of the category-name, line-break, default and message classes are
unmeasured there as within one field. Each field's own list rises through these places, so a stable sort by
them leaves one field's order as it was, which the single-field locks would catch if this table drifted. -/
def FieldTypeNotification.enumerationClass : FieldTypeNotification → Nat
  | .enumerationBlock (.invalidCharacter _ _) => 0
  | .enumerationBlock .supplementaryCharacter => 1
  | .enumerationBlock .categoryNameMissing => 2
  | .declared .internalValueInvalid _ => 3
  | .declared .displayValueInvalid _ => 4
  | .declared .countOfValuesInvalid _ => 5
  | .declared .categoryValueInvalid _ => 6
  | .declared .internalValueMissing _ => 7
  | .declared .internalValuesAndDisplayValues _ => 8
  | .declared .labelledValuesDuplicate _ => 9
  | .declared .displayValuesDuplicate _ => 10
  | .enumerationBlock (.missingCategoryValue _ _) => 11
  | .enumerationBlock (.missingInternalValue _ _) => 12
  | .enumerationBlock (.categoryValueDuplicate _ _) => 13
  | .enumerationBlock (.internalValuesDuplicate _) => 14
  | .enumerationBlock .internalValuesMissing => 15
  | .declared .lineBreak _ => 16
  | .declared .sValueInvalid _ => 17
  -- An Enumeration declaration raises no other declared class.
  | .declared _ _ | .message _ => 18
  | .enumerationBlock (.repeatedValue _) | .enumerationBlock .repeatedTokenless => 19

/-! ## The judgement of one field -/

/-- The notifications with every repeat but a message class's removed: the message owner reports one class
per failing declared locale, which the parameters do not tell apart (a12-dmkits `9dnt` rows `local/0.14`
and `local/1.14`, this project's control E.1 on an Enumeration, kernel 31.3.1). -/
private def eraseRepeatsBesideMessages (raised : List FieldTypeNotification) : List FieldTypeNotification :=
  raised.foldl (init := []) fun kept notification =>
    if notification matches .message _ || !kept.contains notification then kept ++ [notification] else kept

/-- The notifications the field's type declaration raises, or the unbuilt-model outcome. The pattern
admission needs the host's Java compilation, so the compiler is a parameter; `builtinStringPatternCompiler`
refuses Java-valid sources outside its fragment, which this law would then report as invalid
patterns. A repeated notification collapses to one, but a message class repeated per locale. -/
@[no_expose] def FieldTypeDeclaration.judge (compilePattern : StringPatternCompiler) (context : FieldTypeContext) :
    FieldTypeDeclaration → FieldTypeJudgement
  | .string declaration =>
      if hintListLocaleRepeated declaration.hintList then .modelNotBuilt
      else .notifications (eraseRepeatsBesideMessages (stringNotifications compilePattern context declaration))
  | .number declaration => .notifications (numberNotifications declaration).eraseDups
  | .custom declaration => .notifications (customNotifications declaration).eraseDups
  -- An empty format is the kind's default and a Java-blank nonempty one fails the Date constructor the three
  -- kinds share, on a field and through a type definition (this project's controls on kernel 31.3.1,
  -- 2026-12-19, beside a12-dmkits `afmh` §1).
  -- An empty or absent fragment format fails the build: the fragment's format is required (the retained
  -- 31.1.1 row `tb-frag-nobody`; peer KF494's body without the member, and `afmh` on kernel 31.3.1).
  | .date declaration =>
      let declaration := { declaration with format := declaration.format.filter (!·.isEmpty) }
      if declaration.format.any ExecutableDeclaration.blank then .modelNotBuilt
      else .notifications (dateNotifications declaration).eraseDups
  | .temporal declaration =>
      let declaration := { declaration with format := declaration.format.filter (!·.isEmpty) }
      if declaration.format.any ExecutableDeclaration.blank then .modelNotBuilt
      else .notifications (temporalNotifications declaration).eraseDups
  | .dateFragment declaration =>
      if declaration.format.getD "" == "" then .modelNotBuilt
      else .notifications (dateFragmentNotifications declaration).eraseDups
  | .dateRange declaration => .notifications (dateRangeNotifications declaration).eraseDups
  | .enumeration declaration =>
      -- Under a restricted charset the check's character scan fails on an entry with no written token,
      -- which leaves no model whatever else is reported (a12-dmkits `071o` rows `build/omit-none-restricted`
      -- and `build/full-order`, kernel 31.3.1).
      let scanFails := !(context.charset matches .defaultBmp) && declaration.values.any (·.writtenToken?.isNone)
      if declaration.values.isEmpty || categoryNamesCollide declaration.categories || scanFails then .modelNotBuilt
      else .notifications (eraseRepeatsBesideMessages (enumerationNotifications context declaration))
  | .other => .notifications []

end A12Kernel
