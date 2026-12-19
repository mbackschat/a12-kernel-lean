module

public import A12Kernel.Elaboration.JavaOtherCategory
public import A12Kernel.Elaboration.StringPatternMessage
public import A12Kernel.Elaboration.ValidationMessageDiagnostic
public import A12Kernel.Semantics.LegalCharset
public import A12Kernel.Semantics.String

@[expose] public section

/-! # Which classes a field's own messages draw

A field declaration can carry its own message per locale: a String pattern's invalid-value text, an
Enumeration's invalid-value text, a required field's text, or a String text with no pattern to pair.
The model check reads them as one field, not one text at a time
([`spec/11`](../../spec/11-messages-and-custom.md),
[inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-26n-field-message-gates),
[inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-27a-field-message-render)):

- the locales are asked **in the order the model declares them**, whatever order the entries are
  written in, each reading its own entry or else its language's (`FieldMessageEntry.checkedFor?`), and
  an entry no declared locale reads is never asked;
- of two entries for one locale the **later** is asked;
- the texts meet the pattern message's lexical and parameter gates, and **every** declared locale whose
  text fails reports its own class, in declared order (kernel 30.8.1 reported the first only), once per
  language, class and parameter;
- a required field's own text meets no gate, and a field whose messages the declaration walk withholds
  is never reached;
- the pairing and locale classes are asked of the copy the model check makes of the declaration, not
  of the texts as written ([`CopiedText`](#A12Kernel.CopiedText)): a String's pattern and its message
  require each other, so a kept pattern with no kept message draws `MVK_ERROR_MESSAGE_AND_PATTERN_INVALID`,
  a kept message with no kept pattern `MVK_ERROR_MESSAGE_AND_NO_PATTERN`, beside whatever gate its
  characters fail ([`kf318`](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf318)), and a refused text on
  the other side withholds the class; a copied message whose text trims away beside a kept pattern
  draws `MVK_LANGUAGE_MISSING`; and copying one declared locale's message but not another's draws
  `MVK_ERROR_MESSAGE_FOR_LANGUAGE_MISSING` on either arm (a12-dmkits `9dnt`, kernel 31.3.1:
  [checkpoint](../../docs/sources/declaration-locale-and-hint-probes.md#src-message-copy));
- a text carrying a lone surrogate meets the encoding gate after the line break: `WRONG_ENCODING` stands
  in place of the character or parameter class that text would otherwise draw (rows `we-s`, `we-e`,
  [spec/11](../../spec/11-messages-and-custom.md)). A JSON file cannot carry a lone surrogate through a
  parser that replaces it, so the model reader rewrites each to `loneSurrogateStandIn` before parsing and
  the shared gates read that scalar.

Each text's gates are [`StringPatternMessage`](StringPatternMessage.lean)'s; this module owns only
which texts are asked, the pairing classes and the locale classes.
-/

namespace A12Kernel

/-- Java's `Character.isWhitespace`: the space, line and paragraph separators but the three no-break spaces
U+00A0, U+2007 and U+202F, and U+0009 to U+000D and U+001C to U+001F. The hint-text grids measure U+1680,
U+2000, U+2003, U+2028, U+2029 and U+3000 as blank and the three no-break spaces as not (a12-dmkits'
`hint-text-2026-12-18` whitespace grid); the other members follow the JDK's definition, unmeasured. -/
def isJavaWhitespace (character : Char) : Bool :=
  let c := character.toNat
  (0x09 ≤ c && c ≤ 0x0D) || (0x1C ≤ c && c ≤ 0x20) || c == 0x1680 || (0x2000 ≤ c && c ≤ 0x2006) ||
    (0x2008 ≤ c && c ≤ 0x200A) || c == 0x2028 || c == 0x2029 || c == 0x205F || c == 0x3000

/-- Whether a text holds a CR or LF. -/
def hasLineBreak (text : String) : Bool :=
  text.toList.any fun character => character == '\n' || character == '\r'

/-- Whether a text of a field declaration draws the field's line-break notification: a CR or LF left inside
it by Java's `trim`, a comment's closing LF in a pattern included; a text holding a supplementary
scalar draws the repertoire notification instead, and NEL, LS and PS are no break here
(`hint-text-2026-12-18` whitespace and cross grids). -/
def textBreaks (text : String) : Bool :=
  !hasSupplementaryScalar text && hasLineBreak (javaTrim text)

/-- Whether a field message text draws the field's repertoire notification: a lone surrogate, or a
supplementary scalar the invalid-character class does not already name (`we-s`, `we-e`, `we-emoji`). -/
def messageRepertoire (text : String) : Bool :=
  text.toList.any fun character => character == loneSurrogateStandIn ||
    (!isBmpScalar character && !isJavaOtherCategory character)

/-- What becomes of one declaration text when the model check copies the declaration into the document
its declaration rules read: a Java-blank text is not copied, nor the locale of a message it would carry;
every other text is copied as Java's `trim` leaves it, so one holding only characters at or below U+0020
beside a control character, such as U+0001, is copied empty; and a copied text that draws the field's
line-break or repertoire notification is refused there, so no rule asking whether it is present is
decided. The copy step is read in `../a12-kernel/` at checkout `44e051d564cb32ed1d96585552217804d4450302`
(`DataCollectorUtils.addValue` and `addErrorMessageIntern`); the outcomes are a12-dmkits `9dnt` and this
project's controls on kernel 31.3.1
([checkpoint](../../docs/sources/declaration-locale-and-hint-probes.md#src-message-copy)). That a lone
surrogate is refused like a supplementary scalar is this account's extension, unmeasured. -/
inductive CopiedText where
  | skipped
  | emptied
  | refused
  | kept
  deriving Repr, DecidableEq

/-- Classify one text, `refuses` naming the texts its carrier's copy refuses. -/
def CopiedText.of (refuses : String → Bool) (text : String) : CopiedText :=
  if text.all isJavaWhitespace then .skipped
  else if (javaTrim text).isEmpty then .emptied
  else if refuses text then .refused
  else .kept

/-- A field message text's copy: refused exactly when it draws the field's line-break or repertoire
notification. -/
def CopiedText.ofMessage (text : String) : CopiedText :=
  .of (fun text => textBreaks text || messageRepertoire text) text

/-- Which declaration a field message belongs to. A String's arm is its pattern's copy
([`CopiedText`](#A12Kernel.CopiedText)): kept, refused, or neither. -/
inductive FieldMessageCarrier where
  | stringPattern
  /-- A String whose pattern the copy refuses, so neither pairing class is decided. -/
  | stringPatternRefused
  | stringNoPattern
  | enumerationInvalidValue
  | required
  deriving Repr, DecidableEq

/-- One message entry as the model writes it. -/
structure FieldMessageEntry where
  locale : String
  text : String
  deriving Repr, DecidableEq

/-- The text asked for one locale: the last entry written for it. -/
def FieldMessageEntry.askedFor? (entries : List FieldMessageEntry) (locale : String) :
    Option String :=
  (entries.filter (·.locale == locale)).getLast?.map (·.text)

/-- The language of a locale key, the part before its first separator. -/
def localeKeyLanguage (locale : String) : String := (locale.splitOn "_").headD locale

/-- The text the model check reads for one declared locale: the entry for that locale, otherwise the entry
for its language alone, an empty text for the locale masking the language's; never a sibling region or an
intermediate country, so "en_US_POSIX" reads "en" but not "en_US". Read in `../a12-kernel/` at checkout
`44e051d564cb32ed1d96585552217804d4450302` (`FieldTypeMappingUtils.getErrorMessage`, the lookup the hint
lists share) and measured by a12-dmkits `u3x3` rows 2, 3, 11, 12, 23 and 25 of the regional and variant
families on kernel 31.3.1
([checkpoint](../../docs/sources/declaration-locale-and-hint-probes.md#src-message-fallback)). Whether
rendering reads the same entry is unmeasured, so the renderer keeps `askedFor?`. -/
def FieldMessageEntry.checkedFor? (entries : List FieldMessageEntry) (locale : String) : Option String :=
  FieldMessageEntry.askedFor? entries locale <|>
    if localeKeyLanguage locale == locale then none
    else FieldMessageEntry.askedFor? entries (localeKeyLanguage locale)

/-- The parameter a refused text names in its notification: an invalid parameter's name, which separates
two otherwise equal notifications, and nothing for the other classes, whose character the notification
does not name (a12-dmkits `u3x3` regional rows 16, 17 and 24). -/
private def failureParameter? : ValidationMessageTemplateError → Option String
  | .invalidParameter parameter => some parameter
  | .unsupportedCharacterWithError _ cause => failureParameter? cause
  | _ => none

/-- A text's named class under the pattern message's gates, with the parameter its notification names. An
empty text draws none here: whether a message is there at all is the presence rule's question below. -/
private def fieldMessageTextFailure? (tokens : StringPatternMessageTokens) (text : String) :
    Option (KernelStaticDiagnostic × Option String) :=
  match elaborateStringPatternMessageTemplate tokens text with
  | .ok _ | .error .emptyTemplate => none
  | .error error => error.namedStringPatternDiagnostic?.map (·, failureParameter? error)

/-- Every class one field's messages draw, in the order text, locale, pairing: one text class for each
declared locale whose text fails, in declared order, two locales of one language reporting a class and
parameter once (a12-dmkits `u3x3` regional rows 14 and 17 to 24 against bilingual row 22). `reached` is false for a field whose messages the
declaration walk withholds. The pairing and locale rules are measured on a String alone; an
Enumeration's or a required field's message meets neither here, which no row measures, and no row orders
a text class against a locale class. -/
@[no_expose] def fieldMessageDiagnostics (tokens : StringPatternMessageTokens)
    (declaredLocales : List String) (carrier : FieldMessageCarrier)
    (entries : List FieldMessageEntry) (reached : Bool := true) : List KernelStaticDiagnostic :=
  if !reached || carrier == .required then []
  else
    let asked := declaredLocales.filterMap (FieldMessageEntry.checkedFor? entries)
    let failures := declaredLocales.filterMap fun locale => (FieldMessageEntry.checkedFor? entries locale).bind
      fun text => (fieldMessageTextFailure? tokens text).map fun (diagnostic, parameter) =>
        ((localeKeyLanguage locale, diagnostic, parameter), diagnostic)
    let textClasses := (failures.foldl (init := []) fun kept failure =>
      if kept.any (·.1 == failure.1) then kept else kept ++ [failure]).map (·.2)
    let copies := asked.map CopiedText.ofMessage
    let copiedLocales := (copies.filter (· != .skipped)).length
    let isString := carrier == .stringPattern || carrier == .stringPatternRefused || carrier == .stringNoPattern
    let forLanguageMissing := isString && 0 < copiedLocales && copiedLocales < declaredLocales.length
    -- Whether a message is kept: yes beside a kept text, undecided beside only refused ones.
    let messageKept : Option Bool :=
      if copies.contains .kept then some true else if copies.contains .refused then none else some false
    let pairing := match carrier with
      | .stringPattern => if messageKept == some false then [.errorMessageAndPatternInvalid] else []
      | .stringNoPattern => if messageKept == some true then [.errorMessageAndNoPattern] else []
      | _ => []
    textClasses ++ (if forLanguageMissing then [.errorMessageForLanguageMissing] else []) ++
      (if carrier == .stringPattern && copies.contains .emptied then [.languageMissing] else []) ++ pairing

end A12Kernel
