module

public import A12Kernel.Semantics.NumericTarget
public import A12Kernel.Semantics.Observation
public import A12Kernel.Semantics.String

@[expose] public section

/-! # Stored Number input and formal-read selection

This capsule owns the representation boundary between a Number cell's stored value and the one text consumed by formal checking and value-reading operators. A decimal-valued placement retains its exact signed scale and derives a stripped/minimum-scale read; a String-valued placement remains verbatim. Host ingestion, locale-specific separators, semantic-index normalization, and computed-target rendering remain separate.
-/

namespace A12Kernel

/-- Exact decimal-valued source identity, including the negative scales that plain rendering erases. -/
structure NumericInputDecimal where
  unscaled : Int
  scale : Int
  deriving Repr, DecidableEq

namespace NumericInputDecimal

/-- Plain dot-decimal storage text. Negative scale is expanded without losing the retained identity. -/
def storedNumber (value : NumericInputDecimal) : StoredNumber :=
  if value.scale < 0 then
    { unscaled := value.unscaled * (decimalFactor value.scale.natAbs : Nat)
      scale := 0 }
  else
    { unscaled := value.unscaled
      scale := value.scale.toNat }

/-- Render the exact decimal as the plain text physically retained by the document. -/
def storedText (value : NumericInputDecimal) : String :=
  value.storedNumber.render

/-- The computed-target equality quotient. A negative-scale source cannot equal canonical computed output even when its plain text agrees. -/
def sourceIdentity (value : NumericInputDecimal) : NumericSourceIdentity :=
  if value.scale < 0 then
    .nonComputedForm
  else
    .decimal { unscaled := value.unscaled, scale := value.scale.toNat }

/-- The stored value's integer digits as a decimal's precision less its scale: zero or negative below one,
and a coefficient of `0` counting one digit. -/
def integerDigits (value : NumericInputDecimal) : Int :=
  ((toString value.unscaled.natAbs).length : Int) - value.scale

/-- Strip only fractional trailing zeros, pad to the declaration's minimum fractional scale, and cap the
scale so the text keeps at most fifteen digits, rounding the dropped digits half up. Kernel 31.3.1 caps the
scale at `15` less the stored value's `integerDigits`, never below zero; kernel 31.1.1 had no cap
(a12-dmkits KF681, measured on the pad and the rounding; the floor at zero and the count below one are
source reading). -/
def formalReadStored (value : NumericInputDecimal)
    (minimumScale : Nat) : StoredNumber :=
  let stored := value.storedNumber
  let naturalScale := (StoredNumber.stripFractionalZeros stored.unscaled.natAbs stored.scale).2
  let selectedScale := min (max naturalScale minimumScale) (15 - value.integerDigits).toNat
  { unscaled := rescaleHalfUpUnscaled stored.amount selectedScale, scale := selectedScale }

/-- Render the declaration-adjusted text consumed by formal checking and value readers. -/
def formalReadText (value : NumericInputDecimal)
    (minimumScale : Nat) : String :=
  (value.formalReadStored minimumScale).render

end NumericInputDecimal

/-- The two in-memory Number storage regimes. Empty placements are represented outside this type. -/
inductive NumericStoredInput where
  | decimal (value : NumericInputDecimal)
  | text (value : String)
  deriving Repr, DecidableEq

namespace NumericStoredInput

/-- Embed the existing nonnegative-scale stored decimal identity into the input regime. -/
def ofStoredNumber (value : StoredNumber) : NumericStoredInput :=
  .decimal { unscaled := value.unscaled, scale := value.scale }

/-- The exact physical storage text selected by the input regime. -/
def storedText : NumericStoredInput → String
  | .decimal value => value.storedText
  | .text value => value

/-- Select the one text observed by every runtime evaluation channel. -/
def formalReadText (minimumScale : Nat) : NumericStoredInput → String
  | .decimal value => value.formalReadText minimumScale
  | .text value => value

/-- The scale-sensitive identity used when comparing original and computed target storage. -/
def sourceIdentity : NumericStoredInput → NumericSourceIdentity
  | .decimal value => value.sourceIdentity
  | .text _ => .nonComputedForm

end NumericStoredInput

/-- The Number formal check's classes in the Kernel's check order, one per surfaced code. Message
text is a later boundary. -/
inductive NumericFormalReadError where
  | leadingPlus
  | malformed
  | totalDigitsTooLong
  | signedZero
  | negativeNotAllowed
  | decimalSeparatorForbidden
  | decimalSeparatorRequired
  | fractionalDigitsOutOfRange
  | integerDigitsTooLong
  | zeroNotAllowed
  | leadingZerosNotAllowed
  | textTooShort
  | textTooLong
  | belowMinimum
  | aboveMaximum
  deriving Repr, DecidableEq

/-- The code a validation consumer reads, a function of the failing class alone. -/
def NumericFormalReadError.errorCode : NumericFormalReadError → String
  | .leadingPlus => "zahlMitPlus"
  | .malformed => "zahlHatUngueltigeZeichen"
  | .totalDigitsTooLong => "stelligkeitZuLang"
  | .signedZero => "zahlNullEnthaeltVorzeichen"
  | .negativeNotAllowed => "zahlMitVorzeichen"
  | .decimalSeparatorForbidden => "zahlHatDezimalTrenner"
  | .decimalSeparatorRequired => "zahlOhneDezimalTrenner"
  | .fractionalDigitsOutOfRange => "zahlFalscheAnzahlNachkommastellen"
  | .integerDigitsTooLong => "zahlZuvieleVorkommastellen"
  | .zeroNotAllowed => "zahlIstNull"
  | .leadingZerosNotAllowed => "zahlHatFuehrendeNullen"
  | .textTooShort => "zahlZuKurz"
  | .textTooLong => "zahlZuLang"
  | .belowMinimum => "zahlZuKlein"
  | .aboveMaximum => "zahlZuGross"

/-- The plus-signed number the Kernel refuses before reading the text at all: a plus, ASCII digits and
an optional dot with ASCII digits. Any other text led by a plus is unreadable. -/
def hasLeadingPlusShape (text : String) : Bool :=
  match text.toList with
  | '+' :: rest =>
      let (whole, suffix) := rest.span Char.isDigit
      !whole.isEmpty && match suffix with
        | [] => true
        | '.' :: fraction => !fraction.isEmpty && fraction.all Char.isDigit
        | _ => false
  | _ => false

/-- Parsed ASCII dot-decimal text together with lexical facts that exact rational value alone erases. -/
structure ParsedNumericFormalRead where
  value : Rat
  negative : Bool
  hasDecimalSeparator : Bool
  fractionalDigits : Nat
  integerDigits : Nat
  digitCount : Nat
  leadingZeros : Bool
  deriving Repr, DecidableEq

/-- Parse the Number formal check's locale-neutral dot-decimal profile: optional minus, nonempty ASCII integer digits, and an optional dot followed by nonempty ASCII fractional digits. -/
def parseNumericFormalRead? (text : String) : Option ParsedNumericFormalRead := do
  let (negative, characters) := match text.toList with
    | '-' :: rest => (true, rest)
    | rest => (false, rest)
  let (wholeCharacters, suffix) := characters.span (· != '.')
  if wholeCharacters.isEmpty then none else
  let whole ← parseAsciiNatural? (String.ofList wholeCharacters)
  let (fraction, fractionalDigits, hasDecimalSeparator) ← match suffix with
    | [] => some (0, 0, false)
    | '.' :: fractionCharacters =>
        if fractionCharacters.isEmpty then none else
        let fraction ← parseAsciiNatural? (String.ofList fractionCharacters)
        some (fraction, fractionCharacters.length, true)
    | _ => none
  let factor := decimalFactor fractionalDigits
  let magnitude : Rat := whole + (fraction : Rat) / factor
  some {
    value := if negative then -magnitude else magnitude
    negative
    hasDecimalSeparator
    fractionalDigits
    integerDigits := wholeCharacters.length
    digitCount := wholeCharacters.length + fractionalDigits
    leadingZeros := wholeCharacters.length > 1 &&
      wholeCharacters.head? == some '0' }

namespace NumericTargetConstraints

/-- Return the first Number formal-read failure after storage-regime selection. The order follows the ordinary basic check; locale/presentation conversion has already happened. -/
def firstFormalReadError? (constraints : NumericTargetConstraints)
    (info : NumField) (text : String)
    (parsed : ParsedNumericFormalRead) : Option NumericFormalReadError :=
  if numericStoredDigitLimit < parsed.digitCount then
    some .totalDigitsTooLong
  else if parsed.negative && parsed.value = 0 &&
      constraints.zeroAllowed && info.signed then
    some .signedZero
  else if parsed.negative && !info.signed then
    if parsed.value = 0 && !constraints.zeroAllowed && constraints.amount then some .zeroNotAllowed
    else some .negativeNotAllowed
  else if constraints.fractionalDigitsChecked && info.scale = 0 && parsed.hasDecimalSeparator then
    some .decimalSeparatorForbidden
  else if 0 < constraints.minFractionalDigits &&
      !parsed.hasDecimalSeparator then
    some .decimalSeparatorRequired
  else if constraints.fractionalDigitsChecked && (parsed.fractionalDigits < constraints.minFractionalDigits ||
      info.scale < parsed.fractionalDigits) then
    some .fractionalDigitsOutOfRange
  else if constraints.maxIntegerDigits.any
      (fun maximum => maximum < parsed.integerDigits) then
    some .integerDigitsTooLong
  else if parsed.value = 0 && !constraints.zeroAllowed then
    some .zeroNotAllowed
  else if parsed.leadingZeros && !constraints.leadingZerosAllowed then
    some .leadingZerosNotAllowed
  else if constraints.minStoredLength.any
      (fun minimum => text.length < minimum) then
    some .textTooShort
  else if constraints.maxStoredLength.any
      (fun maximum => maximum < text.length) then
    some .textTooLong
  else if constraints.minimum.any (fun minimum => parsed.value < minimum) then
    some .belowMinimum
  else if constraints.maximum.any (fun maximum => maximum < parsed.value) then
    some .aboveMaximum
  else
    none

/-- Select the storage-regime text and run the declaration-owned Number check. -/
def checkFormalRead (constraints : NumericTargetConstraints)
    (info : NumField) (input : NumericStoredInput) :
    Except NumericFormalReadError (String × Rat) :=
  let text := input.formalReadText constraints.minFractionalDigits
  if hasLeadingPlusShape text then .error .leadingPlus else
  match parseNumericFormalRead? text with
  | none => .error .malformed
  | some parsed =>
      match constraints.firstFormalReadError? info text parsed with
      | some error => .error error
      | none => .ok (text, parsed.value)

/-- Project one selected input into the established scalar parser boundary. Detailed Number errors remain available from `checkFormalRead`; the shared checked cell retains the existing coarse formal cause. -/
def classifyFormalRead (constraints : NumericTargetConstraints)
    (info : NumField) (input : NumericStoredInput) : RawCell Value :=
  match constraints.checkFormalRead info input with
  | .ok (_, value) => .parsed (.num value)
  | .error .malformed => .rejected .malformed
  | .error _ => .rejected .declaredConstraint

end NumericTargetConstraints

end A12Kernel
