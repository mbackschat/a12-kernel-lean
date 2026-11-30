module

public import A12Kernel.Semantics.JavaPattern

@[expose] public section

/-! # A12Kernel.Elaboration.JavaPatternParse — reading a source into the regular Java-pattern fragment

The reader accepts only sources whose every construct lies in [the fragment](../Semantics/JavaPattern.lean)
and that Java's `Pattern` compiles to the same meaning, and answers `none` for everything else. `none` is
never a Java rejection: a source outside the fragment may be legal Java, so the built-in compiler reports
it as host-unsupported. The accepted grammar is deliberately narrow:

- a literal is any code point other than `\ ^ $ . | ? * + ( ) [ ] { }`;
- an escape is `\t`, `\n`, `\r`, `\f`, `\d`, `\D`, `\s`, `\S`, `\w`, `\W`, `\h`, `\H`, `\v`, `\V`,
  `\xhh`, `\x{h…h}` or `\uhhhh` naming a non-surrogate code point, or a backslash before ASCII punctuation,
  which Java reads literally; outside a class `\R` is one too;
- a class is `[` with an optional `^`, then one or more unions joined by `&&`, each of single code points,
  escapes and `x-y` ranges with `x ≤ y`, a `-` first or last being literal, a `^` after the first position
  literal; the leading `^` negates the whole intersection; `[`, a lone `&` and a leading `]` are outside the
  fragment;
- groups are `(…)` and `(?:…)`; quantifiers are `?`, `*`, `+`, `{n}`, `{n,}` and `{n,m}` with `n ≤ m ≤ 1000`,
  each optionally reluctant, and a possessive or stacked quantifier is outside the fragment;
- `^` may open and `$` may close a top-level alternative, where whole-value matching makes both inert;
  anywhere else they are outside the fragment.

The [pattern sweep](../../docs/sources/kernel-31-calibration-probes.md#src-fc8-pattern-sweep) runs the
Kernel over most constructs. Those it leaves out, from negated predefined classes inside a class and escaped
range ends to `{0,m}` and the reluctant `{n}?`, `{n,}?`, `??` and `+?`, rest on a local JDK 21 run instead,
listed with their rows in [the fragment's conformance cases](../Conformance/JavaPattern.lean).
-/

namespace A12Kernel

namespace JavaPatternParse

private def hexValue? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def hexDigits? : List Char → Option Nat
  | [] => some 0
  | c :: rest => do
      let high ← hexValue? c
      let low ← hexDigits? rest
      pure (high * 16 ^ rest.length + low)

/-- A code point named by a hex escape; surrogates and out-of-range values stay outside the fragment. -/
private def codePoint? (value : Nat) : Option Char :=
  if value.isValidChar then some (Char.ofNat value) else none

private def isAsciiPunctuation (c : Char) : Bool :=
  c.toNat < 128 && !c.isAlphanum && c.toNat > 32 && c.toNat != 127

private def isMeta (c : Char) : Bool :=
  "\\^$.|?*+()[]{}".contains c

/-- An escape body after the backslash, shared by both loci: a single code point or a predefined class. -/
private def escape? : List Char → Option (JavaClassItem × List Char)
  | 't' :: rest => some (.single '\t', rest)
  | 'n' :: rest => some (.single '\n', rest)
  | 'r' :: rest => some (.single '\r', rest)
  | 'f' :: rest => some (.single (Char.ofNat 0x0C), rest)
  | 'd' :: rest => some (.predefined .digit false, rest)
  | 'D' :: rest => some (.predefined .digit true, rest)
  | 's' :: rest => some (.predefined .space false, rest)
  | 'S' :: rest => some (.predefined .space true, rest)
  | 'w' :: rest => some (.predefined .word false, rest)
  | 'W' :: rest => some (.predefined .word true, rest)
  | 'h' :: rest => some (.whitespace .horizontal false, rest)
  | 'H' :: rest => some (.whitespace .horizontal true, rest)
  | 'v' :: rest => some (.whitespace .vertical false, rest)
  | 'V' :: rest => some (.whitespace .vertical true, rest)
  | 'x' :: '{' :: rest => do
      let digits := rest.takeWhile (· != '}')
      match rest.drop digits.length with
      | '}' :: rest =>
          if digits.isEmpty || digits.length > 6 then none
          else do
            let c ← codePoint? (← hexDigits? digits)
            pure (.single c, rest)
      | _ => none
  | 'x' :: a :: b :: rest => do
      let c ← codePoint? (← hexDigits? [a, b])
      pure (.single c, rest)
  | 'u' :: a :: b :: c :: d :: rest => do
      let ch ← codePoint? (← hexDigits? [a, b, c, d])
      pure (.single ch, rest)
  | c :: rest => if isAsciiPunctuation c then some (.single c, rest) else none
  | [] => none

/-- One class member that may serve as a range endpoint. -/
private def classSingle? : List Char → Option (Char × List Char)
  | '\\' :: rest => match escape? rest with
      | some (.single c, rest) => some (c, rest)
      | _ => none
  | c :: rest => if c == '[' || c == ']' || c == '&' then none else some (c, rest)
  | [] => none

/-- A single endpoint followed by `-` and another endpoint is a range; a `-` before `]` is left for
the next unit, which reads it as a literal. -/
private def rangeFrom? (lower : Char) : List Char → Option (JavaClassItem × List Char)
  | '-' :: next =>
      if next.head? == some ']' then some (.single lower, '-' :: next)
      else do
        let (upper, rest) ← classSingle? next
        if upper < lower then none else pure (.range lower upper, rest)
  | rest => some (.single lower, rest)

/-- One class member; `atStart` admits a literal leading `-`. -/
private def classUnit? (atStart : Bool) : List Char → Option (JavaClassItem × List Char)
  | '-' :: rest => if atStart || rest.head? == some ']' then some (.single '-', rest) else none
  | '\\' :: rest => do
      match ← escape? rest with
      | (.single c, rest) => rangeFrom? c rest
      | (item, rest) => pure (item, rest)
  | chars => do
      let (c, rest) ← classSingle? chars
      rangeFrom? c rest

/-- One union's members up to a `&&` or the closing `]`, neither consumed, at least one. -/
private def classUnion : Nat → Bool → List Char → Option (List JavaClassItem × List Char)
  | 0, _, _ => none
  | _ + 1, false, ']' :: rest => some ([], ']' :: rest)
  | _ + 1, false, '&' :: '&' :: rest => some ([], '&' :: '&' :: rest)
  | fuel + 1, atStart, chars => do
      let (item, rest) ← classUnit? atStart chars
      let (items, rest) ← classUnion fuel false rest
      pure (item :: items, rest)

/-- The unions up to the closing `]`, each later one intersected with those before it. -/
private def classItems : Nat → List JavaClassItem → List Char → Option (List JavaClassItem × List Char)
  | 0, _, _ => none
  | _ + 1, items, ']' :: rest => some (items, rest)
  | fuel + 1, items, '&' :: '&' :: rest => do
      let (next, rest) ← classUnion fuel true rest
      classItems fuel [.intersection items next] rest
  | _ + 1, _, _ => none

private def charClass? (fuel : Nat) : List Char → Option (JavaPattern × List Char)
  | '^' :: rest => do
      let (items, rest) ← classUnion fuel true rest
      let (items, rest) ← classItems fuel items rest
      pure (.charClass true items, rest)
  | ']' :: _ => none
  | chars => do
      let (items, rest) ← classUnion fuel true chars
      let (items, rest) ← classItems fuel items rest
      pure (.charClass false items, rest)

private def digitsPrefix : List Char → List Char × List Char
  | c :: rest =>
      if '0' ≤ c && c ≤ '9' then
        let (digits, rest) := digitsPrefix rest
        (c :: digits, rest)
      else ([], c :: rest)
  | [] => ([], [])

private def decimal? (digits : List Char) : Option Nat :=
  if digits.isEmpty || digits.length > 4 then none
  else
    let value := digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
    if value ≤ 1000 then some value else none

/-- A quantifier's bounds and the text after it; `none` when no quantifier starts here. -/
private def quantifier? : List Char → Option ((Nat × Option Nat) × List Char)
  | '?' :: rest => some ((0, some 1), rest)
  | '*' :: rest => some ((0, none), rest)
  | '+' :: rest => some ((1, none), rest)
  | '{' :: rest => do
      let (low, rest) := digitsPrefix rest
      let min ← decimal? low
      match rest with
      | '}' :: rest => pure ((min, some min), rest)
      | ',' :: '}' :: rest => pure ((min, none), rest)
      | ',' :: rest =>
          let (high, rest) := digitsPrefix rest
          match rest with
          | '}' :: rest => do
              let max ← decimal? high
              if max < min then none else pure ((min, some max), rest)
          | _ => none
      | _ => none
  | _ => none

private def startsQuantifier : List Char → Bool
  | c :: _ => c == '?' || c == '*' || c == '+' || c == '{'
  | [] => false

mutual

/-- Alternatives separated by `|`; `topLevel` admits the inert anchors. -/
private def alternation : Nat → Bool → List Char → Option (JavaPattern × List Char)
  | 0, _, _ => none
  | fuel + 1, topLevel, chars => do
      let (first, rest) ← sequence fuel topLevel true chars
      match rest with
      | '|' :: rest => do
          let (others, rest) ← alternation fuel topLevel rest
          pure (.alt first others, rest)
      | rest => pure (first, rest)

/-- Items up to `|`, `)` or the end. -/
private def sequence : Nat → Bool → Bool → List Char → Option (JavaPattern × List Char)
  | 0, _, _, _ => none
  | fuel + 1, topLevel, atStart, chars =>
      match chars with
      | [] => some (.empty, [])
      | '|' :: _ | ')' :: _ => some (.empty, chars)
      | '^' :: rest => if topLevel && atStart then sequence fuel topLevel false rest else none
      | '$' :: rest =>
          if topLevel && (rest.isEmpty || rest.head? == some '|') then some (.empty, rest) else none
      | _ => do
          let (item, rest) ← quantified fuel chars
          let (others, rest) ← sequence fuel topLevel false rest
          pure (.seq item others, rest)

/-- One atom with its optional quantifier. -/
private def quantified : Nat → List Char → Option (JavaPattern × List Char)
  | 0, _ => none
  | fuel + 1, chars => do
      let (body, rest) ← atom fuel chars
      match quantifier? rest with
      | none => pure (body, rest)
      | some ((min, max), rest) =>
          let rest := match rest with
            | '?' :: rest => rest
            | rest => rest
          if startsQuantifier rest then none else pure (.repetition body min max, rest)

private def atom : Nat → List Char → Option (JavaPattern × List Char)
  | 0, _ => none
  | fuel + 1, chars =>
      match chars with
      | '.' :: rest => some (.dot, rest)
      | '[' :: rest => charClass? fuel rest
      | '(' :: '?' :: ':' :: rest => group fuel rest
      | '(' :: '?' :: _ => none
      | '(' :: rest => group fuel rest
      | '\\' :: 'R' :: rest => some (.lineBreak, rest)
      | '\\' :: rest => do
          let (item, rest) ← escape? rest
          pure (.charClass false [item], rest)
      | c :: rest => if isMeta c then none else some (.literal c, rest)
      | [] => none

private def group : Nat → List Char → Option (JavaPattern × List Char)
  | 0, _ => none
  | fuel + 1, chars => do
      let (body, rest) ← alternation fuel false chars
      match rest with
      | ')' :: rest => pure (body, rest)
      | _ => none

end

end JavaPatternParse

/-- Read a source into the fragment, the empty source as one empty alternative, or `none` when any part lies
outside it. -/
@[no_expose] def JavaPattern.parse? (source : String) : Option JavaPattern :=
  let chars := source.toList
  match JavaPatternParse.alternation (4 * chars.length + 4) true chars with
  | some (pattern, []) => some pattern
  | _ => none

end A12Kernel
