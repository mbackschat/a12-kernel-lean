module

public import A12Kernel.Semantics.JavaPattern

@[expose] public section

/-! # A12Kernel.Elaboration.JavaPatternParse — reading a source into the Java-pattern fragment

The reader accepts only sources whose every construct lies in [the fragment](../Semantics/JavaPattern.lean)
and that Java's `Pattern` compiles to the same meaning, and answers `none` for everything else. `none` is
never a Java rejection: a source outside the fragment may be legal Java, so the built-in compiler reports
it as host-unsupported. The accepted grammar is deliberately narrow:

- a literal is any code point other than `\ ^ $ . | ? * + ( ) [ ] { }`;
- an escape is `\t`, `\n`, `\r`, `\f`, `\d`, `\D`, `\s`, `\S`, `\w`, `\W`, `\h`, `\H`, `\v`, `\V`,
  `\xhh`, `\x{h…h}` or `\uhhhh` naming a non-surrogate code point, or a backslash before ASCII punctuation
  or a space, which Java reads literally; outside a class `\R` is one too;
- a class is `[` with an optional `^`, then one or more unions joined by `&&`, each of single code points,
  escapes and `x-y` ranges with `x ≤ y`, a `-` first or last being literal, a `^` after the first position
  literal; the leading `^` negates the whole intersection; `[`, a lone `&` and a leading `]` are outside the
  fragment;
- groups are `(…)`, `(?:…)`, `(?f-g:…)` and the lookaheads `(?=…)` and `(?!…)`, and `(?f-g)` switches flags for the rest of its group, where
  `f` and `g` are runs of the flags `i`, `s`, `d`, `m` and `x`, at least one in all and at least one after a
  `-`; `u`, `U` and every other flag are outside the fragment. `i` folds ASCII letters in literals, escapes
  and class members, `s` lets the dot take every code point, `d` leaves it only LF and makes LF the anchors' only
  terminator, and `m` makes `^` and `$` line anchors. `x` skips ASCII whitespace and `#` comments, which end before a line
  terminator, LF alone under `d`, or U+0000, that is read as a literal unless it is whitespace; inside a class the
  fragment takes skipped text only before an ordinary member, never after a range's `-`;
- `^` and `$` are anchors anywhere;
- `\n` with `n` from one to nine, then each further digit while the number names a group already opened, is
  a backreference, ASCII-caseless under `i`; a group no backreference reads records nothing, and one that a
  backreference reads must lie outside every repetition and lookahead, where Java can keep a capture from an
  abandoned path;
- quantifiers are `?`, `*`, `+`, `{n}`, `{n,}` and `{n,m}` with `n ≤ m ≤ 1000`,
  each optionally reluctant, over any item, an anchor and a lookahead included; a brace quantifier with no
  item before it, at the start, after `|`, `(`, a flag switch or another quantifier, quantifies the empty
  string, as Java reads it; a possessive quantifier, a `?`, `*` or `+` after another quantifier, and a minimum
  of two or more over a group holding an anchor or a lookahead are outside the fragment.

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
  | c :: rest => if isAsciiPunctuation c || c == ' ' then some (.single c, rest) else none
  | [] => none

/-- The inline flags in force. -/
private structure Flags where
  caseless : Bool := false
  dotAll : Bool := false
  unixLines : Bool := false
  multiline : Bool := false
  comments : Bool := false

/-- Set or clear one flag, or `none` for a letter outside the fragment. -/
private def Flags.set (flags : Flags) (on : Bool) : Char → Option Flags
  | 'i' => some { flags with caseless := on }
  | 's' => some { flags with dotAll := on }
  | 'd' => some { flags with unixLines := on }
  | 'x' => some { flags with comments := on }
  | 'm' => some { flags with multiline := on }
  | _ => none

/-- The longest run of flag letters, its length, and the text after it. -/
private def flagRun (on : Bool) : Flags → List Char → Flags × Nat × List Char
  | flags, c :: rest => match flags.set on c with
      | some flags => let (flags, count, rest) := flagRun on flags rest; (flags, count + 1, rest)
      | none => (flags, 0, c :: rest)
  | flags, [] => (flags, 0, [])

/-- The flags after `(?`, stopping before the `)` or `:` that must follow them. -/
private def inlineFlags? (flags : Flags) (chars : List Char) : Option (Flags × List Char) := do
  let (flags, on, rest) := flagRun true flags chars
  let (flags, off, rest) ← match rest with
    | '-' :: rest =>
        let (flags, off, rest) := flagRun false flags rest
        if off == 0 then none else some (flags, off, rest)
    | rest => some (flags, 0, rest)
  if on + off == 0 then none
  else match rest with
    | ')' :: _ | ':' :: _ => some (flags, rest)
    | _ => none

/-- A flag switch `(?f-g)` and the flags after it. -/
private def flagSwitch? (flags : Flags) : List Char → Option (Flags × List Char)
  | '(' :: '?' :: rest => match inlineFlags? flags rest with
      | some (flags, ')' :: rest) => some (flags, rest)
      | _ => none
  | _ => none

/-- Skip `x`'s whitespace and comments; `inComment` holds inside a `#` comment, which JDK 21 also ends at
U+0000, then a literal (a [conformance case](../Conformance/JavaPattern.lean)). -/
private def skipFree (lineEnd : Char → Bool) : Bool → List Char → List Char
  | _, [] => []
  | inComment, c :: rest =>
      if inComment && !lineEnd c && c.toNat != 0 then skipFree lineEnd true rest
      else if JavaPredefinedClass.space.contains c then skipFree lineEnd false rest
      else if c == '#' then skipFree lineEnd true rest
      else c :: rest

private def skip (flags : Flags) (chars : List Char) : List Char :=
  if flags.comments then
    skipFree (if flags.unixLines then (· == '\n') else javaLineTerminator) false chars
  else chars

/-- A code point or range as the `i` flag reads it. -/
private def fold (flags : Flags) : JavaClassItem → JavaClassItem
  | .single c => if flags.caseless then .caselessRange c c else .single c
  | .range lower upper => if flags.caseless then .caselessRange lower upper else .range lower upper
  | item => item

/-- One class member that may serve as a range endpoint. -/
private def classSingle? : List Char → Option (Char × List Char)
  | '\\' :: rest => match escape? rest with
      | some (.single c, rest) => some (c, rest)
      | _ => none
  | c :: rest => if c == '[' || c == ']' || c == '&' then none else some (c, rest)
  | [] => none

/-- A single endpoint followed by `-` and another endpoint is a range; a `-` before `]` is left for
the next unit, which reads it as a literal. Under `x` Java reads past skipped text to the upper end, so
`[\ - ~]` is the printable ASCII range; the fragment leaves such text after a `-` outside. -/
private def rangeFrom? (flags : Flags) (lower : Char) : List Char → Option (JavaClassItem × List Char)
  | '-' :: next =>
      if next.head? == some ']' then some (.single lower, '-' :: next)
      else if (skip flags next).length < next.length then none
      else do
        let (upper, rest) ← classSingle? next
        if upper < lower then none else pure (.range lower upper, rest)
  | rest => some (.single lower, rest)

/-- One class member; `atStart` admits a literal leading `-`. -/
private def classUnit? (flags : Flags) (atStart : Bool) : List Char → Option (JavaClassItem × List Char)
  | '-' :: rest => if atStart || rest.head? == some ']' then some (.single '-', rest) else none
  | '\\' :: rest => do
      match ← escape? rest with
      | (.single c, rest) => rangeFrom? flags c rest
      | (item, rest) => pure (item, rest)
  | chars => do
      let (c, rest) ← classSingle? chars
      rangeFrom? flags c rest

/-- Whether text skipped under `x` is followed by an ordinary member, the only place the fragment admits
it inside a class. -/
private def opensOrdinaryUnit : List Char → Bool
  | c :: _ => !"]&-^".contains c
  | [] => false

/-- One union's members up to a `&&` or the closing `]`, neither consumed, at least one. -/
private def classUnion (flags : Flags) : Nat → Bool → List Char → Option (List JavaClassItem × List Char)
  | 0, _, _ => none
  | _ + 1, false, ']' :: rest => some ([], ']' :: rest)
  | _ + 1, false, '&' :: '&' :: rest => some ([], '&' :: '&' :: rest)
  | fuel + 1, atStart, chars => do
      let skipped := skip flags chars
      if skipped.length < chars.length && !opensOrdinaryUnit skipped then none
      else
        let (item, rest) ← classUnit? flags atStart skipped
        let (items, rest) ← classUnion flags fuel false rest
        pure (fold flags item :: items, rest)

/-- The unions up to the closing `]`, each later one intersected with those before it. -/
private def classItems (flags : Flags) :
    Nat → List JavaClassItem → List Char → Option (List JavaClassItem × List Char)
  | 0, _, _ => none
  | _ + 1, items, ']' :: rest => some (items, rest)
  | fuel + 1, items, '&' :: '&' :: rest => do
      let (next, rest) ← classUnion flags fuel true rest
      classItems flags fuel [.intersection items next] rest
  | _ + 1, _, _ => none

private def charClass? (flags : Flags) (fuel : Nat) : List Char → Option (JavaPattern × List Char)
  | '^' :: rest => do
      let (items, rest) ← classUnion flags fuel true rest
      let (items, rest) ← classItems flags fuel items rest
      pure (.charClass true items, rest)
  | ']' :: _ => none
  | chars => do
      let (items, rest) ← classUnion flags fuel true chars
      let (items, rest) ← classItems flags fuel items rest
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

/-- Whether a `?`, `*` or `+` follows, which Java rejects after a quantifier; a following brace quantifier
is one over the empty string. -/
private def startsSymbolQuantifier : List Char → Bool
  | c :: _ => c == '?' || c == '*' || c == '+'
  | [] => false

/-- The number a backreference names after its first digit `index`: Java takes each further digit, past
text skipped under `x`, while the number it makes names a group already opened, so with one group `\10` is
`\1` and a literal `0`. -/
private def reference (flags : Flags) (groups : Nat) : Nat → Nat → List Char → Nat × List Char
  | 0, index, chars => (index, chars)
  | fuel + 1, index, chars =>
      match skip flags chars with
      | c :: rest =>
          let next := index * 10 + (c.toNat - '0'.toNat)
          if '0' ≤ c && c ≤ '9' && next ≤ groups then reference flags groups fuel next rest else (index, chars)
      | [] => (index, chars)

mutual

/-- Alternatives separated by `|`, threading the count of capturing groups opened. A flag switch reaches the
later alternatives of its group. -/
private def alternation : Nat → Flags → Nat → List Char → Option (JavaPattern × List Char × Nat)
  | 0, _, _, _ => none
  | fuel + 1, flags, groups, chars => do
      let (first, rest, flags, groups) ← sequence fuel flags groups chars
      match rest with
      | '|' :: rest => do
          let (others, rest, groups) ← alternation fuel flags groups rest
          pure (.alt first others, rest, groups)
      | rest => pure (first, rest, groups)

/-- Items up to `|`, `)` or the end, with the flags in force there. -/
private def sequence : Nat → Flags → Nat → List Char → Option (JavaPattern × List Char × Flags × Nat)
  | 0, _, _, _ => none
  | fuel + 1, flags, groups, chars =>
      let chars := skip flags chars
      match flagSwitch? flags chars with
      | some (flags, rest) => sequence fuel flags groups rest
      | none =>
        match chars with
        | [] => some (.empty, [], flags, groups)
        | '|' :: _ | ')' :: _ => some (.empty, chars, flags, groups)
        | _ => do
            let (item, rest, groups) ← quantified fuel flags groups chars
            let (others, rest, flags, groups) ← sequence fuel flags groups rest
            pure (.seq item others, rest, flags, groups)

/-- Whether an anchor or a lookahead occurs anywhere in a pattern. -/
private def holdsAssertion : JavaPattern → Bool
  | .anchor _ | .lookahead _ _ => true
  | .seq first second | .alt first second => holdsAssertion first || holdsAssertion second
  | .repetition body _ _ | .capture _ body => holdsAssertion body
  | _ => false

/-- One atom with its optional quantifier. A quantified anchor or lookahead holds where it holds once,
or anywhere when its minimum is zero, which is free iteration of a body matching only zero-width; a brace
quantifier with no item before it is `atom`'s empty item, so `a{2}{3}` takes `aa`. The fragment leaves
outside a group needing two iterations that holds an anchor or a lookahead: Java ends a loop at a
zero-width iteration even below its minimum, so `(?:^|a){2}` refuses `a`, which free iteration of the
body would take. A backreference needs no such limit: the group it reads lies outside the loop, so whether
it matches zero-width does not depend on the iteration. Java rejects `?`, `*` and `+` after a quantifier,
but for one reluctant `?`, and the Kernel's blacklist refuses the possessive `+`. -/
private def quantified : Nat → Flags → Nat → List Char → Option (JavaPattern × List Char × Nat)
  | 0, _, _, _ => none
  | fuel + 1, flags, groups, chars => do
      let (body, rest, groups) ← atom fuel flags groups chars
      let rest := skip flags rest
      match quantifier? rest with
      | none => pure (body, rest, groups)
      | some ((min, max), rest) =>
          let bare := match body with
            | .anchor _ | .lookahead _ _ => true
            | _ => false
          let rest := match rest with
            | '?' :: rest => rest
            | rest => rest
          if (2 ≤ min && !bare && holdsAssertion body) || startsSymbolQuantifier rest then none
          else pure (.repetition body min max, rest, groups)

private def atom : Nat → Flags → Nat → List Char → Option (JavaPattern × List Char × Nat)
  | 0, _, _, _ => none
  | fuel + 1, flags, groups, chars =>
      match chars with
      | '.' :: rest =>
          let anyChar : JavaPattern :=
            if flags.dotAll then .charClass true []
            else if flags.unixLines then .charClass true [.single '\n']
            else .dot
          some (anyChar, rest, groups)
      | '^' :: rest =>
          some (.anchor (if flags.multiline then .lineStart flags.unixLines else .inputStart), rest, groups)
      | '$' :: rest =>
          some (.anchor (if flags.multiline then .lineEnd flags.unixLines else .inputEnd flags.unixLines), rest,
            groups)
      | '[' :: rest => do
          let (item, rest) ← charClass? flags fuel rest
          pure (item, rest, groups)
      -- Java reads a brace quantifier with no item before it as quantifying the empty string; `quantified`
      -- reads the quantifier itself.
      | '{' :: _ => if (quantifier? chars).isSome then some (.empty, chars, groups) else none
      | '(' :: '?' :: ':' :: rest => group fuel flags groups rest
      | '(' :: '?' :: '=' :: rest => do
          let (body, rest, groups) ← group fuel flags groups rest
          pure (.lookahead false body, rest, groups)
      | '(' :: '?' :: '!' :: rest => do
          let (body, rest, groups) ← group fuel flags groups rest
          pure (.lookahead true body, rest, groups)
      | '(' :: '?' :: rest => match inlineFlags? flags rest with
          | some (flags, ':' :: rest) => group fuel flags groups rest
          | _ => none
      | '(' :: rest => do
          let (body, rest, groups') ← group fuel flags (groups + 1) rest
          pure (.capture (groups + 1) body, rest, groups')
      | '\\' :: 'R' :: rest => some (.lineBreak, rest, groups)
      | '\\' :: d :: rest =>
          if '1' ≤ d && d ≤ '9' then
            let (index, rest) := reference flags groups rest.length (d.toNat - '0'.toNat) rest
            some (.backref index flags.caseless, rest, groups)
          else do
            let (item, rest) ← escape? (d :: rest)
            pure (.charClass false [fold flags item], rest, groups)
      | c :: rest =>
          if isMeta c then none
          else some (if flags.caseless then .charClass false [.caselessRange c c] else .literal c, rest, groups)
      | [] => none

/-- A group's body; the flags it switches end with it. -/
private def group : Nat → Flags → Nat → List Char → Option (JavaPattern × List Char × Nat)
  | 0, _, _, _ => none
  | fuel + 1, flags, groups, chars => do
      let (body, rest, groups) ← alternation fuel flags groups chars
      match rest with
      | ')' :: rest => pure (body, rest, groups)
      | _ => none

end

/-- The groups the pattern's backreferences read. -/
private def references : JavaPattern → List Nat
  | .backref index _ => [index]
  | .capture _ body | .lookahead _ body | .repetition body _ _ => references body
  | .seq first second | .alt first second => references first ++ references second
  | _ => []

/-- Keep the captures in `read` and erase every other, or `none` when a read group lies inside a repetition
or a lookahead (`enclosed`): there Java can keep a capture made on a path that backtracking abandoned. -/
private def resolve (read : List Nat) (enclosed : Bool) : JavaPattern → Option JavaPattern
  | .capture index body => do
      let body ← resolve read enclosed body
      if !read.contains index then pure body
      else if enclosed then none
      else pure (.capture index body)
  | .lookahead negated body => (.lookahead negated ·) <$> resolve read true body
  | .repetition body min max => (.repetition · min max) <$> resolve read true body
  | .seq first second => .seq <$> resolve read enclosed first <*> resolve read enclosed second
  | .alt left right => .alt <$> resolve read enclosed left <*> resolve read enclosed right
  | pattern => some pattern

end JavaPatternParse

/-- Read a source into the fragment, the empty source as one empty alternative, or `none` when any part lies
outside it. -/
@[no_expose] def JavaPattern.parse? (source : String) : Option JavaPattern :=
  let chars := source.toList
  match JavaPatternParse.alternation (4 * chars.length + 4) {} 0 chars with
  | some (pattern, [], _) => JavaPatternParse.resolve (JavaPatternParse.references pattern) false pattern
  | _ => none

end A12Kernel
