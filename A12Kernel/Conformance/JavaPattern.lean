module

public import A12Kernel.Elaboration.JavaPatternParse
public meta import A12Kernel.Elaboration.JavaPatternParse

@[expose] public section

/-! # Parsing and whole-value matching of fragment constructs the Kernel sweep never ran

Each row reads one source through `JavaPattern.parse?` and matches one value against the whole. The oracle
is not the Kernel: it is `Pattern.compile(source).matcher(value).matches()` on OpenJDK 21.0.13, run locally
on 2026-11-15; the Kernel runs Java's `Pattern`
([spec/06](../../spec/06-strings-and-enumerations.md#pattern-admission-and-execution)), its JVM version unrecorded. The rows cover what the
[pattern sweep](../../docs/sources/kernel-31-calibration-probes.md#src-fc8-pattern-sweep) leaves out:
negated predefined classes inside a class, class escapes and escaped range ends, a single-member class, a
trailing dash after a range, `\f`, the braced hex escape, an empty group, `{0,m}`, `{n,}` above two and the
reluctant `{n}?`, `{n,}?`, `??` and `+?`. -/

namespace A12Kernel.Conformance.JavaPattern

open A12Kernel

private def matches? (source value : String) : Option Bool :=
  (JavaPattern.parse? source).map (·.matchesWhole value)

private def astral : String := String.singleton (Char.ofNat 0x1F600)

private def rows : List (String × String × Bool) := [
  ("[\\D]+", "ab", true), ("[\\D]+", "1", false), ("[\\D]+", "a1", false),
  ("[\\S]+", "x", true), ("[\\S]+", " ", false), ("[\\S]+", "x y", false),
  ("[\\W]+", "-", true), ("[\\W]+", "_", false), ("[\\W]+", "a", false),
  ("[\\t]", "\t", true), ("[\\t]", "t", false),
  ("[\\x41-\\x43]+", "ABC", true), ("[\\x41-\\x43]+", "D", false), ("[\\x41-\\x43]+", "@", false),
  ("[A]", "A", true), ("[A]", "B", false),
  ("a{2}?", "aa", true), ("a{2}?", "a", false), ("a{2}?", "aaa", false),
  ("a{2,}?", "aaa", true), ("a{2,}?", "aa", true), ("a{2,}?", "a", false),
  ("a{0,2}", "", true), ("a{0,2}", "aa", true), ("a{0,2}", "aaa", false),
  ("[a-c-]+", "a-c", true), ("[a-c-]+", "-", true), ("[a-c-]+", "d", false),
  ("\\f", "\x0c", true), ("\\f", "f", false),
  ("\\x{1F600}", astral, true), ("\\x{1F600}", "x", false),
  ("a()b", "ab", true), ("a()b", "a", false),
  ("a{3,}", "aaa", true), ("a{3,}", "aaaa", true), ("a{3,}", "aa", false),
  ("a??b", "ab", true), ("a??b", "b", true), ("a??b", "aab", false),
  ("a+?", "aaa", true), ("a+?", "", false)]

/-- Every row parses and matches as JDK 21 answers. -/
example : rows.all (fun (source, value, expected) => matches? source value == some expected) := by
  native_decide

/-- Inline-flag cases the Kernel's flag capture leaves out, each as JDK 21 answers: a comment also ends at
U+0000, which is then a literal; `x` skips a form feed; `d` and `s` let the dot take PS and `s` NEL; `i`
folds a `\u` escape. -/
example :
    [("(?x)a#c\u0000b", "a\u0000b", true), ("(?x)a#c\u0000b", "a", false), ("(?x)a\x0cb", "ab", true),
      ("(?d)a.b", "a\u2029b", true), ("(?s)a.b", "a\u2029b", true), ("(?s)a.b", "a\u0085b", true),
      ("(?i)\\u0062", "B", true)].all
      (fun (source, value, expected) => matches? source value == some expected) := by
  native_decide

/-- Sources the reader leaves outside the fragment, each of which JDK 21 compiles except `a{ 2}`: under `x`, text skipped after a
range's `-`, which Java reads past to the real upper end, so `[\ - ~]` is the printable ASCII range, and
skipped text before a range's `-`, a negating `^`, a closing `]`, a quantifier's bound or a reluctant `?`,
or after `(`; and the flags `c`, `u` and `U`, an empty switch and an empty clearing run. -/
example :
    ["(?x)[\\ - ~]", "(?x)[!-#\u0085]", "(?x)[a -c]", "(?x)[ ^a]", "(?x)[a ]", "(?x)a{ 2}", "(?x)a* ?",
      "(?x)( ?:a)", "(?c)a", "(?u)a", "(?U)a", "(?)a", "(?i-)a"].all
      (fun source => (JavaPattern.parse? source).isNone) := by
  native_decide

/-- Anchor and lookahead cases the Kernel's assertion capture leaves out, each as JDK 21 answers: under `d`
a CR LF pair is no unit, so `$` holds before its LF, with `m` and without; after a whole pair `^` holds; a multiline `^` holds at
no position of the empty value; `$` without `m` under `d` skips no final CR LF; an alternation and an
anchor inside a lookahead; and an anchor inside a repeated group. -/
example :
    [("(?md)a\\r$\\nb", "a\r\nb", true), ("(?md)a\\r\\n^b", "a\r\nb", true),
      ("(?m)a\\r\\n^b", "a\r\nb", true), ("(?m)^$", "", false), ("(?m)a$", "a", true),
      ("(?d)a$\\r\\n", "a\r\n", false), ("(?d)a\\r$\\n", "a\r\n", true), ("a(?=b|c).", "ac", true), ("(?!a|b).", "c", true),
      ("(?!a|b).", "a", false), ("(a|^b)+", "ab", false), ("(a|^b)+", "b", true), ("(?=a$)a", "a", true),
      ("(?m)(?=a$)a\\n", "a\n", true), ("a(?=\\n$)\\n", "a\n", true)].all
      (fun (source, value, expected) => matches? source value == some expected) := by
  native_decide

/-- Repeated groups the Kernel's loop capture leaves out, each as JDK 21 answers: a loop ends at an iteration
consuming nothing even below its minimum, so `(?:^|a){2}` takes the empty value at its first iteration, and
`(?:^|a){2}`, a capturing `(^|a){2}` and `(?:^|a){2,}` refuse `a`, which free iteration would take, while
`(?:^|a)+` needs one iteration and takes it, as do `(?:|a){2}` and `(?:$|a){2}`, whose zero-width iteration
comes last. -/
example :
    [("(?:^|a){2}", "", true), ("(?:^|a){2}", "a", false), ("(^|a){2}", "a", false),
      ("(?:^|a){2,}", "a", false), ("(?:^|a)+", "a", true), ("(?:|a){2}", "a", true),
      ("(?:$|a){2}", "a", true), ("(?:(?:^|a){2}|b)c", "bc", true)].all
      (fun (source, value, expected) => matches? source value == some expected) := by
  native_decide

/-- Quantified zero-width cases the Kernel's capture leaves out, each as JDK 21 answers: a brace quantifier
after skipped text under `x` and after a reluctant `??`, a reluctant `{2}?` over a lookahead, `$*` before
the value's text, and `^+` under `m`. The reader refuses a `?`, `*` or `+` after a quantifier but for one
reluctant `?`, so `a???` and `a*?+` too, and a brace that opens no quantifier: Java rejects each, except the possessive `a{2}+`, which
Java accepts and the Kernel's blacklist refuses; `a{2}*` and the brace forms are also in the Kernel's
`PQuantRefused`. -/
example :
    [("(?x)a{2} {3}", "aa", true), ("a??{2}", "a", true), ("(?=a){2}?a", "a", true), ("$*a", "a", true),
      ("(?m)^+a", "a", true)].all
      (fun (source, value, expected) => matches? source value == some expected) ∧
    ["a???", "a*?+", "(?x)a{2} *", "a{2}*", "a{2}+", "a{2}{x}", "a{2}{3,1}", "a{2}{"].all
      (fun source => (JavaPattern.parse? source).isNone) := by
  native_decide

/-- Backreference cases the Kernel's backreference capture leaves out, each as JDK 21 answers: a comment
after a backreference under `x`; a group whose own inner group sits in a repetition, which records nothing
because no backreference reads it; nested groups read in reverse; `i` switched off before the reference;
and a quantified backreference. -/
example :
    [("(?x)(a)\\1 #c", "aa", true), ("((?:(a)b)*)\\1", "abab", true), ("((?:(a)b)*)\\1", "aba", false),
      ("(a)(b)\\2\\1", "abba", true), ("(a(b))\\2", "abb", true), ("(?i)(A)\\1", "aa", true),
      ("(?i)(a)(?-i)\\1", "aA", false), ("(a)(?:x|\\1)", "aa", true), ("(a)\\1?", "a", true)].all
      (fun (source, value, expected) => matches? source value == some expected) := by
  native_decide

/-- A backreference to a group inside a repetition or a lookahead stays outside the fragment: JDK 21 and the
Kernel keep a capture made on a path that backtracking abandoned, so `(?:(.)x)*\1x.*` takes `axbb` and
`(?:(?=(a))b|a)\1` takes `aa`, which a path's own captures refuse. A backreference inside a class is one Java
rejects. -/
example :
    ["(?:(.)x)*\\1x.*", "(?:(?=(a))b|a)\\1", "(a)?\\1", "(?:(a)|b)+\\1", "(?=(a))a\\1",
      "(?:(?!(a)b)|a)\\1", "(a)[\\1]"].all (fun source => (JavaPattern.parse? source).isNone) := by
  native_decide

/-- The default-flag classes at the code points the laws in `Proofs.JavaPattern` quantify over: the
Arabic-Indic digit one is no `\d`, the vertical tab and form feed are `\s` but the no-break space is not,
`é` is no `\w`, and the dot refuses LF, CR, NEL, LS and PS but accepts VT and the no-break space. -/
example :
    matches? "\\d" "١" = some false ∧ matches? "\\d" "1" = some true ∧
    matches? "\\s" "\x0b" = some true ∧ matches? "\\s" " " = some false ∧
    matches? "\\s" "\x0c" = some true ∧
    matches? "\\w" "é" = some false ∧ matches? "\\w" "_" = some true ∧
    ["\n", "\r", "\u0085", " ", " "].all (matches? "." · == some false) ∧
    ["\x0b", " "].all (matches? "." · == some true) := by
  native_decide

end A12Kernel.Conformance.JavaPattern
