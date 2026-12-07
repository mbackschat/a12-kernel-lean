module


@[expose] public section
/-! # A12Kernel.Semantics.JavaPattern — whole-value matching for a Java-pattern fragment

The Kernel runs an admitted pattern as a Java `Pattern` against the complete normalized value
([spec/06](../../spec/06-strings-and-enumerations.md#pattern-admission-and-execution)). Within a fragment
free of lookbehind, possessive quantifiers, atomic groups, word boundaries and Unicode properties, a
backtracking engine asked for a whole-value match answers whether some path through the pattern spans the
value: greedy and reluctant quantifiers only change which path is found first, never whether one exists,
and a lookahead holds exactly when its body matches some prefix of the rest. A backreference makes the
language irregular, so a path also carries the spans its groups captured. Java can keep a capture made inside a
repetition or a lookahead after backtracking abandons the path that made it, depending on how it compiles the
construct, so JDK 21 and the Kernel take `axbb` with `(?:(.)x)*\1x.*`, while JDK 21 refuses it with
`(?:(a|b)x)*\1x.*`; the reader therefore reads a backreference only to a group outside both,
which each path captures at most once. A repetition follows Java's loop: an iteration that ends where it began
ends the loop there, even below its minimum, so `(?:^|a){2}` refuses `a`, which free iteration of its body
takes. Java compiles a group whose body has one fixed-length match into another loop; such a body is either
always or never zero-width, so the rule gives the same answer there. This
module states path existence directly over code points, which is how a Java pattern reads a supplementary
character. The fragment's character classes keep Java's default, non-Unicode definitions:
`\d`, `\s` and `\w` are ASCII-only and the dot excludes Java's five line terminators, each separated by a
row of the [pattern sweep](../../docs/sources/kernel-31-calibration-probes.md#src-fc8-pattern-sweep).
Inline flags have no node of their own: the reader compiles each into the classes it selects.
-/

namespace A12Kernel

/-- Java's default predefined classes. -/
inductive JavaPredefinedClass where
  | digit
  | space
  | word
  deriving Repr, DecidableEq

namespace JavaPredefinedClass

/-- The ASCII-only default membership: `\s` is space, tab, LF, VT, FF and CR. -/
def contains : JavaPredefinedClass → Char → Bool
  | .digit, c => '0' ≤ c && c ≤ '9'
  | .space, c => c == ' ' || c == '\t' || c == '\n' || c.toNat == 0x0B || c.toNat == 0x0C || c == '\r'
  | .word, c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

end JavaPredefinedClass

/-- Java's horizontal and vertical whitespace classes, `\h` and `\v`, which unlike the default classes
reach beyond ASCII. -/
inductive JavaWhitespaceClass where
  | horizontal
  | vertical
  deriving Repr, DecidableEq

namespace JavaWhitespaceClass

/-- Java's documented members: `\h` is space, tab, NBSP, U+1680, U+180E, U+2000 to U+200A, U+202F, U+205F
and U+3000; `\v` is LF, VT, FF, CR, NEL, LS and PS. The [class capture](../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-classes)
measures most of them and a near miss of each. -/
def contains : JavaWhitespaceClass → Char → Bool
  | .horizontal, c => c == ' ' || c == '\t' || c.toNat == 0xA0 || c.toNat == 0x1680 || c.toNat == 0x180E ||
      (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) || c.toNat == 0x202F || c.toNat == 0x205F || c.toNat == 0x3000
  | .vertical, c => c == '\n' || c.toNat == 0x0B || c.toNat == 0x0C || c == '\r' || c.toNat == 0x85 ||
      c.toNat == 0x2028 || c.toNat == 0x2029

end JavaWhitespaceClass

/-- One member of a character class: a code point, an inclusive code-point range, a predefined class, the
latter possibly negated (`\D`, `\S`, `\W`, `\H`, `\V`), or the intersection `left&&right` of two member
unions, which binds looser than union: `[a-c&&b-dx]` is `{b, c}`. -/
inductive JavaClassItem where
  | single (c : Char)
  | range (lower upper : Char)
  /-- A code point or range read under the `i` flag without `u`: a code point matches when it, its ASCII
  upper case or its ASCII lower case lies in the range, so `[X-c]` takes `w`'s neighbour `x` but not `w`,
  and the Kelvin sign never meets `k`. Java folds each leaf before intersecting, so `[a&&A]` holds `a`. -/
  | caselessRange (lower upper : Char)
  | predefined (cls : JavaPredefinedClass) (negated : Bool)
  | whitespace (cls : JavaWhitespaceClass) (negated : Bool)
  | intersection (left right : List JavaClassItem)

mutual
def JavaClassItem.contains : JavaClassItem → Char → Bool
  | .single expected, c => c == expected
  | .range lower upper, c => lower ≤ c && c ≤ upper
  | .caselessRange lower upper, c =>
      (lower ≤ c && c ≤ upper) || (lower ≤ c.toUpper && c.toUpper ≤ upper) ||
        (lower ≤ c.toLower && c.toLower ≤ upper)
  | .predefined cls negated, c => cls.contains c != negated
  | .whitespace cls negated, c => cls.contains c != negated
  | .intersection left right, c => JavaClassItem.anyContains left c && JavaClassItem.anyContains right c

/-- Whether some member of a union holds `c`. -/
def JavaClassItem.anyContains : List JavaClassItem → Char → Bool
  | [], _ => false
  | item :: rest, c => item.contains c || JavaClassItem.anyContains rest c
end

/-- The code points Java's dot does not match without `DOTALL`: LF, CR, NEL, LS and PS. -/
def javaLineTerminator (c : Char) : Bool :=
  c == '\n' || c == '\r' || c.toNat == 0x85 || c.toNat == 0x2028 || c.toNat == 0x2029

/-- Java's line anchors, each a test of a position between code points: `^` without `m` is `inputStart`,
with it `lineStart`; `$` without `m` is `inputEnd`, with it `lineEnd`; `unixLines` is the `d` flag, under
which LF is the only terminator and a CR LF pair is no unit; otherwise no anchor holds between its CR and LF. -/
inductive JavaAnchor where
  | inputStart
  | lineStart (unixLines : Bool)
  | inputEnd (unixLines : Bool)
  | lineEnd (unixLines : Bool)
  deriving Repr, DecidableEq

namespace JavaAnchor

/-- Whether `i` falls between the CR and LF of a pair. -/
def insidePair (input : Array Char) (i : Nat) : Bool :=
  0 < i && input[i - 1]? == some '\r' && input[i]? == some '\n'

/-- A line terminator for the anchors: LF alone under `d`, otherwise the dot's five. -/
def isTerminator (unixLines : Bool) (c : Char) : Bool :=
  if unixLines then c == '\n' else javaLineTerminator c

/-- Whether a terminator starts at `i`; without `d`, an LF completing a pair does not. -/
def terminatorAt (unixLines : Bool) (input : Array Char) (i : Nat) : Bool :=
  (input[i]?.any (isTerminator unixLines)) && (unixLines || !insidePair input i)

/-- Whether the anchor holds at position `i` of `input`. `lineStart` never holds at the end, even after a
terminator; `inputEnd` holds at the end, before a final terminator, and before a final CR LF pair. -/
def holds (input : Array Char) (i : Nat) : JavaAnchor → Bool
  | .inputStart => i == 0
  | .lineStart unixLines => i < input.size && (i == 0 ||
      ((input[i - 1]?.any (isTerminator unixLines)) && (unixLines || !insidePair input i)))
  | .inputEnd unixLines => i == input.size || (i + 1 == input.size && terminatorAt unixLines input i) ||
      (!unixLines && i + 2 == input.size && input[i]? == some '\r' && input[i + 1]? == some '\n')
  | .lineEnd unixLines => i == input.size || terminatorAt unixLines input i

end JavaAnchor

/-- The spans the groups a backreference reads have captured on one path, each as `(index, start, stop)`. -/
abbrev JavaCaptures := List (Nat × Nat × Nat)

/-- Whether the text from `start` to `stop` recurs at `i`, compared code point by code point, an ASCII
letter meeting its other case when `caseless`: Java's caseless backreference folds ASCII only. -/
def JavaCaptures.recursAt (input : Array Char) (caseless : Bool) (start stop i : Nat) : Bool :=
  i + (stop - start) ≤ input.size && (List.range (stop - start)).all fun k =>
    let expected := input.getD (start + k) ' '
    let actual := input.getD (i + k) ' '
    expected == actual || (caseless && expected.toLower == actual.toLower)

/-- The fragment. Sequence and alternation are binary; `repetition body min max` matches
between `min` and `max` iterations, `none` being unbounded. -/
inductive JavaPattern where
  | empty
  | dot
  | charClass (negated : Bool) (items : List JavaClassItem)
  /-- `\R`: a `CR LF` pair or one `\v` member. On a pair it may also end after the CR alone, when the rest of
  the match needs the LF, except directly under a quantifier or under one over groups holding only it, other
  than an optional group's, whose iterations each take the pair whole (see `repetition`). A pattern reads its value after CR LF becomes LF, so the pair reaches it only after a CR
  preceding another CR LF. -/
  | lineBreak
  | anchor (anchor : JavaAnchor)
  /-- `(?=body)`, or `(?!body)` when negated: a zero-width test that `body` matches some prefix of the
  rest of the value. -/
  | lookahead (negated : Bool) (body : JavaPattern)
  | seq (first second : JavaPattern)
  | alt (left right : JavaPattern)
  | repetition (body : JavaPattern) (min : Nat) (max : Option Nat)
  /-- A group whose span a backreference reads, recorded under its number. Only `run` records it, so the
  reader keeps it outside every repetition and lookahead; inside one it would record nothing. -/
  | capture (index : Nat) (body : JavaPattern)
  /-- `\n`: the text group `index` captured on this path, ASCII letters folded when `caseless`; it fails while
  the group has captured nothing. -/
  | backref (index : Nat) (caseless : Bool)

namespace JavaPattern

/-- One code point of the pattern's own text. -/
def literal (c : Char) : JavaPattern := .charClass false [.single c]

/-- The positions of `candidates` not yet marked in `seen`, each once, with `seen` updated to mark them.
Positions never exceed the input's size, so `seen` is allocated one longer than the input. -/
private def freshPositions (seen : Array Bool) (candidates : List Nat) : Array Bool × List Nat :=
  candidates.foldl (fun (seen, fresh) position =>
    if seen.getD position false then (seen, fresh) else (seen.set! position true, position :: fresh)) (seen, [])

/-- The distinct positions of `positions`. -/
private def distinctPositions (size : Nat) (positions : List Nat) : List Nat :=
  (freshPositions (Array.replicate (size + 1) false) positions).2

/-- Close `reached` under `step` for at most `rounds` further rounds. `step` distributes over a union of
start sets, so each round applies it only to the positions the previous round added; a position first
reached in a later round is never revisited, so no round rescans every reached position. A body that
deduplicates its own ends, an alternation or a repetition, still allocates one position array per round, so
an unbounded repetition of such a body takes time quadratic in the value's length (measured 2026-11-15:
`(a|b)*` interpreted over 16k characters in 0.27 s), and so does a body holding a split-capable `\R` over a
value holding a CR LF pair; a lookahead over such a body inside a repetition does
too, since it runs its body afresh from each position. -/
private def closeUnder (step : List Nat → List Nat) : Nat → Array Bool → List Nat → List Nat → List Nat
  | 0, _, reached, _ => reached
  | rounds + 1, seen, reached, frontier =>
      let (seen, fresh) := freshPositions seen (step frontier)
      if fresh.isEmpty then reached else closeUnder step rounds seen (fresh ++ reached) fresh

/-- Whether the pattern is one `\R`, possibly inside non-capturing groups, which the reader closes as a
sequence ending in `empty`. -/
def isLineBreak : JavaPattern → Bool
  | .lineBreak => true
  | .seq first .empty => first.isLineBreak
  | _ => false

/-- The ends of one `\R` taking a `CR LF` pair whole, from each of `starts`. -/
def lineBreakWhole (input : Array Char) (starts : List Nat) : List Nat :=
  starts.filterMap fun i =>
    if input[i]? == some '\r' && input[i + 1]? == some '\n' then some (i + 2)
    else input[i]?.bind fun c => if JavaWhitespaceClass.vertical.contains c then some (i + 1) else none

/-- The end positions reachable by matching the pattern from any of `starts` in `input` under the fixed
`captures`, each once when `starts` holds each position once. -/
@[no_expose] def ends (input : Array Char) (captures : JavaCaptures) : JavaPattern → List Nat → List Nat
  | .empty, starts => starts
  | .dot, starts =>
      starts.filterMap fun i => input[i]?.bind fun c => if javaLineTerminator c then none else some (i + 1)
  | .charClass negated items, starts =>
      starts.filterMap fun i => input[i]?.bind fun c =>
        if JavaClassItem.anyContains items c != negated then some (i + 1) else none
  | .lineBreak, starts =>
      -- Only a pair adds an end, after its CR, which another start's end may repeat; a value without a pair
      -- keeps the whole break's single pass.
      let splits := starts.filter fun i => input[i]? == some '\r' && input[i + 1]? == some '\n'
      if splits.isEmpty then lineBreakWhole input starts
      else distinctPositions input.size (lineBreakWhole input starts ++ splits.map (· + 1))
  | .anchor a, starts => starts.filter (a.holds input)
  | .lookahead negated body, starts =>
      starts.filter fun i => (ends input captures body [i]).isEmpty == negated
  | .seq first second, starts => ends input captures second (ends input captures first starts)
  | .alt left right, starts =>
      distinctPositions input.size (ends input captures left starts ++ ends input captures right starts)
  | .repetition body min max, starts =>
      -- Kernel 31.3.1 never splits a pair under a quantifier applied directly to `\R`, or to groups holding
      -- only it, even where a later iteration or the rest of the pattern needs the LF, while a `\R` inside a
      -- larger quantified body splits across iterations (the line-break capture's `(?:\R){2}` against
      -- `(?:\R|x){2}`). A group made optional reads as a choice between its body and nothing, so its `\R`
      -- splits as an unquantified one does (the optional-group capture's `(?:\R)?` against `\R?`).
      let whole := match body with
        | .lineBreak => true
        | _ => body.isLineBreak && !(min == 0 && max == some 1)
      let step := if whole then lineBreakWhole input else ends input captures body
      -- Below the minimum an iteration ending where it began exits the loop at once, so each round before
      -- the last mandatory one keeps only the iterations that consumed, running the body from each start
      -- alone to tell them apart. From the last mandatory round on, free iteration is exact: such an exit
      -- ends where free iteration also ends, and an iteration after it reaches only what one in its place
      -- reaches.
      let (frontier, exits) := (List.range (min - 1)).foldl (fun (frontier, exits) _ =>
          let (next, exits) := frontier.foldl (fun (next, exits) p =>
            let reached := step [p]
            (reached.filter (p < ·) ++ next, if reached.contains p then p :: exits else exits)) ([], exits)
          (distinctPositions input.size next, exits)) (starts, [])
      let mandatory := if min = 0 then frontier else step frontier
      -- Every non-final round adds a position in `0..input.size`, so `input.size + 1` rounds reach
      -- the closure of an unbounded repetition.
      let rounds := match max with
        | some bound => bound - min
        | none => input.size + 1
      let (seen, reached) := freshPositions (Array.replicate (input.size + 1) false) mandatory
      let closed := closeUnder step rounds seen reached reached
      if exits.isEmpty then closed else distinctPositions input.size (exits ++ closed)
  | .capture _ body, starts => ends input captures body starts
  | .backref index caseless, starts =>
      match captures.lookup index with
      | none => []
      | some (start, stop) =>
          starts.filterMap fun i =>
            if JavaCaptures.recursAt input caseless start stop i then some (i + (stop - start)) else none

/-- End positions grouped by the captures in force on the paths that reach them. -/
abbrev Reached := List (JavaCaptures × List Nat)

/-- One group per distinct captures, each with its positions once. -/
private def merge (size : Nat) (reached : Reached) : Reached :=
  (reached.map (·.1)).eraseDups.map fun captures =>
    (captures, distinctPositions size ((reached.filter (·.1 == captures)).flatMap (·.2)))

/-- The end positions reachable from each group of `reached`, with the captures recorded on the way. A
pattern without a capture keeps every position in its starting group, so it runs as `ends` does over all of
them at once (`javaPattern_run_captureFree`); a capture splits a group by the span it records, running its
body once per start, so `x*(a*)\1` costs time quadratic in the value's length; `merge` compares capture sets
pairwise, and a read group can record a number of distinct spans quadratic in that length, so a pattern such
as `.*(.*)\1` costs a higher power of it. -/
@[no_expose] def run (input : Array Char) : JavaPattern → Reached → Reached
  | .seq first second, reached => run input second (run input first reached)
  | .alt left right, reached => merge input.size (run input left reached ++ run input right reached)
  | .capture index body, reached =>
      merge input.size <| reached.flatMap fun (captures, starts) => starts.flatMap fun start =>
        (run input body [(captures, [start])]).flatMap fun (inner, stops) =>
          stops.map fun stop => ((index, start, stop) :: inner, [stop])
  | pattern, reached => reached.map fun (captures, starts) => (captures, ends input captures pattern starts)

/-- Java's `Matcher.matches()`: some match spans the complete value. -/
def matchesWhole (pattern : JavaPattern) (value : String) : Bool :=
  let input := value.toList.toArray
  (run input pattern [([], [0])]).any fun (_, stops) => stops.contains input.size

end JavaPattern

end A12Kernel
