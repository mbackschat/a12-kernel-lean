module


@[expose] public section
/-! # A12Kernel.Semantics.JavaPattern — whole-value matching for a regular Java-pattern fragment

The Kernel runs an admitted pattern as a Java `Pattern` against the complete normalized value
([spec/06](../../spec/06-strings-and-enumerations.md#pattern-admission-and-execution)). Within a fragment
free of backreferences, lookaround, possessive quantifiers, atomic groups, boundaries, inline flags and
Unicode properties, a backtracking engine asked for a whole-value match answers plain regular-language
membership: greedy and reluctant quantifiers only change which match is found first, never whether one
exists. This module states that membership directly over code points, which is how a Java pattern reads a
supplementary character. The fragment's character classes keep Java's default, non-Unicode definitions:
`\d`, `\s` and `\w` are ASCII-only and the dot excludes Java's five line terminators, each separated by a
row of the [pattern sweep](../../docs/sources/kernel-31-calibration-probes.md#src-fc8-pattern-sweep).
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

/-- One member of a character class: a code point, an inclusive code-point range, or a predefined
class, the latter possibly negated (`\D`, `\S`, `\W`). -/
inductive JavaClassItem where
  | single (c : Char)
  | range (lower upper : Char)
  | predefined (cls : JavaPredefinedClass) (negated : Bool)
  deriving Repr, DecidableEq

def JavaClassItem.contains : JavaClassItem → Char → Bool
  | .single expected, c => c == expected
  | .range lower upper, c => lower ≤ c && c ≤ upper
  | .predefined cls negated, c => cls.contains c != negated

/-- The code points Java's dot does not match without `DOTALL`: LF, CR, NEL, LS and PS. -/
def javaLineTerminator (c : Char) : Bool :=
  c == '\n' || c == '\r' || c.toNat == 0x85 || c.toNat == 0x2028 || c.toNat == 0x2029

/-- The regular fragment. Sequence and alternation are binary; `repetition body min max` matches
between `min` and `max` iterations, `none` being unbounded. -/
inductive JavaPattern where
  | empty
  | dot
  | charClass (negated : Bool) (items : List JavaClassItem)
  | seq (first second : JavaPattern)
  | alt (left right : JavaPattern)
  | repetition (body : JavaPattern) (min : Nat) (max : Option Nat)
  deriving Repr

namespace JavaPattern

/-- One code point of the pattern's own text. -/
def literal (c : Char) : JavaPattern := .charClass false [.single c]

private def insertPosition (position : Nat) (positions : List Nat) : List Nat :=
  if positions.contains position then positions else position :: positions

private def unionPositions (left right : List Nat) : List Nat :=
  right.foldl (fun acc position => insertPosition position acc) left

/-- Iterate `step` from `start` at most `rounds` times, keeping every position reached; it stops early
once a round adds nothing. -/
private def closeUnder (step : List Nat → List Nat) : Nat → List Nat → List Nat
  | 0, reached => reached
  | rounds + 1, reached =>
      let next := unionPositions reached (step reached)
      if next.length == reached.length then reached else closeUnder step rounds next

/-- The end positions reachable by matching the pattern from any of `starts` in `input`. -/
@[no_expose] def ends (input : Array Char) : JavaPattern → List Nat → List Nat
  | .empty, starts => starts
  | .dot, starts =>
      starts.foldl (fun acc i =>
        match input[i]? with
        | some c => if javaLineTerminator c then acc else insertPosition (i + 1) acc
        | none => acc) []
  | .charClass negated items, starts =>
      starts.foldl (fun acc i =>
        match input[i]? with
        | some c => if items.any (·.contains c) != negated then insertPosition (i + 1) acc else acc
        | none => acc) []
  | .seq first second, starts => ends input second (ends input first starts)
  | .alt left right, starts => unionPositions (ends input left starts) (ends input right starts)
  | .repetition body min max, starts =>
      let step := ends input body
      let mandatory := (List.range min).foldl (fun reached _ => step reached) starts
      -- Every non-final round adds a position in `0..input.size`, so `input.size + 1` rounds reach
      -- the closure of an unbounded repetition.
      let rounds := match max with
        | some bound => bound - min
        | none => input.size + 1
      closeUnder step rounds mandatory

/-- Java's `Matcher.matches()`: some match spans the complete value. -/
def matchesWhole (pattern : JavaPattern) (value : String) : Bool :=
  let input := value.toList.toArray
  (ends input pattern [0]).contains input.size

end JavaPattern

end A12Kernel
