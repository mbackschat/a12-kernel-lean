# Field move: report the five effects `MoveImpact` does not name

> **Status:** draft of 2026-12-15, not sent; it waits for the owner's approval. Audited against a12-dmkits `ef6ae0dde378a9bd3ddd8821f17d3b4a0680b41a`. Deleted here once the handback is accepted.

## Why

A field move can change what validation reports although no rule text changes. `MoveImpact` already names three such effects, and `field move` and `model diff` both show them: group operands that lose or gain the field (`lostBy`, `gainedBy`), the moved field's own `ifParentPresent` requirement, and repeatable groups left or entered.

Five more are [measured on the Kernel](../sources/cross-layer-routes.md#src-field-move-conditions) and draw no diagnostic today. Without them a reviewer reads a move with no warning as harmless.

## What to report

Report each effect wherever `MoveImpact` is reported today: as a warning of `field move`, standalone, under `--dry-run` and in `apply`, and as an optional member of the `model diff` operation. Codes, member names and texts are a12-dmkits' choice. A move is still never refused for them, and existing codes and members keep their meaning.

A group **holds** a field declared in it or in any group below it. Moving a field from a group into its own subgroup therefore changes nothing for the outer group.

| Effect | Report it when | Name | What the author may see |
|---|---|---|---|
| `neighbour` | another field is required `ifParentPresent`, and its parent group stops or starts holding the moved field | each such field | its required message disappears or appears |
| `index` | a nonrepeatable group with an index field stops or starts holding the moved field | each such group | the message on an empty index field disappears or appears |
| `ranges` | the moved field is a DateRange field and changes its order relative to another DateRange field that differs in format, separator or year interpretation | each such other field | text that one of the two fields accepted is refused, or the reverse, even when the other is empty |
| `first filled` | a rule or computation reads `FirstFilledValue` over a group that holds the field before and after, and the field changes its order relative to another field of that group | each such reader | another value is picked, or a message changes between value and omission error |
| `root` | the field's first path segment changes | the old and the new root group | a rule that now reads fields of two roots fires on a blank document, or a rule stops firing when the moved field held the old root's only content |

Order always means the order of declaration in the whole model, a group's fields standing where the group stands. `ranges` follows Lean's check and is wider than the [runtime sharing](../../spec/05-dates-and-time.md#82-the-two-stage-runtime-reading) behind it: ranges of different year interpretation share nothing, so a warning between them is needless but allowed.

## Scope

- **Required:** the move of one field between nonrepeatable groups.
- **Optional:** the same effects for a group move and for a move across a repeatable boundary. The conditions read the same there, but neither was measured. The same holds for a computation reading `FirstFilledValue`, which is named because it uses the same operator.
- **Excluded:** refusing a move; a statement that a move is safe; effects on partial validation; the result of a computation beyond naming its `FirstFilledValue` reader.

A move without any warning is still not shown to be safe: Lean proves it for the rules its [record](../implementation/transform.md#cap-field-relocation-check) covers and calls every other rule undecided.

## Acceptance

The base model and the changes are those of the [field relocation task](../consumer-probes/TRANSFORM.md#task-field-relocation). Lean's check accepts the pair or refuses it for the named effect in every row but the last three. Of those the first is measured on the Kernel, and the other two follow from the condition in the table above.

| Change | Expected |
|---|---|
| `M07` | `neighbour`: `Memo` |
| `M08` | `neighbour`: `Code` |
| `M24` | `neighbour`: `Memo`, which the field leaves from a subgroup |
| `M09` | none of the five |
| `M16` | `index`: `/Order/Right` |
| `M21` | `ranges`: `Code` |
| `M22` | none of the five |
| `M13` | `root`: `/Order` and `/Other` |
| `M01`, `M02`, `M03` | none of the five |
| `Data/A` moves into `Data/Inner`, behind `B`, under `FirstFilledValue(Data) > 5` | `first filled`: that rule |
| the same move with `A` still before `B` | none of the five |
| the same move under `FieldFilled(Data/A)` alone | none of the five |

`M21` and `M22` differ in where the moved field lands among the fields. If `field move` always appends, only the diff can show `M22`.

Each effect needs a separating test that fails when the effect is dropped, and one that fails when **holds** is read as "declared directly in": `M09` and `M24` are that pair.

## Handback

The committed revision, the commands or tests that run the table, and any row answered differently with the reason. A row a12-dmkits declines is a valid answer.
