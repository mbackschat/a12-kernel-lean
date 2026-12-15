# Field move: report the five effects `MoveImpact` does not name

> **Status:** approved by the owner and sent on 2026-12-15; awaiting the handback. Dry-run twice, the second time without a blocker at `dd17a44eb`; the wording fixes after that are unreviewed. Audited against a12-dmkits `ef6ae0dde378a9bd3ddd8821f17d3b4a0680b41a`. Deleted here once the handback is accepted.

## Why

A field move can change what validation reports although no rule text changes. `MoveImpact` already names three such effects, and `field move` and `model diff` both show them: group operands that lose or gain the field (`lostBy`, `gainedBy`), the moved field's own `ifParentPresent` requirement, and repeatable groups left or entered.

Five more are [measured on the Kernel](../sources/cross-layer-routes.md#src-field-move-conditions) and draw no diagnostic today. Without them a reviewer reads a move with no warning as harmless.

## What to report

Report each effect as `MoveImpact` effects are reported today: as a warning of standalone `field move`, under `--dry-run` too, and as an optional member of the `model diff` operation. `apply` reports none of them at present, not even the existing three; its field-move operation should report all. Codes, member names and texts are a12-dmkits' choice. A move is still never refused for them, and existing codes and members keep their meaning.

A group **holds** a field declared in it or in any group below it. Moving a field from a group into its own subgroup therefore changes nothing for the outer group.

| Effect | Report it when | Name | What the author may see |
|---|---|---|---|
| `neighbour` | another field is required `ifParentPresent`, and its parent group stops or starts holding the moved field | each such field | its required message disappears or appears |
| `index` | a nonrepeatable group with an index field stops or starts holding the moved field | each such group | the message on an empty index field, or the reading of its [default value](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), disappears or appears |
| `ranges` | the moved field was or becomes the first declared DateRange field of its year interpretation, `FROM` or `TO`, and the first one's format or separator thereby changes; only fields present on both sides count | every field of that interpretation | text that one of them accepted is refused, or the reverse, even when the moved field is empty |
| `first filled` | a rule or computation reads `FirstFilledValue` over a group that holds the field before and after, and the field changes its order relative to another field of that group | each such reader | another value is picked, or a message changes between value and omission error |
| `root` | the field's first path segment changes | the old and the new root group | a rule that now reads fields of two roots fires on a blank document, or a rule stops firing when the moved field held the old root's only content |

- **Order** is the order of declaration in the authored model, a group's fields standing where the group stands.
- **Ranges** without a year interpretation keep their own format and separator and are never named. An empty separator counts as `/`. Lean's check is coarser here: it refuses any changed order of differing ranges.
- **Sides of the diff:** requirements, index fields, range definitions and readers are taken from the base, the new order from the head.

## Scope

- **Required:** the move of one field between nonrepeatable groups, over the authored model without its includes.
- **Optional:** the same effects for a group move. The conditions read the same there, but it was not measured.
- **Excluded:** moves across a repeatable boundary, whose gates also depend on rows; refusing a move; a statement that a move is safe; partial validation; the result of a computation beyond naming its `FirstFilledValue` reader, which is unmeasured; conditions and computations the reader returns as opaque or refused.

A move without any warning is still not shown to be safe: Lean proves it for the rules its [record](../implementation/transform.md#cap-field-relocation-check) covers and calls every other rule undecided.

## Acceptance

The `M` rows take the base model and the changes of the [field relocation task](../consumer-probes/TRANSFORM.md#task-field-relocation), and Lean's check accepts the pair or refuses it for the named effect. The `R` rows use DateRange fields, all `FROM`: `A` (`dd.MM`, `-`) in `/Order`, `B` (`MM`, `/`) in `/Order/G1` and `C` in `/Order/G2`, declared in that order. The `F` rows use the Numbers `A` in `/Order/Data` and, after it, `B` in `/Order/Data/Inner`.

| Row | Change | Expected | Settled by |
|---|---|---|---|
| `M07` | | `neighbour`: `Memo` | Lean, Kernel |
| `M08` | | `neighbour`: `Code` | Lean, Kernel |
| `M24` | | `neighbour`: `Memo`, whose group loses a field of its subgroup | Lean |
| `M09` | | none of the five | Lean |
| `M16` | | `index`: `/Order/Right` | Lean, Kernel |
| `M23` | with `Memo` the index field of `/Order/Left` | `index`: `/Order/Left` | Lean |
| `M03` | with `Memo` the index field of `/Order/Left` | none of the five | Lean |
| `M21` | | `ranges`: `Memo`, `Code` | Lean, Kernel |
| `M22` | | none of the five | Lean |
| `M13` | | `root`: `/Order` and `/Other` | Lean, Kernel |
| `M02`, `M03` | | none of the five | Lean |
| `R1` | `C` is `MM` with `/`; `A` moves to `/Order/G1`, behind `B` | `ranges`: `A`, `B`, `C` | Kernel |
| `R2` | `C` is `dd.MM` with `-`; `B` moves to `/Order/G2`, behind `C` | none of the five | Kernel |
| `F1` | `A` moves to `/Order/Data/Inner`, behind `B`, under `FirstFilledValue(/Order/Data) > 5` | `first filled`: that rule | Kernel |
| `F2` | as `F1`, `A` standing before `B` | none of the five | the condition above |
| `F3` | as `F1`, under `FieldFilled(/Order/Data/A)` alone | none of the five | the condition above |

`Kernel` means that the [capture](../sources/cross-layer-routes.md#src-field-move-conditions) measured the same condition on a model of its own. `field move` always appends to the destination group, so only the diff can show `M22` and `F2`.

Each effect needs a test that fails when the effect is dropped. Three effects use **holds**, and each also needs one that fails when it is read as "declared directly in": `M24` with `M09`, `M23` with `M03`, and `F1`.

## Handback

The committed revision, the commands or tests that run the table, and any row answered differently with the reason. A row a12-dmkits declines is a valid answer.
