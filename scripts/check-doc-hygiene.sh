#!/usr/bin/env bash
set -euo pipefail

for required_tool in awk grep sort uniq wc; do
  if ! command -v "$required_tool" >/dev/null 2>&1; then
    echo "documentation hygiene guard requires ${required_tool}" >&2
    exit 1
  fi
done

repository_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repository_root"

operational_documents=(
  docs/IMPLEMENTATION-MAP.md
  docs/implementation/*.md
  docs/SEMANTICS-GAPS.md
  docs/gaps/*.md
  docs/SOURCES.md
  docs/sources/*.md
)

failed=false

for document in "${operational_documents[@]}"; do
  if [[ ! -f "$document" ]]; then
    echo "documentation hygiene owner is missing: ${document}" >&2
    failed=true
    continue
  fi

  document_size="$(wc -c < "$document")"
  if (( document_size > 200000 )); then
    echo "${document}: operational document has ${document_size} bytes; split it before the 200000-byte hard ceiling" >&2
    failed=true
  fi

  while IFS=$'\t' read -r line_number line_length; do
    [[ -z "$line_number" ]] && continue
    echo "${document}:${line_number}: claim line has ${line_length} characters; hard ceiling is 1000" >&2
    failed=true
  done < <(awk 'length($0) > 1000 { print NR "\t" length($0) }' "$document")

  while IFS=$'\t' read -r line_number semicolons; do
    [[ -z "$line_number" ]] && continue
    echo "${document}:${line_number}: claim line has ${semicolons} semicolons; split independent claims instead of appending them" >&2
    failed=true
  done < <(awk '{ line = $0; count = gsub(/;/, ";", line); if (count > 4) print NR "\t" count }' "$document")
done

# The plan and the temporary upstream proposals follow the same keyed-bullet rule but sat outside the
# ceiling above, and on 2026-11-10/11 the Q2-P1 checklist line grew from 3,990 to 6,689 characters
# over eight commits, each appending a refusal or constraint to one sentence, with nothing firing.
# Their older long lines are not split retroactively, so this is a ratchet: a line over 1000
# characters passes only when the range base held a line with the same first 60 characters that was
# at least as long. A new or changed long line fails; an old one may only shrink.
ratchet_range="${A12_REVISION_RANGE:-HEAD~1..HEAD}"
ratchet_base="${ratchet_range%%..*}"
if ! git rev-parse --verify --quiet "${ratchet_base}^{commit}" >/dev/null; then
  echo "documentation hygiene guard: range base ${ratchet_base} is unresolvable, so the plan line ratchet did NOT run; deepen the checkout or set A12_REVISION_RANGE" >&2
else
  for document in docs/PLAN.md docs/MODEL-ANALYSIS-CONTRACT.md docs/upstream/*-UPSTREAM-PROPOSAL.md; do
    [[ -f "$document" ]] || continue
    while IFS=$'\t' read -r line_number line_length; do
      [[ -z "$line_number" ]] && continue
      echo "${document}:${line_number}: line has ${line_length} characters, past the 1000-character ceiling and longer than at ${ratchet_base}; split it into keyed sub-bullets instead of appending" >&2
      failed=true
    done < <(awk '
      FILENAME == ARGV[1] {
        if (length($0) > 1000) { key = substr($0, 1, 60); if (length($0) > base[key]) base[key] = length($0) }
        next
      }
      length($0) > 1000 {
        key = substr($0, 1, 60)
        if (!(key in base) || length($0) > base[key]) print FNR "\t" length($0)
      }
    ' <(git show "${ratchet_base}:${document}" 2>/dev/null || true) "$document")
  done
fi

# The plan is a resumption packet, not a history: it grew from 109 KB to 191 KB between 2026-11-12
# and 2026-11-15 under the FC programme, closed items keeping their chronology and the consumer
# contract accumulating in it. DOC-DISCIPLINE's closure rule keeps it small; this enforces the bound.
plan_size="$(wc -c < docs/PLAN.md)"
if (( plan_size >= 60000 )); then
  echo "docs/PLAN.md: ${plan_size} bytes, at or past the 60000-byte bound; collapse closed items and move contract text to its owner until it is at most 50000 bytes (DOC-DISCIPLINE hysteresis)" >&2
  failed=true
fi

status_owners=(
  docs/IMPLEMENTATION-MAP.md
  docs/implementation/*.md
  docs/SEMANTICS-GAPS.md
  docs/gaps/*.md
)

for status_owner in "${status_owners[@]}"; do
  while IFS=: read -r line_number _; do
    [[ -z "$line_number" ]] && continue
    echo "${status_owner}:${line_number}: exact revision/hash identity belongs in SOURCES.md or EVIDENCE.md; link its keyed record here" >&2
    failed=true
  done < <(grep -En '([0-9a-fA-F]{40,}|`[0-9a-fA-F]{7,64}`)' "$status_owner" || true)
done

check_anchored_record_size() {
  local document="$1"
  local anchor_prefix="$2"
  local ceiling="$3"

  while IFS=$'\t' read -r line_number record_size anchor_id; do
    [[ -z "$line_number" ]] && continue
    echo "${document}:${line_number}: ${anchor_id} has ${record_size} bytes; split the record before the ${ceiling}-byte hard ceiling" >&2
    failed=true
  done < <(awk -v prefix="$anchor_prefix" -v ceiling="$ceiling" '
    function flush() {
      if (anchor != "" && bytes > ceiling) print start "\t" bytes "\t" anchor
    }
    $0 ~ "^<a id=\"" prefix {
      flush()
      anchor = $0
      sub(/^<a id="/, "", anchor)
      sub(/"><\/a>$/, "", anchor)
      start = NR
      bytes = 0
    }
    anchor != "" { bytes += length($0) + 1 }
    END { flush() }
  ' "$document")
}

check_anchored_record_lines() {
  local document="$1"
  local anchor_prefix="$2"

  while IFS=$'\t' read -r line_number record_lines anchor_id; do
    [[ -z "$line_number" ]] && continue
    echo "${document}:${line_number}: ${anchor_id} spans ${record_lines} lines; split the record before the 80-line hard ceiling" >&2
    failed=true
  done < <(awk -v prefix="$anchor_prefix" '
    function flush() {
      if (anchor != "" && lines > 80) print start "\t" lines "\t" anchor
    }
    $0 ~ "^<a id=\"" prefix {
      flush()
      anchor = $0
      sub(/^<a id="/, "", anchor)
      sub(/"><\/a>$/, "", anchor)
      start = NR
      lines = 0
    }
    anchor != "" { lines += 1 }
    END { flush() }
  ' "$document")
}

for document in docs/implementation/*.md; do
  check_anchored_record_size "$document" "cap-" 24000
  check_anchored_record_lines "$document" "cap-"
done

for document in docs/sources/*.md; do
  check_anchored_record_size "$document" "src-" 24000
  check_anchored_record_lines "$document" "src-"
done

# The gap records live in the family shards; the hub carries only their compatibility entries, so
# both per-record ceilings are checked wherever a record actually is.
#
# The bound is 24,000 bytes, the same one capability and source records carry. It was 12,000 until
# 2026-09-08, which held an open obligation to half the budget of a closed capability for no recorded
# reason -- and inverted, since a gap carries discriminators, prerequisites and remaining rows that a
# finished capability does not. Measured when the bound was raised: the largest gap record was 10,981
# prose bytes against 19,428 for the largest capability and 19,726 for the largest checkpoint, and no
# record of any family was near its bound except the gaps. DOC-DISCIPLINE.md keeps 12,000 as the soft
# target to write inside, the same soft/hard pair the 500/1000-character claim line uses.
#
# The byte ceiling counts a record's PROSE and deliberately not its link targets. The ceiling bounds
# what an agent must read to use a record, and a link target is machine addressing rather than claim
# text -- but it is also the one part of a record whose length depends on where the file sits. Moving
# these records one directory deeper on 2026-09-07 added three bytes per link and pushed two of them
# over a bound they had passed unchanged that morning, with five more within a hundred bytes; counting
# targets would make every future shard boundary force splits that no claim asked for. Labels are
# still counted, so prose stays bounded, and the whole-file ceiling above still counts every byte.
for document in docs/SEMANTICS-GAPS.md docs/gaps/*.md; do
  while IFS=$'\t' read -r line_number record_size heading; do
    [[ -z "$line_number" ]] && continue
    echo "${document}:${line_number}: ${heading} has ${record_size} bytes; split the open obligation before the 24000-byte hard ceiling" >&2
    failed=true
  done < <(awk '
    function flush() {
      if (heading != "" && bytes > 24000) print start "\t" bytes "\t" heading
    }
    /^### SG[0-9]+ / {
      flush()
      heading = $0
      start = NR
      bytes = 0
    }
    heading != "" { prose = $0; gsub(/\]\([^)]*\)/, "]()", prose); bytes += length(prose) + 1 }
    END { flush() }
  ' "$document")

  while IFS=$'\t' read -r line_number record_lines heading; do
    [[ -z "$line_number" ]] && continue
    echo "${document}:${line_number}: ${heading} spans ${record_lines} lines; split the open obligation before the 80-line hard ceiling" >&2
    failed=true
  done < <(awk '
    function flush() {
      if (heading != "" && lines > 80) print start "\t" lines "\t" heading
    }
    /^### SG[0-9]+ / {
      flush()
      heading = $0
      start = NR
      lines = 0
    }
    heading != "" { lines += 1 }
    END { flush() }
  ' "$document")
done

if grep -Fq '| Capability | Exists | Owner | Assurance | Remains |' docs/implementation/*.md; then
  echo "docs/implementation/: capability tables are not allowed; use one anchored keyed record per capability" >&2
  failed=true
fi

while IFS=: read -r file line_number _; do
  [[ -z "$file" ]] && continue
  echo "${file}:${line_number}: a source-checkpoint link must target a specific src- anchor; label an intentional hub link as source registry" >&2
  failed=true
done < <(grep -HnF '[source checkpoint](../SOURCES.md)' docs/implementation/*.md || true)

for prefix in cap src gap; do
  case "$prefix" in
    cap)
      hub="docs/IMPLEMENTATION-MAP.md"
      shards=(docs/implementation/*.md)
      ;;
    src)
      hub="docs/SOURCES.md"
      shards=(docs/sources/*.md)
      ;;
    gap)
      hub="docs/SEMANTICS-GAPS.md"
      shards=(docs/gaps/*.md)
      ;;
  esac

  while IFS= read -r duplicate; do
    [[ -z "$duplicate" ]] && continue
    echo "${hub}: duplicate ${prefix}-anchor ${duplicate}" >&2
    failed=true
  done < <(grep -h "^<a id=\"${prefix}-" "$hub" | sort | uniq -d)

  while IFS= read -r duplicate; do
    [[ -z "$duplicate" ]] && continue
    echo "${shards[0]%/*}/: duplicate detailed ${prefix}-anchor ${duplicate}" >&2
    failed=true
  done < <(grep -h "^<a id=\"${prefix}-" "${shards[@]}" | sort | uniq -d)

  if [[ "$prefix" == "src" ]]; then
    # SOURCES.md routes directly to family owners; each record stays searchable in its owner.
    # DOC-DISCIPLINE.md requires each source family to be reachable without a duplicate index.
    for shard in "${shards[@]}"; do
      if ! grep -Fq "](sources/${shard##*/})" "$hub"; then
        echo "${hub}: missing source-family link to ${shard}" >&2
        failed=true
      fi
    done
    continue
  fi

  while IFS= read -r anchor; do
    [[ -z "$anchor" ]] && continue
    if ! grep -Fqx "$anchor" "$hub"; then
      echo "${hub}: missing compatibility entry for ${anchor}" >&2
      failed=true
      continue
    fi
    anchor_id="${anchor#*id=\"}"
    anchor_id="${anchor_id%\"*}"
    if ! grep -Fq "#${anchor_id})" "$hub"; then
      echo "${hub}: compatibility entry ${anchor_id} does not link to its detailed shard record" >&2
      failed=true
    fi
  done < <(grep -h "^<a id=\"${prefix}-" "${shards[@]}" | sort -u)
done

while IFS=: read -r chronology_file line_number _; do
  [[ -z "$line_number" ]] && continue
  echo "${chronology_file}:${line_number}: completed or correction chronology does not belong in the open-only gap owner" >&2
  failed=true
done < <(grep -Ein '^- (\*\*|`)?(closed|resolved|corrected|partly resolved|upstream reconciliation closed)(\*\*|`)?([ :,.]|$)' docs/SEMANTICS-GAPS.md docs/gaps/*.md || true)

# Revision citations newly written in this range must resolve. A citation is "new" only when it
# does not already appear in the tree at the range's start, so moving or re-quoting a record does
# not re-flag its existing receipts; peer history is rewritten upstream and 176 of the 426 existing
# citations resolve nowhere, which is honest history rather than a defect (see docs/SOURCES.md).
# Carrier scope, and it retires nothing. This resolves the 40-hex REVISION carrier only. The
# 64-hex artifact-SHA-256 carrier is a different one and stays owned by LF138, whose own text
# names it as the carrier the revision rule's wording misses; the boundary regex below excludes
# 64-hex strings by construction, so a fabricated artifact hash passes here unseen. Extending to
# that carrier means comparing added 64-hex strings against the capture directories' real hashes.
revision_range="${A12_REVISION_RANGE:-HEAD~1..HEAD}"
range_base="${revision_range%%..*}"
if ! git rev-parse --verify --quiet "${range_base}^{commit}" >/dev/null; then
  echo "documentation hygiene guard: range base ${range_base} is unresolvable, so the revision-citation check did NOT run; deepen the checkout or set A12_REVISION_RANGE" >&2
else
  hex_of() { grep -hoE '(^|[^0-9a-f])[0-9a-f]{40}([^0-9a-f]|$)' | grep -oE '[0-9a-f]{40}' | sort -u; }
  added_citations="$(git diff "$revision_range" -- docs/ spec/ | grep '^+' | hex_of || true)"
  existing_citations="$(git grep -hI -e '' "$range_base" -- docs/ spec/ 2>/dev/null | hex_of || true)"
  new_citations="$(comm -23 <(printf '%s\n' "$added_citations") <(printf '%s\n' "$existing_citations"))"
  siblings_present=true
  for sibling in ../a12-rulekit ../a12-kernel; do
    git -C "$sibling" rev-parse --git-dir >/dev/null 2>&1 || siblings_present=false
  done
  for citation in $new_citations; do
    if git cat-file -t "$citation" >/dev/null 2>&1 \
      || git -C ../a12-rulekit cat-file -t "$citation" >/dev/null 2>&1 \
      || git -C ../a12-kernel cat-file -t "$citation" >/dev/null 2>&1; then
      continue
    fi
    if [[ "$siblings_present" == true ]]; then
      echo "new revision citation ${citation} resolves in no checkout; cite the revision you read, never an extension of a short form" >&2
      failed=true
    else
      echo "documentation hygiene guard: citation ${citation} UNVERIFIABLE, a sibling checkout is absent; re-run where ../a12-rulekit and ../a12-kernel are present" >&2
    fi
  done
fi

# An absence claim must name the surface it searched. Triggered on the phrasing CLAUDE.md MANDATES
# ("no witness known as of", "unmeasured", "not measured", "untested") rather than the spellings it
# forbids. "never" is deliberately NOT a trigger: 10 of its 12 corpus hits are behavioural universals
# such as "DateRange never reaches a homogeneity gate", whose correct row is `limit`, not a denominator.
# because 0 of the 283 existing `limit` rows contain a forbidden spelling: a compliant author never
# writes one, so a gate keyed to them would fire on nothing. `limit` is untouched and keeps bounding
# positive claims. Scoped to records this range adds or modifies, because a denominator can only be
# written by someone who knows which surface was actually searched.
# LIMIT: this reaches a claim phrased as a negative existential, not an absence stated without one.
# A claim like "an over-limit row receives no outcome at all" carries no trigger word and is missed.
denominator_range="${A12_REVISION_RANGE:-HEAD~1..HEAD}"
if ! git rev-parse --verify --quiet "${denominator_range%%..*}^{commit}" >/dev/null; then
  echo "documentation hygiene guard: range base ${denominator_range%%..*} is unresolvable, so the denominator check did NOT run; deepen the checkout or set A12_REVISION_RANGE" >&2
else
  while IFS= read -r shard; do
    [[ -f "$shard" ]] || continue
    added_claims="$(git diff "$denominator_range" -- "$shard" | grep '^+- `claim`:' | sed 's/^+//' || true)"
    [[ -z "$added_claims" ]] && continue
    while IFS= read -r offender; do
      [[ -z "$offender" ]] && continue
      echo "${shard}: record ${offender} states an absence but carries no \`denominator\` row; name the surface actually searched" >&2
      failed=true
    done < <(printf '%s\n' "$added_claims" | awk '
      NR==FNR { added[$0]=1; next }
      /^<a id="src-/ {
        if (anchor != "" && neg && !den) print anchor
        anchor = $0; sub(/^<a id="/, "", anchor); sub(/"><\/a>$/, "", anchor)
        neg = 0; den = 0; next
      }
      /^- `claim`:/ {
        if ($0 in added && tolower($0) ~ /no witness|unmeasured|not measured|untested/) neg = 1
        next
      }
      /^- `denominator`:/ { den = 1 }
      END { if (anchor != "" && neg && !den) print anchor }
    ' - "$shard")
  done < <(git diff --name-only "$denominator_range" -- docs/sources/ | grep '\.md$' || true)
fi

# Artifact-hash citations on FILE-BACKED row keys must match a tracked file under evidence/.
# Key-filtered on purpose: of 1,155 distinct 64-hex citations, 736 pin a tracked file while 419 sit
# on `integrity`, `runtime-identity` and `static-identity` rows quoting hashes the probe reported for
# request, model and document payloads held in ignored sibling storage. No local computation can
# reach those, so a blanket check would fail on the dominant row shape of every recent checkpoint.
# That carrier stays owned by LF138; this closes only the half a local hash can settle.
hash_range="${A12_REVISION_RANGE:-HEAD~1..HEAD}"
hash_base="${hash_range%%..*}"
if ! git rev-parse --verify --quiet "${hash_base}^{commit}" >/dev/null; then
  echo "documentation hygiene guard: range base ${hash_base} is unresolvable, so the artifact-hash check did NOT run; deepen the checkout or set A12_REVISION_RANGE" >&2
else
  # Chosen by measurement, not by hand: on these keys all 401 corpus hashes match a tracked file
  # and none misses, and the `bytes` substring picks up later variants such as `grid-bytes`.
  file_backed_keys='[a-z0-9-]*bytes[a-z0-9-]*|retained|models?|evidence'
  added_hashes="$(git diff "$hash_range" -- docs/ spec/ \
    | grep -E "^\+- \`(${file_backed_keys})\`:" \
    | grep -oE '\b[0-9a-f]{64}\b' | sort -u || true)"
  existing_hashes="$(git grep -hI -e '' "$hash_base" -- docs/ spec/ 2>/dev/null \
    | grep -oE '\b[0-9a-f]{64}\b' | sort -u || true)"
  new_hashes="$(comm -23 <(printf '%s\n' "$added_hashes") <(printf '%s\n' "$existing_hashes") | grep -E '^[0-9a-f]{64}$' || true)"
  if [[ -n "$new_hashes" ]]; then
    if command -v sha256sum >/dev/null 2>&1; then
      tracked_hashes="$(git ls-files -z evidence/ | xargs -0 sha256sum 2>/dev/null | awk '{print $1}' | sort -u)"
    elif command -v shasum >/dev/null 2>&1; then
      tracked_hashes="$(git ls-files -z evidence/ | xargs -0 shasum -a 256 2>/dev/null | awk '{print $1}' | sort -u)"
    else
      echo "documentation hygiene guard: a new file-backed hash citation needs sha256sum or shasum to verify; neither is available" >&2
      failed=true
      tracked_hashes=""
    fi
    if [[ -n "$tracked_hashes" ]]; then
      while IFS= read -r orphan; do
        [[ -z "$orphan" ]] && continue
        echo "new file-backed hash citation ${orphan} matches no tracked file under evidence/; run the hashing command and paste its output rather than typing a hash [LF138]" >&2
        failed=true
      done < <(comm -23 <(printf '%s\n' "$new_hashes") <(printf '%s\n' "$tracked_hashes"))
    fi
  fi
fi

# Every relative link in tracked Markdown and Lean prose must name a file, and an anchor, that
# exists. A moved record keeps links relative to its old directory, a copied docstring keeps its old
# depth, and a renamed heading or relocated record strands its anchors, and none of that fails
# anything else: 21 dead files and 33 dead anchors across tracked prose were found by hand on
# 2026-09-23, one of them a citation that never resolved. scripts/check-doc-links.py owns the rules.
if ! command -v python3 >/dev/null 2>&1; then
  echo "documentation hygiene guard: the relative-link check needs python3, so it did NOT run" >&2
  failed=true
elif ! python3 scripts/check-doc-links.py; then
  failed=true
fi

if [[ "$failed" == true ]]; then
  exit 1
fi

echo "documentation hygiene guard passed: bounded operational claims, open-only gaps, and provenance ownership"
