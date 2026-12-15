#!/usr/bin/env bash
set -euo pipefail

repository_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
guard="${repository_root}/scripts/check-lean-source-hygiene.sh"

if [[ ! -x "$guard" ]]; then
  echo "source-hygiene self-test requires executable ${guard}" >&2
  exit 1
fi

temporary_root="$(mktemp -d "${TMPDIR:-/tmp}/a12-source-hygiene-test.XXXXXX")"
trap 'rm -rf "$temporary_root"' EXIT

write_nonblank_lines() {
  local path="$1"
  local count="$2"
  local prefix="${3:--- fixture line}"
  awk -v count="$count" -v prefix="$prefix" '
    BEGIN {
      for (line = 1; line <= count; line++) {
        print prefix " " line
      }
    }
  ' > "$path"
}

write_registry_lines() {
  local path="$1"
  local count="$2"
  awk -v count="$count" '
    BEGIN {
      for (line = 1; line <= count; line++) {
        print "#print axioms Example.root" line
      }
    }
  ' > "$path"
}

write_testing_doc() {
  local path="$1"
  shift
  {
    printf '%s\n' '<!-- lean-source-hygiene-exceptions:start -->'
    while (( $# > 0 )); do
      printf '<!-- lean-source-hygiene-exception: %s -->\n' "$1"
      shift
    done
    printf '%s\n' '<!-- lean-source-hygiene-exceptions:end -->'
  } > "$path"
}

new_fixture() {
  local name="$1"
  local fixture="${temporary_root}/${name}"
  mkdir -p "$fixture/scripts" "$fixture/docs" \
    "$fixture/A12Kernel/Elaboration" "$fixture/A12Kernel/Semantics"
  cp "$guard" "$fixture/scripts/check-lean-source-hygiene.sh"
  chmod +x "$fixture/scripts/check-lean-source-hygiene.sh"
  git -C "$fixture" init -q
  printf '%s\n' 'import A12Kernel.Basic' > "$fixture/A12Kernel.lean"
  printf '%s\n' '-- smoke' > "$fixture/A12Kernel/Basic.lean"
  # An independent caller inventory makes a guard-contract change fail the passing control.
  printf '%s\n' 'def topologyCaller := StarPath.resolveTopology' \
    > "$fixture/A12Kernel/Elaboration/CheckedStarDocument.lean"
  printf '%s\n' \
    'def topologyCaller1 := StarPath.resolveTopology' \
    'def topologyCaller2 := StarPath.resolveTopology' \
    > "$fixture/A12Kernel/Elaboration/RepetitionNotUnique.lean"
  printf '%s\n' 'def topologyCaller := StarPath.resolveTopology' \
    > "$fixture/A12Kernel/Elaboration/StarGroup.lean"
  printf '%s\n' \
    'def topologyCaller1 := StarPath.resolveTopology' \
    'def topologyCaller2 := StarPath.resolveTopology' \
    'def topologyCaller3 := StarPath.resolveTopology' \
    'def topologyCaller4 := StarPath.resolveTopology' \
    'def topologyCaller5 := StarPath.resolveTopology' \
    > "$fixture/A12Kernel/Semantics/StarAddressing.lean"
  write_testing_doc "$fixture/docs/TESTING.md"
  printf '%s\n' "$fixture"
}

track_fixture() {
  git -C "$1" add .
}

expect_failure() {
  local fixture="$1"
  local expected="$2"
  local output
  if output="$(cd "$fixture" && ./scripts/check-lean-source-hygiene.sh 2>&1)"; then
    echo "source-hygiene self-test expected failure containing: ${expected}" >&2
    exit 1
  fi
  if [[ "$output" != *"$expected"* ]]; then
    printf '%s\n' "$output" >&2
    echo "source-hygiene self-test missed diagnostic: ${expected}" >&2
    exit 1
  fi
}

over_ceiling="$(new_fixture over-ceiling)"
write_nonblank_lines "$over_ceiling/A12Kernel/Oversized.lean" 1201
track_fixture "$over_ceiling"
expect_failure "$over_ceiling" "A12Kernel/Oversized.lean: 1201 nonblank lines exceeds the ordinary hard ceiling of 1200"

unreviewed="$(new_fixture unreviewed)"
write_nonblank_lines "$unreviewed/A12Kernel/NeedsReview.lean" 801
track_fixture "$unreviewed"
expect_failure "$unreviewed" "A12Kernel/NeedsReview.lean: 801 nonblank lines requires an exact reviewed exception"

umbrella="$(new_fixture umbrella)"
printf '%s\n' 'import A12Kernel.Basic' 'def executableContent := 1' > "$umbrella/A12Kernel.lean"
track_fixture "$umbrella"
expect_failure "$umbrella" "A12Kernel.lean:2: umbrella roots may contain only imports, comments, and whitespace"

stale="$(new_fixture stale)"
write_testing_doc "$stale/docs/TESTING.md" \
  'A12Kernel/Missing.lean | review-threshold | cohesive reviewed owner'
track_fixture "$stale"
expect_failure "$stale" "stale source-hygiene exception path is not a tracked Lean file: A12Kernel/Missing.lean"

unauthorized="$(new_fixture unauthorized-exception)"
write_nonblank_lines "$unauthorized/A12Kernel/OtherAudit.lean" 1201
write_testing_doc "$unauthorized/docs/TESTING.md" \
  'A12Kernel/OtherAudit.lean | exceptional-ceiling | unauthorized registry'
track_fixture "$unauthorized"
expect_failure "$unauthorized" "only A12Kernel/TrustAudit.lean may use the exceptional-ceiling mode"

duplicate="$(new_fixture duplicate-exception)"
write_nonblank_lines "$duplicate/A12Kernel/Reviewed.lean" 801
write_testing_doc "$duplicate/docs/TESTING.md" \
  'A12Kernel/Reviewed.lean | review-threshold | first rationale' \
  'A12Kernel/Reviewed.lean | review-threshold | second rationale'
track_fixture "$duplicate"
expect_failure "$duplicate" "duplicate source-hygiene exception path: A12Kernel/Reviewed.lean"

malformed_registry="$(new_fixture malformed-registry)"
write_registry_lines "$malformed_registry/A12Kernel/TrustAudit.lean" 1201
printf '%s\n' 'example : True := by trivial' >> "$malformed_registry/A12Kernel/TrustAudit.lean"
write_testing_doc "$malformed_registry/docs/TESTING.md" \
  'A12Kernel/TrustAudit.lean | exceptional-ceiling | single-session theorem-root registry'
track_fixture "$malformed_registry"
expect_failure "$malformed_registry" "A12Kernel/TrustAudit.lean:1202: exceptional registry contains semantic or fixture declaration"

missing_topology_caller="$(new_fixture missing-topology-caller)"
rm "$missing_topology_caller/A12Kernel/Elaboration/StarGroup.lean"
track_fixture "$missing_topology_caller"
expect_failure "$missing_topology_caller" "StarPath.resolveTopology callers changed"

wrong_topology_count="$(new_fixture wrong-topology-count)"
printf '%s\n' 'def extraTopologyCaller := StarPath.resolveTopology' \
  >> "$wrong_topology_count/A12Kernel/Elaboration/RepetitionNotUnique.lean"
track_fixture "$wrong_topology_count"
expect_failure "$wrong_topology_count" "StarPath.resolveTopology callers changed"

extra_topology_caller="$(new_fixture extra-topology-caller)"
mkdir -p "$extra_topology_caller/A12Kernel/Reference"
printf '%s\n' 'def topologyCaller := StarPath.resolveTopology' \
  > "$extra_topology_caller/A12Kernel/Reference/Extra.lean"
track_fixture "$extra_topology_caller"
expect_failure "$extra_topology_caller" "StarPath.resolveTopology callers changed"

redistributed_topology_callers="$(new_fixture redistributed-topology-callers)"
printf '%s\n' 'def topologyCaller := StarPath.resolveTopology' \
  > "$redistributed_topology_callers/A12Kernel/Elaboration/RepetitionNotUnique.lean"
printf '%s\n' 'def extraTopologyCaller := StarPath.resolveTopology' \
  >> "$redistributed_topology_callers/A12Kernel/Elaboration/CheckedStarDocument.lean"
track_fixture "$redistributed_topology_callers"
expect_failure "$redistributed_topology_callers" "StarPath.resolveTopology callers changed"

commented_topology_caller="$(new_fixture commented-topology-caller)"
printf '%s\n' '-- def topologyCaller := StarPath.resolveTopology' \
  > "$commented_topology_caller/A12Kernel/Elaboration/StarGroup.lean"
track_fixture "$commented_topology_caller"
expect_failure "$commented_topology_caller" "StarPath.resolveTopology callers changed"

quoted_topology_caller="$(new_fixture quoted-topology-caller)"
printf '%s\n' 'def topologyCaller := "StarPath.resolveTopology"' \
  > "$quoted_topology_caller/A12Kernel/Elaboration/CheckedStarDocument.lean"
track_fixture "$quoted_topology_caller"
expect_failure "$quoted_topology_caller" "StarPath.resolveTopology callers changed"

unreached="$(new_fixture unreached-module)"
printf '%s\n' '-- smoke' > "$unreached/A12Kernel/Unreached.lean"
track_fixture "$unreached"
expect_failure "$unreached" "A12Kernel/Unreached.lean: no tracked module imports it and no lakefile root names it"

unreached_use_case="$(new_fixture unreached-use-case)"
mkdir -p "$unreached_use_case/A12UseCases/Transform"
printf '%s\n' '-- smoke' > "$unreached_use_case/A12UseCases/Transform/Unreached.lean"
track_fixture "$unreached_use_case"
expect_failure "$unreached_use_case" "A12UseCases/Transform/Unreached.lean: no tracked module imports it and no lakefile root names it"

green="$(new_fixture green)"
printf '%s\n' 'import A12Kernel.Basic' 'import A12Kernel.Ordinary' 'import A12Kernel.Reviewed' \
  'import A12Kernel.Elaboration.CheckedStarDocument' 'import A12Kernel.Elaboration.RepetitionNotUnique' \
  'import A12Kernel.Elaboration.StarGroup' 'import A12Kernel.Semantics.StarAddressing' > "$green/A12Kernel.lean"
write_nonblank_lines "$green/A12Kernel/Ordinary.lean" 800
write_nonblank_lines "$green/A12Kernel/Reviewed.lean" 801
write_registry_lines "$green/A12Kernel/TrustAudit.lean" 1201
write_testing_doc "$green/docs/TESTING.md" \
  'A12Kernel/Reviewed.lean | review-threshold | cohesive reviewed owner' \
  'A12Kernel/TrustAudit.lean | exceptional-ceiling | single-session theorem-root registry'
printf '%s\n' \
  '-- StarPath.resolveTopology' \
  '/- StarPath.resolveTopology -/' \
  'def topologyLabel := "StarPath.resolveTopology"' \
  >> "$green/A12Kernel/Elaboration/CheckedStarDocument.lean"
mkdir -p "$green/.lake/build"
write_nonblank_lines "$green/.lake/build/Generated.lean" 1400
track_fixture "$green"
if ! output="$(cd "$green" && ./scripts/check-lean-source-hygiene.sh 2>&1)"; then
  printf '%s\n' "$output" >&2
  echo "source-hygiene self-test expected the valid fixture to pass" >&2
  exit 1
fi
if [[ "$output" != "Lean source hygiene passed: 9 tracked files; largest ordinary file 801 nonblank lines; 2 reviewed exceptions" ]]; then
  printf 'unexpected source-hygiene success summary: %s\n' "$output" >&2
  exit 1
fi

echo "Lean source-hygiene self-test passed"
