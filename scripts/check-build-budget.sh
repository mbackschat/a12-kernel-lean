#!/usr/bin/env bash
set -euo pipefail

# The lock build-time budget: reads a saved `lake build` or `lake test` log and fails when any module took
# longer than the budget to build. A lock evaluates its model in Lean's IR interpreter
# (docs/LEAN-FINDINGS.md, LF227), so a cost superlinear in a capture model's size shows first as a lock
# that builds for minutes; the star-operator lock of 2026-11-15 ran over an hour before it was stopped
# (docs/PLAN.md#performance-and-scalability). Fix a module over budget by fixing the algorithm it runs or
# splitting its model; raising the budget needs the owner's approval.
#
# Usage: check-build-budget.sh LOG [BUDGET_SECONDS]

log="${1:?usage: check-build-budget.sh LOG [BUDGET_SECONDS]}"
budget="${2:-120}"

# A missing or empty log would match no module and pass; a log of only replayed modules built nothing.
if [[ ! -s "$log" ]]; then
  echo "build budget: log ${log} is missing or empty" >&2
  exit 2
fi

over="$(grep -Eo 'Built [^ ]+ \([0-9.]+s\)' "$log" | sed -E 's/Built ([^ ]+) \(([0-9.]+)s\)/\2 \1/' |
  awk -v budget="$budget" '$1 + 0 > budget + 0' | sort -rn || true)"
if [[ -n "$over" ]]; then
  echo "build budget: modules over ${budget}s:"
  echo "$over"
  exit 1
fi
echo "build budget: every module within ${budget}s"
