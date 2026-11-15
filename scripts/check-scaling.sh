#!/usr/bin/env bash
set -euo pipefail

# The scaling guard: builds the native benchmark `checkScaling` and runs it. It lowers, plans and runs
# synthetic models of growing size through the reader's real route and fails when a phase grows faster
# than its bound as the model doubles (A12Kernel/ScalingMain.lean states the model and the bound).
#
# Owner direction of 2026-11-15 made performance and scalability the top priority after the 407-field
# capture model QStarOps cost over a minute per document in the native reference and never finished its
# lock (docs/PLAN.md#performance-and-scalability). Locks and conformance cases run small fixtures, so a
# cost superlinear in the model's size passed every other gate; this one measures growth directly.
#
# Arguments, when given, are the sizes to run; the default is the guard's own.

cd "$(dirname "$0")/.."
log="$(mktemp -t check-scaling-build)"
trap 'rm -f "$log"' EXIT
if ! nice -n 15 lake build checkScaling >"$log" 2>&1; then
  cat "$log"
  exit 1
fi
exec nice -n 15 .lake/build/bin/checkScaling "$@"
