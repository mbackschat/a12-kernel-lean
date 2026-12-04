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
log="$(mktemp "${TMPDIR:-/tmp}/check-scaling-build.XXXXXX")"
replayed="$(mktemp "${TMPDIR:-/tmp}/check-scaling-replay.XXXXXX")"
trap 'rm -f "$log" "$replayed"' EXIT
if ! nice -n 15 lake build checkScaling a12-kernel-replay >"$log" 2>&1; then
  cat "$log"
  exit 1
fi
nice -n 15 .lake/build/bin/checkScaling "$@"

# The largest retained capture, replayed end to end at the default stack. Its replay overflowed the stack and
# then ran for over ten minutes before the replay prepared its rules and computations once per request; it
# finished in 5.5 seconds on 2026-11-16. The ceiling catches a blow-up, not a slowdown: wall time under
# machine load is no measure of growth, which the ratios above judge.
capture="evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15/request-QStarOps.json"
ceiling=120
started=$SECONDS
nice -n 15 .lake/build/bin/a12-kernel-replay "$capture" >"$replayed" 2>&1 &
replay=$!
( sleep "$ceiling" && kill "$replay" 2>/dev/null ) &
watchdog=$!
status=0
wait "$replay" || status=$?
pkill -P "$watchdog" 2>/dev/null || true
kill "$watchdog" 2>/dev/null || true
if (( status != 0 )); then
  echo "FAIL replay: $capture exited with status $status after $((SECONDS - started)) s (ceiling ${ceiling} s)"
  exit 1
fi
if grep -q $'\tabsent\tIO\t' "$replayed"; then
  echo "FAIL replay: $capture did not read: $(grep $'\tabsent\tIO\t' "$replayed" | head -1)"
  exit 1
fi
echo "replay: $capture within its ${ceiling} s ceiling ($((SECONDS - started)) s)"
