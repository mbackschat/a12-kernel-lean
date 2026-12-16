#!/usr/bin/env bash
# Build named Lake targets; run the full check only when asked for by name.
#
#   ./scripts/build.sh A12Kernel.Proofs.ValidationRule [more targets]   # the targets and what they import
#   ./scripts/build.sh --full                                          # everything, when the change merits it
#
# The full check compiles nearly every module on every core, so it never starts by default, by a
# mistyped option or through a target that stands for the whole tree (docs/TESTING.md, "Tier gates").
# CI builds, tests and measures the whole tree on every push, so neither a commit nor a push needs it here;
# CI does not run the kernel-prose, spec-sync and whitespace guards, which every commit runs. The trust
# audit stays with prepare-github-publish.sh --update, which every push runs first.
set -euo pipefail

usage() {
  sed -n '2,5p' "$0" | sed 's/^# \{0,1\}//'
}

refuse() {
  echo "build.sh: $1" >&2
  usage >&2
  exit 2
}

cd "$(dirname "$0")/.."

case "${1:-}" in
  -h | --help) usage; exit 0 ;;
  '') refuse "name the targets to build, or pass --full for the full check" ;;
  --full) [ $# -eq 1 ] || refuse "--full takes no targets" ;;
  *)
    for target in "$@"; do
      case "$target" in
        -*) refuse "unknown option $target" ;;
        # Lake's other spellings (`+Module`, `@/target`, `target:facet`, a path) would pass the names below.
        *[!A-Za-z0-9._-]*) refuse "$target is no plain module or target name" ;;
        A12Kernel | A12UseCases | A12KernelReferenceLocks | A12Kernel.Reference.Locks | checkKernelEvidence \
          | A12Kernel.Conformance | A12Kernel.Proofs | A12Kernel.TrustAudit | A12Kernel.Trust.Adversarial)
          refuse "$target only gathers other modules; name the ones the change affects or pass --full" ;;
      esac
    done
    exec nice -n 10 lake build "$@"
    ;;
esac

logs=.lake/full-check
mkdir -p "$logs"

# Run one step with its output in a log, and stop the check at the first failure.
step() {
  local name=$1 started=$SECONDS
  shift
  if nice -n 10 "$@" >"$logs/$name.log" 2>&1; then
    echo "$name passed ($((SECONDS - started)) s)"
  else
    echo "$name FAILED ($((SECONDS - started)) s), log $logs/$name.log:" >&2
    tail -n 20 "$logs/$name.log" >&2
    exit 1
  fi
}

# The cheap guards come first, so that what they catch does not cost a build.
step doc-hygiene bash scripts/check-doc-hygiene.sh
step source-hygiene bash scripts/check-lean-source-hygiene.sh
step kernel-prose bash scripts/check-no-kernel-prose.sh
step spec-sync bash scripts/check-spec-sync.sh
step whitespace git diff HEAD --check
step build lake build
step test lake test
step build-budget bash scripts/check-build-budget.sh "$logs/build.log"
step test-budget bash scripts/check-build-budget.sh "$logs/test.log"
step scaling bash scripts/check-scaling.sh
echo "full check passed; scripts/prepare-github-publish.sh --update runs the trust audit"
