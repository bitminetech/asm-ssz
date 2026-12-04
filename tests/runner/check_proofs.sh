#!/bin/sh
# Check the registered `equal` proofs (ARCHITECTURE.md section 8, Proof validation).
#
# Usage, from any folder, with pinned Lean 4.29.1 on PATH:
#   tests/runner/check_proofs.sh fetch
#   tests/runner/check_proofs.sh check [--skip STEP,...] [--vectors DIR] [GROUP...]
#   tests/runner/check_proofs.sh [--vectors DIR]       # fetch, then check every group
#
# fetch: clone the Lake dependencies at the lake-manifest.json pins, check out
# asm-crypto's model submodules (Lake does not fetch them) and fetch the Mathlib
# build cache for the Mathlib modules that the sources import. It never runs
# `lake update`.
#
# check: run tests/runner/check_proofs.py for each GROUP (x86_64, arm64, riscv64,
# reference; all by default). It needs build/ from platform/build-all.sh of the
# same commit and writes build/verification/proofs-<group>.json.
set -eu
cd "$(dirname "$0")/../.."
case "$(lean --version)" in
  'Lean (version 4.29.1,'*) ;;
  *) echo 'Expected pinned Lean 4.29.1' >&2; exit 1 ;;
esac

fetch() {
    lake env true
    git -C .lake/packages/asm-crypto submodule update --init
    modules=$(python3 -I tests/runner/check_proofs.py mathlib-modules)
    for attempt in 1 2 3; do
        # shellcheck disable=SC2086
        if lake exe cache get $modules; then
            return 0
        fi
        sleep $((attempt * 10))
    done
    echo 'The Mathlib cache fetch failed 3 times' >&2
    exit 1
}

case "${1:-}" in
    fetch) fetch ;;
    check) shift; exec python3 -I tests/runner/check_proofs.py check "$@" ;;
    ''|--vectors) fetch; exec python3 -I tests/runner/check_proofs.py check "$@" ;;
    *) sed -n '2,16p' "$0" >&2; exit 2 ;;
esac
