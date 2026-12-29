#!/usr/bin/env bash
# verify_all.sh: one-command verification of the paper and its Lean proof.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --lean-only] [Lean options]

Part 1  Six deterministic Python checks of the constants, interval-certified
        margins, and finite identities in the paper. They run in parallel and
        take about one minute.
Part 2  The Lean 4.37.0 proof: lean/verify_all.sh, five gates. Plan for several
        hours, because every file of the library is compiled from source.

  --python-only   Run Part 1 only.
  --lean-only     Run Part 2 only.
  --help          Show this text.

Options for Part 2:
  --keep-build    Build incrementally, for example after an interrupted run.
  --skip-build    Repeat the audit on an existing build, compiling nothing.
  --jobs N        Limit the number of threads, for example if memory is short.

Part 1 needs Python 3. If numpy or mpmath is missing, both are installed into a
temporary environment that is deleted afterwards. Part 2 needs git and elan
(https://github.com/leanprover/elan).
EOF
}

RUN_PYTHON=1
RUN_LEAN=1
LEAN_ARGS=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only) RUN_LEAN=0 ;;
    --lean-only) RUN_PYTHON=0 ;;
    --skip-build|--keep-build|--jobs=*) LEAN_ARGS+=("$1") ;;
    --jobs)
      [[ $# -ge 2 ]] || { echo "--jobs needs a positive integer" >&2; exit 2; }
      LEAN_ARGS+=("--jobs" "$2")
      shift
      ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done
if [[ "$RUN_PYTHON" -eq 0 && "$RUN_LEAN" -eq 0 ]]; then
  echo "--python-only and --lean-only exclude each other" >&2
  exit 2
fi

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_VERIFY="$DIR/lean/verify_all.sh"
PYTHON="${PYTHON:-python3}"

# Report missing tools now, not after Part 1.
command -v "$PYTHON" >/dev/null || { echo "$PYTHON not found. Python 3 is required." >&2; exit 1; }
if [[ "$RUN_LEAN" -eq 1 ]]; then
  [[ -x "$LEAN_VERIFY" ]] || { echo "Not found or not executable: $LEAN_VERIFY" >&2; exit 1; }
  if ! PATH="$HOME/.elan/bin:$PATH" command -v lake >/dev/null; then
    echo "lake not found. Install elan (https://github.com/leanprover/elan)," >&2
    echo "or run only the Python checks: ./verify_all.sh --python-only" >&2
    exit 1
  fi
fi

PYTHON_RESULT="not run"
LEAN_RESULT="not run"

if [[ "$RUN_PYTHON" -eq 1 ]]; then
  echo "=== Part 1: Python checks"
  # With PYTHONOPTIMIZE set, Python would skip the assert statements that do the checking.
  unset PYTHONOPTIMIZE
  OUT="$(mktemp -d)"
  trap 'rm -rf "$OUT"' EXIT
  if ! "$PYTHON" -B -c 'import mpmath, numpy' 2>/dev/null; then
    echo "  numpy or mpmath is missing. Installing both into a temporary environment."
    if ! { "$PYTHON" -m venv "$OUT/venv" && "$OUT/venv/bin/python" -m pip install --quiet --disable-pip-version-check numpy mpmath; }; then
      echo "Could not install them. Install numpy and mpmath yourself and run this script again." >&2
      exit 1
    fi
    PYTHON="$OUT/venv/bin/python"
  fi
  SCRIPTS=(
    verify_first_moment_and_harvest
    verify_two_1d_engines
    verify_unified_landscape_and_breakdown
    verify_v3_phase_transition
    verify_v4_corridor
    verify_p_half_ball
  )
  PIDS=()
  for s in "${SCRIPTS[@]}"; do
    "$PYTHON" -B -W error "$DIR/scripts/$s.py" >"$OUT/$s.log" 2>&1 &
    PIDS+=("$!")
  done
  FAILED=0
  for i in "${!SCRIPTS[@]}"; do
    s="${SCRIPTS[$i]}"
    if wait "${PIDS[$i]}"; then
      echo "  PASS: $s.py"
    else
      echo "  FAIL: $s.py"
      cat "$OUT/$s.log"
      FAILED=1
    fi
  done
  if [[ "$FAILED" -ne 0 ]]; then
    echo "PYTHON CHECKS FAILED" >&2
    exit 1
  fi
  PYTHON_RESULT="PASS (6 of 6 scripts, $((SECONDS / 60))m $((SECONDS % 60))s)"
fi

if [[ "$RUN_LEAN" -eq 1 ]]; then
  echo
  echo "=== Part 2: Lean proof"
  LEAN_START=$SECONDS
  # The expansion below also works for an empty list in bash 3.2 under `set -u`.
  "$LEAN_VERIFY" ${LEAN_ARGS[@]+"${LEAN_ARGS[@]}"} || {
    echo "LEAN VERIFICATION FAILED" >&2
    exit 1
  }
  LEAN_RESULT="PASS (5 of 5 gates, $(((SECONDS - LEAN_START) / 60))m $(((SECONDS - LEAN_START) % 60))s)"
fi

echo
echo "Result"
echo "  Python checks: $PYTHON_RESULT"
echo "  Lean proof:    $LEAN_RESULT"
if [[ "$RUN_PYTHON" -eq 1 && "$RUN_LEAN" -eq 1 ]]; then
  echo "EVERYTHING PASSED."
else
  echo "The requested part passed."
fi
