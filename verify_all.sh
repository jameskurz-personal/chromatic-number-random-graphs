#!/usr/bin/env bash
# verify_all.sh: one-command verification of the paper and its Lean proof.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --lean-only] [Lean options]

Part 1  Seven deterministic Python checks of the constants, interval-certified
        margins, and finite identities in the paper (six in scripts/ plus the
        v6.0 outward-rounded interval certificate in verify/). They take about
        one minute.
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
    "scripts/verify_first_moment_and_harvest.py"
    "scripts/verify_two_1d_engines.py"
    "scripts/verify_unified_landscape_and_breakdown.py"
    "scripts/verify_v3_phase_transition.py"
    "scripts/verify_v4_corridor.py"
    "scripts/verify_p_half_ball.py"
    "verify/verify_v6_intervals.py"
  )
  PY_JOBS="${PYTHON_JOBS:-0}"
  FAILED=0
  if [[ "$PY_JOBS" -gt 0 ]]; then
    # Bounded concurrency mode
    RUNNING=0
    PIDS=()
    NAMES=()
    for s in "${SCRIPTS[@]}"; do
      bname="$(basename "$s" .py)"
      "$PYTHON" -B -W error "$DIR/$s" >"$OUT/$bname.log" 2>&1 &
      PIDS+=("$!")
      NAMES+=("$s")
      RUNNING=$((RUNNING + 1))
      if [[ "$RUNNING" -ge "$PY_JOBS" ]]; then
        if wait "${PIDS[0]}"; then
          echo "  PASS: ${NAMES[0]}"
        else
          echo "  FAIL: ${NAMES[0]}"
          cat "$OUT/$(basename "${NAMES[0]}" .py).log"
          FAILED=1
        fi
        PIDS=("${PIDS[@]:1}")
        NAMES=("${NAMES[@]:1}")
        RUNNING=$((RUNNING - 1))
      fi
    done
    for i in "${!PIDS[@]}"; do
      if wait "${PIDS[$i]}"; then
        echo "  PASS: ${NAMES[$i]}"
      else
        echo "  FAIL: ${NAMES[$i]}"
        cat "$OUT/$(basename "${NAMES[$i]}" .py).log"
        FAILED=1
      fi
    done
  else
    PIDS=()
    for s in "${SCRIPTS[@]}"; do
      bname="$(basename "$s" .py)"
      "$PYTHON" -B -W error "$DIR/$s" >"$OUT/$bname.log" 2>&1 &
      PIDS+=("$!")
    done
    for i in "${!SCRIPTS[@]}"; do
      s="${SCRIPTS[$i]}"
      bname="$(basename "$s" .py)"
      if wait "${PIDS[$i]}"; then
        echo "  PASS: $s"
      else
        echo "  FAIL: $s"
        cat "$OUT/$bname.log"
        FAILED=1
      fi
    done
  fi
  if [[ "$FAILED" -ne 0 ]]; then
    echo "PYTHON CHECKS FAILED" >&2
    exit 1
  fi
  PYTHON_RESULT="PASS (7 of 7 scripts, $((SECONDS / 60))m $((SECONDS % 60))s)"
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
