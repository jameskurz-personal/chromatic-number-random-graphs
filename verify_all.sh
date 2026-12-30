#!/usr/bin/env bash
# verify_all.sh: deterministic Python/interval verification and optional Lean 4.37.0 build for Paper I.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --lean-fast | --lean-only] [Lean options]

Part 1  Deterministic Python 3 checks and outward-rounded interval-arithmetic
        certificates covering Paper I (6 scripts in scripts/ + verify/verify_v6_intervals.py),
        executed under `python3 -B -W error`.
Part 2  Lean 4.37.0 verification:
          default       Runs Part 1, and if `lake` is installed also runs the fast
                        Lean 4 analytic-core build, kernel replay, and axiom audit.
          --lean-fast   Builds, replays, and checks named axioms for the six fast
                        `ChiGnp` analytic targets.
          --lean-only   Runs the full five-gate Lean 4.37.0 audit across all modules
                        (including all 86 PalomarChallenge theorems and KernelCompare).

  --python-only   Run Part 1 only (all 7 Paper I Python and interval checks).
  --lean-fast     Run fast Lean 4 verification of `ChiGnp` analytic modules only.
  --lean-only     Run the complete 5-gate Lean 4 verification only (`lean/verify_all.sh`).
  --help          Show this text.

Options for full Lean audit (--lean-only):
  --keep-build    Build incrementally, for example after an interrupted run.
  --skip-build    Repeat the audit on an existing build, compiling nothing.
  --jobs N        Limit the number of Lean threads.

Part 1 needs Python 3 (`numpy` and `mpmath==1.3.0` are installed into a temporary
venv if absent). Part 2 needs git and elan (https://github.com/leanprover/elan).
EOF
}

RUN_PYTHON=1
RUN_LEAN=1
LEAN_FAST=1
LEAN_REQUIRED=0
LEAN_ARGS=()
MODE=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only|--lean-fast|--lean-only)
      [[ -z "$MODE" || "$MODE" == "$1" ]] || { echo "Choose one verification mode" >&2; exit 2; }
      MODE="$1" ;;
  esac
  case "$1" in
    --python-only) RUN_LEAN=0; LEAN_FAST=0 ;;
    --lean-fast) RUN_PYTHON=0; RUN_LEAN=1; LEAN_FAST=1; LEAN_REQUIRED=1 ;;
    --lean-only) RUN_PYTHON=0; RUN_LEAN=1; LEAN_FAST=0; LEAN_REQUIRED=1 ;;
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
if [[ "${#LEAN_ARGS[@]}" -gt 0 && ( "$RUN_LEAN" -eq 0 || "$LEAN_FAST" -eq 1 ) ]]; then
  echo "Build options (--skip-build, --keep-build, --jobs) require --lean-only" >&2
  exit 2
fi

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_VERIFY="$DIR/lean/verify_all.sh"
PYTHON="${PYTHON:-python3}"

command -v "$PYTHON" >/dev/null || { echo "$PYTHON not found. Python 3 is required." >&2; exit 1; }

HAVE_LAKE=0
if PATH="$HOME/.elan/bin:$PATH" command -v lake >/dev/null 2>&1; then
  HAVE_LAKE=1
fi

if [[ "$RUN_LEAN" -eq 1 && "$HAVE_LAKE" -eq 0 ]]; then
  if [[ "$LEAN_REQUIRED" -eq 1 ]]; then
    echo "lake not found. Install elan (https://github.com/leanprover/elan)," >&2
    echo "or run only the Python checks: ./verify_all.sh --python-only" >&2
    exit 1
  else
    echo "Note: lake not found in PATH or ~/.elan/bin; skipping optional Lean build."
    RUN_LEAN=0
  fi
fi

PYTHON_RESULT="not run"
LEAN_RESULT="not run"

if [[ "$RUN_PYTHON" -eq 1 ]]; then
  echo "=== Part 1: Paper I Python & outward-rounded interval-arithmetic checks"
  unset PYTHONOPTIMIZE
  OUT="$(mktemp -d)"
  trap 'rm -rf "$OUT"' EXIT
  if ! "$PYTHON" -B -c 'import mpmath, numpy, sys; sys.exit(mpmath.__version__ != "1.3.0")' 2>/dev/null; then
    echo "  Installing numpy and mpmath 1.3.0 in a temporary environment."
    if ! { "$PYTHON" -m venv "$OUT/venv" && "$OUT/venv/bin/python" -m pip install --quiet --disable-pip-version-check numpy mpmath==1.3.0; }; then
      echo "Install numpy and mpmath==1.3.0 and retry." >&2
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
  PY_JOBS="${PYTHON_JOBS:-2}"
  IV_WORKERS_VAL="${IV_WORKERS:-1}"
  FAILED=0
  RUNNING=0
  PIDS=()
  NAMES=()
  for s in "${SCRIPTS[@]}"; do
    bname="$(basename "$s" .py)"
    OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}" \
    OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-1}" \
    MKL_NUM_THREADS="${MKL_NUM_THREADS:-1}" \
    IV_WORKERS="$IV_WORKERS_VAL" \
      "$PYTHON" -B -W error "$DIR/$s" >"$OUT/$bname.out" 2>"$OUT/$bname.err" &
    PIDS+=("$!")
    NAMES+=("$s")
    RUNNING=$((RUNNING + 1))
    if [[ "$PY_JOBS" -gt 0 && "$RUNNING" -ge "$PY_JOBS" ]]; then
      if wait "${PIDS[0]}"; then
        echo "  PASS: ${NAMES[0]}"
      else
        echo "  FAIL: ${NAMES[0]}"
        cat "$OUT/$(basename "${NAMES[0]}" .py).out" "$OUT/$(basename "${NAMES[0]}" .py).err"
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
      cat "$OUT/$(basename "${NAMES[$i]}" .py).out" "$OUT/$(basename "${NAMES[$i]}" .py).err"
      FAILED=1
    fi
  done

  if [[ "$FAILED" -ne 0 ]]; then
    echo "PYTHON CHECKS FAILED" >&2
    exit 1
  fi
  PYTHON_RESULT="PASS (${#SCRIPTS[@]} of ${#SCRIPTS[@]} scripts, $((SECONDS / 60))m $((SECONDS % 60))s)"
fi

if [[ "$RUN_LEAN" -eq 1 && "$LEAN_FAST" -eq 1 ]]; then
  echo
  echo "=== Part 2 (Fast): Lean 4.37.0 analytic-core build, replay & axiom audit"
  LEAN_START=$SECONDS
  export PATH="$HOME/.elan/bin:$PATH"
  (
    cd "$DIR/lean"
    tmp="$(mktemp -d)"
    trap 'rm -rf "$tmp"' EXIT
    if [[ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]]; then
      lake exe cache get
    fi
    targets=(ChiGnp.PhaseDiagramAllP ChiGnp.Audit ChiGnp.V62AllPBounds ChiGnp.V62Audit ChiGnp.V7BoundaryBounds ChiGnp.V7Audit)
    lake build --wfail "${targets[@]}"
    lake env leanchecker -v "${targets[@]}" 2>&1 | tee "$tmp/replay"
    for target in "${targets[@]}"; do
      grep -Fxq "replaying $target" "$tmp/replay" || { echo "Missing replay of $target" >&2; exit 1; }
    done
    for file in ChiGnp/Audit.lean ChiGnp/V62Audit.lean ChiGnp/V7Audit.lean; do
      lake env lean "$file" | tee -a "$tmp/answers"
    done
    "$PYTHON" -I - "$tmp/answers" <<'PYTHON'
import pathlib, re, sys
want = set()
prefix_map = {
    "ChiGnp/Audit.lean": "",
    "ChiGnp/V62Audit.lean": "ChiGnp.V62AllPBounds.",
    "ChiGnp/V7Audit.lean": "ChiGnp.V7BoundaryBounds.",
}
for f, pref in prefix_map.items():
    for n in re.findall(r"^#print axioms (\S+)", pathlib.Path(f).read_text(), re.M):
        want.add(n if "." in n else pref + n)
got = set()
for name, deps in re.findall(r"'(\S+)'\s+depends\s+on\s+axioms:\s*\[([^\]]*)\]", pathlib.Path(sys.argv[1]).read_text()):
    if set(map(str.strip, deps.split(","))) - {"propext", "Classical.choice", "Quot.sound"}:
        sys.exit("Unexpected axiom for " + name)
    got.add(name)
if len(want) != 88 or got != want:
    sys.exit(f"Fast audit requires 88 matching reports (got {len(got)}/{len(want)})")
PYTHON
  )
  LEAN_RESULT="PASS (fast Lean 4.37.0 analytic-core build, replay & 88-theorem axiom audit, $(((SECONDS - LEAN_START) / 60))m $(((SECONDS - LEAN_START) % 60))s)"
elif [[ "$RUN_LEAN" -eq 1 ]]; then
  echo
  echo "=== Part 2: Full Lean 4.37.0 five-gate proof audit"
  [[ -x "$LEAN_VERIFY" ]] || { echo "Not found or not executable: $LEAN_VERIFY" >&2; exit 1; }
  LEAN_START=$SECONDS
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
