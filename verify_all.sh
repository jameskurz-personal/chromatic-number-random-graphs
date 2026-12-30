#!/usr/bin/env bash
# verify_all.sh: one-command verification of the paper, interval certificates, and Lean 4 proofs.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --lean-fast | --lean-only] [Lean options]

Part 1  Deterministic Python checks and outward-rounded interval-arithmetic
        certificates (scripts/ + verify/, including the v6.2 all-p certificate
        and the v7.0 jammed and boundary suites).
        Takes roughly 2-3 minutes on a standard laptop.
Part 2  Lean 4.37.0 verification:
          --lean-fast   Fetches the Mathlib cache and builds, replays and
                        checks the named axioms for six ChiGnp targets.
          --lean-only   Runs the full five-gate Lean audit across all modules
                        (plan for several hours from a cold build).

  --python-only   Run Part 1 only (all Python + interval-arithmetic checks).
  --lean-fast     Run fast Lean 4 verification of ChiGnp all-p, v6.2 & v7.0 modules.
  --lean-only     Run the complete 5-gate Lean 4 verification only.
  --help          Show this text.

Options for full Part 2 (--lean-only or default):
  --keep-build    Build incrementally, for example after an interrupted run.
  --skip-build    Repeat the audit on an existing build, compiling nothing.
  --jobs N        Limit the number of threads, for example if memory is short.

Part 1 needs Python 3 (numpy and mpmath are installed into a temporary venv if
absent). Part 2 needs git and elan (https://github.com/leanprover/elan).
EOF
}

RUN_PYTHON=1
RUN_LEAN=1
LEAN_FAST=0
LEAN_ARGS=()
MODE=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only|--lean-fast|--lean-only)
      [[ -z "$MODE" || "$MODE" == "$1" ]] || { echo "Choose one verification mode" >&2; exit 2; }
      MODE="$1" ;;
  esac
  case "$1" in
    --python-only) RUN_LEAN=0 ;;
    --lean-fast) RUN_PYTHON=0; RUN_LEAN=1; LEAN_FAST=1 ;;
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
if [[ "${#LEAN_ARGS[@]}" -gt 0 && ( "$RUN_LEAN" -eq 0 || "$LEAN_FAST" -eq 1 ) ]]; then
  echo "Build options require the full Lean audit" >&2
  exit 2
fi

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_VERIFY="$DIR/lean/verify_all.sh"
PYTHON="${PYTHON:-python3}"

command -v "$PYTHON" >/dev/null || { echo "$PYTHON not found. Python 3 is required." >&2; exit 1; }
if [[ "$RUN_LEAN" -eq 1 ]]; then
  if ! PATH="$HOME/.elan/bin:$PATH" command -v lake >/dev/null; then
    echo "lake not found. Install elan (https://github.com/leanprover/elan)," >&2
    echo "or run only the Python checks: ./verify_all.sh --python-only" >&2
    exit 1
  fi
fi

PYTHON_RESULT="not run"
LEAN_RESULT="not run"

if [[ "$RUN_PYTHON" -eq 1 ]]; then
  echo "=== Part 1: Python & outward-rounded interval-arithmetic checks"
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
    "scripts/verify_v7_jammed.py"
    "scripts/verify_v7_boundaries.py"
    "verify/verify_v6_intervals.py"
    "verify/verify_v61_100d_iv.py"
    "verify/verify_v62_allp_iv.py"
    "verify/verify_v62_allp_100d_iv.py"
  )
  PY_JOBS="${PYTHON_JOBS:-2}"
  FAILED=0
  RUNNING=0
  PIDS=()
  NAMES=()
  for s in "${SCRIPTS[@]}"; do
    bname="$(basename "$s" .py)"
    IV_WORKERS=2 "$PYTHON" -B -W error "$DIR/$s" >"$OUT/$bname.out" 2>"$OUT/$bname.err" &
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

  # Byte-identical replay checks against saved JSON certificates
  for id in v61_100d v62_allp v62_allp_100d; do
    cert="verify/certificate_${id}.json"
    if cmp -s "$OUT/verify_${id}_iv.out" "$DIR/$cert"; then
      echo "  PASS: byte-identical replay of $cert"
    else
      echo "  FAIL: missing or different $cert" >&2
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
  echo "=== Part 2 (Fast): Lean 4 all-p phase diagram, v6.2 & v7.0 bounds"
  LEAN_START=$SECONDS
  export PATH="$HOME/.elan/bin:$PATH"
  (
    cd "$DIR/lean"
    tmp="$(mktemp -d)"
    trap 'rm -rf "$tmp"' EXIT
    lake exe cache get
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
  LEAN_RESULT="PASS (fast all-p + v6.2 + v7.0 build & axiom audit, $(((SECONDS - LEAN_START) / 60))m $(((SECONDS - LEAN_START) % 60))s)"
elif [[ "$RUN_LEAN" -eq 1 ]]; then
  echo
  echo "=== Part 2: Full Lean 4 proof audit"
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
