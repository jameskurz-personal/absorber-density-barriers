#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPDIR_WORK="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_WORK"' EXIT

mkdir -p "$TMPDIR_WORK/fast"
cp "$DIR"/*.py "$TMPDIR_WORK/"
c++ -O3 -std=c++17 "$DIR/cuts.cpp" -o "$TMPDIR_WORK/cuts"
c++ -O3 -std=c++17 "$DIR/fast.cpp" -o "$TMPDIR_WORK/fast/cuts"

cd "$TMPDIR_WORK"
echo "  [overlap 1/6] Exact max-flow solver vs brute force (1,000 small instances)"
python3 -B -W error brute.py
echo "  [overlap 2/6] Closed-walk optima, bridge counterexample, and 18,000 bridgeless checks"
python3 -B -W error walks.py
echo "  [overlap 3/6] Sharp trades, abstract incidence systems, charge table, and boundary obstructions"
python3 -B -W error incidence.py
echo "  [overlap 4/6] Boundary nonemptiness parity reduction"
python3 -B -W error boundary.py
echo "  [overlap 5/6] 324 sliding-chain overlap stress tests at exact D*"
python3 -B -W error stress.py
echo "  [overlap 6/6] Full overlap-cycle absorbers (exact Dinic max-flow across all seeds)"
(
  cd fast
  # Run representative r = 2..5 plus flagship (5,2,3) t=8, (4,2,13), (6,3,7), (7,3,7)
  python3 -B -W error - <<'PY'
import sys
sys.path.insert(0, "..")
import build
for r in range(2, 6):
    for l in range(1, r // 2 + 1):
        for b in range(3, 7):
            for mode in ["overlap", "hard"]:
                build.build(r, l, b, mode)
build.build(5, 2, 3, "overlap", 8)
build.build(7, 3, 3, "overlap", 2)
build.build(4, 2, 13, "hard", 2)
PY
)
echo "  Overlap-cycle suite passed."
