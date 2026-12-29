#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=== [1/5] Cycles and complete bipartite graphs ==="
python3 -B -W error "$DIR/verify_cycles_and_bipartite.py"

echo "=== [2/5] Mixed-trade stability gap and linear strips ==="
python3 -B -W error "$DIR/verify_mixed_and_strips.py"

echo "=== [3/5] Hypergraph cliques, suspensions, and simplex bounds ==="
python3 -B -W error "$DIR/verify_hypergraph_and_simplex.py"

echo "=== [4/5] Rooted degeneracy, 3-spoke cone lifts, and discharging ==="
python3 -B -W error "$DIR/verify_degeneracy_and_129_20.py"

echo "=== [5/5] Pendant edges, loose cycles, K_{s,s} < s, K_5^(3), and K_4^(3) LP ==="
python3 -B -W error "$DIR/verify_pendant_bipartite_and_barriers.py"

echo "=== ALL 5 DETERMINISTIC VERIFICATION SUITES PASSED ==="
