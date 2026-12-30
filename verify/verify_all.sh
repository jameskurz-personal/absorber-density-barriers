#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

echo "=== Running Absorber Density Barriers v2.0 Deterministic Verification Suite ==="

echo "[1/10] Core clique structural & witness gates (verify_dkp_core.py)"
python3 -B -W error verify_dkp_core.py

echo "[2/10] q = 4, 5 exhaustive local link & replacement checks (verify_q4_q5_local.py)"
python3 -B -W error verify_q4_q5_local.py

echo "[3/10] q = 4, 5 multiset trade induction stress tests (verify_q4_q5_trades.py)"
python3 -B -W error verify_q4_q5_trades.py

echo "[4/10] All-q F_p-rank, q = 6 compatibility & upper-bound checks (verify_all_q_rank_and_upper.py)"
python3 -B -W error verify_all_q_rank_and_upper.py

echo "[5/10] All-q mixed-trade gap witnesses & linear strip transformers (verify_mixed_and_strips.py)"
python3 -B -W error verify_mixed_and_strips.py

echo "[6/10] Exact graph cycle barriers & complete bipartite K_{2,t} switches (verify_cycles_and_bipartite.py)"
python3 -B -W error verify_cycles_and_bipartite.py

echo "[7/10] Hypergraph polynomial suspensions, simplex chains & 4-colour holonomy cover (verify_hypergraph_and_simplex.py)"
python3 -B -W error verify_hypergraph_and_simplex.py

echo "[8/10] Rooted degeneracy hinges, 3-spoke cone lifts & discharging (verify_degeneracy_and_129_20.py)"
python3 -B -W error verify_degeneracy_and_129_20.py

echo "[9/10] Pendant edges, loose cycles, K_{s,s} < s, K_5^(3) & K_4^(3) >= 1087/164 (verify_pendant_bipartite_and_barriers.py)"
python3 -B -W error verify_pendant_bipartite_and_barriers.py

echo "[10/10] Exact r-uniform overlap-cycle walks, trades, boundary separation & Dinic max-flow suite"
bash overlap_cycles/run_overlap_cycles.sh

echo "=== ALL 10 DETERMINISTIC VERIFICATION SUITES PASSED ==="
