module

public import DKPAbsorberBarrier.Basic
public import DKPAbsorberBarrier.TriangleBarrier
public import DKPAbsorberBarrier.UniversalBarrier
public import DKPAbsorberBarrier.ConnectivityAndSplitGrid
public import DKPAbsorberBarrier.MasterReduction
public import DKPAbsorberBarrier.MultisetTradeBase
public import DKPAbsorberBarrier.MultisetTradeQ4
public import DKPAbsorberBarrier.MultisetTradeQ5
public import DKPAbsorberBarrier.MultisetTradeQ5Close
public import DKPAbsorberBarrier.RankAndUpperBound
public import DKPAbsorberBarrier.DAbsEndToEnd
public import DKPAbsorberBarrier.IntegralDecomp
public import DKPAbsorberBarrier.InitialAbsorber
public import DKPAbsorberBarrier.UpperBase
public import DKPAbsorberBarrier.CylinderQ3
public import DKPAbsorberBarrier.StarTransformer
public import DKPAbsorberBarrier.AntiCliqueGe4
public import DKPAbsorberBarrier.UpperBoundAllQ
public import DKPAbsorberBarrier.TradeTrailsAndRank
public import DKPAbsorberBarrier.ResidualDischargingQGe7
public import DKPAbsorberBarrier.ResidualQ6
public import DKPAbsorberBarrier.BlockCutsQ6
public import DKPAbsorberBarrier.MixedTradeWitnesses
public import DKPAbsorberBarrier.DAbsAllQ
public import DKPAbsorberBarrier.MixedExactGap
public import DKPAbsorberBarrier.CycleDensityBarrier
public import DKPAbsorberBarrier.EvenBipartiteBarrier
public import DKPAbsorberBarrier.PendantEdgeDichotomy
public import DKPAbsorberBarrier.LinearStripAbsorber
public import DKPAbsorberBarrier.SimplexHypergraphBarrier

/-!
# Root Library: Complete Unconditional Resolution of DKP Conjecture 11.3 & v2 Extensions

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Imports all thirty zero-`sorry` Lean 4.37.0 modules establishing:
1. Complete unconditional resolution of DKP Conjecture 11.3 (`∀ q ≥ 3, d_abs(K_q) = q`) with strict
   non-attainment (`Admissible q r → q < r`);
2. Universal exact mixed-trade gap (`∀ q ≥ 4`, `b > 0 → 2qv + q^2 ≤ 2e + 7q`, universal purity of
   sharp extremizers for all `q ≥ 4`, and explicit sharpness witnesses for every `q ≥ 4`);
3. Exact cycle absorber density threshold `∀ ℓ ≥ 3, d_abs(C_ℓ) = ℓ / (ℓ - 2)` with strict
   non-attainment;
4. Exact complete bipartite absorber density threshold `∀ t ≥ 2, d_abs(K_{2,t}) = 2` (both even and
   odd `t`) with strict non-attainment;
5. Universal pendant-edge dichotomy `d_abs^{[r]}(F) = m_r(F)` with exact threshold attainment
   whenever `m_r(F) > 1 / (r - 1)` (including `d_abs(paw) = 2`, attained);
6. Linear-size `O_q((m + 1) / ε)` dense `K_q`-absorbers via strip star transformers and bounded-norm
   integral `K_q`-decompositions;
7. Cross-polytope hypergraph simplex boosters (`≤ 2^r - 1`), chain averaging, and holonomy
   elimination inequalities (`56/9`, `19/3`, `21/2`, `2^r - 1`, and the Holonomy Defect Theorem).
-/
