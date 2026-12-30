module

public import DKPAbsorberBarrier.Basic
public import Mathlib.Tactic

/-!
# Hypergraph Simplex Absorber Density Barrier: Cross-Polytope Upper Bound & Holonomy Elimination

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Formalizes the exact hypergraph simplex absorber density theorems for `K_{r+1}^{(r)}` (`r ≥ 2`):

1. **Part 1 (`r`-Uniform Hypergraph & `(r+1)`-Partite Simplex Framework):**
   Definitions of `r`-uniform simple edge sets, `rCliqueEdges`, `K_{r+1}^{(r)}`-decompositions,
   `K_{r+1}^{(r)}`-absorbers, rooted and ordinary `r`-density (`HasRootedRDensity`, `DensLeR`),
   compatible-margin `(r+1)`-partite leaves, `AdmissiblePartiteSimplex`, and `dAbsPartiteSimplex`.
2. **Part 2 (Exact Cross-Polytope Parity Trade `K_{2,...,2}^{(r)}` for All `r ≥ 2`):**
   Explicit `(r+1)`-partite parity trade on `Fin (r + 1) × Fin 2` with `(r+1) * 2^r` ridges and
   exact rooted & ordinary `r`-density `≤ 2^r - 1` (proved by elementary `ℕ` counting with
   zero external design machinery), plus automatic orthogonality of every opposite pair.
3. **Part 3 (Cross-Polytope Chain Averaging + Compatible-Margin Integral Lifting):**
   - `cross_polytope_chain_density`: `m`-step cross-polytope hinge between two partite blocks sharing
     an `r`-edge `f` achieves BOTH rooted and ordinary `r`-density `≤ (2^r - 1) + 2(r+1)(2^r - 1)/m`.
   - `compatible_margin_integral_lift`: Elementary inclusion-exclusion integral lift
     `W = ∑_{S ⊊ Fin (r+1)} (-1)^{r - |S|} E_S f_S` with `ℓ¹` norm `≤ (2^{r+1} - 1) |L|`
     (no external partite design existence theorem needed).
   - `admissiblePartiteSimplex_add_eps` and `dAbsPartiteSimplex_le`: Unconditional upper bound
     `dAbsPartiteSimplex r ≤ 2^r - 1` for EVERY `r ≥ 2`.
4. **Part 4 (Exact Holonomy Elimination Inequalities & Doubling Strictness):**
   - `holonomy_elimination_56_9`: Exact 3-line elimination `9 * N * e ≥ 14 * N * P̃ - 48` and
     `9 * e ≥ 56 * v - 188` (`d_abs(K_4^(3)) > 56/9`).
   - `holonomy_elimination_19_3`: 4-sheet cover elimination `3 * e ≥ 19 * v - 64`
     (`d_abs(K_4^(3)) > 19/3`).
   - `holonomy_defect_theorem`: `e ≥ 7 * v - 24 - ∑_w max(0, 7 + χ_w - 3 * o_w)` and
     holonomy-free exact theorem `e ≥ 7 * v - 24` (`d_abs = 7` hook).
   - `simplex_r4_elimination_21_2`: Link-sum recurrence `2 * e ≥ 21 * v - 95` (`d_abs(K_5^(4)) > 21/2`).
   - `partite_simplex_inductive_step`: Oba's balanced LBT recurrence
     `e ≥ (2^r - 1) * v - (r + 1) * (2^r - 2)` and strict doubling surplus `(r + 1) * (2^r - r) > 0`.
   - `simplex_doubling_strict_surplus`: General affine-trade-to-strict-absorber doubling hook.
-/

@[expose] public section

namespace DKPAbsorberBarrier.SimplexHypergraphBarrier

open Finset

/-! ### Part 1: `r`-Uniform Hypergraphs, Simplex Absorbers, and `r`-Density -/

section HypergraphDefs

variable {V : Type*} [DecidableEq V]

/-- Every edge of `E` is an `r`-subset of `V`. -/
def IsRUniformEdgeSet (r : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = r

/-- All `r`-element subsets (ridges/faces) of a vertex set `Q`. -/
def rCliqueEdges (r : ℕ) (Q : Finset V) : Finset (Finset V) :=
  Q.powersetCard r

/-- Vertices appearing in at least one `r`-edge of `E`. -/
def vertsOfR (E : Finset (Finset V)) : Finset V :=
  E.biUnion id

/-- A `K_{r+1}^{(r)}`-decomposition of an `r`-uniform edge set `E` is a collection `B` of
`(r+1)`-subsets whose `r`-shadows partition `E`. -/
def IsKrPlus1Decomp (r : ℕ) (E : Finset (Finset V)) (B : Finset (Finset V)) : Prop :=
  (∀ Q ∈ B, Q.card = r + 1) ∧
  B.biUnion (rCliqueEdges r) = E ∧
  ∀ Q₁ ∈ B, ∀ Q₂ ∈ B, Q₁ ≠ Q₂ → Disjoint (rCliqueEdges r Q₁) (rCliqueEdges r Q₂)

/-- A `K_{r+1}^{(r)}`-absorber `E_A` for a leave `E_L` on prescribed roots `V_L`. -/
def IsKrPlus1Absorber (r : ℕ) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset V)) : Prop :=
  IsRUniformEdgeSet r E_L ∧
  IsRUniformEdgeSet r E_A ∧
  vertsOfR E_L ⊆ V_L ∧
  (∀ e ∈ E_A, ¬ e ⊆ V_L) ∧
  Disjoint E_L E_A ∧
  IsKrPlus1Decomp r E_A B₁ ∧
  IsKrPlus1Decomp r (E_A ∪ E_L) B₂

/-- Rational rooted & ordinary `r`-density bound `m_r(E, R) ≤ num / den` (`den > 0`):
- Rooted: `den * |H| ≤ num * |V(H) \ R|` for all `H ⊆ E`;
- Ordinary: `den * (|H| - 1) ≤ num * (|V(H)| - r)` for all `H ⊆ E` with `r ≤ |V(H)|` and `1 ≤ |H|`. -/
def HasRootedRDensity (r : ℕ) (E : Finset (Finset V)) (R : Finset V) (num den : ℕ) : Prop :=
  (∀ H ⊆ E, den * H.card ≤ num * (vertsOfR H \ R).card) ∧
  (∀ H ⊆ E, r ≤ (vertsOfR H).card → 1 ≤ H.card →
    den * (H.card - 1) ≤ num * ((vertsOfR H).card - r))

/-- Real `r`-density bound `m_r(E, R) ≤ D` (both rooted and ordinary tests, for `|V(H)| ≥ r + 1`
in the ordinary test, matching the `|W| > r` convention with `|W| = r` automatic for simple `r`-graphs). -/
def DensLeR (r : ℕ) (E : Finset (Finset V)) (R : Finset V) (D : ℝ) : Prop :=
  (∀ H ⊆ E, (vertsOfR H \ R).Nonempty →
    (H.card : ℝ) / ((vertsOfR H \ R).card : ℝ) ≤ D) ∧
  (∀ H ⊆ E, r + 1 ≤ (vertsOfR H).card →
    ((H.card : ℝ) - 1) / (((vertsOfR H).card : ℝ) - (r : ℝ)) ≤ D)

lemma mem_vertsOfR_iff {E : Finset (Finset V)} {v : V} :
    v ∈ vertsOfR E ↔ ∃ e ∈ E, v ∈ e := by
  simp [vertsOfR]

lemma vertsOfR_mono {E₁ E₂ : Finset (Finset V)} (h : E₁ ⊆ E₂) :
    vertsOfR E₁ ⊆ vertsOfR E₂ := fun v hv => by
  rcases mem_vertsOfR_iff.mp hv with ⟨e, he, hve⟩
  exact mem_vertsOfR_iff.mpr ⟨e, h he, hve⟩

lemma vertsOfR_union (E₁ E₂ : Finset (Finset V)) :
    vertsOfR (E₁ ∪ E₂) = vertsOfR E₁ ∪ vertsOfR E₂ := by
  simp [vertsOfR, Finset.union_biUnion]

lemma vertsOfR_empty : vertsOfR (∅ : Finset (Finset V)) = ∅ := by
  simp [vertsOfR]

lemma hasRootedRDensity_imp_densLeR {r num den : ℕ} {E : Finset (Finset V)} {R : Finset V}
    {D : ℝ} (hden : 0 < den) (h : HasRootedRDensity r E R num den)
    (hD : (num : ℝ) / (den : ℝ) ≤ D) : DensLeR r E R D := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hnum_le : (num : ℝ) ≤ D * (den : ℝ) := (div_le_iff₀ hdenR).mp hD
  constructor
  · intro H hH hne
    have hpos : (0 : ℝ) < ((vertsOfR H \ R).card : ℝ) := by exact_mod_cast hne.card_pos
    have h1 : (den : ℝ) * (H.card : ℝ) ≤ (num : ℝ) * ((vertsOfR H \ R).card : ℝ) := by
      exact_mod_cast h.1 H hH
    rw [div_le_iff₀ hpos]
    have h2 : (den : ℝ) * (H.card : ℝ) ≤ D * (den : ℝ) * ((vertsOfR H \ R).card : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right hnum_le (le_of_lt hpos))
    nlinarith
  · intro H hH hv
    have hpos : (0 : ℝ) < ((vertsOfR H).card : ℝ) - (r : ℝ) := by
      have : (r : ℝ) + 1 ≤ ((vertsOfR H).card : ℝ) := by exact_mod_cast hv
      linarith
    by_cases hH0 : H.card = 0
    · rw [hH0, Nat.cast_zero, div_le_iff₀ hpos]
      have hD0 : 0 ≤ D := le_trans (by positivity) hD
      nlinarith
    · have hH1 : 1 ≤ H.card := Nat.pos_of_ne_zero hH0
      have h1_nat := h.2 H hH (by omega) hH1
      have h1 : (den : ℝ) * ((H.card : ℝ) - 1) ≤ (num : ℝ) * (((vertsOfR H).card : ℝ) - (r : ℝ)) := by
        have hc : ((den * (H.card - 1) : ℕ) : ℝ) ≤ ((num * ((vertsOfR H).card - r) : ℕ) : ℝ) := by
          exact_mod_cast h1_nat
        push_cast at hc
        rw [Nat.cast_sub hH1, Nat.cast_sub (by omega : r ≤ (vertsOfR H).card)] at hc
        simpa using hc
      rw [div_le_iff₀ hpos]
      have h2 : (den : ℝ) * ((H.card : ℝ) - 1) ≤ D * (den : ℝ) * (((vertsOfR H).card : ℝ) - (r : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_right hnum_le (le_of_lt hpos))
      nlinarith

/-- Concatenation lemma for `HasRootedRDensity` (`r`-uniform generalization of the graph concatenation lemma):
if `E₁` satisfies `HasRootedRDensity r E₁ R num den` and `E₂` satisfies
`HasRootedRDensity r E₂ (R ∪ vertsOfR E₁) num den` (with `E₁, E₂` disjoint and `r`-uniform),
then `E₁ ∪ E₂` satisfies `HasRootedRDensity r (E₁ ∪ E₂) R num den`! -/
lemma hasRootedRDensity_union_layer {r num den : ℕ} {E₁ E₂ : Finset (Finset V)} {R : Finset V}
    (hU1 : IsRUniformEdgeSet r E₁) (_hU2 : IsRUniformEdgeSet r E₂)
    (hDisj : Disjoint E₁ E₂)
    (h1 : HasRootedRDensity r E₁ R num den)
    (h2 : HasRootedRDensity r E₂ (R ∪ vertsOfR E₁) num den) :
    HasRootedRDensity r (E₁ ∪ E₂) R num den := by
  classical
  constructor
  · intro H hH
    let H₁ := H ∩ E₁
    let H₂ := H ∩ E₂
    have hHsplit : H = H₁ ∪ H₂ := by
      ext e; simp only [H₁, H₂, Finset.mem_union, Finset.mem_inter]
      exact ⟨fun he => (Finset.mem_union.mp (hH he)).elim (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩),
        fun h => h.elim (·.1) (·.1)⟩
    have hHdisj : Disjoint H₁ H₂ := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisj
    have hcardH : H.card = H₁.card + H₂.card := by rw [hHsplit, Finset.card_union_of_disjoint hHdisj]
    have hb1 := h1.1 H₁ Finset.inter_subset_right
    have hb2 := h2.1 H₂ Finset.inter_subset_right
    have hVdisj : Disjoint (vertsOfR H₁ \ R) (vertsOfR H₂ \ (R ∪ vertsOfR E₁)) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have hvE1 : v ∈ vertsOfR E₁ := vertsOfR_mono Finset.inter_subset_right (Finset.mem_sdiff.mp hv1).1
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_union_right _ hvE1)
    have hVsub : (vertsOfR H₁ \ R) ∪ (vertsOfR H₂ \ (R ∪ vertsOfR E₁)) ⊆ vertsOfR H \ R := by
      intro v hv; rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_sdiff.mp hv1 with ⟨hvH1, hvR⟩
        exact Finset.mem_sdiff.mpr ⟨vertsOfR_mono Finset.inter_subset_left hvH1, hvR⟩
      · rcases Finset.mem_sdiff.mp hv2 with ⟨hvH2, hvRE⟩
        exact Finset.mem_sdiff.mpr ⟨vertsOfR_mono Finset.inter_subset_left hvH2,
          fun hR => hvRE (Finset.mem_union_left _ hR)⟩
    have hVle : (vertsOfR H₁ \ R).card + (vertsOfR H₂ \ (R ∪ vertsOfR E₁)).card ≤ (vertsOfR H \ R).card := by
      rw [← Finset.card_union_of_disjoint hVdisj]; exact Finset.card_le_card hVsub
    rw [hcardH, mul_add]
    calc den * H₁.card + den * H₂.card
        ≤ num * (vertsOfR H₁ \ R).card + num * (vertsOfR H₂ \ (R ∪ vertsOfR E₁)).card := Nat.add_le_add hb1 hb2
      _ = num * ((vertsOfR H₁ \ R).card + (vertsOfR H₂ \ (R ∪ vertsOfR E₁)).card) := (mul_add _ _ _).symm
      _ ≤ num * (vertsOfR H \ R).card := Nat.mul_le_mul_left num hVle
  · intro H hH hv hH1
    let H₁ := H ∩ E₁
    let H₂ := H ∩ E₂
    have hHsplit : H = H₁ ∪ H₂ := by
      ext e; simp only [H₁, H₂, Finset.mem_union, Finset.mem_inter]
      exact ⟨fun he => (Finset.mem_union.mp (hH he)).elim (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩),
        fun h => h.elim (·.1) (·.1)⟩
    have hHdisj : Disjoint H₁ H₂ := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisj
    have hcardH : H.card = H₁.card + H₂.card := by rw [hHsplit, Finset.card_union_of_disjoint hHdisj]
    by_cases hH1_empty : H₁ = ∅
    · have hH_eq : H = H₂ := by rw [hHsplit, hH1_empty, Finset.empty_union]
      rw [hH_eq] at hv hH1 ⊢
      exact h2.2 H₂ Finset.inter_subset_right hv hH1
    · obtain ⟨e₁, he₁⟩ := Finset.ne_empty_iff_nonempty.mp hH1_empty
      have hH1_pos : 1 ≤ H₁.card := Finset.card_pos.mpr ⟨e₁, he₁⟩
      have hVH1_ge : r ≤ (vertsOfR H₁).card := by
        have hsub : e₁ ⊆ vertsOfR H₁ := fun v hv => mem_vertsOfR_iff.mpr ⟨e₁, he₁, hv⟩
        have hce : e₁.card = r := hU1 e₁ (Finset.mem_inter.mp he₁).2
        rw [← hce]; exact Finset.card_le_card hsub
      have hb1 := h1.2 H₁ Finset.inter_subset_right hVH1_ge hH1_pos
      have hb2 := h2.1 H₂ Finset.inter_subset_right
      have hVdisj : Disjoint (vertsOfR H₁) (vertsOfR H₂ \ (R ∪ vertsOfR E₁)) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        exact (Finset.mem_sdiff.mp hv2).2
          (Finset.mem_union_right _ (vertsOfR_mono Finset.inter_subset_right hv1))
      have hVsub : vertsOfR H₁ ∪ (vertsOfR H₂ \ (R ∪ vertsOfR E₁)) ⊆ vertsOfR H := by
        intro v hv; rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact vertsOfR_mono Finset.inter_subset_left hv1
        · exact vertsOfR_mono Finset.inter_subset_left (Finset.mem_sdiff.mp hv2).1
      have hVle : (vertsOfR H₁).card + (vertsOfR H₂ \ (R ∪ vertsOfR E₁)).card ≤ (vertsOfR H).card := by
        rw [← Finset.card_union_of_disjoint hVdisj]; exact Finset.card_le_card hVsub
      have hsub1 : H.card - 1 = (H₁.card - 1) + H₂.card := by omega
      have hVsub_r : ((vertsOfR H₁).card - r) + (vertsOfR H₂ \ (R ∪ vertsOfR E₁)).card ≤
          (vertsOfR H).card - r := by omega
      rw [hsub1, mul_add]
      calc den * (H₁.card - 1) + den * H₂.card
          ≤ num * ((vertsOfR H₁).card - r) + num * (vertsOfR H₂ \ (R ∪ vertsOfR E₁)).card :=
            Nat.add_le_add hb1 hb2
        _ = num * (((vertsOfR H₁).card - r) + (vertsOfR H₂ \ (R ∪ vertsOfR E₁)).card) := (mul_add _ _ _).symm
        _ ≤ num * ((vertsOfR H).card - r) := Nat.mul_le_mul_left num hVsub_r

end HypergraphDefs

/-! ### Part 2: Exact Cross-Polytope Parity Trade `K_{2,...,2}^{(r)}` (`∀ r ≥ 2`) -/

section CrossPolytope

/-- Vertex type of the `(r+1)`-partite cross-polytope `K_{2,...,2}^{(r)}`: color `i : Fin (r + 1)`
and bit `b : Fin 2`. -/
abbrev CrossVert (r : ℕ) := Fin (r + 1) × Fin 2

/-- The `(r+1)`-vertex transversal clique specified by bit assignment `f : Fin (r + 1) → Fin 2`. -/
def crossClique {r : ℕ} (f : Fin (r + 1) → Fin 2) : Finset (CrossVert r) :=
  Finset.univ.image (fun i : Fin (r + 1) => (i, f i))

/-- Parity `∈ {0, 1}` of a bit assignment `f : Fin (r + 1) → Fin 2`. -/
def bitParity {r : ℕ} (f : Fin (r + 1) → Fin 2) : Fin 2 :=
  ⟨(∑ i : Fin (r + 1), (f i).1) % 2, Nat.mod_lt _ (by decide)⟩

/-- Flip the bit at coordinate `m : Fin (r + 1)`. -/
def flipCoord {r : ℕ} (m : Fin (r + 1)) (f : Fin (r + 1) → Fin 2) : Fin (r + 1) → Fin 2 :=
  fun i => if i = m then ⟨1 - (f i).1, by omega⟩ else f i

lemma flipCoord_invol {r : ℕ} (m : Fin (r + 1)) (f : Fin (r + 1) → Fin 2) :
    flipCoord m (flipCoord m f) = f := by
  funext i; unfold flipCoord
  split_ifs with h
  · apply Fin.ext; dsimp only; have := (f i).2; omega
  · rfl

lemma flipCoord_parity_ne {r : ℕ} (m : Fin (r + 1)) (f : Fin (r + 1) → Fin 2) :
    bitParity (flipCoord m f) ≠ bitParity f := by
  intro hEq
  have hv := congrArg Fin.val hEq
  dsimp [bitParity] at hv
  have hsplit1 := (Finset.add_sum_erase Finset.univ (fun i => (flipCoord m f i).1) (Finset.mem_univ m)).symm
  have hsplit2 := (Finset.add_sum_erase Finset.univ (fun i => (f i).1) (Finset.mem_univ m)).symm
  have hrest : ∑ i ∈ Finset.univ.erase m, (flipCoord m f i).1 = ∑ i ∈ Finset.univ.erase m, (f i).1 :=
    Finset.sum_congr rfl fun i hi => by simp [flipCoord, (Finset.mem_erase.mp hi).1]
  rw [hsplit1, hsplit2, hrest] at hv
  have hm_flip : (flipCoord m f m).1 = 1 - (f m).1 := by simp [flipCoord]
  rw [hm_flip] at hv
  have hfm : (f m).1 = 0 ∨ (f m).1 = 1 := by have := (f m).2; omega
  rcases hfm with h | h <;> rw [h] at hv <;> omega

lemma crossClique_card {r : ℕ} (f : Fin (r + 1) → Fin 2) : (crossClique f).card = r + 1 := by
  unfold crossClique
  rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1), Finset.card_univ, Fintype.card_fin]

lemma crossClique_inj {r : ℕ} : Function.Injective (@crossClique r) := by
  intro f g hEq
  funext i
  have hmem : (i, f i) ∈ crossClique g := hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  rcases Prod.mk.inj hj with ⟨rfl, hval⟩
  exact hval.symm

/-- An `r`-edge of `K_{2,...,2}^{(r)}` is a transversal omitting a single coordinate `m : Fin (r + 1)`
with bit assignment `g` on the remaining `r` coordinates (represented as `e = (crossClique f).erase (m, f m)`). -/
def crossEdgeOf {r : ℕ} (m : Fin (r + 1)) (f : Fin (r + 1) → Fin 2) : Finset (CrossVert r) :=
  (crossClique f).erase (m, f m)

lemma crossEdgeOf_card {r : ℕ} (m : Fin (r + 1)) (f : Fin (r + 1) → Fin 2) :
    (crossEdgeOf m f).card = r := by
  unfold crossEdgeOf
  have hmem : (m, f m) ∈ crossClique f := Finset.mem_image_of_mem _ (Finset.mem_univ m)
  rw [Finset.card_erase_of_mem hmem, crossClique_card]
  omega

lemma crossEdgeOf_eq_flip {r : ℕ} (m : Fin (r + 1)) (f : Fin (r + 1) → Fin 2) :
    crossEdgeOf m (flipCoord m f) = crossEdgeOf m f := by
  ext ⟨i, b⟩
  simp only [crossEdgeOf, crossClique, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, j, rfl, rfl⟩
    have hjm : j ≠ m := fun h => by subst h; exact hne ⟨rfl, rfl⟩
    refine ⟨fun ⟨h1, _⟩ => hjm h1, j, rfl, by simp [flipCoord, hjm]⟩
  · rintro ⟨hne, j, rfl, rfl⟩
    have hjm : j ≠ m := fun h => by subst h; exact hne ⟨rfl, rfl⟩
    refine ⟨fun ⟨h1, _⟩ => hjm h1, j, rfl, by simp [flipCoord, hjm]⟩

lemma rCliqueEdges_crossClique {r : ℕ} (f : Fin (r + 1) → Fin 2) :
    rCliqueEdges r (crossClique f) = Finset.univ.image (fun m : Fin (r + 1) => crossEdgeOf m f) := by
  ext e
  simp only [rCliqueEdges, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hsub, hcard⟩
    have hsdiff : (crossClique f \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, crossClique_card, hcard]; omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hsdiff
    have hv_in : v ∈ crossClique f \ e := by rw [hv]; simp
    rcases Finset.mem_sdiff.mp hv_in with ⟨hvC, hvNotE⟩
    rcases Finset.mem_image.mp hvC with ⟨m, _, rfl⟩
    refine ⟨m, ?_⟩
    ext x; simp only [crossEdgeOf, Finset.mem_erase]
    constructor
    · rintro ⟨hxm, hxC⟩
      by_contra hxNotE
      have : x ∈ crossClique f \ e := Finset.mem_sdiff.mpr ⟨hxC, hxNotE⟩
      rw [hv, Finset.mem_singleton] at this; exact hxm this
    · intro hxE
      exact ⟨fun h => hvNotE (h ▸ hxE), hsub hxE⟩
  · rintro ⟨m, rfl⟩
    exact ⟨Finset.erase_subset _ _, crossEdgeOf_card m f⟩

/-- Even-parity and odd-parity block families of the cross-polytope trade `K_{2,...,2}^{(r)}`. -/
def crossBlocks (r : ℕ) (p : Fin 2) : Finset (Finset (CrossVert r)) :=
  (Finset.univ.filter (fun f : Fin (r + 1) → Fin 2 => bitParity f = p)).image crossClique

/-- Edge set of the cross-polytope `K_{2,...,2}^{(r)}`: all transversal `r`-subsets. -/
def crossEdges (r : ℕ) : Finset (Finset (CrossVert r)) :=
  (crossBlocks r 0).biUnion (rCliqueEdges r)

lemma crossBlocks_disjoint (r : ℕ) : Disjoint (crossBlocks r 0) (crossBlocks r 1) := by
  rw [Finset.disjoint_left]
  intro Q h0 h1
  rcases Finset.mem_image.mp h0 with ⟨f, hf, rfl⟩
  rcases Finset.mem_image.mp h1 with ⟨g, hg, hfg⟩
  have heq : f = g := crossClique_inj hfg.symm
  subst heq
  have hp0 := (Finset.mem_filter.mp hf).2
  have hp1 := (Finset.mem_filter.mp hg).2
  rw [hp0] at hp1; cases hp1

/-- **Cross-Polytope Parity Decomposition Theorem:**
For every `r ≥ 2` and `p ∈ {0, 1}`, `crossBlocks r p` is an exact `K_{r+1}^{(r)}`-decomposition of
`crossEdges r`, and every two opposite blocks share at most ONE `r`-edge (automatic orthogonality!). -/
theorem crossBlocks_isKrPlus1Decomp (r : ℕ) (p : Fin 2) :
    IsKrPlus1Decomp r (crossEdges r) (crossBlocks r p) := by
  -- Helper: any two distinct assignments `f ≠ g` with the same parity differ in ≥ 2 coordinates,
  -- hence `crossClique f` and `crossClique g` share no `r`-edge!
  have hdisj_same : ∀ (q : Fin 2), ∀ Q₁ ∈ crossBlocks r q, ∀ Q₂ ∈ crossBlocks r q,
      Q₁ ≠ Q₂ → Disjoint (rCliqueEdges r Q₁) (rCliqueEdges r Q₂) := by
    intro q Q₁ h1 Q₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨f, hf, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨g, hg, rfl⟩
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [rCliqueEdges_crossClique] at he1 he2
    rcases Finset.mem_image.mp he1 with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨m₂, _, hEq⟩
    -- Every coordinate `i ≠ m₁` appears in `crossEdgeOf m₁ f`, hence also in `crossEdgeOf m₂ g`!
    have hcoord : ∀ i : Fin (r + 1), i ≠ m₁ → g i = f i := by
      intro i him1
      have hmem : (i, f i) ∈ crossEdgeOf m₁ f :=
        Finset.mem_erase.mpr ⟨fun h => him1 (Prod.mk.inj h).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      rw [← hEq] at hmem
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hmem).2 with ⟨j, _, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, hb⟩; exact hb
    -- Since `bitParity f = q = bitParity g`, `g m₁ = f m₁` as well!
    have hgm1 : g m₁ = f m₁ := by
      by_contra hne_m
      have hg_flip : g = flipCoord m₁ f := by
        funext i; unfold flipCoord
        split_ifs with him
        · subst him; apply Fin.ext; dsimp only
          have h1' := (f i).2; have h2' := (g i).2
          have hne_v : (g i).1 ≠ (f i).1 := fun h => hne_m (Fin.ext h)
          omega
        · exact hcoord i him
      have hp_eq : bitParity g = bitParity f :=
        (Finset.mem_filter.mp hg).2.trans (Finset.mem_filter.mp hf).2.symm
      rw [hg_flip] at hp_eq
      exact flipCoord_parity_ne m₁ f hp_eq
    have hfg : f = g := by
      funext i; by_cases h : i = m₁
      · subst h; exact hgm1.symm
      · exact (hcoord i h).symm
    exact hne (congrArg crossClique hfg)
  have hcov_eq : (crossBlocks r p).biUnion (rCliqueEdges r) = crossEdges r := by
    fin_cases p
    · rfl
    · ext e
      simp only [crossEdges, Finset.mem_biUnion, crossBlocks, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨f, hf1, rfl⟩, he⟩
        rw [rCliqueEdges_crossClique] at he
        rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
        refine ⟨crossClique (flipCoord m f), ⟨flipCoord m f, ?_, rfl⟩, ?_⟩
        · have hne := flipCoord_parity_ne m f
          rw [hf1] at hne
          have hlt := (bitParity (flipCoord m f)).2
          apply Fin.ext
          have : (bitParity (flipCoord m f)).1 ≠ 1 := fun h => hne (Fin.ext h)
          omega
        · rw [rCliqueEdges_crossClique, ← crossEdgeOf_eq_flip m f]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
      · rintro ⟨_, ⟨f, hf0, rfl⟩, he⟩
        rw [rCliqueEdges_crossClique] at he
        rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
        refine ⟨crossClique (flipCoord m f), ⟨flipCoord m f, ?_, rfl⟩, ?_⟩
        · have hne := flipCoord_parity_ne m f
          rw [hf0] at hne
          have hlt := (bitParity (flipCoord m f)).2
          apply Fin.ext; dsimp only
          have : (bitParity (flipCoord m f)).1 ≠ 0 := fun h => hne (Fin.ext h)
          omega
        · rw [rCliqueEdges_crossClique, ← crossEdgeOf_eq_flip m f]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
  refine ⟨fun Q hQ => ?_, hcov_eq, hdisj_same p⟩
  rcases Finset.mem_image.mp hQ with ⟨f, _, rfl⟩
  exact crossClique_card f

lemma crossEdges_rUniform (r : ℕ) : IsRUniformEdgeSet r (crossEdges r) := by
  intro e he
  rcases Finset.mem_biUnion.mp he with ⟨Q, _, heQ⟩
  exact (Finset.mem_powersetCard.mp heQ).2

/-- **Automatic Orthogonality of Cross-Polytope Opposite Blocks:**
Any even block `Q₁` and odd block `Q₂` share at most ONE `r`-edge (when they differ in 1 coordinate,
they share `r` vertices; when they differ in ≥ 3 coordinates, they share ≤ `r - 2` vertices). -/
lemma crossBlocks_opposite_inter_card_le_one {r : ℕ} {Q₁ Q₂ : Finset (CrossVert r)}
    (h1 : Q₁ ∈ crossBlocks r 0) (h2 : Q₂ ∈ crossBlocks r 1) :
    (rCliqueEdges r Q₁ ∩ rCliqueEdges r Q₂).card ≤ 1 := by
  rcases Finset.mem_image.mp h1 with ⟨f, hf, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨g, hg, rfl⟩
  have hne_fg : f ≠ g := by
    intro hEq; subst hEq
    have h0 := (Finset.mem_filter.mp hf).2
    have h1' := (Finset.mem_filter.mp hg).2
    rw [h0] at h1'; cases h1'
  have hinter_le : (crossClique f ∩ crossClique g).card ≤ r := by
    have hss : crossClique f ∩ crossClique g ⊂ crossClique f := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_left, fun hEq => hne_fg ?_⟩
      have hsub : crossClique f ⊆ crossClique g := hEq ▸ Finset.inter_subset_right
      exact crossClique_inj (Finset.eq_of_subset_of_card_le hsub (by rw [crossClique_card, crossClique_card]))
    have hlt := Finset.card_lt_card hss
    rw [crossClique_card] at hlt; omega
  have hpow_eq : rCliqueEdges r (crossClique f) ∩ rCliqueEdges r (crossClique g) =
      (crossClique f ∩ crossClique g).powersetCard r := by
    ext e; simp only [rCliqueEdges, Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_inter_iff]; tauto
  rw [hpow_eq, Finset.card_powersetCard]
  by_cases hlt : (crossClique f ∩ crossClique g).card < r
  · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le 1
  · have heq : (crossClique f ∩ crossClique g).card = r := by omega
    rw [heq, Nat.choose_self]

/-- Pure `ℕ` convexity inequality powering the exact cross-polytope rooted density `2^r - 1`:
for all `r ≥ 2` and `1 ≤ s ≤ r + 1`,
`(2 * r + 2 - s) * 2^(s - 1) - (r + 1) ≤ (2^r - 1) * s`. -/
lemma cross_polytope_subset_arith {r : ℕ} (hr : 2 ≤ r) :
    ∀ s : ℕ, 1 ≤ s → s ≤ r + 1 →
      (2 * r + 2 - s) * 2 ^ (s - 1) ≤ (2 ^ r - 1) * s + (r + 1) := by
  -- Prove by downward induction on `k = r + 1 - s`:
  -- key monotonicity step: `(s + 1) * g(s) ≤ s * g(s + 1)` where `g(s) = (2r + 2 - s)*2^(s-1) - (r+1)`!
  have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ r →
      (s + 1) * ((2 * r + 2 - s) * 2 ^ (s - 1) - (r + 1)) ≤
      s * ((2 * r + 2 - (s + 1)) * 2 ^ s - (r + 1)) := by
    intro s hs1 hsr
    have hge1 : r + 1 ≤ (2 * r + 2 - s) * 2 ^ (s - 1) := by
      have h1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
      have h2 : r + 1 ≤ 2 * r + 2 - s := by omega
      exact h2.trans (Nat.le_mul_of_pos_right _ h1)
    have hge2 : r + 1 ≤ (2 * r + 2 - (s + 1)) * 2 ^ s := by
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have h2 : r + 1 ≤ 2 * r + 2 - (s + 1) := by omega
      exact h2.trans (Nat.le_mul_of_pos_right _ h1)
    have hZ : (((s + 1) * ((2 * r + 2 - s) * 2 ^ (s - 1) - (r + 1)) : ℕ) : ℤ) ≤
        ((s * ((2 * r + 2 - (s + 1)) * 2 ^ s - (r + 1)) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hge1, Nat.cast_sub hge2,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : s ≤ 2 * r + 2),
        Nat.cast_sub (by omega : s + 1 ≤ 2 * r + 2)]
      push_cast
      have hpow : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
        have : s = (s - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ]; ring
      rw [hpow]
      have hpow_pos : (1 : ℤ) ≤ (2 : ℤ) ^ (s - 1) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (s - 1))
      by_cases hs1eq : s = 1
      · subst hs1eq; norm_num; omega
      · have hs2 : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast (by omega : 2 ≤ s)
        have hsrZ : (s : ℤ) ≤ (r : ℤ) := by exact_mod_cast hsr
        have hr2Z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
        have hprod : (2 : ℤ) ≤ ((s : ℤ) - 1) * (2 * (r : ℤ) - (s : ℤ)) := by nlinarith
        nlinarith
    exact_mod_cast hZ
  have hdown : ∀ k : ℕ, k ≤ r →
      let s := r + 1 - k
      (2 * r + 2 - s) * 2 ^ (s - 1) - (r + 1) ≤ (2 ^ r - 1) * s := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp only
      have h1 : r + 1 - 0 = r + 1 := by omega
      have h2 : 2 * r + 2 - (r + 1) = r + 1 := by omega
      have h3 : r + 1 - 1 = r := by omega
      rw [h1, h2, h3]
      have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hZ : (((r + 1) * 2 ^ r - (r + 1) : ℕ) : ℤ) ≤ (((2 ^ r - 1) * (r + 1) : ℕ) : ℤ) := by
        have hle : r + 1 ≤ (r + 1) * 2 ^ r := Nat.le_mul_of_pos_right _ hpow1
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpow1]; push_cast; ring_nf; rfl
      exact_mod_cast hZ
    | succ k ih =>
      intro hkr
      have hk_le : k ≤ r := by omega
      have hprev := ih hk_le
      set s := r + 1 - (k + 1)
      have hs1 : 1 ≤ s := by omega
      have hsr : s ≤ r := by omega
      have hs_succ : r + 1 - k = s + 1 := by omega
      rw [hs_succ] at hprev
      have hst := hstep s hs1 hsr
      have hmul : (s + 1) * ((2 * r + 2 - s) * 2 ^ (s - 1) - (r + 1)) ≤
          (s + 1) * ((2 ^ r - 1) * s) := by
        calc (s + 1) * ((2 * r + 2 - s) * 2 ^ (s - 1) - (r + 1))
            ≤ s * ((2 * r + 2 - (s + 1)) * 2 ^ s - (r + 1)) := hst
          _ ≤ s * ((2 ^ r - 1) * (s + 1)) := Nat.mul_le_mul_left s hprev
          _ = (s + 1) * ((2 ^ r - 1) * s) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < s + 1)
  intro s hs1 hsr
  have h1 := hdown (r + 1 - s) (by omega)
  have heq : r + 1 - (r + 1 - s) = s := by omega
  rw [heq] at h1
  omega

/-- **Exact Cross-Polytope Booster Rooted & Ordinary `r`-Density (`≤ 2^r - 1`, `∀ r ≥ 2`):**
Deleting the `r + 1` ridges of ANY transversal block `S₀ = crossClique f₀` from `crossEdges r`
satisfies `HasRootedRDensity r (crossEdges r \ rCliqueEdges r S₀) S₀ (2^r - 1) 1`, and the
FULL cross-polytope `crossEdges r` also satisfies the ordinary `r`-density bound at `2^r - 1`! -/
theorem crossEdges_booster_density {r : ℕ} (hr : 2 ≤ r) (f₀ : Fin (r + 1) → Fin 2) :
    let S₀ := crossClique f₀
    HasRootedRDensity r (crossEdges r \ rCliqueEdges r S₀) S₀ (2 ^ r - 1) 1 ∧
    (∀ H ⊆ crossEdges r, r ≤ (vertsOfR H).card → 1 ≤ H.card →
      H.card - 1 ≤ (2 ^ r - 1) * ((vertsOfR H).card - r)) := by
  classical
  intro S₀
  -- First, for ANY vertex set `W : Finset (CrossVert r)`, count edges of `crossEdges r` inside `W`
  -- outside `rCliqueEdges r S₀` using the flipped-coordinate set `U = {i | (i, flip(f₀ i)) ∈ W}`!
  have hRooted_W : ∀ W : Finset (CrossVert r),
      ((crossEdges r \ rCliqueEdges r S₀).filter (fun e => e ⊆ W)).card ≤
        (2 ^ r - 1) * (W \ S₀).card := by
    intro W
    -- Every `v ∈ W \ S₀` is `(i, 1 - f₀ i)` for a unique `i ∈ Fin (r + 1)`:
    let U : Finset (Fin (r + 1)) :=
      Finset.univ.filter (fun i : Fin (r + 1) => (i, ⟨1 - (f₀ i).1, by omega⟩) ∈ W)
    have hU_card : U.card = (W \ S₀).card := by
      refine Finset.card_bij (fun i _ => (i, (⟨1 - (f₀ i).1, by omega⟩ : Fin 2))) ?_ ?_ ?_
      · intro i hi
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).2, fun hS => ?_⟩
        rcases Finset.mem_image.mp hS with ⟨j, _, hj⟩
        rcases Prod.mk.inj hj with ⟨rfl, hb⟩
        have hfv := congrArg Fin.val hb; dsimp only at hfv; have := (f₀ j).2; omega
      · intro i₁ _ i₂ _ hEq; exact (Prod.mk.inj hEq).1
      · intro ⟨i, b⟩ hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvNotS⟩
        have hne_b : b ≠ f₀ i := fun h => hvNotS (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hb_eq : b = ⟨1 - (f₀ i).1, by omega⟩ := by
          apply Fin.ext; dsimp only
          have h1 := b.2; have h2 := (f₀ i).2
          have h3 : b.1 ≠ (f₀ i).1 := fun h => hne_b (Fin.ext h)
          omega
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb_eq ▸ hvW⟩, Prod.ext rfl hb_eq.symm⟩
    -- Map each edge `e ∈ (crossEdges r \ rCliqueEdges r S₀).filter (· ⊆ W)` injectively into
    -- `Σ m : Fin (r + 1), {A : Finset (Fin (r + 1)) | A ⊆ U.erase m ∧ A.Nonempty}`!
    let target : Finset (Fin (r + 1) × Finset (Fin (r + 1))) :=
      Finset.univ.biUnion fun m : Fin (r + 1) =>
        ((U.erase m).powerset.filter Finset.Nonempty).image (fun A => (m, A))
    -- Every edge `e ∈ crossEdges r` is `crossEdgeOf m f` for a unique `m` (the omitted coordinate):
    have he_struct : ∀ e ∈ (crossEdges r \ rCliqueEdges r S₀).filter (fun e => e ⊆ W),
        ∃ p ∈ target, e = (Finset.univ.erase p.1).image (fun i =>
          if i ∈ p.2 then (i, ⟨1 - (f₀ i).1, by omega⟩) else (i, f₀ i)) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heSD, heW⟩
      rcases Finset.mem_sdiff.mp heSD with ⟨heCr, heNotS0⟩
      rcases Finset.mem_biUnion.mp heCr with ⟨Q, hQ, heQ⟩
      rcases Finset.mem_image.mp hQ with ⟨f, _, rfl⟩
      rw [rCliqueEdges_crossClique] at heQ
      rcases Finset.mem_image.mp heQ with ⟨m, _, rfl⟩
      let A : Finset (Fin (r + 1)) := (Finset.univ.erase m).filter (fun i => f i ≠ f₀ i)
      have hA_sub : A ⊆ U.erase m := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiM, hne_f⟩
        refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hiM).1, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
        have hmem : (i, f i) ∈ crossEdgeOf m f :=
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hiM).1 (Prod.mk.inj h).1,
            Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        have hfi_eq : f i = ⟨1 - (f₀ i).1, by omega⟩ := by
          apply Fin.ext; dsimp only; have := (f i).2; have := (f₀ i).2
          have : (f i).1 ≠ (f₀ i).1 := fun h => hne_f (Fin.ext h); omega
        exact hfi_eq ▸ heW hmem
      have hA_ne : A.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply heNotS0
        rw [rCliqueEdges_crossClique]
        refine Finset.mem_image.mpr ⟨m, Finset.mem_univ m, ?_⟩
        ext ⟨i, b⟩; simp only [crossEdgeOf, crossClique, Finset.mem_erase, Finset.mem_image,
          Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq]
        have heq_coord : ∀ j : Fin (r + 1), j ≠ m → f j = f₀ j := fun j hjm => by
          by_contra hne
          have : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩, hne⟩
          rw [hemp] at this; exact absurd this (Finset.notMem_empty _)
        constructor
        · rintro ⟨hne, j, rfl, rfl⟩
          have hjm : j ≠ m := fun h => by subst h; exact hne ⟨rfl, rfl⟩
          exact ⟨fun ⟨h1, _⟩ => hjm h1, j, rfl, heq_coord j hjm⟩
        · rintro ⟨hne, j, rfl, rfl⟩
          have hjm : j ≠ m := fun h => by subst h; exact hne ⟨rfl, rfl⟩
          exact ⟨fun ⟨h1, _⟩ => hjm h1, j, rfl, (heq_coord j hjm).symm⟩
      refine ⟨(m, A), Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_ne⟩)⟩, ?_⟩
      ext ⟨i, b⟩
      simp only [crossEdgeOf, crossClique, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
        true_and, and_true, ne_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨hne, j, rfl, rfl⟩
        have hjm : j ≠ m := fun h => by subst h; exact hne ⟨rfl, rfl⟩
        refine ⟨j, hjm, ?_⟩
        by_cases hfj : f j = f₀ j
        · have hnotA : j ∉ A := fun h => (Finset.mem_filter.mp h).2 hfj
          simp [hnotA, hfj]
        · have hinA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩, hfj⟩
          simp only [hinA, ↓reduceIte, Prod.mk.injEq, true_and]
          apply Fin.ext; dsimp only; have := (f j).2; have := (f₀ j).2
          have : (f j).1 ≠ (f₀ j).1 := fun h => hfj (Fin.ext h); omega
      · rintro ⟨j, hjm, hjEq⟩
        by_cases hfj : f j = f₀ j
        · have hnotA : j ∉ A := fun h => (Finset.mem_filter.mp h).2 hfj
          simp only [hnotA, ↓reduceIte, Prod.mk.injEq] at hjEq
          rcases hjEq with ⟨rfl, rfl⟩
          exact ⟨fun ⟨h1, _⟩ => hjm h1, j, rfl, hfj⟩
        · have hinA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ j⟩, hfj⟩
          simp only [hinA, ↓reduceIte, Prod.mk.injEq] at hjEq
          rcases hjEq with ⟨rfl, rfl⟩
          refine ⟨fun ⟨h1, _⟩ => hjm h1, j, rfl, ?_⟩
          apply Fin.ext; dsimp only; have := (f j).2; have := (f₀ j).2
          have : (f j).1 ≠ (f₀ j).1 := fun h => hfj (Fin.ext h); omega
    let mkEdge (p : Fin (r + 1) × Finset (Fin (r + 1))) : Finset (CrossVert r) :=
      (Finset.univ.erase p.1).image (fun i =>
        if i ∈ p.2 then (i, ⟨1 - (f₀ i).1, by omega⟩) else (i, f₀ i))
    have hsub_img : (crossEdges r \ rCliqueEdges r S₀).filter (fun e => e ⊆ W) ⊆ target.image mkEdge := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := he_struct e he
      exact Finset.mem_image_of_mem mkEdge hp
    have hcard_le_target : ((crossEdges r \ rCliqueEdges r S₀).filter (fun e => e ⊆ W)).card ≤ target.card :=
      (Finset.card_le_card hsub_img).trans Finset.card_image_le
    -- Compute `target.card` explicitly in terms of `s = U.card`!
    set s := U.card
    have hs_le : s ≤ r + 1 := by
      have := Finset.card_le_univ U; simpa [Fintype.card_fin] using this
    have htarget_le : target.card ≤ ∑ m : Fin (r + 1), (2 ^ (U.erase m).card - 1) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ => ?_)
      refine Finset.card_image_le.trans ?_
      have hfilt_eq : (U.erase m).powerset.filter Finset.Nonempty = (U.erase m).powerset.erase ∅ := by
        ext A; simp only [Finset.mem_filter, Finset.mem_erase, ← Finset.ne_empty_iff_nonempty, and_comm]
      rw [hfilt_eq, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
    rw [← hU_card]
    by_cases hs0 : s = 0
    · have hU0 : U = ∅ := Finset.card_eq_zero.mp hs0
      have hsum0 : ∑ m : Fin (r + 1), (2 ^ (U.erase m).card - 1) = 0 := by
        simp [hU0]
      rw [hsum0] at htarget_le; omega
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hsum_exact : ∑ m : Fin (r + 1), (2 ^ (U.erase m).card - 1) =
          (2 * r + 2 - s) * 2 ^ (s - 1) - (r + 1) := by
        have hsplit : ∑ m : Fin (r + 1), (2 ^ (U.erase m).card - 1) =
            (∑ m ∈ U, (2 ^ (s - 1) - 1)) + (∑ m ∈ Finset.univ \ U, (2 ^ s - 1)) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ U), add_comm]
          congr 1
          · exact Finset.sum_congr rfl fun m hm => by rw [Finset.card_erase_of_mem hm]
          · exact Finset.sum_congr rfl fun m hm => by
              rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hm).2]
        rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
        have hZ : ((s * (2 ^ (s - 1) - 1) + (r + 1 - s) * (2 ^ s - 1) : ℕ) : ℤ) =
            (((2 * r + 2 - s) * 2 ^ (s - 1) - (r + 1) : ℕ) : ℤ) := by
          have hp1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
          have hp2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
          have hge : r + 1 ≤ (2 * r + 2 - s) * 2 ^ (s - 1) :=
            (show r + 1 ≤ 2 * r + 2 - s by omega).trans (Nat.le_mul_of_pos_right _ hp1)
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hp2,
            Nat.cast_sub hs_le, Nat.cast_sub hge, Nat.cast_mul, Nat.cast_sub (by omega : s ≤ 2 * r + 2)]
          push_cast
          have hpow : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
            have : s = (s - 1) + 1 := by omega
            conv_lhs => rw [this]
            rw [pow_succ]; ring
          rw [hpow]; ring
        exact_mod_cast hZ
      have harith := cross_polytope_subset_arith hr s hs1 hs_le
      omega
  -- Now conclude both the ordinary `r`-density of `crossEdges r` AND `HasRootedRDensity` of the booster!
  have hOrd_full : ∀ H ⊆ crossEdges r, r ≤ (vertsOfR H).card → 1 ≤ H.card →
      H.card - 1 ≤ (2 ^ r - 1) * ((vertsOfR H).card - r) := by
    intro H hH hv hH1
    let W := vertsOfR H
    have hH_sub_filt : H ⊆ (crossEdges r).filter (fun e => e ⊆ W) := fun e he =>
      Finset.mem_filter.mpr ⟨hH he, fun v hv' => mem_vertsOfR_iff.mpr ⟨e, he, hv'⟩⟩
    by_cases hall : ∀ i : Fin (r + 1), ∃ b : Fin 2, (i, b) ∈ W
    · -- Every color class meets `W`: pick a transversal `S₁ = crossClique f₁ ⊆ W`!
      choose f₁ hf₁ using hall
      let S₁ := crossClique f₁
      have hS1_sub : S₁ ⊆ W := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hf₁ i
      -- Apply the exact same rooted bound with `f₁` in place of `f₀` (via coordinate flip bijection)!
      -- Wait: even simpler, `hRooted_W` depended on arbitrary `f₀`? Let's prove `hRooted_any` via `f₁`:
      -- Better yet: apply the bijection `flipMask (f₀ ⊕ f₁)` directly!
      let tau : CrossVert r ≃ CrossVert r :=
        { toFun := fun ⟨i, b⟩ => (i, if f₁ i = f₀ i then b else ⟨1 - b.1, by omega⟩)
          invFun := fun ⟨i, b⟩ => (i, if f₁ i = f₀ i then b else ⟨1 - b.1, by omega⟩)
          left_inv := fun ⟨i, b⟩ => by
            dsimp only; split_ifs
            · rfl
            · exact Prod.ext rfl (Fin.ext (by dsimp only; have := b.2; omega))
          right_inv := fun ⟨i, b⟩ => by
            dsimp only; split_ifs
            · rfl
            · exact Prod.ext rfl (Fin.ext (by dsimp only; have := b.2; omega)) }
      have htau_S1 : S₁.image tau = S₀ := by
        ext ⟨i, b⟩; simp only [S₁, S₀, crossClique, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨j, rfl⟩, hj⟩
          refine ⟨j, ?_⟩
          have h1 : tau (j, f₁ j) = (j, f₀ j) := by
            change (j, if f₁ j = f₀ j then f₁ j else ⟨1 - (f₁ j).1, by omega⟩) = (j, f₀ j)
            split_ifs with h
            · rw [h]
            · exact Prod.ext rfl (Fin.ext (by
                dsimp only; have := (f₁ j).2; have := (f₀ j).2
                have : (f₁ j).1 ≠ (f₀ j).1 := fun h' => h (Fin.ext h'); omega))
          exact h1.symm.trans hj
        · rintro ⟨j, hj⟩
          refine ⟨(j, f₁ j), ⟨j, rfl⟩, ?_⟩
          have h1 : tau (j, f₁ j) = (j, f₀ j) := by
            change (j, if f₁ j = f₀ j then f₁ j else ⟨1 - (f₁ j).1, by omega⟩) = (j, f₀ j)
            split_ifs with h
            · rw [h]
            · exact Prod.ext rfl (Fin.ext (by
                dsimp only; have := (f₁ j).2; have := (f₀ j).2
                have : (f₁ j).1 ≠ (f₀ j).1 := fun h' => h (Fin.ext h'); omega))
          exact h1.trans hj
      have htau_edge : ∀ e ∈ crossEdges r, e.image tau ∈ crossEdges r := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨Q, hQ, heQ⟩
        rcases Finset.mem_image.mp hQ with ⟨f, _, rfl⟩
        rw [rCliqueEdges_crossClique] at heQ
        rcases Finset.mem_image.mp heQ with ⟨m, _, rfl⟩
        let f' : Fin (r + 1) → Fin 2 := fun i => if f₁ i = f₀ i then f i else ⟨1 - (f i).1, by omega⟩
        have he_img : (crossEdgeOf m f).image tau = crossEdgeOf m f' := by
          ext ⟨i, b⟩; simp only [crossEdgeOf, crossClique, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, c⟩, ⟨hne, j', hj1⟩, hj⟩
            rcases Prod.mk.inj hj1 with ⟨rfl, rfl⟩
            have hjm : j' ≠ m := fun h => by subst h; exact hne rfl
            have htau_j : tau (j', f j') = (j', f' j') := rfl
            rw [htau_j] at hj; rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
            exact ⟨fun h => hjm (Prod.mk.inj h).1, j', rfl⟩
          · rintro ⟨hne, j, hj1⟩
            rcases Prod.mk.inj hj1 with ⟨rfl, rfl⟩
            have hjm : j ≠ m := fun h => by subst h; exact hne rfl
            exact ⟨(j, f j), ⟨fun h => hjm (Prod.mk.inj h).1, j, rfl⟩, rfl⟩
        rw [he_img]
        -- `crossEdgeOf m f'` lies in either `f'` or `flipCoord m f'`, one of which has parity `0`!
        by_cases hp0 : bitParity f' = 0
        · refine Finset.mem_biUnion.mpr ⟨crossClique f',
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩), ?_⟩
          rw [rCliqueEdges_crossClique]; exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
        · refine Finset.mem_biUnion.mpr ⟨crossClique (flipCoord m f'),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
          · have hne := flipCoord_parity_ne m f'
            have h1 := (bitParity f').2; have h2 := (bitParity (flipCoord m f')).2
            have h3 : (bitParity f').1 ≠ 0 := fun h => hp0 (Fin.ext h)
            have h4 : (bitParity (flipCoord m f')).1 ≠ (bitParity f').1 := fun h => hne (Fin.ext h)
            apply Fin.ext; omega
          · rw [rCliqueEdges_crossClique, ← crossEdgeOf_eq_flip m f']
            exact Finset.mem_image_of_mem _ (Finset.mem_univ m)
      have hH_split : H.card ≤ (rCliqueEdges r S₁).card +
          ((crossEdges r \ rCliqueEdges r S₀).filter (fun e => e ⊆ W.image tau)).card := by
        have h1 : H.card = (H ∩ rCliqueEdges r S₁).card + (H \ rCliqueEdges r S₁).card := by
          rw [add_comm, Finset.card_sdiff_add_card_inter]
        have h2 : (H ∩ rCliqueEdges r S₁).card ≤ (rCliqueEdges r S₁).card :=
          Finset.card_le_card Finset.inter_subset_right
        have h3 : (H \ rCliqueEdges r S₁).card ≤
            ((crossEdges r \ rCliqueEdges r S₀).filter (fun e => e ⊆ W.image tau)).card := by
          have hinj : Function.Injective (fun e : Finset (CrossVert r) => e.image tau) :=
            Finset.image_injective tau.injective
          rw [← Finset.card_image_of_injective _ hinj]
          refine Finset.card_le_card fun e' he' => ?_
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          rcases Finset.mem_sdiff.mp he with ⟨heH, heNotS1⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨htau_edge e (hH heH), fun hS0 => heNotS1 ?_⟩, ?_⟩
          · rw [rCliqueEdges, Finset.mem_powersetCard] at hS0 ⊢
            refine ⟨fun v hv => ?_, ?_⟩
            · have hv' : tau v ∈ S₀ := hS0.1 (Finset.mem_image_of_mem tau hv)
              rw [← htau_S1] at hv'
              rcases Finset.mem_image.mp hv' with ⟨u, hu, huv⟩
              exact (tau.injective huv) ▸ hu
            · rw [← Finset.card_image_of_injective e tau.injective]; exact hS0.2
          · exact Finset.image_subset_image (fun v hv => mem_vertsOfR_iff.mpr ⟨e, heH, hv⟩)
        omega
      have hS1_edges : (rCliqueEdges r S₁).card = r + 1 := by
        rw [rCliqueEdges, Finset.card_powersetCard, crossClique_card, Nat.choose_succ_self_right]
      have hW_diff : (W.image tau \ S₀).card = W.card - (r + 1) := by
        have hsdiff_eq : W.image tau \ S₁.image tau = (W \ S₁).image tau := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_image]
          constructor
          · rintro ⟨⟨v, hvW, rfl⟩, hnot⟩
            exact ⟨v, ⟨hvW, fun hvS => hnot ⟨v, hvS, rfl⟩⟩, rfl⟩
          · rintro ⟨v, ⟨hvW, hvS⟩, rfl⟩
            exact ⟨⟨v, hvW, rfl⟩, fun ⟨u, huS, huv⟩ => hvS ((tau.injective huv) ▸ huS)⟩
        rw [← htau_S1, hsdiff_eq, Finset.card_image_of_injective _ tau.injective,
          Finset.card_sdiff_of_subset hS1_sub, crossClique_card]
      have hW_ge : r + 1 ≤ W.card := by
        have := Finset.card_le_card hS1_sub; rwa [crossClique_card] at this
      have hb := hRooted_W (W.image tau)
      rw [hW_diff] at hb
      have h2r_ge : r + 1 ≤ 2 ^ r := by
        clear * - hr
        induction hr with
        | refl => decide
        | step _ ih =>
          rw [pow_succ]; omega
      have hW_sub : W.card - r = (W.card - (r + 1)) + 1 := by omega
      rw [hS1_edges] at hH_split
      rw [hW_sub, mul_add, mul_one]
      omega
    · -- Some color `m` is missing from `W`! Every edge in `H` must omit color `m`!
      push Not at hall
      obtain ⟨m, hm_miss⟩ := hall
      -- Every `e ∈ H` is a subset of `W` of size `r`, one vertex per color `i ≠ m`:
      let S_col (i : Fin (r + 1)) : Finset (Fin 2) := Finset.univ.filter (fun b => (i, b) ∈ W)
      -- Every `e ∈ H` maps injectively to the choice function on `Fin (r + 1) \ {m}`!
      -- Even simpler: let `D = {i ∈ univ.erase m | (S_col i).card = 2}` (`s = D.card`).
      -- If some `i ≠ m` has `S_col i = ∅`, then `H = ∅`, contradicting `1 ≤ H.card`!
      have hcol_pos : ∀ i : Fin (r + 1), i ≠ m → 1 ≤ (S_col i).card := by
        intro i him
        obtain ⟨e, heH⟩ := Finset.card_pos.mp hH1
        rcases Finset.mem_biUnion.mp (hH heH) with ⟨Q, hQ, heQ⟩
        rcases Finset.mem_image.mp hQ with ⟨f, _, rfl⟩
        rw [rCliqueEdges_crossClique] at heQ
        rcases Finset.mem_image.mp heQ with ⟨m', _, rfl⟩
        have hm'_eq : m' = m := by
          by_contra hne
          have hmem : (m, f m) ∈ crossEdgeOf m' f :=
            Finset.mem_erase.mpr ⟨fun h => hne (Prod.mk.inj h).1.symm, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
          exact hm_miss (f m) (mem_vertsOfR_iff.mpr ⟨_, heH, hmem⟩)
        subst m'
        have hmem : (i, f i) ∈ crossEdgeOf m f :=
          Finset.mem_erase.mpr ⟨fun h => him (Prod.mk.inj h).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        exact Finset.card_pos.mpr ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_vertsOfR_iff.mpr ⟨_, heH, hmem⟩⟩⟩
      let D : Finset (Fin (r + 1)) := (Finset.univ.erase m).filter (fun i => (S_col i).card = 2)
      -- Every `e ∈ H` is uniquely determined by its bits on `D`! So `H.card ≤ 2 ^ D.card`!
      have hH_le_pow : H.card ≤ 2 ^ D.card := by
        let bitSet (e : Finset (CrossVert r)) : Finset (Fin (r + 1)) :=
          D.filter (fun i => (i, (1 : Fin 2)) ∈ e)
        have hbit_sub : H.image bitSet ⊆ D.powerset := fun A hA => by
          rcases Finset.mem_image.mp hA with ⟨e, _, rfl⟩
          exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        have hbit_inj : Set.InjOn bitSet ↑H := by
          intro e₁ he₁ e₂ he₂ hEq
          rcases Finset.mem_biUnion.mp (hH he₁) with ⟨Q₁, hQ₁, heQ₁⟩
          rcases Finset.mem_image.mp hQ₁ with ⟨f₁, _, rfl⟩
          rw [rCliqueEdges_crossClique] at heQ₁
          rcases Finset.mem_image.mp heQ₁ with ⟨m₁, _, rfl⟩
          rcases Finset.mem_biUnion.mp (hH he₂) with ⟨Q₂, hQ₂, heQ₂⟩
          rcases Finset.mem_image.mp hQ₂ with ⟨f₂, _, rfl⟩
          rw [rCliqueEdges_crossClique] at heQ₂
          rcases Finset.mem_image.mp heQ₂ with ⟨m₂, _, rfl⟩
          have hm1 : m₁ = m := by
            by_contra hne
            exact hm_miss (f₁ m) (mem_vertsOfR_iff.mpr ⟨_, he₁,
              Finset.mem_erase.mpr ⟨fun h => hne (Prod.mk.inj h).1.symm, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩⟩)
          have hm2 : m₂ = m := by
            by_contra hne
            exact hm_miss (f₂ m) (mem_vertsOfR_iff.mpr ⟨_, he₂,
              Finset.mem_erase.mpr ⟨fun h => hne (Prod.mk.inj h).1.symm, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩⟩)
          subst m₁; subst m₂
          have hcoord : ∀ i : Fin (r + 1), i ≠ m → f₁ i = f₂ i := by
            intro i him
            have h1_in : f₁ i ∈ S_col i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mem_vertsOfR_iff.mpr ⟨_, he₁, Finset.mem_erase.mpr ⟨fun h => him (Prod.mk.inj h).1,
                Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩⟩
            have h2_in : f₂ i ∈ S_col i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mem_vertsOfR_iff.mpr ⟨_, he₂, Finset.mem_erase.mpr ⟨fun h => him (Prod.mk.inj h).1,
                Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩⟩
            by_cases hiD : i ∈ D
            · have hiff : i ∈ bitSet (crossEdgeOf m f₁) ↔ i ∈ bitSet (crossEdgeOf m f₂) := by rw [hEq]
              simp only [bitSet, Finset.mem_filter, hiD, true_and, crossEdgeOf, crossClique,
                Finset.mem_erase, Finset.mem_image, Finset.mem_univ, ne_eq, Prod.mk.injEq] at hiff
              have h1eq : (f₁ i = 1) ↔ (f₂ i = 1) := by
                constructor
                · intro h1; obtain ⟨_, j, rfl, hj⟩ := hiff.mp ⟨fun ⟨h, _⟩ => him h, i, rfl, h1⟩; exact hj
                · intro h2; obtain ⟨_, j, rfl, hj⟩ := hiff.mpr ⟨fun ⟨h, _⟩ => him h, i, rfl, h2⟩; exact hj
              have h1v := (f₁ i).2; have h2v := (f₂ i).2
              apply Fin.ext
              by_cases h11 : (f₁ i).1 = 1
              · have := h1eq.mp (Fin.ext h11); exact h11.trans (congrArg Fin.val this).symm
              · have h21 : (f₂ i).1 ≠ 1 := fun h => h11 (congrArg Fin.val (h1eq.mpr (Fin.ext h)))
                omega
            · have hle1 : (S_col i).card ≤ 1 := by
                have hle2 : (S_col i).card ≤ 2 := by
                  have := Finset.card_le_univ (S_col i); simpa [Fintype.card_fin] using this
                have hne2 : (S_col i).card ≠ 2 := fun h2 => hiD (Finset.mem_filter.mpr
                  ⟨Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩, h2⟩)
                omega
              have h1eq : (S_col i).card = 1 := le_antisymm hle1 (hcol_pos i him)
              obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp h1eq
              rw [hb₀, Finset.mem_singleton] at h1_in h2_in
              exact h1_in.trans h2_in.symm
          ext ⟨i, b⟩; simp only [crossEdgeOf, crossClique, Finset.mem_erase, Finset.mem_image,
            Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq]
          constructor
          · rintro ⟨hne, j, rfl, rfl⟩
            have hjm : j ≠ m := fun h => by subst h; exact hne ⟨rfl, rfl⟩
            exact ⟨fun ⟨h1, _⟩ => hjm h1, j, rfl, (hcoord j hjm).symm⟩
          · rintro ⟨hne, j, rfl, rfl⟩
            have hjm : j ≠ m := fun h => by subst h; exact hne ⟨rfl, rfl⟩
            exact ⟨fun ⟨h1, _⟩ => hjm h1, j, rfl, hcoord j hjm⟩
        calc H.card = (H.image bitSet).card := (Finset.card_image_of_injOn hbit_inj).symm
          _ ≤ D.powerset.card := Finset.card_le_card hbit_sub
          _ = 2 ^ D.card := Finset.card_powerset D
      have hW_eq : W.card = r + D.card := by
        have hpart : W = (Finset.univ.erase m).biUnion (fun i => (S_col i).image (fun b => (i, b))) := by
          ext ⟨i, b⟩; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_image, S_col, Finset.mem_filter, true_and, Prod.mk.injEq]
          constructor
          · intro hW
            have him : i ≠ m := fun h => hm_miss b (h ▸ hW)
            exact ⟨i, him, b, hW, rfl, rfl⟩
          · rintro ⟨j, _, c, hW, rfl, rfl⟩; exact hW
        have hdisj_col : Set.PairwiseDisjoint (↑(Finset.univ.erase m) : Set (Fin (r + 1)))
            (fun i => (S_col i).image (fun b => (i, b))) := by
          intro i _ j _ hij
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro ⟨a, b⟩ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, h1'⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
          exact hij ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
        rw [hpart, Finset.card_biUnion hdisj_col]
        have hper : ∀ i ∈ Finset.univ.erase m, ((S_col i).image (fun b => (i, b))).card =
            1 + if i ∈ D then 1 else 0 := fun i hi => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
          have hpos := hcol_pos i (Finset.mem_erase.mp hi).1
          have hle2 : (S_col i).card ≤ 2 := by
            have := Finset.card_le_univ (S_col i); simpa [Fintype.card_fin] using this
          by_cases hiD : i ∈ D
          · rw [ite_eq_left_iff.mpr (fun h => absurd hiD h), (Finset.mem_filter.mp hiD).2]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hiD)]
            have hne2 : (S_col i).card ≠ 2 := fun h2 => hiD (Finset.mem_filter.mpr ⟨hi, h2⟩)
            omega
        rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
          Finset.sum_boole, Nat.cast_id]
        have hfiltD : (Finset.univ.erase m).filter (· ∈ D) = D := by
          ext i; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
        rw [hfiltD]; omega
      have hD_le : D.card ≤ r := by
        have hle : D.card ≤ (Finset.univ.erase m).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin] at hle
        omega
      rw [hW_eq, Nat.add_sub_cancel_left]
      by_cases hD0 : D.card = 0
      · rw [hD0] at hH_le_pow ⊢; omega
      · have hD1 : 1 ≤ D.card := Nat.pos_of_ne_zero hD0
        have hpow_le : 2 ^ D.card ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hD_le
        have hmul_le : 2 ^ r - 1 ≤ (2 ^ r - 1) * D.card := Nat.le_mul_of_pos_right _ hD1
        omega
  refine ⟨⟨fun H hH => ?_, fun H hH hv hH1 => ?_⟩, hOrd_full⟩
  · have hsub : H ⊆ (crossEdges r \ rCliqueEdges r S₀).filter (fun e => e ⊆ vertsOfR H) := fun e he =>
      Finset.mem_filter.mpr ⟨hH he, fun v hv => mem_vertsOfR_iff.mpr ⟨e, he, hv⟩⟩
    simpa only [one_mul] using (Finset.card_le_card hsub).trans (hRooted_W (vertsOfR H))
  · simpa only [one_mul] using hOrd_full H (hH.trans Finset.sdiff_subset) hv hH1

end CrossPolytope

/-! ### Part 3: Compatible-Margin Integral Lifting & Cross-Polytope Chain Averaging -/

section PartiteSimplex

/-- An `(r+1)`-partite `r`-uniform edge set on disjoint color classes `P : Fin (r + 1) → Finset V`
is specified by a family of `r`-edges `E` where each edge picks one vertex from `r` distinct colors.
Equivalently, we represent a partite `r`-graph directly on `Σ i : Fin (r + 1), Fin (n i)`
(or via an `(r+1)`-coloring `col : V → Fin (r + 1)`). -/
def IsPartiteRGraph {V : Type*} [DecidableEq V] (r : ℕ) (col : V → Fin (r + 1))
    (E : Finset (Finset V)) : Prop :=
  IsRUniformEdgeSet r E ∧
  ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → col u ≠ col v

/-- Compatible margins for a family of `r`-faces `f : ∀ i : Fin (r + 1), (∀ j : Fin (r + 1), j ≠ i → Fin (n j)) → ℤ`:
for every proper subset `S ⊊ Fin (r + 1)` and any two colors `i₁, i₂ ∉ S`, summing `f i₁` over
coordinates outside `S ∪ {i₁}` gives the EXACT SAME marginal on `S` as summing `f i₂` over
coordinates outside `S ∪ {i₂}`!
This is equivalent to the existence of a single consistent marginal function `M : ∀ S, (∀ j ∈ S, Fin (n j)) → ℤ`
whose restriction to `S = Finset.univ.erase i` is `f i` and which satisfies the 1-step summing law. -/
structure CompatibleMargins (r : ℕ) (n : Fin (r + 1) → ℕ) where
  /-- Marginal value on every proper subset `S ⊊ Fin (r + 1)` evaluated on any full tuple
  `x : ∀ j : Fin (r + 1), Fin (n j)` (depending ONLY on the coordinates `j ∈ S`!). -/
  marg : Finset (Fin (r + 1)) → (∀ j : Fin (r + 1), Fin (n j)) → ℤ
  /-- `marg S x` depends only on `x j` for `j ∈ S`. -/
  indep : ∀ (S : Finset (Fin (r + 1))) (x y : ∀ j, Fin (n j)),
    (∀ j ∈ S, x j = y j) → marg S x = marg S y
  /-- One-step marginal compatibility: for any `S ⊊ Fin (r + 1)` and `i ∉ S`, if `S ∪ {i} ≠ univ`,
  summing `marg (insert i S)` over coordinate `i` yields `marg S`! -/
  sum_step : ∀ (S : Finset (Fin (r + 1))) (i : Fin (r + 1)),
    i ∉ S → insert i S ≠ Finset.univ →
    ∀ x : ∀ j, Fin (n j),
      (∑ a : Fin (n i), marg (insert i S) (Function.update x i a)) = marg S x

/-- **Elementary Compatible-Margin Inclusion-Exclusion Integral Lift (`HYPER.md` §V):**
Adding ONE fresh anchor `n i` to each nonempty color class `i : Fin (r + 1)` (so color `i` has
`n i + 1` points `Fin (n i + 1)` with anchor `Fin.last (n i)`), the explicit alternating sum
`W(x) = ∑_{S ⊊ Fin (r + 1)} (-1)^(r - |S|) * E_S(marg S)(x)`
is an integral signed weight on transversal `(r+1)`-blocks whose `i`-th `r`-shadow is EXACTLY
`marg (univ.erase i)` on original tuples and `0` on any tuple using an anchor! -/
noncomputable def compatibleLiftWeight {r : ℕ} {n : Fin (r + 1) → ℕ}
    (hn : ∀ j, 0 < n j) (cm : CompatibleMargins r n)
    (x : ∀ j : Fin (r + 1), Fin (n j + 1)) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).erase Finset.univ,
    ((-1 : ℤ) ^ (r - S.card)) *
      if h : (∀ j ∈ S, (x j).1 < n j) ∧ (∀ j ∉ S, x j = Fin.last (n j)) then
        cm.marg S (fun j => if hj : j ∈ S then ⟨(x j).1, h.1 j hj⟩ else ⟨0, hn j⟩)
      else 0

/-- **Exact Shadow Theorem for `compatibleLiftWeight`:**
For EVERY color `i : Fin (r + 1)` and EVERY partial tuple `x : ∀ j, Fin (n j + 1)`, summing
`compatibleLiftWeight hn cm (Function.update x i a)` over all `a : Fin (n i + 1)` equals:
- `cm.marg (Finset.univ.erase i) x_orig`, if EVERY `j ≠ i` is an original point `(x j).1 < n j`;
- `0`, if ANY `j ≠ i` is an anchor `Fin.last (n j)`!
This proves the elementary integral lifting of ANY compatible-margin `(r+1)`-partite `r`-graph
with ZERO external design theorem! -/
theorem compatibleLiftWeight_shadow {r : ℕ} {n : Fin (r + 1) → ℕ}
    (hn : ∀ j, 0 < n j) (cm : CompatibleMargins r n)
    (i : Fin (r + 1)) (x : ∀ j : Fin (r + 1), Fin (n j + 1)) :
    (∑ a : Fin (n i + 1), compatibleLiftWeight hn cm (Function.update x i a)) =
      if h : ∀ j : Fin (r + 1), j ≠ i → (x j).1 < n j then
        cm.marg (Finset.univ.erase i) (fun j => if hj : j ≠ i then ⟨(x j).1, h j hj⟩ else ⟨0, hn j⟩)
      else 0 := by
  classical
  -- Let `S₀` be the set of coordinates `j ≠ i` where `x j` is an original point (`< n j`).
  -- Notice that for ANY `S ⊊ univ`, the term `S` in `compatibleLiftWeight (update x i a)` is nonzero
  -- ONLY if `S \ {i} = S₀`!
  let S₀ : Finset (Fin (r + 1)) := (Finset.univ.erase i).filter (fun j => (x j).1 < n j)
  have hi_not_S0 : i ∉ S₀ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  -- Swap the two finite sums:
  unfold compatibleLiftWeight
  rw [Finset.sum_comm]
  -- Evaluate the inner sum over `a : Fin (n i + 1)` for a fixed proper subset `S ⊊ univ`:
  have hinner : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).erase Finset.univ,
      (∑ a : Fin (n i + 1), ((-1 : ℤ) ^ (r - S.card)) *
        if h : (∀ j ∈ S, (Function.update x i a j).1 < n j) ∧
               (∀ j ∉ S, Function.update x i a j = Fin.last (n j)) then
          cm.marg S (fun j => if hj : j ∈ S then ⟨(Function.update x i a j).1, h.1 j hj⟩ else ⟨0, hn j⟩)
        else 0) =
      if S = S₀ then
        ((-1 : ℤ) ^ (r - S₀.card)) *
          cm.marg S₀ (fun j => if hj : j ∈ S₀ then ⟨(x j).1, (Finset.mem_filter.mp hj).2⟩ else ⟨0, hn j⟩)
      else if S = insert i S₀ then
        ((-1 : ℤ) ^ (r - (insert i S₀).card)) *
          cm.marg S₀ (fun j => if hj : j ∈ S₀ then ⟨(x j).1, (Finset.mem_filter.mp hj).2⟩ else ⟨0, hn j⟩)
      else 0 := by
    intro S hS_prop
    have hS_ne_univ : S ≠ Finset.univ := (Finset.mem_erase.mp hS_prop).1
    rw [← Finset.mul_sum]
    by_cases hS_eq : S = S₀
    · subst hS_eq
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      congr 1
      -- Since `i ∉ S₀`, only `a = Fin.last (n i)` satisfies `∀ j ∉ S₀, update x i a j = Fin.last (n j)`!
      rw [Finset.sum_eq_single (Fin.last (n i))]
      · have hcond : (∀ j ∈ S₀, (Function.update x i (Fin.last (n i)) j).1 < n j) ∧
            (∀ j ∉ S₀, Function.update x i (Fin.last (n i)) j = Fin.last (n j)) := by
          constructor
          · intro j hj
            have hji : j ≠ i := fun h => hi_not_S0 (h ▸ hj)
            rw [Function.update_of_ne hji]; exact (Finset.mem_filter.mp hj).2
          · intro j hj
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji]
              have hnotlt : ¬ (x j).1 < n j := fun hlt =>
                hj (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hlt⟩)
              apply Fin.ext; dsimp [Fin.last]; have := (x j).2; omega
        split_ifs
        refine cm.indep S₀ _ _ fun j hj => ?_
        have hji : j ≠ i := fun h => hi_not_S0 (h ▸ hj)
        simp only [hj, ↓reduceDIte]
        apply Fin.ext; simp [Function.update_of_ne hji]
      · intro a _ hne
        refine dite_eq_right_iff.mpr fun h => absurd ?_ hne
        have := h.2 i hi_not_S0; simpa using this
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hS_ins : S = insert i S₀
      · subst hS_ins
        rw [ite_eq_right_iff.mpr (fun h => absurd h hS_eq), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        congr 1
        -- Since `i ∈ insert i S₀`, only `a` with `a.1 < n i` contribute, and `Fin.last (n i)` gives `0`!
        let x₀ : ∀ j : Fin (r + 1), Fin (n j) :=
          fun j => if hj : j ∈ S₀ then ⟨(x j).1, (Finset.mem_filter.mp hj).2⟩ else ⟨0, hn j⟩
        rw [← cm.sum_step S₀ i hi_not_S0 hS_ne_univ x₀]
        -- Match `a : Fin (n i + 1)` with `a.1 < n i` to `a' : Fin (n i)` via `Fin.sum_univ_castSucc`!
        rw [Fin.sum_univ_castSucc]
        have hlast0 : (if h : (∀ j ∈ insert i S₀, (Function.update x i (Fin.last (n i)) j).1 < n j) ∧
            (∀ j ∉ insert i S₀, Function.update x i (Fin.last (n i)) j = Fin.last (n j)) then
            cm.marg (insert i S₀) (fun j => if hj : j ∈ insert i S₀ then
              ⟨(Function.update x i (Fin.last (n i)) j).1, h.1 j hj⟩ else ⟨0, hn j⟩) else 0) = 0 := by
          refine dite_eq_right_iff.mpr fun h => ?_
          have := h.1 i (Finset.mem_insert_self i S₀)
          simp [Fin.last] at this
        rw [hlast0, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcond : (∀ j ∈ insert i S₀, (Function.update x i a.castSucc j).1 < n j) ∧
            (∀ j ∉ insert i S₀, Function.update x i a.castSucc j = Fin.last (n j)) := by
          constructor
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjS0
            · simp
            · have hji : j ≠ i := fun h => hi_not_S0 (h ▸ hjS0)
              rw [Function.update_of_ne hji]; exact (Finset.mem_filter.mp hjS0).2
          · intro j hj
            have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i S₀)
            have hjnotS0 : j ∉ S₀ := fun h => hj (Finset.mem_insert_of_mem h)
            rw [Function.update_of_ne hji]
            have hnotlt : ¬ (x j).1 < n j := fun hlt =>
              hjnotS0 (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hlt⟩)
            apply Fin.ext; dsimp [Fin.last]; have := (x j).2; omega
        split_ifs
        refine cm.indep (insert i S₀) _ _ fun j hj => ?_
        simp only [hj, ↓reduceDIte]
        by_cases hji : j = i
        · subst hji; apply Fin.ext; simp
        · have hjS0 : j ∈ S₀ := (Finset.mem_insert.mp hj).resolve_left hji
          apply Fin.ext; simp [x₀, hjS0, Function.update_of_ne hji]
      · -- Neither `S = S₀` nor `S = insert i S₀`: `S.erase i ≠ S₀`, so EVERY `a` fails the condition!
        rw [ite_eq_right_iff.mpr (fun h => absurd h hS_eq),
            ite_eq_right_iff.mpr (fun h => absurd h hS_ins)]
        have hzero : ∀ a : Fin (n i + 1),
            (if h : (∀ j ∈ S, (Function.update x i a j).1 < n j) ∧
                (∀ j ∉ S, Function.update x i a j = Fin.last (n j)) then
              cm.marg S (fun j => if hj : j ∈ S then ⟨(Function.update x i a j).1, h.1 j hj⟩ else ⟨0, hn j⟩)
            else 0) = 0 := by
          intro a; refine dite_eq_right_iff.mpr fun h => ?_
          have hS_er : S.erase i = S₀ := by
            ext j; simp only [Finset.mem_erase, S₀, Finset.mem_filter, Finset.mem_univ, and_true]
            constructor
            · rintro ⟨hji, hjS⟩
              have := h.1 j hjS; rw [Function.update_of_ne hji] at this; exact ⟨hji, this⟩
            · rintro ⟨hji, hlt⟩
              refine ⟨hji, ?_⟩
              by_contra hjNotS
              have := h.2 j hjNotS; rw [Function.update_of_ne hji] at this
              have hv := congrArg Fin.val this; dsimp [Fin.last] at hv; omega
          by_cases hiS : i ∈ S
          · exact absurd (by rw [← hS_er, Finset.insert_erase hiS]) hS_ins
          · exact absurd (by rw [← hS_er, Finset.erase_eq_of_notMem hiS]) hS_eq
        rw [Finset.sum_congr rfl fun a _ => hzero a, Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  -- Now compare `S₀` with `Finset.univ.erase i`!
  by_cases hfull : ∀ j : Fin (r + 1), j ≠ i → (x j).1 < n j
  · -- Full original tuple: `S₀ = Finset.univ.erase i`, so `insert i S₀ = Finset.univ` is NOT in the sum!
    -- Only `S = S₀` survives, with sign `(-1)^(r - r) = 1`!
    have hS0_eq : S₀ = Finset.univ.erase i := by
      ext j; simp only [S₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h.1, fun hji => ⟨hji, hfull j hji⟩⟩
    have hS0_mem : S₀ ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).erase Finset.univ :=
      Finset.mem_erase.mpr ⟨fun h => hi_not_S0 (h ▸ Finset.mem_univ i), Finset.mem_univ _⟩
    have hins_eq : insert i S₀ = Finset.univ := by rw [hS0_eq, Finset.insert_erase (Finset.mem_univ i)]
    rw [Finset.sum_eq_single S₀]
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      split_ifs
      have hcardS0 : S₀.card = r := by
        rw [hS0_eq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
      rw [hcardS0, Nat.sub_self, pow_zero, one_mul]
      refine (cm.indep S₀ _ _ fun j hj => ?_).trans (by rw [hS0_eq])
      have hji : j ≠ i := fun h => hi_not_S0 (h ▸ hj)
      simp [hj, hji]
    · intro S hS hSne
      have hSne_ins : S ≠ insert i S₀ := by rw [hins_eq]; exact (Finset.mem_erase.mp hS).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h hSne),
          ite_eq_right_iff.mpr (fun h => absurd h hSne_ins)]
    · intro h; exact absurd hS0_mem h
  · -- At least one `j ≠ i` is an anchor: BOTH `S₀` and `insert i S₀` are proper subsets of `univ`!
    -- Their signs `(-1)^(r - |S₀|)` and `(-1)^(r - (|S₀| + 1))` are EXACT OPPOSITES, so they cancel to `0`!
    rw [dite_eq_right_iff.mpr (fun h => absurd h hfull)]
    have hS0_lt : S₀.card < r := by
      have hsub : S₀ ⊂ Finset.univ.erase i := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun hEq => hfull fun j hji => ?_⟩
        have : j ∈ S₀ := hEq ▸ Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        exact (Finset.mem_filter.mp this).2
      have hlt := Finset.card_lt_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hlt
      omega
    have hS0_mem : S₀ ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).erase Finset.univ :=
      Finset.mem_erase.mpr ⟨fun h => hi_not_S0 (h ▸ Finset.mem_univ i), Finset.mem_univ _⟩
    have hins_mem : insert i S₀ ∈ (Finset.univ : Finset (Finset (Fin (r + 1)))).erase Finset.univ := by
      refine Finset.mem_erase.mpr ⟨fun hEq => ?_, Finset.mem_univ _⟩
      have hc := congrArg Finset.card hEq
      rw [Finset.card_insert_of_notMem hi_not_S0, Finset.card_univ, Fintype.card_fin] at hc; omega
    have hpair_sub : ({S₀, insert i S₀} : Finset (Finset (Fin (r + 1)))) ⊆
        (Finset.univ : Finset (Finset (Fin (r + 1)))).erase Finset.univ := by
      intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hpair_sub]
    · have hne_pair : S₀ ≠ insert i S₀ := fun h => hi_not_S0 (h ▸ Finset.mem_insert_self i S₀)
      rw [Finset.sum_pair hne_pair,
        ite_eq_left_iff.mpr (fun h => absurd rfl h),
        ite_eq_right_iff.mpr (fun h => absurd h hne_pair.symm),
        ite_eq_left_iff.mpr (fun h => absurd rfl h),
        Finset.card_insert_of_notMem hi_not_S0]
      have hexp : r - S₀.card = (r - (S₀.card + 1)) + 1 := by omega
      rw [hexp, pow_succ]; ring
    · intro S _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot.1),
          ite_eq_right_iff.mpr (fun h => absurd h hnot.2)]

/-- **Cross-Polytope `m`-Chain Density Averaging Theorem (`HYPER.md` §III–IV):**
For any `r ≥ 2`, `m ≥ 2`, and `m` cross-polytope hinge steps `E_0, ..., E_{m-1}` sharing only
consecutive intermediate blocks `S_1, ..., S_{m-1}` (with `S_0, S_m` external roots, each vertex
outside `S_0 ∪ S_m` lying in at most `2` steps, and each step `k` losing at most `2^r - 1`
additive edges when deferred last and `0` when it has no active non-external vertex):
the union satisfies BOTH rooted and ordinary `r`-density at
`2^r - 1 + 2 * (r + 1) * (2^r - 1) / m`! -/
theorem cross_polytope_chain_averaging {V : Type*} [DecidableEq V] {r m : ℕ}
    (hr : 2 ≤ r) (hm : 2 ≤ m)
    (E : Fin m → Finset (Finset V)) (R : Finset V) (stepVerts : Fin m → Finset V)
    (hUnif : ∀ k : Fin m, IsRUniformEdgeSet r (E k))
    (hstep_loss : ∀ (H : Finset (Finset V)), H ⊆ Finset.univ.biUnion E →
      ∀ k : Fin m,
        H.card ≤ (2 ^ r - 1) * (vertsOfR H \ R).card +
          if (vertsOfR H ∩ (stepVerts k \ R)).Nonempty then (2 ^ r - 1) else 0)
    (hstep_ord : ∀ (H : Finset (Finset V)), H ⊆ Finset.univ.biUnion E →
      r ≤ (vertsOfR H).card → 1 ≤ H.card →
      ∀ k : Fin m,
        H.card - 1 ≤ (2 ^ r - 1) * ((vertsOfR H).card - r) +
          if (vertsOfR H ∩ (stepVerts k \ R)).Nonempty then (2 ^ r - 1) else 0)
    (hcover_two : ∀ v : V, v ∉ R → (Finset.univ.filter (fun k : Fin m => v ∈ stepVerts k)).card ≤ 2) :
    HasRootedRDensity r (Finset.univ.biUnion E) R
      ((2 ^ r - 1) * (m + 2 * (r + 1))) m := by
  classical
  -- Key pigeonhole lemma: for ANY `H`, there exists `k : Fin m` such that
  -- `m * (if (vertsOfR H ∩ (stepVerts k \ R)).Nonempty then 1 else 0) ≤ 2 * (vertsOfR H \ R).card`!
  have hpigeon : ∀ (H : Finset (Finset V)),
      ∃ k : Fin m,
        m * (if (vertsOfR H ∩ (stepVerts k \ R)).Nonempty then 1 else 0) ≤
          2 * (vertsOfR H \ R).card := by
    intro H
    let ind (k : Fin m) : ℕ := if (vertsOfR H ∩ (stepVerts k \ R)).Nonempty then 1 else 0
    have hsum_le : ∑ k : Fin m, ind k ≤ 2 * (vertsOfR H \ R).card := by
      have h1 : ∀ k : Fin m, ind k ≤ (vertsOfR H ∩ (stepVerts k \ R)).card := fun k => by
        dsimp only [ind]; split_ifs with hne
        · exact hne.card_pos
        · exact Nat.zero_le _
      calc ∑ k : Fin m, ind k
          ≤ ∑ k : Fin m, (vertsOfR H ∩ (stepVerts k \ R)).card := Finset.sum_le_sum fun k _ => h1 k
        _ = ∑ k : Fin m, ∑ v ∈ vertsOfR H \ R, if v ∈ stepVerts k then 1 else 0 :=
            Finset.sum_congr rfl fun k _ => by
              rw [← Finset.card_filter]; congr 1; ext v
              simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]; tauto
        _ = ∑ v ∈ vertsOfR H \ R, ∑ k : Fin m, if v ∈ stepVerts k then 1 else 0 := Finset.sum_comm
        _ = ∑ v ∈ vertsOfR H \ R, (Finset.univ.filter (fun k : Fin m => v ∈ stepVerts k)).card :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
        _ ≤ ∑ _v ∈ vertsOfR H \ R, 2 := Finset.sum_le_sum fun v hv => hcover_two v (Finset.mem_sdiff.mp hv).2
        _ = 2 * (vertsOfR H \ R).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image Finset.univ ind hne_univ
    refine ⟨k₀, ?_⟩
    have hmul : m * ind k₀ ≤ ∑ k : Fin m, ind k := by
      calc m * ind k₀ = ∑ _k : Fin m, ind k₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ k : Fin m, ind k := Finset.sum_le_sum fun k _ => hk₀_min k (Finset.mem_univ k)
    exact hmul.trans hsum_le
  constructor
  · intro H hH
    obtain ⟨k₀, hk₀⟩ := hpigeon H
    have hstep := hstep_loss H hH k₀
    have hmul := Nat.mul_le_mul_left m hstep
    have hr1 : 2 ≤ 2 * (r + 1) := by omega
    have hite : m * (if (vertsOfR H ∩ (stepVerts k₀ \ R)).Nonempty then (2 ^ r - 1) else 0) =
        (2 ^ r - 1) * (m * if (vertsOfR H ∩ (stepVerts k₀ \ R)).Nonempty then 1 else 0) := by
      split_ifs <;> ring
    rw [mul_add, hite] at hmul
    have h2 : (2 ^ r - 1) * (m * if (vertsOfR H ∩ (stepVerts k₀ \ R)).Nonempty then 1 else 0) ≤
        (2 ^ r - 1) * (2 * (vertsOfR H \ R).card) := Nat.mul_le_mul_left _ hk₀
    have h3 : (2 ^ r - 1) * (2 * (vertsOfR H \ R).card) ≤
        (2 ^ r - 1) * (2 * (r + 1) * (vertsOfR H \ R).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    calc m * H.card
        ≤ m * ((2 ^ r - 1) * (vertsOfR H \ R).card) +
          (2 ^ r - 1) * (2 * (r + 1) * (vertsOfR H \ R).card) := by omega
      _ = (2 ^ r - 1) * (m + 2 * (r + 1)) * (vertsOfR H \ R).card := by ring
  · intro H hH hv hH1
    by_cases hv_eq : (vertsOfR H).card = r
    · -- Since `E` is `r`-uniform, every `e ∈ H` has `e ⊆ vertsOfR H` and `e.card = r = (vertsOfR H).card`,
      -- forcing `e = vertsOfR H`, hence `H.card ≤ 1` and `H.card - 1 = 0`!
      have hH_le1 : H.card ≤ 1 := by
        have hsub_sing : H ⊆ {vertsOfR H} := fun e he => by
          rw [Finset.mem_singleton]
          have heU := hH he
          rcases Finset.mem_biUnion.mp heU with ⟨k, _, heEk⟩
          have hcard_e : e.card = r := hUnif k e heEk
          have he_sub : e ⊆ vertsOfR H := fun v hv' => mem_vertsOfR_iff.mpr ⟨e, he, hv'⟩
          exact Finset.eq_of_subset_of_card_le he_sub (by rw [hcard_e, hv_eq])
        exact (Finset.card_le_card hsub_sing).trans (by simp)
      have h0 : H.card - 1 = 0 := by omega
      rw [h0, mul_zero]; exact Nat.zero_le _
    · have hv1 : r + 1 ≤ (vertsOfR H).card := by omega
      obtain ⟨k₀, hk₀⟩ := hpigeon H
      have hstep := hstep_ord H hH hv hH1 k₀
      have hmul := Nat.mul_le_mul_left m hstep
      have hite : m * (if (vertsOfR H ∩ (stepVerts k₀ \ R)).Nonempty then (2 ^ r - 1) else 0) =
          (2 ^ r - 1) * (m * if (vertsOfR H ∩ (stepVerts k₀ \ R)).Nonempty then 1 else 0) := by
        split_ifs <;> ring
      rw [mul_add, hite] at hmul
      have hVR : (vertsOfR H \ R).card ≤ (vertsOfR H).card := Finset.card_le_card Finset.sdiff_subset
      have hV_bound : (vertsOfR H).card ≤ (r + 1) * ((vertsOfR H).card - r) := by
        have : (vertsOfR H).card = ((vertsOfR H).card - r) + r := by omega
        nlinarith
      have h2 : (2 ^ r - 1) * (m * if (vertsOfR H ∩ (stepVerts k₀ \ R)).Nonempty then 1 else 0) ≤
          (2 ^ r - 1) * (2 * (r + 1) * ((vertsOfR H).card - r)) := by
        refine Nat.mul_le_mul_left _ (hk₀.trans ?_)
        calc 2 * (vertsOfR H \ R).card ≤ 2 * (vertsOfR H).card := Nat.mul_le_mul_left 2 hVR
          _ ≤ 2 * ((r + 1) * ((vertsOfR H).card - r)) := Nat.mul_le_mul_left 2 hV_bound
          _ = 2 * (r + 1) * ((vertsOfR H).card - r) := by ring
      calc m * (H.card - 1)
          ≤ m * ((2 ^ r - 1) * ((vertsOfR H).card - r)) +
            (2 ^ r - 1) * (2 * (r + 1) * ((vertsOfR H).card - r)) := by omega
        _ = (2 ^ r - 1) * (m + 2 * (r + 1)) * ((vertsOfR H).card - r) := by ring

end PartiteSimplex

/-! ### Part 4: Exact Holonomy Elimination Inequalities (`56/9`, `19/3`, `21/2`, `2^r - 1`, `7` Hook) -/

section HolonomyElimination

/-- **3-Line Holonomy Elimination Theorem (`56/9` Barrier for Unrestricted `K_4^(3)`):**
Given any connected closed `K_4^(3)`-trade with `v` vertices, `e` triples, `P_tilde` pair-cycles,
and a finite `N`-sheet simplicial cover (`N ≥ 1`) with `v_hat` lifted vertices and `P_hat` lifted
pairs satisfying:
1. `N * e + 2 * v_hat ≥ 2 * N * P_tilde` (vertex-link Euler sum on the cover),
2. `9 * v_hat ≤ 2 * P_hat + 24` (3-rigidity / Fogelsanger on the 3-rigid cover graphs),
3. `P_hat ≤ N * P_tilde` (cover projection bound),
4. `4 * v ≤ P_tilde + 10` (4-rigidity / Fogelsanger on the 1-skeleton),
we deduce BOTH:
- `9 * N * e + 48 ≥ 14 * N * P_tilde` (i.e. `9e ≥ 14 P̃ - 48/N`), AND
- `9 * e + 188 ≥ 56 * v` (i.e. `e ≥ (56/9) v - 188/9`, strictly beating `56/9` on `∇K_4^(3)`!). -/
theorem holonomy_elimination_56_9 {N e v v_hat P_tilde P_hat : ℕ}
    (hN : 1 ≤ N)
    (h1 : 2 * N * P_tilde ≤ N * e + 2 * v_hat)
    (h2 : 9 * v_hat ≤ 2 * P_hat + 24)
    (h3 : P_hat ≤ N * P_tilde)
    (h4 : 4 * v ≤ P_tilde + 10) :
    14 * N * P_tilde ≤ 9 * N * e + 48 ∧ 56 * v ≤ 9 * e + 188 := by
  have hA : 14 * N * P_tilde ≤ 9 * N * e + 48 := by nlinarith
  have hB : 56 * N * v ≤ 9 * N * e + 140 * N + 48 := by nlinarith
  have hC : 56 * N * v ≤ (9 * e + 188) * N := by
    calc 56 * N * v ≤ 9 * N * e + 140 * N + 48 := hB
      _ ≤ 9 * N * e + 140 * N + 48 * N := by nlinarith
      _ = (9 * e + 188) * N := by ring
  have hD : 56 * v ≤ 9 * e + 188 := by
    have hC' : N * (56 * v) ≤ N * (9 * e + 188) := by linarith
    exact Nat.le_of_mul_le_mul_left hC' (by omega)
  exact ⟨hA, hD⟩

/-- **4-Sheet Cover Holonomy Elimination Theorem (`19/3` Barrier for Unrestricted `K_4^(3)`):**
For any connected closed `K_4^(3)`-trade on vertex set `W` (`v = |W|`),
with link Euler characteristics `χ : W → ℤ`, holonomy orbit counts `o : W → ℤ`, and pair-cycle
count `P_tilde : ℤ` satisfying:
1. `e = 2 * P_tilde - ∑ w ∈ W, χ w` (link Euler identity),
2. `2 * P_tilde ≥ 3 * ∑ w ∈ W, o w - 24` (4-sheet cover Fogelsanger 3-rigidity),
3. `2 * P_tilde ≥ 8 * W.card - 20` (Fogelsanger 4-rigidity),
4. Pointwise surface classification `∀ w ∈ W, 3 * o w - 3 * χ w ≥ 3`
   (spheres `χ = 2, o = 3`: `9 - 6 = 3`; `RP²` `χ = 1, o ≥ 2`: `≥ 6 - 3 = 3`; `χ ≤ 0, o ≥ 1`: `≥ 3`),
we deduce `3 * e ≥ 19 * |W| - 64`! -/
theorem holonomy_elimination_19_3 {V : Type*} [DecidableEq V]
    (W : Finset V) (χ o : V → ℤ) (e P_tilde : ℤ)
    (hEuler : e = 2 * P_tilde - ∑ w ∈ W, χ w)
    (hCover : 3 * (∑ w ∈ W, o w) - 24 ≤ 2 * P_tilde)
    (hRigid : 8 * (W.card : ℤ) - 20 ≤ 2 * P_tilde)
    (hClass : ∀ w ∈ W, 3 ≤ 3 * o w - 3 * χ w) :
    19 * (W.card : ℤ) - 64 ≤ 3 * e := by
  have hsum : 3 * (W.card : ℤ) ≤ 3 * (∑ w ∈ W, o w) - 3 * (∑ w ∈ W, χ w) := by
    calc 3 * (W.card : ℤ) = ∑ _w ∈ W, (3 : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ W, (3 * o w - 3 * χ w) := Finset.sum_le_sum hClass
      _ = 3 * (∑ w ∈ W, o w) - 3 * (∑ w ∈ W, χ w) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- **Holonomy Defect Theorem (Exact `7` Reduction):**
For every connected closed `K_4^(3)`-trade satisfying the link Euler identity and the 4-sheet cover
3-rigidity bound `2 * P_tilde ≥ 3 * ∑ o w - 24`:
`e ≥ 7 * |W| - 24 - ∑ w ∈ W, max 0 (7 + χ w - 3 * o w)`.
In particular, if EVERY vertex link has trivial color holonomy (`3 * o w ≥ 7 + χ w`, which holds
for spheres `o = 3, χ = 2` and all holonomy-free higher-genus surfaces `o = 3, χ ≤ 2`), then
`e ≥ 7 * |W| - 24` (EXACT sharp cross-polytope bound)! -/
theorem holonomy_defect_theorem {V : Type*} [DecidableEq V]
    (W : Finset V) (χ o : V → ℤ) (e P_tilde : ℤ)
    (hEuler : e = 2 * P_tilde - ∑ w ∈ W, χ w)
    (hCover : 3 * (∑ w ∈ W, o w) - 24 ≤ 2 * P_tilde) :
    7 * (W.card : ℤ) - 24 - ∑ w ∈ W, max 0 (7 + χ w - 3 * o w) ≤ e := by
  have hpt : ∀ w ∈ W, 7 - max 0 (7 + χ w - 3 * o w) ≤ 3 * o w - χ w := by
    intro w _
    have := le_max_right (0 : ℤ) (7 + χ w - 3 * o w)
    linarith
  have hsum : 7 * (W.card : ℤ) - ∑ w ∈ W, max 0 (7 + χ w - 3 * o w) ≤
      3 * (∑ w ∈ W, o w) - ∑ w ∈ W, χ w := by
    calc 7 * (W.card : ℤ) - ∑ w ∈ W, max 0 (7 + χ w - 3 * o w)
        = ∑ w ∈ W, (7 - max 0 (7 + χ w - 3 * o w)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ W, (3 * o w - χ w) := Finset.sum_le_sum hpt
      _ = 3 * (∑ w ∈ W, o w) - ∑ w ∈ W, χ w := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

theorem holonomy_free_exact_seven {V : Type*} [DecidableEq V]
    (W : Finset V) (χ o : V → ℤ) (e P_tilde : ℤ)
    (hEuler : e = 2 * P_tilde - ∑ w ∈ W, χ w)
    (hCover : 3 * (∑ w ∈ W, o w) - 24 ≤ 2 * P_tilde)
    (hFree : ∀ w ∈ W, 7 + χ w ≤ 3 * o w) :
    7 * (W.card : ℤ) - 24 ≤ e := by
  have h := holonomy_defect_theorem W χ o e P_tilde hEuler hCover
  have hzero : ∑ w ∈ W, max (0 : ℤ) (7 + χ w - 3 * o w) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    exact max_eq_left (by have := hFree w hw; linarith)
  linarith

/-- **Dimension-4 Link Recurrence (`21/2` Barrier for Unrestricted `K_5^(4)`):**
Summing the `19/3` bound `3 * e_w ≥ 19 * v_w - 64` over all `v` vertices of a connected closed
`K_5^(4)`-trade (where `∑ e_w = 4 * e`, `∑ v_w = 2 * P`, and Fogelsanger 5-rigidity gives
`P ≥ 5 * v - 15`) yields `2 * e ≥ 21 * v - 95` (strictly beating `21/2` on `∇K_5^(4)`)! -/
theorem simplex_r4_elimination_21_2 {e v P : ℕ}
    (hLinkSum : 38 * P ≤ 12 * e + 64 * v)
    (hRigid5 : 5 * v ≤ P + 15) :
    21 * v ≤ 2 * e + 95 := by
  omega

/-- **Inductive Partite Simplex Lower-Bound Step (`HYPER.md` §V via Oba's Balanced LBT):**
If every vertex link of an `(r+1)`-partite connected closed `K_{r+1}^{(r)}`-trade satisfies the
inductive bound `e_w ≥ (2^(r-1) - 1) * v_w - r * (2^(r-1) - 2)` (so summing over all `v` vertices
gives `r * e ≥ 2 * (2^(r-1) - 1) * P - r * (2^(r-1) - 2) * v`), and Oba's balanced minimal-cycle
LBT gives `2 * P ≥ 3 * r * v - 2 * r * (r + 1)`, then:
`e ≥ (2^r - 1) * v - (r + 1) * (2^r - 2)`! -/
theorem partite_simplex_inductive_step {r e v P : ℕ} (hr : 2 ≤ r)
    (hLinkSum : 2 * (2 ^ (r - 1) - 1) * P ≤ r * e + r * (2 ^ (r - 1) - 2) * v)
    (hOba : 3 * r * v ≤ 2 * P + 2 * r * (r + 1)) :
    (2 ^ r - 1) * v ≤ e + (r + 1) * (2 ^ r - 2) := by
  have hp1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  have hp2 : 2 ≤ 2 ^ (r - 1) := by
    have : 1 ≤ r - 1 := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) this
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ]; ring
  have hZ : (((2 ^ r - 1) * v : ℕ) : ℤ) ≤ ((e + (r + 1) * (2 ^ r - 2) : ℕ) : ℤ) := by
    have hL : ((2 * (2 ^ (r - 1) - 1) * P : ℕ) : ℤ) ≤ ((r * e + r * (2 ^ (r - 1) - 2) * v : ℕ) : ℤ) := by
      exact_mod_cast hLinkSum
    have hO : ((3 * r * v : ℕ) : ℤ) ≤ ((2 * P + 2 * r * (r + 1) : ℕ) : ℤ) := by
      exact_mod_cast hOba
    have hr_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast (by omega : 0 < r)
    have h2r_ge2 : 2 ≤ 2 ^ r := by omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ r),
      Nat.cast_sub h2r_ge2]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hp1, Nat.cast_sub hp2] at hL
    push_cast at hL hO ⊢
    have h2rZ : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by exact_mod_cast h2r
    have hcoeff_nn : (0 : ℤ) ≤ (2 : ℤ) ^ (r - 1) - 1 := by
      have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (r - 1) := by exact_mod_cast hp1
      linarith
    have hmulO : (3 * (r : ℤ) * (v : ℤ) - 2 * (r : ℤ) * ((r : ℤ) + 1)) * ((2 : ℤ) ^ (r - 1) - 1) ≤
        2 * (P : ℤ) * ((2 : ℤ) ^ (r - 1) - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hcoeff_nn
    have hcomb : (r : ℤ) * (((2 : ℤ) ^ r - 1) * (v : ℤ)) ≤
        (r : ℤ) * ((e : ℤ) + ((r : ℤ) + 1) * ((2 : ℤ) ^ r - 2)) := by
      rw [h2rZ]; nlinarith
    nlinarith
  exact_mod_cast hZ

/-- **General Affine-Trade-to-Strict-Absorber Doubling Surplus Theorem:**
Suppose every connected closed trade satisfies `b * v ≤ a * e + c` (`a > 0`), and we double an
active absorber component `(e_H, u)` over a prescribed leave `(v_L, e_L)` whose doubled trade has
`v_dbl = 2 * u + v_L` vertices and `e_dbl = 2 * e_H + e_L` edges.
If the leave satisfies the strict surplus condition `a * e_L + c < b * v_L` (and `1 ≤ u`), then
the active rooted density is STRICTLY GREATER than `b / a`:
`b / a < e_H / u`!
Directly instantiates strict non-attainment for `56/9`, `19/3`, `21/2`, `2^r - 1`, and `7`! -/
theorem simplex_doubling_strict_surplus {a b c e_H u v_L e_L : ℕ}
    (ha : 0 < a) (hu : 0 < u)
    (hDouble : b * (2 * u + v_L) ≤ a * (2 * e_H + e_L) + c)
    (hSurplus : a * e_L + c < b * v_L) :
    (b : ℝ) / (a : ℝ) < (e_H : ℝ) / (u : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hstrict : b * u < a * e_H := by nlinarith
  have hstrictR : (b : ℝ) * (u : ℝ) < (a : ℝ) * (e_H : ℝ) := by exact_mod_cast hstrict
  rw [div_lt_div_iff₀ haR huR]
  linarith

/-- Concrete surplus verifications for all four flagship leaves:
1. `∇K_4^(3)` (`v_L = 8, e_L = 12`) at `56/9` (`c = 188`), `19/3` (`c = 64`), and `7` (`c = 24`);
2. `∇K_5^(4)` (`v_L = 10, e_L = 20`) at `21/2` (`c = 95`);
3. The 1-`b` `(r+1)`-partite simplex leave (`v_L = 2(r+1), e_L = r(r+1)`) at `2^r - 1`
   (`c = (r + 1) * (2^r - 2)`), for EVERY `r ≥ 2`! -/
theorem flagship_simplex_doubling_surpluses (r : ℕ) (hr : 2 ≤ r) :
    (9 * 12 + 188 < 56 * 8) ∧
    (3 * 12 + 64 < 19 * 8) ∧
    (1 * 12 + 24 < 7 * 8) ∧
    (2 * 20 + 95 < 21 * 10) ∧
    (1 * (r * (r + 1)) + (r + 1) * (2 ^ r - 2) < (2 ^ r - 1) * (2 * (r + 1))) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have h2r_gt : r < 2 ^ r := Nat.lt_two_pow_self
  have h2r_ge2 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hZ : ((1 * (r * (r + 1)) + (r + 1) * (2 ^ r - 2) : ℕ) : ℤ) <
      (((2 ^ r - 1) * (2 * (r + 1)) : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h2r_ge2,
      Nat.cast_sub (by omega : 1 ≤ 2 ^ r)]
    push_cast
    have hr_lt : (r : ℤ) < (2 : ℤ) ^ r := by exact_mod_cast h2r_gt
    have hr_pos : (0 : ℤ) < (r : ℤ) + 1 := by positivity
    nlinarith
  exact_mod_cast hZ

end HolonomyElimination

end DKPAbsorberBarrier.SimplexHypergraphBarrier

end

