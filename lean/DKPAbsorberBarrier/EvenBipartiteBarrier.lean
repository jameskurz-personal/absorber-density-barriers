module

public import DKPAbsorberBarrier.CycleDensityBarrier
public import Mathlib.Tactic

/-!
# Exact Complete Bipartite Absorber Density Barrier: `d_abs(K_{2,t}) = 2` for ALL `t ≥ 2`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Formalizes the exact absorber density threshold for EVERY complete bipartite graph `K_{2,t}`
(`t ≥ 2`, covering BOTH even `K_{2,2j}` AND odd `K_{2,2j+1}` via the unified `ZMod 2` path-group
cycle-space rank theorem and the alternating Euler-tour
transformer):

1. **Definitions (`Part 1`):** `k2tEdges`, `IsK2t`, `IsK2tDecomp`, `IsK2tDivisible`,
   `IsK2tAbsorber`, `AdmissibleK2t`, `dAbsK2t`.
2. **Exact Lower Bound & Strict Non-Attainment for ALL `t ≥ 2` (`Part 2`):**
   - `k2t_even_absorber_strict_barrier`: Direct `C_4`-refinement reduction for all even `t = 2j`
     (`j ≥ 1`), proving `2 * u + (4 * j - 2) ≤ e` on `C_{8j}`.
   - `k2t_t3_slot_kernel_bound`: Exact binary slot-counting rank/nullity bound for `t = 3`
     (`2 * finrank (ker A) ≤ P` for any `P`-row binary matrix with `≤ 3` slots per row and
     `≥ 4` slots per column).
   - `k2t_absorber_strict_barrier_all_t`: Unified ALL `t ≥ 2` `ZMod 2` path-group cycle-space
     rank barrier on `C_{4t}`, proving `2 * u + (2 * t - 2) ≤ e` and hence strict non-attainment
     `admissibleK2t_gt_two (ht : 2 ≤ t) (h : AdmissibleK2t t r) : 2 < r` and `dAbsK2t_ge_two`!
3. **Exact Upper Bound `d_abs(K_{2,t}) ≤ 2` for ALL `t ≥ 2` (`Part 3`):**
   - Rooted 2-degenerate padding `Z` + decomposable final graph `E_final` + `h`-step alternating
     Euler-tour transformer chain (`h ≥ 4` even) with averaging over `h - 3` fresh-fresh layers,
     proving `admissibleK2t_add_eps`, **`dAbsK2t_eq_two (ht : 2 ≤ t) : dAbsK2t t = 2`**, and
     **`dAbsK2t_even_eq_two (hj : 1 ≤ j) : dAbsK2t (2 * j) = 2`**!
-/

@[expose] public section

namespace DKPAbsorberBarrier.EvenBipartiteBarrier

open Finset Matrix CycleDensityBarrier

/-! ### Part 1: `K_{2,t}` Copies, Decompositions, Divisibility, Absorbers, and `d_abs(K_{2,t})` -/

section K2tDefs

variable {V : Type*} [DecidableEq V]

/-- Edge set of a `K_{2,t}` copy with hubs `u, v` and middle set `M`:
all `2 * |M|` edges `{u, m}` and `{v, m}` for `m ∈ M`. -/
def k2tEdges (u v : V) (M : Finset V) : Finset (Finset V) :=
  M.image (fun m => ({u, m} : Finset V)) ∪ M.image (fun m => ({v, m} : Finset V))

/-- An edge set `K` is a simple `K_{2,t}` copy (`t ≥ 2`) if `K = k2tEdges u v M` for distinct
hubs `u ≠ v` outside a `t`-element set `M`. -/
def IsK2t (t : ℕ) (K : Finset (Finset V)) : Prop :=
  2 ≤ t ∧ ∃ (u v : V) (M : Finset V), u ≠ v ∧ u ∉ M ∧ v ∉ M ∧ M.card = t ∧ K = k2tEdges u v M

/-- A `K_{2,t}`-decomposition of a simple edge set `E` is a collection `B` of edge-disjoint
`K_{2,t}` copies whose union is `E`. -/
def IsK2tDecomp (t : ℕ) (E : Finset (Finset V)) (B : Finset (Finset (Finset V))) : Prop :=
  (∀ K ∈ B, IsK2t t K) ∧
  B.biUnion id = E ∧
  ∀ K₁ ∈ B, ∀ K₂ ∈ B, K₁ ≠ K₂ → Disjoint K₁ K₂

/-- `K_{2,t}`-divisibility of a leave `(E_L, V_L)`:
`E_L` is a simple graph on `V_L` with `2 * t ∣ |E_L|` and `gcd(2, t) ∣ deg_{E_L}(v)` at every
`v ∈ V_L` (so degrees are even when `t` is even, and unrestricted when `t` is odd). -/
def IsK2tDivisible (t : ℕ) (E_L : Finset (Finset V)) (V_L : Finset V) : Prop :=
  IsSimpleEdgeSet E_L ∧
  vertsOf E_L ⊆ V_L ∧
  (2 * t) ∣ E_L.card ∧
  ∀ v ∈ V_L, Nat.gcd 2 t ∣ degOf E_L v

/-- A `K_{2,t}`-absorber `E_A` for a leave `E_L` on prescribed independent roots `V_L`. -/
def IsK2tAbsorber (t : ℕ) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset (Finset V))) : Prop :=
  IsSimpleEdgeSet E_L ∧
  IsSimpleEdgeSet E_A ∧
  vertsOf E_L ⊆ V_L ∧
  (∀ e ∈ E_A, ¬ e ⊆ V_L) ∧
  Disjoint E_L E_A ∧
  IsK2tDecomp t E_A B₁ ∧
  IsK2tDecomp t (E_A ∪ E_L) B₂

/-- DKP admissibility of density `r > 0` for `K_{2,t}`-absorbers (with `V = ℕ`). -/
def AdmissibleK2t (t : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ C₁ : ℕ, ∃ C₂ : ℕ,
    ∀ (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ),
      V_L.card ≤ C₁ →
      IsK2tDivisible t E_L V_L →
      ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset (Finset ℕ))),
        V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧ V_A.card ≤ C₂ ∧
        IsK2tAbsorber t E_L E_A V_L B₁ B₂ ∧
        DensLe E_A V_L r

/-- Exact `K_{2,t}` absorber density threshold `d_abs(K_{2,t})`. -/
noncomputable def dAbsK2t (t : ℕ) : ℝ :=
  sInf {r : ℝ | AdmissibleK2t t r}

/-! Basic structural lemmas for `k2tEdges`. -/

lemma k2tEdges_simple {u v : V} {M : Finset V} (hu : u ∉ M) (hv : v ∉ M) :
    IsSimpleEdgeSet (k2tEdges u v M) := by
  intro e he
  rcases Finset.mem_union.mp he with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨m, hm, rfl⟩
    exact Finset.card_pair fun h => hu (h ▸ hm)
  · rcases Finset.mem_image.mp h2 with ⟨m, hm, rfl⟩
    exact Finset.card_pair fun h => hv (h ▸ hm)

lemma k2tEdges_disj_stars {u v : V} {M : Finset V} (huv : u ≠ v) (hu : u ∉ M) (_hv : v ∉ M) :
    Disjoint (M.image (fun m => ({u, m} : Finset V))) (M.image (fun m => ({v, m} : Finset V))) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases Finset.mem_image.mp h1 with ⟨m₁, hm₁, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨m₂, hm₂, hEq⟩
  have hu_in : u ∈ ({v, m₂} : Finset V) := hEq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
  exact hu_in.elim huv (fun h => hu (h ▸ hm₂))

lemma k2tEdges_card {u v : V} {M : Finset V} (huv : u ≠ v) (hu : u ∉ M) (hv : v ∉ M) :
    (k2tEdges u v M).card = 2 * M.card := by
  unfold k2tEdges
  rw [Finset.card_union_of_disjoint (k2tEdges_disj_stars huv hu hv)]
  have hinj1 : Set.InjOn (fun m : V => ({u, m} : Finset V)) ↑M := by
    intro m₁ hm₁ m₂ hm₂ hEq
    dsimp only at hEq
    have h1 : m₁ ∈ ({u, m₂} : Finset V) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h1.resolve_left (fun h => hu (h.symm ▸ hm₁))
  have hinj2 : Set.InjOn (fun m : V => ({v, m} : Finset V)) ↑M := by
    intro m₁ hm₁ m₂ hm₂ hEq
    dsimp only at hEq
    have h1 : m₁ ∈ ({v, m₂} : Finset V) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h1.resolve_left (fun h => hv (h.symm ▸ hm₁))
  rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]; ring

/-- Every `K_{2, 2}` is literally a `C_4` cycle! -/
lemma isCycle_four_of_k2t_pair {u v m₁ m₂ : V} (huv : u ≠ v) (hm12 : m₁ ≠ m₂)
    (hu1 : u ≠ m₁) (hu2 : u ≠ m₂) (hv1 : v ≠ m₁) (hv2 : v ≠ m₂) :
    IsCycle 4 (k2tEdges u v {m₁, m₂}) := by
  let f : Fin 4 ↪ V :=
    ⟨fun i => match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => m₁ | ⟨2, _⟩ => v | ⟨3, _⟩ => m₂, by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
  refine ⟨by decide, f, ?_⟩
  ext e
  simp only [k2tEdges, cycleEdgesEmb, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨m, rfl | rfl, rfl⟩ | ⟨m, rfl | rfl, rfl⟩)
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, Finset.pair_comm _ _⟩
    · exact ⟨⟨1, by decide⟩, Finset.pair_comm _ _⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; exact ⟨m₁, Or.inl rfl, rfl⟩
    · right; exact ⟨m₁, Or.inl rfl, Finset.pair_comm _ _⟩
    · right; exact ⟨m₂, Or.inr rfl, rfl⟩
    · left; exact ⟨m₂, Or.inr rfl, Finset.pair_comm _ _⟩

/-- Every `K_{2, 2j}` (`j ≥ 1`) decomposes into `j` edge-disjoint `C_4` cycles! -/
lemma isK2t_even_to_cycleDecomp_four {j : ℕ} (_hj : 1 ≤ j) {K : Finset (Finset V)}
    (hK : IsK2t (2 * j) K) :
    ∃ C : Finset (Finset (Finset V)), IsCycleDecomp 4 K C := by
  classical
  rcases hK with ⟨_, u, v, M, huv, huM, hvM, hMcard, rfl⟩
  -- Partition `M` of size `2 * j` into `j` disjoint pairs `{m₁, m₂}`:
  have hpart : ∀ (k : ℕ) (S : Finset V), S.card = 2 * k → u ∉ S → v ∉ S →
      ∃ C : Finset (Finset (Finset V)), IsCycleDecomp 4 (k2tEdges u v S) C := by
    intro k; induction k with
    | zero =>
      intro S hSc _ _
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      refine ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), ?_, fun _ h => absurd h (Finset.notMem_empty _)⟩
      simp [k2tEdges]
    | succ k ih =>
      intro S hSc huS hvS
      obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨m₂, hm₂⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hm₁]; omega : 0 < (S.erase m₁).card)
      have hm12 : m₁ ≠ m₂ := (Finset.mem_erase.mp hm₂).1.symm
      have hm₂S : m₂ ∈ S := (Finset.mem_erase.mp hm₂).2
      let S' := (S.erase m₁).erase m₂
      have hS'card : S'.card = 2 * k := by
        rw [Finset.card_erase_of_mem hm₂, Finset.card_erase_of_mem hm₁]; omega
      have huS' : u ∉ S' := fun h => huS (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
      have hvS' : v ∉ S' := fun h => hvS (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
      obtain ⟨C', hC'⟩ := ih S' hS'card huS' hvS'
      let Q := k2tEdges u v {m₁, m₂}
      have hQcyc : IsCycle 4 Q :=
        isCycle_four_of_k2t_pair huv hm12
          (fun h => huS (h ▸ hm₁)) (fun h => huS (h ▸ hm₂S))
          (fun h => hvS (h ▸ hm₁)) (fun h => hvS (h ▸ hm₂S))
      have hS_split : S = {m₁, m₂} ∪ S' := by
        ext x; simp only [S', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · intro hx
          by_cases h1 : x = m₁
          · left; left; exact h1
          · by_cases h2 : x = m₂
            · left; right; exact h2
            · right; exact ⟨h2, h1, hx⟩
        · rintro ((rfl | rfl) | ⟨_, _, hx⟩) <;> assumption
      have hE_split : k2tEdges u v S = Q ∪ k2tEdges u v S' := by
        unfold Q k2tEdges; rw [hS_split, Finset.image_union, Finset.image_union]
        ext e; simp only [Finset.mem_union]; tauto
      have hDisj_Q : Disjoint Q (k2tEdges u v S') := by
        rw [Finset.disjoint_left]; intro e heQ heS'
        have hmem_of : ∀ (T : Finset V), u ∉ T → v ∉ T → e ∈ k2tEdges u v T →
            ∃ m ∈ T, e = {u, m} ∨ e = {v, m} := fun T _ _ heT => by
          rcases Finset.mem_union.mp heT with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨m, hm, rfl⟩; exact ⟨m, hm, Or.inl rfl⟩
          · rcases Finset.mem_image.mp h2 with ⟨m, hm, rfl⟩; exact ⟨m, hm, Or.inr rfl⟩
        obtain ⟨a, ha, ha_eq⟩ := hmem_of {m₁, m₂}
          (by simp [show u ≠ m₁ from fun h => huS (h ▸ hm₁), show u ≠ m₂ from fun h => huS (h ▸ hm₂S)])
          (by simp [show v ≠ m₁ from fun h => hvS (h ▸ hm₁), show v ≠ m₂ from fun h => hvS (h ▸ hm₂S)]) heQ
        obtain ⟨b, hb, hb_eq⟩ := hmem_of S' huS' hvS' heS'
        have hab : a = b := by
          have haS : a ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption
          have hbS : b ∈ S := Finset.erase_subset _ _ (Finset.erase_subset _ _ hb)
          rcases ha_eq with rfl | rfl <;> rcases hb_eq with hEq | hEq
          · have : a ∈ ({u, b} : Finset V) := hEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (fun h => huS (h ▸ haS))
          · have : u ∈ ({v, b} : Finset V) := hEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact absurd (this.resolve_left huv) (fun h => huS (h ▸ hbS))
          · have : v ∈ ({u, b} : Finset V) := hEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact absurd (this.resolve_left huv.symm) (fun h => hvS (h ▸ hbS))
          · have : a ∈ ({v, b} : Finset V) := hEq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left (fun h => hvS (h ▸ haS))
        subst hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases Finset.mem_erase.mp hb with ⟨h2, hb1⟩
        rcases Finset.mem_erase.mp hb1 with ⟨h1, _⟩
        exact ha.elim h1 h2
      have hQ_not_C' : Q ∉ C' := fun hQC' => by
        have hQne : Q.Nonempty := Finset.card_pos.mp (by rw [isCycle_card hQcyc]; decide)
        rcases hQne with ⟨e, heQ⟩
        exact Finset.disjoint_left.mp hDisj_Q heQ (hC'.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQC', heQ⟩)
      refine ⟨insert Q C', ?_, ?_, ?_⟩
      · intro C hC; rcases Finset.mem_insert.mp hC with rfl | hC'm
        · exact hQcyc
        · exact hC'.1 C hC'm
      · rw [Finset.biUnion_insert, id_eq, hC'.2.1, hE_split]
      · intro C₁ h1 C₂ h2 hne
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact Disjoint.mono_right (fun e he => hC'.2.1 ▸ Finset.mem_biUnion.mpr ⟨C₂, h2', he⟩) hDisj_Q
        · exact (Disjoint.mono_right (fun e he => hC'.2.1 ▸ Finset.mem_biUnion.mpr ⟨C₁, h1', he⟩) hDisj_Q).symm
        · exact hC'.2.2 C₁ h1' C₂ h2' hne
  exact hpart j M hMcard huM hvM

/-- **Exact Lower Bound & Strict Non-Attainment for All Even `K_{2, 2j}` (`j ≥ 1`):**
Directly refines every `K_{2, 2j}` copy into `j` edge-disjoint `C_4`'s and applies
`CycleDensityBarrier.cycle_absorber_strict_barrier` at `ℓ = 4, k = 2j`! -/
theorem k2t_even_absorber_strict_barrier {j : ℕ} (hj : 1 ≤ j)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset (Finset V))}
    (hLcyc : IsCycle (8 * j) E_L) (hVL : V_L = vertsOf E_L)
    (hAbs : IsK2tAbsorber (2 * j) E_L E_A V_L B₁ B₂) :
    ∃ E_H ⊆ E_A, (vertsOf E_H \ V_L).Nonempty ∧
      2 * (vertsOf E_H \ V_L).card + (4 * j - 2) ≤ E_H.card := by
  classical
  have hrefine : ∀ {E : Finset (Finset V)} {B : Finset (Finset (Finset V))},
      IsK2tDecomp (2 * j) E B → ∃ C : Finset (Finset (Finset V)), IsCycleDecomp 4 E C := by
    intro E B hB
    have hch : ∀ K : Finset (Finset V), K ∈ B → ∃ C, IsCycleDecomp 4 K C :=
      fun K hK => isK2t_even_to_cycleDecomp_four hj (hB.1 K hK)
    choose f hf using fun K : B => hch K.1 K.2
    refine ⟨Finset.univ.biUnion f, ?_, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_biUnion.mp hc with ⟨K, _, hcK⟩
      exact (hf K).1 c hcK
    · ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq]
      constructor
      · rintro ⟨c, ⟨K, hcK⟩, hec⟩
        have heK : e ∈ K.1 := (hf K).2.1 ▸ Finset.mem_biUnion.mpr ⟨c, hcK, hec⟩
        exact hB.2.1 ▸ Finset.mem_biUnion.mpr ⟨K.1, K.2, heK⟩
      · intro heE
        rw [← hB.2.1, Finset.mem_biUnion] at heE
        rcases heE with ⟨K, hKB, heK⟩
        have heK' : e ∈ (f ⟨K, hKB⟩).biUnion id := (hf ⟨K, hKB⟩).2.1.symm ▸ heK
        rcases Finset.mem_biUnion.mp heK' with ⟨c, hcf, hec⟩
        exact ⟨c, ⟨⟨K, hKB⟩, hcf⟩, hec⟩
    · intro c₁ h1 c₂ h2 hne
      rcases Finset.mem_biUnion.mp h1 with ⟨K₁, _, hc1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨K₂, _, hc2⟩
      by_cases hKeq : K₁ = K₂
      · subst hKeq; exact (hf K₁).2.2 c₁ hc1 c₂ hc2 hne
      · have hsub1 : c₁ ⊆ K₁.1 := fun e he => (hf K₁).2.1 ▸ Finset.mem_biUnion.mpr ⟨c₁, hc1, he⟩
        have hsub2 : c₂ ⊆ K₂.1 := fun e he => (hf K₂).2.1 ▸ Finset.mem_biUnion.mpr ⟨c₂, hc2, he⟩
        exact Disjoint.mono hsub1 hsub2 (hB.2.2 K₁.1 K₁.2 K₂.1 K₂.2 (fun h => hKeq (Subtype.ext h)))
  obtain ⟨C₁, hC₁⟩ := hrefine hAbs.2.2.2.2.2.1
  obtain ⟨C₂, hC₂⟩ := hrefine hAbs.2.2.2.2.2.2
  have hCycAbs : IsCycleAbsorber 4 E_L E_A V_L C₁ C₂ :=
    ⟨hAbs.1, hAbs.2.1, hAbs.2.2.1, hAbs.2.2.2.1, hAbs.2.2.2.2.1, hC₁, hC₂⟩
  have hLcyc' : IsCycle ((2 * j) * 4) E_L := by simpa [show (2 * j) * 4 = 8 * j by ring] using hLcyc
  obtain ⟨E_H, hHsub, hUne, hnat⟩ :=
    cycle_absorber_strict_barrier (ℓ := 4) (k := 2 * j) (by decide) (by omega) hLcyc' hVL hCycAbs
  exact ⟨E_H, hHsub, hUne, by omega⟩

theorem admissibleK2t_even_gt_two {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (h : AdmissibleK2t (2 * j) r) :
    2 < r := by
  classical
  let f : Fin (8 * j) ↪ ℕ := Fin.valEmbedding
  let E_L : Finset (Finset ℕ) := cycleEdgesEmb f
  let V_L : Finset ℕ := vertsOf E_L
  have hLcyc : IsCycle (8 * j) E_L := ⟨by omega, f, rfl⟩
  have hVL_card : V_L.card = 8 * j := isCycle_vertsOf_card hLcyc
  have hDiv : IsK2tDivisible (2 * j) E_L V_L := by
    refine ⟨isCycle_simple hLcyc, Subset.rfl, ?_, ?_⟩
    · rw [isCycle_card hLcyc]; exact ⟨2, by ring⟩
    · intro v _
      have hgcd : Nat.gcd 2 (2 * j) = 2 := Nat.gcd_eq_left ⟨j, rfl⟩
      rw [hgcd]; obtain ⟨t, ht⟩ := isCycle_degOf_even hLcyc v; exact ⟨t, by omega⟩
  obtain ⟨_, hAdm⟩ := h
  obtain ⟨C₂, hC₂⟩ := hAdm (8 * j)
  obtain ⟨E_A, _, B₁, B₂, _, _, _, hAbs, hDens, _⟩ := hC₂ E_L V_L hVL_card.le hDiv
  obtain ⟨E_H, hHsub, hUne, hnat⟩ := k2t_even_absorber_strict_barrier hj hLcyc rfl hAbs
  have hu_pos : (0 : ℝ) < ((vertsOf E_H \ V_L).card : ℝ) := by exact_mod_cast hUne.card_pos
  have hle_r : (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) ≤ r := hDens E_H hHsub hUne
  have hstrict : (2 : ℝ) * ((vertsOf E_H \ V_L).card : ℝ) < (E_H.card : ℝ) := by
    have hnat' : 2 * (vertsOf E_H \ V_L).card + (4 * j - 2) ≤ E_H.card := hnat
    have h1 : 2 * (vertsOf E_H \ V_L).card < E_H.card := by omega
    exact_mod_cast h1
  have hlt : (2 : ℝ) < (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) :=
    (lt_div_iff₀ hu_pos).mpr hstrict
  linarith

end K2tDefs

/-! ### Part 2: Exact `t = 3` Slot-Counting Kernel Bound & Unified ALL `t ≥ 2` `ZMod 2` Barrier -/

section AllTLowerBound

/-- **Binary Slot-Counting Kernel Bound (`t = 3`):**
Let `I` (rows, pure 3-groups) and `J` (columns, unpinned components) be finite index sets, and
suppose a non-negative integer incidence matrix `w : I → J → ℕ` (counting path occurrences before
mod-2 reduction) satisfies:
1. Every row has at most `3` total slots: `∀ i, ∑ j, w i j ≤ 3`;
2. Every column uses at least `4` total slots: `∀ j, 4 ≤ ∑ i, w i j`.
Let `A : Matrix I J (ZMod 2)` be the mod-2 reduction `A i j = (w i j : ZMod 2)`.
Then `2 * Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) ≤ Fintype.card I`! -/
theorem k2t_t3_slot_kernel_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (w : I → J → ℕ)
    (hrow : ∀ i : I, ∑ j : J, w i j ≤ 3)
    (hcol : ∀ j : J, 4 ≤ ∑ i : I, w i j) :
    let A : Matrix I J (ZMod 2) := fun i j => (w i j : ZMod 2)
    2 * Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) ≤ Fintype.card I := by
  classical
  intro A
  -- Partition columns `J` into:
  -- 1. `Z`: zero columns of `A` (`∀ i, A i j = 0`, i.e. `Even (w i j)` for all `i`);
  -- 2. `H_rows`: marked rows touched by some zero column (`∃ j ∈ Z, 0 < w i j`);
  -- 3. `F_cols`: nonzero columns touching some marked row `i ∈ H_rows` (FORCED to 0 in `ker A`!);
  -- 4. `K_cols`: remaining nonzero columns (supported purely on unmarked rows `I \ H_rows`!).
  let Z : Finset J := Finset.univ.filter (fun j => ∀ i : I, A i j = 0)
  let H_rows : Finset I := Finset.univ.filter (fun i => ∃ j ∈ Z, 0 < w i j)
  let F_cols : Finset J := (Finset.univ \ Z).filter (fun j => ∃ i ∈ H_rows, 0 < w i j)
  let K_cols : Finset J := (Finset.univ \ Z) \ F_cols
  -- Helper: any `j ∈ Z` has `2 ∣ w i j` for all `i`, so `0 < w i j → 2 ≤ w i j`!
  have hZ_even : ∀ j ∈ Z, ∀ i : I, 0 < w i j → 2 ≤ w i j := by
    intro j hj i hpos
    have h0 : ((w i j : ℕ) : ZMod 2) = 0 := (Finset.mem_filter.mp hj).2 i
    have hdvd : 2 ∣ w i j := (ZMod.natCast_eq_zero_iff (w i j) 2).mp h0
    rcases hdvd with ⟨k, hk⟩; omega
  -- Step 1: No row can serve two zero columns (`2 + 2 = 4 > 3`), and each zero column touches ≥ 2 rows
  -- (since `∑_i w i j ≥ 4` and each row has `w i j ≤ 3`, and evenness gives `w i j ≤ 2`, so ≥ 2 rows!).
  -- Hence `2 * Z.card ≤ H_rows.card`!
  have hZ_touch_ge2 : ∀ j ∈ Z, 2 ≤ (H_rows.filter (fun i => 0 < w i j)).card := by
    intro j hj
    have hsum_le : ∑ i : I, w i j ≤ 2 * (H_rows.filter (fun i => 0 < w i j)).card := by
      have hper : ∀ i : I, w i j ≤ if i ∈ H_rows.filter (fun i => 0 < w i j) then 2 else 0 := by
        intro i
        by_cases hpos : 0 < w i j
        · have hiH : i ∈ H_rows := Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hj, hpos⟩
          have hmem : i ∈ H_rows.filter (fun i => 0 < w i j) := Finset.mem_filter.mpr ⟨hiH, hpos⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)]
          have hle3 : w i j ≤ 3 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hrow i)
          have hdvd : 2 ∣ w i j := (ZMod.natCast_eq_zero_iff (w i j) 2).mp ((Finset.mem_filter.mp hj).2 i)
          rcases hdvd with ⟨k, hk⟩; omega
        · have hnotm : i ∉ H_rows.filter (fun i => 0 < w i j) := fun hm => hpos (Finset.mem_filter.mp hm).2
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnotm)]; omega
      calc ∑ i : I, w i j
          ≤ ∑ i : I, (if i ∈ H_rows.filter (fun i => 0 < w i j) then 2 else 0) := Finset.sum_le_sum fun i _ => hper i
        _ = 2 * (H_rows.filter (fun i => 0 < w i j)).card := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hc4 := hcol j; omega
  have hrow_at_most_one_Z : ∀ i ∈ H_rows, (Z.filter (fun j => 0 < w i j)).card ≤ 1 := by
    intro i _
    by_contra hgt
    have hge2 : 2 ≤ (Z.filter (fun j => 0 < w i j)).card := by omega
    obtain ⟨j₁, h1, j₂, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Z.filter (fun j => 0 < w i j)).card)
    have hj1Z : j₁ ∈ Z := (Finset.mem_filter.mp h1).1
    have hj2Z : j₂ ∈ Z := (Finset.mem_filter.mp h2).1
    have hw1 : 2 ≤ w i j₁ := hZ_even j₁ hj1Z i (Finset.mem_filter.mp h1).2
    have hw2 : 2 ≤ w i j₂ := hZ_even j₂ hj2Z i (Finset.mem_filter.mp h2).2
    have hpair_le : w i j₁ + w i j₂ ≤ ∑ j : J, w i j := by
      have := Finset.sum_le_sum_of_subset (Finset.subset_univ ({j₁, j₂} : Finset J)) (f := fun j => w i j)
      rwa [Finset.sum_pair hne] at this
    have hr3 := hrow i; omega
  have h2Z_le_H : 2 * Z.card ≤ H_rows.card := by
    calc 2 * Z.card = ∑ _j ∈ Z, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Z, (H_rows.filter (fun i => 0 < w i j)).card := Finset.sum_le_sum hZ_touch_ge2
      _ = ∑ j ∈ Z, ∑ i ∈ H_rows, if 0 < w i j then 1 else 0 :=
          Finset.sum_congr rfl fun j _ => by rw [← Finset.card_filter]
      _ = ∑ i ∈ H_rows, ∑ j ∈ Z, if 0 < w i j then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ H_rows, (Z.filter (fun j => 0 < w i j)).card :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.card_filter]
      _ ≤ ∑ _i ∈ H_rows, 1 := Finset.sum_le_sum hrow_at_most_one_Z
      _ = H_rows.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  -- Step 2: Every column `j ∈ F_cols` is FORCED to `0` for every `x ∈ ker A`!
  -- Because `j` touches some `i ∈ H_rows` (which already uses ≥ 2 slots on a `j_0 ∈ Z`),
  -- leaving AT MOST 1 slot in row `i`: so `w i j = 1` and `w i j' = 0` for all other `j' ≠ j, j_0`!
  have hF_forced : ∀ x : J → ZMod 2, A.mulVec x = 0 → ∀ j ∈ F_cols, x j = 0 := by
    intro x hx j hjF
    rcases Finset.mem_filter.mp hjF with ⟨hjNotZ, i, hiH, hwij_pos⟩
    obtain ⟨j₀, hj₀Z, hwij0_pos⟩ := (Finset.mem_filter.mp hiH).2
    have hjne : j ≠ j₀ := fun h => (Finset.mem_sdiff.mp hjNotZ).2 (h ▸ hj₀Z)
    have hw0_ge2 : 2 ≤ w i j₀ := hZ_even j₀ hj₀Z i hwij0_pos
    have hpair_le : w i j₀ + w i j ≤ ∑ k : J, w i k := by
      have := Finset.sum_le_sum_of_subset (Finset.subset_univ ({j₀, j} : Finset J)) (f := fun k => w i k)
      rwa [Finset.sum_pair hjne.symm] at this
    have hr3 := hrow i
    have hwij1 : w i j = 1 := by omega
    have hwij0_2 : w i j₀ = 2 := by omega
    have hother0 : ∀ k : J, k ≠ j₀ → k ≠ j → w i k = 0 := by
      intro k hk0 hkj
      by_contra hne0
      have h3_le : w i j₀ + w i j + w i k ≤ ∑ t : J, w i t := by
        have hsub : ({j₀, j, k} : Finset J) ⊆ Finset.univ := Finset.subset_univ _
        have h1 := Finset.sum_le_sum_of_subset hsub (f := fun t => w i t)
        rw [Finset.sum_insert (by simp [hjne.symm, hk0.symm]), Finset.sum_pair hkj.symm] at h1
        omega
      omega
    have hrow_eq := congrFun hx i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow_eq
    rw [Finset.sum_eq_single j] at hrow_eq
    · have hA1 : A i j = 1 := by simp [A, hwij1]
      rw [hA1, one_mul] at hrow_eq; exact hrow_eq
    · intro k _ hkj
      by_cases hk0 : k = j₀
      · subst hk0; rw [(Finset.mem_filter.mp hj₀Z).2 i, zero_mul]
      · simp [A, hother0 k hk0 hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Step 3: Remaining columns `K_cols` touch ONLY unmarked rows `U_rows := univ \ H_rows`,
  -- giving `4 * K_cols.card ≤ 3 * U_rows.card`!
  let U_rows : Finset I := Finset.univ \ H_rows
  have hK_only_U : ∀ j ∈ K_cols, ∀ i ∈ H_rows, w i j = 0 := by
    intro j hjK i hiH
    by_contra hne0
    have hnotF := (Finset.mem_sdiff.mp hjK).2
    exact hnotF (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hjK).1, i, hiH, Nat.pos_of_ne_zero hne0⟩)
  have h4K_le_3U : 4 * K_cols.card ≤ 3 * U_rows.card := by
    calc 4 * K_cols.card = ∑ _j ∈ K_cols, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ K_cols, ∑ i : I, w i j := Finset.sum_le_sum fun j _ => hcol j
      _ = ∑ j ∈ K_cols, ∑ i ∈ U_rows, w i j := Finset.sum_congr rfl fun j hj => by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiNotU => ?_
          have hiH : i ∈ H_rows := by
            by_contra hnotH; exact hiNotU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnotH⟩)
          exact hK_only_U j hj i hiH
      _ = ∑ i ∈ U_rows, ∑ j ∈ K_cols, w i j := Finset.sum_comm
      _ ≤ ∑ i ∈ U_rows, ∑ j : J, w i j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ ∑ _i ∈ U_rows, 3 := Finset.sum_le_sum fun i _ => hrow i
      _ = 3 * U_rows.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 4: Restrict `A` to `B : Matrix U_rows K_cols (ZMod 2)`:
  -- Every column of `B` is NONZERO (since `j ∉ Z` and `w i j = 0` on `H_rows`), and every row of `B`
  -- has AT MOST 3 nonzero entries (`∑_j w i j ≤ 3`).
  -- Any spanning set of the row space of `B` of size `r = rank B` must collectively cover every
  -- nonzero column, and each row in the standard spanning family hits ≤ 3 columns!
  -- Wait: a basis of `range Bᵀ` CAN be chosen as a SUBSET of the rows of `B` (since `Bᵀ`'s columns
  -- are the rows of `B`!) — EVERY row of `B` has support ≤ 3, so `K_cols.card ≤ 3 * rank B`!!
  let B : Matrix U_rows K_cols (ZMod 2) := fun i j => A i.1 j.1
  have hB_col_nz : ∀ j : K_cols, ∃ i : U_rows, B i j ≠ 0 := by
    intro j
    have hnotZ : j.1 ∉ Z := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp j.2).1).2
    have hex : ∃ i : I, A i j.1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hnotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    obtain ⟨i, hi⟩ := hex
    have hiU : i ∈ U_rows := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiH => hi ?_⟩
      simp [A, hK_only_U j.1 j.2 i hiH]
    exact ⟨⟨i, hiU⟩, hi⟩
  -- Pick a subset `S_rows ⊆ U_rows` of rows of `B` forming a basis of `range Bᵀ.mulVecLin`:
  -- Use `exists_linearIndependent` on `Set.range (fun i : U_rows => fun j : K_cols => B i j)`!
  have hrankB_ge : K_cols.card ≤ 3 * Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) := by
    -- Let `rows : U_rows → (K_cols → ZMod 2) := fun i j => B i j`.
    -- `Submodule.span (ZMod 2) (Set.range rows) = LinearMap.range Bᵀ.mulVecLin`!
    let rows : U_rows → (K_cols → ZMod 2) := fun i j => B i j
    obtain ⟨S, hS_sub, hS_span, hS_indep⟩ := exists_linearIndependent (ZMod 2) (Set.range rows)
    have hspan_eq : Submodule.span (ZMod 2) (Set.range rows) = LinearMap.range (Bᵀ.mulVecLin) := by
      rw [Matrix.range_mulVecLin]
      rfl
    -- Every `j : K_cols` has some `v ∈ S` with `v j ≠ 0` (otherwise every vector in `span S` vanishes at `j`,
    -- contradicting `hB_col_nz j`)!
    have hS_fin : S.Finite := Set.toFinite S
    let Sf : Finset (K_cols → ZMod 2) := hS_fin.toFinset
    have hSf_card : Sf.card ≤ Module.finrank (ZMod 2) (LinearMap.range (Bᵀ.mulVecLin)) := by
      have hsub_le : Submodule.span (ZMod 2) (Sf : Set (K_cols → ZMod 2)) ≤ LinearMap.range (Bᵀ.mulVecLin) := by
        rw [← hspan_eq, ← hS_span]; apply Submodule.span_mono; intro v hv; simpa [Sf] using hv
      have hind : LinearIndependent (ZMod 2) (fun v : Sf => (v : K_cols → ZMod 2)) := by
        have : (Sf : Set (K_cols → ZMod 2)) = S := Set.Finite.coe_toFinset hS_fin
        rw [← this] at hS_indep
        exact hS_indep
      let fS : Sf → LinearMap.range (Bᵀ.mulVecLin) :=
        fun v => ⟨v.1, hsub_le (Submodule.subset_span (by simp))⟩
      have hfS_ind : LinearIndependent (ZMod 2) fS := by
        rw [linearIndependent_iff'] at hind ⊢
        intro s g hg k hk
        have hg' : ∑ x ∈ s, g x • (x.1 : K_cols → ZMod 2) = 0 := by
          have := congrArg Subtype.val hg; simpa [fS] using this
        exact hind s g hg' k hk
      simpa using hfS_ind.fintype_card_le_finrank
    have hSf_supp : ∀ v ∈ Sf, (Finset.univ.filter (fun j : K_cols => v j ≠ 0)).card ≤ 3 := by
      intro v hv
      have hvS : v ∈ S := (Set.Finite.mem_toFinset hS_fin).mp hv
      rcases hS_sub hvS with ⟨i, rfl⟩
      have hle : (Finset.univ.filter (fun j : K_cols => rows i j ≠ 0)).card ≤ ∑ j : J, w i.1 j := by
        calc (Finset.univ.filter (fun j : K_cols => rows i j ≠ 0)).card
            = ∑ j ∈ Finset.univ.filter (fun j : K_cols => rows i j ≠ 0), 1 := by simp
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j : K_cols => rows i j ≠ 0), w i.1 j.1 :=
              Finset.sum_le_sum fun j hj => by
                have hnz : ((w i.1 j.1 : ℕ) : ZMod 2) ≠ 0 := (Finset.mem_filter.mp hj).2
                by_contra h0; apply hnz; simp [show w i.1 j.1 = 0 by omega]
          _ ≤ ∑ j : K_cols, w i.1 j.1 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = ∑ j ∈ K_cols, w i.1 j := Finset.sum_coe_sort K_cols (fun j => w i.1 j)
          _ ≤ ∑ j : J, w i.1 j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      exact hle.trans (hrow i.1)
    have hcov : (Finset.univ : Finset K_cols) ⊆
        Sf.biUnion (fun v => Finset.univ.filter (fun j : K_cols => v j ≠ 0)) := by
      intro j _
      obtain ⟨i, hi⟩ := hB_col_nz j
      have hri_mem : rows i ∈ Submodule.span (ZMod 2) S := hS_span ▸ Submodule.subset_span ⟨i, rfl⟩
      by_contra hnone
      have hall0 : ∀ v ∈ S, v j = 0 := fun v hv => by
        by_contra hnz
        exact hnone (Finset.mem_biUnion.mpr ⟨v, (Set.Finite.mem_toFinset hS_fin).mpr hv,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩⟩)
      have hspan0 : ∀ u ∈ Submodule.span (ZMod 2) S, u j = 0 := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem v hv => exact hall0 v hv
        | zero => rfl
        | add a b _ _ ha hb => simp [ha, hb]
        | smul c a _ ha => simp [ha]
      exact hi (hspan0 (rows i) hri_mem)
    have hcardK : K_cols.card ≤ 3 * Sf.card := by
      calc K_cols.card = (Finset.univ : Finset K_cols).card := by simp
        _ ≤ (Sf.biUnion (fun v => Finset.univ.filter (fun j : K_cols => v j ≠ 0))).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ v ∈ Sf, (Finset.univ.filter (fun j : K_cols => v j ≠ 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ Sf, 3 := Finset.sum_le_sum hSf_supp
        _ = 3 * Sf.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hrank_eq : Module.finrank (ZMod 2) (LinearMap.range Bᵀ.mulVecLin) =
        Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) := by
      rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
    rw [hrank_eq] at hSf_card
    omega
  -- Step 5: Map `ker A` injectively into `(Z → ZMod 2) × ker B`, giving
  -- `finrank (ker A) ≤ Z.card + finrank (ker B)`!
  have hkerA_le : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) ≤
      Z.card + Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) := by
    let phi : LinearMap.ker A.mulVecLin →ₗ[ZMod 2] ((Z → ZMod 2) × LinearMap.ker B.mulVecLin) :=
      { toFun := fun ⟨x, hx⟩ =>
          (fun j => x j.1,
           ⟨fun j => x j.1, by
              rw [LinearMap.mem_ker]
              ext ⟨i, hiU⟩
              have h0 := congrFun (LinearMap.mem_ker.mp hx) i
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
              change ∑ j : K_cols, A i j.1 * x j.1 = 0
              rw [Finset.sum_coe_sort K_cols (fun j => A i j * x j)]
              rw [← Finset.sum_subset (Finset.subset_univ K_cols)] at h0
              · exact h0
              · intro j _ hjNotK
                by_cases hjZ : j ∈ Z
                · rw [(Finset.mem_filter.mp hjZ).2 i, zero_mul]
                · have hjF : j ∈ F_cols := by
                    by_contra hnotF
                    exact hjNotK (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjZ⟩, hnotF⟩)
                  rw [hF_forced x (LinearMap.mem_ker.mp hx) j hjF, mul_zero]⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hphi_inj : Function.Injective phi := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hEq
      ext j
      change x j = y j
      by_cases hjZ : j ∈ Z
      · exact congrFun (congrArg Prod.fst hEq) ⟨j, hjZ⟩
      · by_cases hjF : j ∈ F_cols
        · rw [hF_forced x (LinearMap.mem_ker.mp hx) j hjF, hF_forced y (LinearMap.mem_ker.mp hy) j hjF]
        · have hjK : j ∈ K_cols := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjZ⟩, hjF⟩
          exact congrFun (congrArg (fun p => p.2.1) hEq) ⟨j, hjK⟩
    have hle := LinearMap.finrank_le_finrank_of_injective hphi_inj
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe] at hle
    exact hle
  -- Combine via rank-nullity on `B`: `finrank (range B) + finrank (ker B) = K_cols.card`,
  -- `3 * finrank (range B) ≥ K_cols.card`, `4 * K_cols.card ≤ 3 * U_rows.card`,
  -- `2 * Z.card ≤ H_rows.card`, `H_rows.card + U_rows.card = Fintype.card I`!
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_pi, Fintype.card_coe] at hrnB
  have hHU : H_rows.card + U_rows.card = Fintype.card I := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H_rows)
    simpa [U_rows, add_comm] using this
  omega

/-- **General `t ≥ 4` Kernel Bound:**
For `t ≥ 4`, if there are `P` pure `t`-groups and `c` unpinned components each containing `≥ 4`
pure paths (so `4 * c ≤ t * P`), then `2 * c ≤ (t - 2) * P`! -/
lemma k2t_ge4_kernel_arith {t P c : ℕ} (ht : 4 ≤ t) (h4c : 4 * c ≤ t * P) :
    2 * c ≤ (t - 2) * P := by
  have hZ : ((2 * c : ℕ) : ℤ) ≤ (((t - 2) * P : ℕ) : ℤ) := by
    have h1 : ((4 * c : ℕ) : ℤ) ≤ ((t * P : ℕ) : ℤ) := by exact_mod_cast h4c
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ t)]
    push_cast at h1 ⊢
    have ht4 : (4 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    have hP0 : (0 : ℤ) ≤ (P : ℤ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hZ

private def zeroSumLin {α : Type*} [Fintype α] : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ a : α, x a
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

/-- **Finrank of Zero-Sum Hyperplane over `ZMod 2`:**
For any nonempty finite type `α`, `{x : α → ZMod 2 // ∑ a, x a = 0}` has dimension `Fintype.card α - 1`. -/
private lemma finrank_zeroSum_zmod2 {α : Type*} [Fintype α] [DecidableEq α] (hne : Nonempty α) :
    Module.finrank (ZMod 2) (LinearMap.ker (zeroSumLin (α := α))) = Fintype.card α - 1 := by
  have hsurj : Function.Surjective (zeroSumLin (α := α)) := by
    obtain ⟨a₀⟩ := hne
    intro z
    refine ⟨fun a => if a = a₀ then z else 0, ?_⟩
    simp [zeroSumLin]
  have hrange : LinearMap.range (zeroSumLin (α := α)) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (zeroSumLin (α := α))
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi] at hrn
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hne
  omega

set_option maxHeartbeats 600000 in
/-- **Abstract `ZMod 2` Path-Group Cycle-Space Rank Engine (`t ≥ 3`):**
Given a connected simple graph `E_tot = E_H ∪ E_L` (with `E_L` a `4t`-cycle on `V_L` disjoint from
`E_H`) and a finite system of length-2 paths partitioned into `P` pure `t`-groups and `M'` mixed
pairs such that:
- every edge of `E_H` lies in 1 plus path and 1 minus path, and every edge of `E_L` lies in 1 plus path;
- no hub pair appears in pure groups of both signs;
- every auxiliary component (joining paths sharing an edge or sharing a mixed group) either contains
  a leave-pinned path or at least one pure path;
then `2 * (vertsOf E_H \ V_L).card + (2 * t - 2) ≤ E_H.card`! -/
private lemma k2t_path_system_cycle_rank_bound {V : Type*} [DecidableEq V] {t : ℕ} (ht : 3 ≤ t)
    {E_L E_H : Finset (Finset V)} {V_L : Finset V}
    (hLcyc : IsCycle (4 * t) E_L) (hVL : V_L = vertsOf E_L)
    (hSimH : IsSimpleEdgeSet E_H) (hDisjLH : Disjoint E_L E_H)
    (hConn : IsGraphConnectedOn (E_H ∪ E_L) (vertsOf (E_H ∪ E_L)))
    {PIdx : Type*} [Fintype PIdx] [DecidableEq PIdx]
    (sign : PIdx → Bool) (hubs : PIdx → Finset V) (mid : PIdx → V)
    (hhub_card : ∀ p, (hubs p).card = 2) (hmid_not : ∀ p, mid p ∉ hubs p)
    (pEdges : PIdx → Finset (Finset V))
    (hpEdges_def : ∀ p, pEdges p = (hubs p).image (fun u => ({u, mid p} : Finset V)))
    (hpEdges_sub : ∀ p, pEdges p ⊆ E_H ∪ E_L)
    (hcov_H : ∀ e ∈ E_H,
      (Finset.univ.filter (fun p : PIdx => sign p = true ∧ e ∈ pEdges p)).card = 1 ∧
      (Finset.univ.filter (fun p : PIdx => sign p = false ∧ e ∈ pEdges p)).card = 1)
    (hcov_L : ∀ e ∈ E_L,
      (Finset.univ.filter (fun p : PIdx => sign p = true ∧ e ∈ pEdges p)).card = 1 ∧
      (Finset.univ.filter (fun p : PIdx => sign p = false ∧ e ∈ pEdges p)).card = 0)
    -- Grouping into `G_pure` (`t`-groups, same sign & hub pair, no hub pair in both signs) and `G_mix` (mixed pairs):
    (G_pure G_mix : Finset (Finset PIdx))
    (hG_disj : Disjoint G_pure G_mix)
    (hG_pure_spec : ∀ g ∈ G_pure, g.card = t ∧
      (∃ s : Bool, ∀ p ∈ g, sign p = s) ∧ (∃ h : Finset V, ∀ p ∈ g, hubs p = h))
    (hG_pure_no_opp : ∀ g₁ ∈ G_pure, ∀ g₂ ∈ G_pure, ∀ p₁ ∈ g₁, ∀ p₂ ∈ g₂,
      hubs p₁ = hubs p₂ → sign p₁ = sign p₂)
    (hG_mix_spec : ∀ g ∈ G_mix, ∃ p₁ p₂ : PIdx, p₁ ≠ p₂ ∧ g = {p₁, p₂} ∧
      sign p₁ = true ∧ sign p₂ = false ∧ hubs p₁ = hubs p₂)
    (hG_part : (G_pure ∪ G_mix).biUnion id = Finset.univ ∧
      ∀ g₁ ∈ G_pure ∪ G_mix, ∀ g₂ ∈ G_pure ∪ G_mix, g₁ ≠ g₂ → Disjoint g₁ g₂)
    -- Every auxiliary component (closure of shared-edge + same-mixed-group) is pinned OR contains a pure path:
    (auxAdj : PIdx → PIdx → Prop)
    (haux_def : ∀ p q, auxAdj p q ↔ (∃ e ∈ E_H ∪ E_L, e ∈ pEdges p ∧ e ∈ pEdges q) ∨
      (∃ g ∈ G_mix, p ∈ g ∧ q ∈ g))
    (haux_keep : ∀ p : PIdx,
      (∃ q, Relation.ReflTransGen auxAdj p q ∧ ∃ e ∈ E_L, e ∈ pEdges q) ∨
      (∃ q, Relation.ReflTransGen auxAdj p q ∧ ∃ g ∈ G_pure, q ∈ g)) :
    2 * (vertsOf E_H \ V_L).card + (2 * t - 2) ≤ E_H.card := by
  classical
  let E_tot := E_H ∪ E_L
  have hSimL : IsSimpleEdgeSet E_L := isCycle_simple hLcyc
  have hSimTot : IsSimpleEdgeSet E_tot := fun e he => (Finset.mem_union.mp he).elim (hSimH e) (hSimL e)
  have hEL_card : E_L.card = 4 * t := isCycle_card hLcyc
  have hVL_card : V_L.card = 4 * t := by rw [hVL]; exact isCycle_vertsOf_card hLcyc
  have hEtot_card : E_tot.card = E_H.card + 4 * t := by
    rw [Finset.card_union_of_disjoint hDisjLH.symm, hEL_card]
  have hVtot_card : (vertsOf E_tot).card = (vertsOf E_H \ V_L).card + 4 * t := by
    have hEq : vertsOf E_tot = (vertsOf E_H \ V_L) ∪ V_L := by
      rw [vertsOf_union, ← hVL]; ext v; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hEq, Finset.card_union_of_disjoint Finset.sdiff_disjoint, hVL_card]
  -- Basic facts on `pEdges p`: card = 2, and `∑_{e ∈ pEdges p} (if v ∈ e then 1 else 0) : ZMod 2` equals `if v ∈ hubs p then 1 else 0`!
  have hpEdges_card : ∀ p : PIdx, (pEdges p).card = 2 := by
    intro p; rw [hpEdges_def p]
    obtain ⟨u, w, huw, hEq⟩ := edge_eq_pair (hhub_card p)
    have hum : u ≠ mid p := fun h => hmid_not p (by rw [hEq, h]; simp)
    have hwm : w ≠ mid p := fun h => hmid_not p (by rw [hEq, h]; simp)
    rw [hEq, Finset.image_insert, Finset.image_singleton, Finset.card_pair]
    intro hpair
    have hu_in : u ∈ ({w, mid p} : Finset V) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
    exact hu_in.elim huw hum
  have hp_bdry : ∀ (p : PIdx) (v : V),
      (∑ e ∈ pEdges p, if v ∈ e then (1 : ZMod 2) else 0) = if v ∈ hubs p then (1 : ZMod 2) else 0 := by
    intro p v
    obtain ⟨u, w, huw, hEq⟩ := edge_eq_pair (hhub_card p)
    have hum : u ≠ mid p := fun h => hmid_not p (by rw [hEq, h]; simp)
    have hwm : w ≠ mid p := fun h => hmid_not p (by rw [hEq, h]; simp)
    have hne_e : ({u, mid p} : Finset V) ≠ {w, mid p} := fun hpair => by
      have : u ∈ ({w, mid p} : Finset V) := hpair ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim huw hum
    rw [hpEdges_def p, hEq, Finset.image_insert, Finset.image_singleton, Finset.sum_pair hne_e]
    by_cases hv_u : v = u
    · subst hv_u; simp [huw, hum]
    · by_cases hv_w : v = w
      · subst hv_w; simp [Ne.symm huw, hwm]
      · by_cases hv_m : v = mid p
        · subst hv_m
          simp only [Finset.mem_insert, Finset.mem_singleton, hv_u, hv_w, or_false, or_true, ↓reduceIte]
          decide
        · simp [hv_u, hv_w, hv_m]
  -- Step 1: Double-count path-edge incidences ⇒ `t * G_pure.card + 2 * G_mix.card = E_H.card + 2 * t`!
  have hPIdx_card : Fintype.card PIdx = t * G_pure.card + 2 * G_mix.card := by
    have h1 : (Finset.univ : Finset PIdx).card =
        ∑ g ∈ G_pure ∪ G_mix, g.card := by
      have hb := Finset.card_biUnion (s := G_pure ∪ G_mix) (t := id)
        (fun g₁ h1 g₂ h2 hne => hG_part.2 g₁ h1 g₂ h2 hne)
      rw [hG_part.1] at hb; exact hb
    rw [Finset.card_univ] at h1
    rw [h1, Finset.sum_union hG_disj]
    have hp : ∑ g ∈ G_pure, g.card = t * G_pure.card := by
      rw [Finset.sum_congr rfl fun g hg => (hG_pure_spec g hg).1, Finset.sum_const, smul_eq_mul, mul_comm]
    have hm : ∑ g ∈ G_mix, g.card = 2 * G_mix.card := by
      have hcard2 : ∀ g ∈ G_mix, g.card = 2 := fun g hg => by
        obtain ⟨p₁, p₂, hne, rfl, _, _, _⟩ := hG_mix_spec g hg; exact Finset.card_pair hne
      rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hp, hm]
  have hcount_eq : t * G_pure.card + 2 * G_mix.card = E_H.card + 2 * t := by
    have hsum1 : ∑ p : PIdx, (pEdges p).card = 2 * Fintype.card PIdx := by
      simp [hpEdges_card, mul_comm]
    have hsum2 : ∑ p : PIdx, (pEdges p).card =
        ∑ e ∈ E_tot, (Finset.univ.filter (fun p : PIdx => e ∈ pEdges p)).card := by
      calc ∑ p : PIdx, (pEdges p).card
          = ∑ p : PIdx, ∑ e ∈ E_tot, if e ∈ pEdges p then 1 else 0 :=
            Finset.sum_congr rfl fun p _ => by
              rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hpEdges_sub p)]
        _ = ∑ e ∈ E_tot, ∑ p : PIdx, if e ∈ pEdges p then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ E_tot, (Finset.univ.filter (fun p : PIdx => e ∈ pEdges p)).card := by
            apply Finset.sum_congr rfl; intro e _; rw [Finset.sum_boole, Nat.cast_id]
    have hdeg_e : ∀ e ∈ E_tot,
        (Finset.univ.filter (fun p : PIdx => e ∈ pEdges p)).card = if e ∈ E_H then 2 else 1 := by
      intro e he
      have hsplit : Finset.univ.filter (fun p : PIdx => e ∈ pEdges p) =
          Finset.univ.filter (fun p : PIdx => sign p = true ∧ e ∈ pEdges p) ∪
          Finset.univ.filter (fun p : PIdx => sign p = false ∧ e ∈ pEdges p) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases sign p <;> simp
      have hdisj_tf : Disjoint (Finset.univ.filter (fun p : PIdx => sign p = true ∧ e ∈ pEdges p))
          (Finset.univ.filter (fun p : PIdx => sign p = false ∧ e ∈ pEdges p)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have a := (Finset.mem_filter.mp h1).2.1; have b := (Finset.mem_filter.mp h2).2.1
        rw [a] at b; exact Bool.noConfusion b
      rw [hsplit, Finset.card_union_of_disjoint hdisj_tf]
      rcases Finset.mem_union.mp he with heH | heL
      · rw [ite_eq_left_iff.mpr (fun h => absurd heH h), (hcov_H e heH).1, (hcov_H e heH).2]
      · have hnotH : e ∉ E_H := Finset.disjoint_left.mp hDisjLH heL
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnotH), (hcov_L e heL).1, (hcov_L e heL).2]
    have hsum3 : ∑ e ∈ E_tot, (Finset.univ.filter (fun p : PIdx => e ∈ pEdges p)).card =
        2 * E_H.card + 4 * t := by
      rw [Finset.sum_congr rfl hdeg_e, Finset.sum_union hDisjLH.symm]
      have h1 : ∑ e ∈ E_H, (if e ∈ E_H then 2 else 1) = 2 * E_H.card := by
        rw [Finset.sum_congr rfl fun e he => ite_eq_left_iff.mpr (fun h => absurd he h), Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ e ∈ E_L, (if e ∈ E_H then 2 else 1) = E_L.card := by
        rw [Finset.sum_congr rfl fun e he => ite_eq_right_iff.mpr (fun h => absurd h (Finset.disjoint_left.mp hDisjLH he)),
          Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1, h2, hEL_card]
    omega
  -- Step 2: Unique group membership for every `p : PIdx`:
  have hp_mem_G : ∀ p : PIdx, ∃ g ∈ G_pure ∪ G_mix, p ∈ g := fun p => by
    have : p ∈ (G_pure ∪ G_mix).biUnion id := by rw [hG_part.1]; exact Finset.mem_univ p
    rcases Finset.mem_biUnion.mp this with ⟨g, hg, hpg⟩; exact ⟨g, hg, hpg⟩
  have hp_uniq_G : ∀ (p : PIdx) {g₁ g₂}, g₁ ∈ G_pure ∪ G_mix → g₂ ∈ G_pure ∪ G_mix →
      p ∈ g₁ → p ∈ g₂ → g₁ = g₂ := fun p g₁ g₂ h1 h2 hp1 hp2 => by
    by_contra hne; exact Finset.disjoint_left.mp (hG_part.2 g₁ h1 g₂ h2 hne) hp1 hp2
  -- Step 3: Build the domain `Dom = (∀ g : G_pure, EvenSum g) × (G_mix → ZMod 2)` and map `Φ : Dom → ker (incMatrixZ2 E_tot)`!
  let sumMap (g : G_pure) : (g.1 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := zeroSumLin
  let EvenG (g : G_pure) := LinearMap.ker (sumMap g)
  let Dom := (∀ g : G_pure, EvenG g) × (G_mix → ZMod 2)
  have hDom_dim : Module.finrank (ZMod 2) Dom = (t - 1) * G_pure.card + G_mix.card := by
    dsimp only [Dom]
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi, Fintype.card_coe]
    congr 1
    have hper : ∀ g : G_pure, Module.finrank (ZMod 2) (EvenG g) = t - 1 := fun g => by
      have hcard : Fintype.card g.1 = t := by rw [Fintype.card_coe]; exact (hG_pure_spec g.1 g.2).1
      have hne : Nonempty g.1 := Fintype.card_pos_iff.mp (by omega)
      have h := finrank_zeroSum_zmod2 (α := g.1) hne
      rw [hcard] at h; exact h
    rw [Finset.sum_congr rfl fun g _ => hper g, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_comm]
  -- Extract the scalar `coeff x p : ZMod 2` for `x : Dom` and `p : PIdx`:
  let coeff (x : Dom) (p : PIdx) : ZMod 2 :=
    if hP : ∃ g : G_pure, p ∈ g.1 then (x.1 hP.choose).1 ⟨p, hP.choose_spec⟩
    else if hM : ∃ g : G_mix, p ∈ g.1 then x.2 hM.choose
    else 0
  have hcoeff_pure : ∀ (x : Dom) (g : G_pure) (p : g.1), coeff x p.1 = (x.1 g).1 p := by
    intro x g p
    have hP : ∃ g' : G_pure, p.1 ∈ g'.1 := ⟨g, p.2⟩
    simp only [coeff, dite_eq_left hP]
    have hEq : hP.choose = g := Subtype.ext (hp_uniq_G p.1 (Finset.mem_union_left _ hP.choose.2)
      (Finset.mem_union_left _ g.2) hP.choose_spec p.2)
    have hfn : ∀ (g' : G_pure) (hp' : p.1 ∈ g'.1), g' = g → (x.1 g').1 ⟨p.1, hp'⟩ = (x.1 g).1 p := by
      rintro g' hp' rfl; rfl
    exact hfn hP.choose hP.choose_spec hEq
  have hcoeff_mix : ∀ (x : Dom) (g : G_mix) (p : PIdx), p ∈ g.1 → coeff x p = x.2 g := by
    intro x g p hpg
    have hnotP : ¬ ∃ g' : G_pure, p ∈ g'.1 := by
      rintro ⟨g', hpg'⟩
      have hEq := hp_uniq_G p (Finset.mem_union_left _ g'.2) (Finset.mem_union_right _ g.2) hpg' hpg
      exact Finset.disjoint_left.mp hG_disj g'.2 (hEq ▸ g.2)
    have hM : ∃ g' : G_mix, p ∈ g'.1 := ⟨g, hpg⟩
    simp only [coeff, dite_eq_right hnotP, dite_eq_left hM]
    exact congrArg x.2 (Subtype.ext (hp_uniq_G p (Finset.mem_union_right _ hM.choose.2)
      (Finset.mem_union_right _ g.2) hM.choose_spec hpg))
  have hcoeff_add : ∀ x y p, coeff (x + y) p = coeff x p + coeff y p := by
    intro x y p
    rcases hp_mem_G p with ⟨g, hg, hpg⟩
    rcases Finset.mem_union.mp hg with hP | hM
    · rw [hcoeff_pure (x + y) ⟨g, hP⟩ ⟨p, hpg⟩, hcoeff_pure x ⟨g, hP⟩ ⟨p, hpg⟩,
        hcoeff_pure y ⟨g, hP⟩ ⟨p, hpg⟩]; rfl
    · rw [hcoeff_mix (x + y) ⟨g, hM⟩ p hpg, hcoeff_mix x ⟨g, hM⟩ p hpg, hcoeff_mix y ⟨g, hM⟩ p hpg]; rfl
  have hcoeff_smul : ∀ (c : ZMod 2) x p, coeff (c • x) p = c * coeff x p := by
    intro c x p
    rcases hp_mem_G p with ⟨g, hg, hpg⟩
    rcases Finset.mem_union.mp hg with hP | hM
    · rw [hcoeff_pure (c • x) ⟨g, hP⟩ ⟨p, hpg⟩, hcoeff_pure x ⟨g, hP⟩ ⟨p, hpg⟩]; rfl
    · rw [hcoeff_mix (c • x) ⟨g, hM⟩ p hpg, hcoeff_mix x ⟨g, hM⟩ p hpg]; rfl
  -- Define `Φ : Dom →ₗ[ZMod 2] (E_tot → ZMod 2)`:
  let Φ : Dom →ₗ[ZMod 2] (E_tot → ZMod 2) :=
    { toFun := fun x e => ∑ p : PIdx, if e.1 ∈ pEdges p then coeff x p else 0
      map_add' := fun x y => by
        ext e; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp [hcoeff_add]
      map_smul' := fun c x => by
        ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp [hcoeff_smul] }
  -- Verify `LinearMap.range Φ ≤ LinearMap.ker (incMatrixZ2 E_tot).mulVecLin`:
  have hΦ_in_cyc : LinearMap.range Φ ≤ LinearMap.ker (incMatrixZ2 E_tot).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    ext v
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, incMatrixZ2, Pi.zero_apply, Φ,
      LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ e : E_tot, (if v.1 ∈ e.1 then (1 : ZMod 2) else 0) * (∑ p : PIdx, if e.1 ∈ pEdges p then coeff x p else 0)
        = ∑ p : PIdx, coeff x p * (∑ e : E_tot, if e.1 ∈ pEdges p then (if v.1 ∈ e.1 then (1 : ZMod 2) else 0) else 0) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
      _ = ∑ p : PIdx, coeff x p * (if v.1 ∈ hubs p then (1 : ZMod 2) else 0) := by
          apply Finset.sum_congr rfl; intro p _; congr 1
          rw [← hp_bdry p v.1]
          rw [Finset.sum_coe_sort E_tot (fun e => if e ∈ pEdges p then (if v.1 ∈ e then (1 : ZMod 2) else 0) else 0)]
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hpEdges_sub p)]
      _ = ∑ g ∈ G_pure ∪ G_mix, ∑ p ∈ g, coeff x p * (if v.1 ∈ hubs p then (1 : ZMod 2) else 0) := by
          have h1 := Finset.sum_biUnion (s := G_pure ∪ G_mix) (t := id)
            (f := fun p => coeff x p * (if v.1 ∈ hubs p then (1 : ZMod 2) else 0))
            (fun g₁ h1 g₂ h2 hne => hG_part.2 g₁ h1 g₂ h2 hne)
          rw [hG_part.1] at h1; exact h1
      _ = 0 := by
          apply Finset.sum_eq_zero; intro g hg
          rcases Finset.mem_union.mp hg with hP | hM
          · obtain ⟨_, _, h, hh⟩ := hG_pure_spec g hP
            have hsum_x : ∑ p ∈ g, coeff x p = 0 := by
              have h0 := LinearMap.mem_ker.mp (x.1 ⟨g, hP⟩).2
              simp only [sumMap, zeroSumLin, LinearMap.coe_mk, AddHom.coe_mk] at h0
              rw [← Finset.sum_coe_sort g (fun p => coeff x p)]
              convert h0 using 1; apply Finset.sum_congr rfl; intro p _; exact hcoeff_pure x ⟨g, hP⟩ p
            calc ∑ p ∈ g, coeff x p * (if v.1 ∈ hubs p then (1 : ZMod 2) else 0)
                = (∑ p ∈ g, coeff x p) * (if v.1 ∈ h then (1 : ZMod 2) else 0) := by
                  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p hp; rw [hh p hp]
              _ = 0 := by rw [hsum_x, zero_mul]
          · obtain ⟨p₁, p₂, hne, rfl, _, _, hhub⟩ := hG_mix_spec g hM
            rw [Finset.sum_pair hne, hcoeff_mix x ⟨{p₁, p₂}, hM⟩ p₁ (by simp),
              hcoeff_mix x ⟨{p₁, p₂}, hM⟩ p₂ (by simp), hhub]
            have h2 : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> decide
            exact h2 _
  -- Step 4: Analyze `ker Φ` via auxiliary components!
  have haux_symm : ∀ {p q : PIdx}, auxAdj p q → auxAdj q p := fun {p q} h => by
    rw [haux_def] at h ⊢
    rcases h with ⟨e, he, hp, hq⟩ | ⟨g, hg, hp, hq⟩
    · exact Or.inl ⟨e, he, hq, hp⟩
    · exact Or.inr ⟨g, hg, hq, hp⟩
  let auxEquiv : Setoid PIdx :=
    ⟨fun p q => Relation.ReflTransGen auxAdj p q,
     ⟨fun _ => Relation.ReflTransGen.refl,
      fun h => by
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih => exact Relation.ReflTransGen.head (haux_symm hab) ih,
      fun h1 h2 => h1.trans h2⟩⟩
  let Comp := Quotient auxEquiv
  let compOf : PIdx → Comp := Quotient.mk auxEquiv
  let isPinned (C : Comp) : Prop := ∃ p : PIdx, compOf p = C ∧ ∃ e ∈ E_L, e ∈ pEdges p
  let Unpin := Finset.univ.filter (fun C : Comp => ¬ isPinned C)
  -- For any `x ∈ ker Φ`, `coeff x` is constant on aux components and vanishes on pinned components!
  have hker_const : ∀ x ∈ LinearMap.ker Φ, ∀ p q : PIdx, auxAdj p q → coeff x p = coeff x q := by
    intro x hx p q hadj
    rw [haux_def] at hadj
    rcases hadj with ⟨e, he, hep, heq⟩ | ⟨g, hg, hpg, hqg⟩
    · by_cases hpq : p = q
      · subst hpq; rfl
      · have h0 := congrFun (LinearMap.mem_ker.mp hx) ⟨e, he⟩
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
        -- `e` lies in at most 2 paths (so ONLY `p` and `q`!)
        have hcard_le2 : (Finset.univ.filter (fun r : PIdx => e ∈ pEdges r)).card ≤ 2 := by
          have hsplit : Finset.univ.filter (fun r : PIdx => e ∈ pEdges r) =
              Finset.univ.filter (fun r : PIdx => sign r = true ∧ e ∈ pEdges r) ∪
              Finset.univ.filter (fun r : PIdx => sign r = false ∧ e ∈ pEdges r) := by
            ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            cases sign r <;> simp
          rw [hsplit]
          refine (Finset.card_union_le _ _).trans ?_
          rcases Finset.mem_union.mp he with heH | heL
          · rw [(hcov_H e heH).1, (hcov_H e heH).2]
          · rw [(hcov_L e heL).1, (hcov_L e heL).2]; omega
        have hsub2 : ({p, q} : Finset PIdx) ⊆ Finset.univ.filter (fun r : PIdx => e ∈ pEdges r) := by
          intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
        have hEq2 : Finset.univ.filter (fun r : PIdx => e ∈ pEdges r) = {p, q} :=
          (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hpq]; exact hcard_le2)).symm
        have hsum_eq : ∑ r : PIdx, (if e ∈ pEdges r then coeff x r else 0) = coeff x p + coeff x q := by
          rw [← Finset.sum_filter, hEq2, Finset.sum_pair hpq]
        rw [hsum_eq] at h0
        have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b hab => by
          have h := congrArg (· + b) hab
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h
          exact h
        exact h2 _ _ h0
    · rw [hcoeff_mix x ⟨g, hg⟩ p hpg, hcoeff_mix x ⟨g, hg⟩ q hqg]
  have hker_comp : ∀ x ∈ LinearMap.ker Φ, ∀ p q : PIdx, compOf p = compOf q → coeff x p = coeff x q := by
    intro x hx p q hEq
    have hrel : Relation.ReflTransGen auxAdj p q := Quotient.exact hEq
    clear hEq
    induction hrel with
    | refl => rfl
    | tail _ hab ih => exact Eq.trans ih (hker_const x hx _ _ hab)
  have hker_pin : ∀ x ∈ LinearMap.ker Φ, ∀ p : PIdx, isPinned (compOf p) → coeff x p = 0 := by
    intro x hx p ⟨q, hqC, e, heL, heq⟩
    rw [hker_comp x hx p q hqC.symm]
    have h0 := congrFun (LinearMap.mem_ker.mp hx) ⟨e, Finset.mem_union_right _ heL⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    have hcard1 : (Finset.univ.filter (fun r : PIdx => e ∈ pEdges r)).card = 1 := by
      have hsplit : Finset.univ.filter (fun r : PIdx => e ∈ pEdges r) =
          Finset.univ.filter (fun r : PIdx => sign r = true ∧ e ∈ pEdges r) ∪
          Finset.univ.filter (fun r : PIdx => sign r = false ∧ e ∈ pEdges r) := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases sign r <;> simp
      have hd : Disjoint (Finset.univ.filter (fun r : PIdx => sign r = true ∧ e ∈ pEdges r))
          (Finset.univ.filter (fun r : PIdx => sign r = false ∧ e ∈ pEdges r)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have a := (Finset.mem_filter.mp h1).2.1; have b := (Finset.mem_filter.mp h2).2.1
        rw [a] at b; exact Bool.noConfusion b
      rw [hsplit, Finset.card_union_of_disjoint hd, (hcov_L e heL).1, (hcov_L e heL).2]
    have hsub1 : ({q} : Finset PIdx) ⊆ Finset.univ.filter (fun r : PIdx => e ∈ pEdges r) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    have hEq1 : Finset.univ.filter (fun r : PIdx => e ∈ pEdges r) = {q} :=
      (Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_singleton]; exact hcard1.le)).symm
    rw [← Finset.sum_filter, hEq1, Finset.sum_singleton] at h0
    exact h0
  -- Step 5: Every unpinned component `C ∈ Unpin` has `≥ 4` pure paths!
  let w (g : G_pure) (C : Unpin) : ℕ := (g.1.filter (fun p => compOf p = C.1)).card
  have hw_row : ∀ g : G_pure, ∑ C : Unpin, w g C ≤ t := by
    intro g
    have h1 : ∑ C : Unpin, (g.1.filter (fun p => compOf p = C.1)).card =
        (Finset.univ.biUnion (fun C : Unpin => g.1.filter (fun p => compOf p = C.1))).card := by
      rw [Finset.card_biUnion]
      intro C₁ _ C₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [show ∑ C : Unpin, w g C = (Finset.univ.biUnion (fun C : Unpin => g.1.filter (fun p => compOf p = C.1))).card from h1]
    calc _ ≤ g.1.card := Finset.card_le_card fun p hp => by
          rcases Finset.mem_biUnion.mp hp with ⟨_, _, h2⟩; exact (Finset.mem_filter.mp h2).1
      _ = t := (hG_pure_spec g.1 g.2).1
  have hw_col : ∀ C : Unpin, 4 ≤ ∑ g : G_pure, w g C := by
    intro C
    let S_C : Finset PIdx := Finset.univ.filter (fun p => compOf p = C.1)
    have hC_not_pin : ¬ isPinned C.1 := (Finset.mem_filter.mp C.2).2
    -- Every `p ∈ S_C` has `pEdges p ⊆ E_H` (not touching `E_L`)!
    have hSC_sub_H : ∀ p ∈ S_C, pEdges p ⊆ E_H := by
      intro p hp e he
      rcases Finset.mem_union.mp (hpEdges_sub p he) with heH | heL
      · exact heH
      · exact absurd ⟨p, (Finset.mem_filter.mp hp).2, e, heL, he⟩ hC_not_pin
    -- Partition `S_C` into `+` and `-`: equal sizes (each edge in `E_C` touches 1 `+` and 1 `-` path in `S_C`!)
    let S_pos := S_C.filter (fun p => sign p = true)
    let S_neg := S_C.filter (fun p => sign p = false)
    let E_C : Finset (Finset V) := S_C.biUnion pEdges
    have hEC_bal : 2 * S_pos.card = E_C.card ∧ 2 * S_neg.card = E_C.card := by
      have hside : ∀ (b : Bool), 2 * (S_C.filter (fun p => sign p = b)).card = E_C.card := fun b => by
        have h1 : 2 * (S_C.filter (fun p => sign p = b)).card =
            ∑ p ∈ S_C.filter (fun p => sign p = b), (pEdges p).card := by
          rw [Finset.sum_congr rfl fun p _ => hpEdges_card p, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [h1]
        have h2 : ∑ p ∈ S_C.filter (fun p => sign p = b), (pEdges p).card =
            ∑ e ∈ E_C, (S_C.filter (fun p => sign p = b ∧ e ∈ pEdges p)).card := by
          calc ∑ p ∈ S_C.filter (fun p => sign p = b), (pEdges p).card
              = ∑ p ∈ S_C.filter (fun p => sign p = b), ∑ e ∈ E_C, if e ∈ pEdges p then 1 else 0 :=
                Finset.sum_congr rfl fun p hp => by
                  have hsub : pEdges p ⊆ E_C := Finset.subset_biUnion_of_mem pEdges (Finset.mem_filter.mp hp).1
                  rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
            _ = ∑ e ∈ E_C, ∑ p ∈ S_C.filter (fun p => sign p = b), if e ∈ pEdges p then 1 else 0 := Finset.sum_comm
            _ = ∑ e ∈ E_C, (S_C.filter (fun p => sign p = b ∧ e ∈ pEdges p)).card := by
                apply Finset.sum_congr rfl; intro e _
                rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
        rw [h2]
        have h3 : ∀ e ∈ E_C, (S_C.filter (fun p => sign p = b ∧ e ∈ pEdges p)).card = 1 := fun e he => by
          rcases Finset.mem_biUnion.mp he with ⟨p₀, hp₀, hep₀⟩
          have heH : e ∈ E_H := hSC_sub_H p₀ hp₀ hep₀
          have hEq_filt : S_C.filter (fun p => sign p = b ∧ e ∈ pEdges p) =
              Finset.univ.filter (fun p : PIdx => sign p = b ∧ e ∈ pEdges p) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_C]
            refine ⟨fun h => h.2, fun ⟨hs, hep⟩ => ⟨?_, hs, hep⟩⟩
            have hadj : auxAdj p p₀ := (haux_def p p₀).mpr (Or.inl ⟨e, Finset.mem_union_left _ heH, hep, hep₀⟩)
            exact (Quotient.sound (Relation.ReflTransGen.single hadj)).trans (Finset.mem_filter.mp hp₀).2
          rw [hEq_filt]
          cases b
          · exact (hcov_H e heH).2
          · exact (hcov_H e heH).1
        rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_one]
      exact ⟨hside true, hside false⟩
    have hpos_eq_neg : S_pos.card = S_neg.card := by omega
    -- Partition `S_C` into pure paths `S_pure` and mixed paths `S_mix`:
    let S_pure := S_C.filter (fun p => ∃ g ∈ G_pure, p ∈ g)
    let S_mix := S_C.filter (fun p => ∃ g ∈ G_mix, p ∈ g)
    have hSpure_card : S_pure.card = ∑ g : G_pure, w g C := by
      have hEq : S_pure = Finset.univ.biUnion (fun g : G_pure => g.1.filter (fun p => compOf p = C.1)) := by
        ext p; simp only [S_pure, S_C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hpC, g, hg, hpg⟩; exact ⟨⟨g, hg⟩, hpg, hpC⟩
        · rintro ⟨g, hpg, hpC⟩; exact ⟨hpC, g.1, g.2, hpg⟩
      rw [hEq, Finset.card_biUnion]
      intro g₁ _ g₂ _ hne
      exact (hG_part.2 g₁.1 (Finset.mem_union_left _ g₁.2) g₂.1 (Finset.mem_union_left _ g₂.2)
        (fun h => hne (Subtype.ext h))).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← hSpure_card]
    -- Every mixed group intersecting `S_C` lies wholly in `S_C` and contributes 1 `+` and 1 `-`!
    let GM_C := G_mix.filter (fun g => ∀ p ∈ g, p ∈ S_C)
    have hmix_bal : (S_mix.filter (fun p => sign p = true)).card = GM_C.card ∧
        (S_mix.filter (fun p => sign p = false)).card = GM_C.card := by
      have hside : ∀ (b : Bool), (S_mix.filter (fun p => sign p = b)).card = GM_C.card := fun b => by
        have hEq : S_mix.filter (fun p => sign p = b) =
            GM_C.biUnion (fun g => g.filter (fun p => sign p = b)) := by
          ext p; simp only [S_mix, S_C, GM_C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨hpC, g, hg, hpg⟩, hsb⟩
            refine ⟨g, ⟨hg, fun q hqg => ?_⟩, hpg, hsb⟩
            exact (Quotient.sound (Relation.ReflTransGen.single ((haux_def q p).mpr (Or.inr ⟨g, hg, hqg, hpg⟩)))).trans hpC
          · rintro ⟨g, ⟨hg, hall⟩, hpg, hsb⟩
            exact ⟨⟨hall p hpg, g, hg, hpg⟩, hsb⟩
        rw [hEq, Finset.card_biUnion]
        · have h1 : ∀ g ∈ GM_C, (g.filter (fun p => sign p = b)).card = 1 := fun g hg => by
            obtain ⟨p₁, p₂, hne, rfl, h1, h2, _⟩ := hG_mix_spec g (Finset.mem_filter.mp hg).1
            cases b
            · have : ({p₁, p₂} : Finset PIdx).filter (fun p => sign p = false) = {p₂} := by
                ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hq, hs⟩ => hq.elim (fun h => by rw [h, h1] at hs; exact Bool.noConfusion hs) id,
                  fun h => ⟨Or.inr h, h ▸ h2⟩⟩
              rw [this, Finset.card_singleton]
            · have : ({p₁, p₂} : Finset PIdx).filter (fun p => sign p = true) = {p₁} := by
                ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun ⟨hq, hs⟩ => hq.elim id (fun h => by rw [h, h2] at hs; exact Bool.noConfusion hs),
                  fun h => ⟨Or.inl h, h ▸ h1⟩⟩
              rw [this, Finset.card_singleton]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        · intro g₁ h1 g₂ h2 hne
          exact (hG_part.2 g₁ (Finset.mem_union_right _ (Finset.mem_filter.mp h1).1)
            g₂ (Finset.mem_union_right _ (Finset.mem_filter.mp h2).1) hne).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      exact ⟨hside true, hside false⟩
    have hSpure_pm : (S_pure.filter (fun p => sign p = true)).card = (S_pure.filter (fun p => sign p = false)).card := by
      have hsplit : ∀ b : Bool, (S_C.filter (fun p => sign p = b)).card =
          (S_pure.filter (fun p => sign p = b)).card + (S_mix.filter (fun p => sign p = b)).card := fun b => by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp only [S_pure, S_mix, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hpC, hsb⟩
            rcases hp_mem_G p with ⟨g, hg, hpg⟩
            rcases Finset.mem_union.mp hg with hP | hM
            · exact Or.inl ⟨⟨hpC, g, hP, hpg⟩, hsb⟩
            · exact Or.inr ⟨⟨hpC, g, hM, hpg⟩, hsb⟩
          · rintro (⟨⟨hpC, _⟩, hsb⟩ | ⟨⟨hpC, _⟩, hsb⟩) <;> exact ⟨hpC, hsb⟩
        · rw [Finset.disjoint_left]; intro p h1 h2
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 with ⟨g₁, hg₁, hp₁⟩
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 with ⟨g₂, hg₂, hp₂⟩
          have hEq := hp_uniq_G p (Finset.mem_union_left _ hg₁) (Finset.mem_union_right _ hg₂) hp₁ hp₂
          exact Finset.disjoint_left.mp hG_disj hg₁ (hEq ▸ hg₂)
      have hT := hsplit true; have hF := hsplit false
      dsimp only [S_pos, S_neg] at hpos_eq_neg
      omega
    have hSpure_sum : S_pure.card = (S_pure.filter (fun p => sign p = true)).card +
        (S_pure.filter (fun p => sign p = false)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; cases sign p <;> simp
      · rw [Finset.disjoint_left]; intro p h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
        rw [a] at b; exact Bool.noConfusion b
    -- `S_pure` is nonempty (by `haux_keep` and `¬ isPinned C.1`):
    have hSpure_ne : S_pure.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep C.1
      rcases haux_keep p₀ with ⟨q, hrel, e, heL, heq⟩ | ⟨q, hrel, g, hg, hqg⟩
      · exact absurd ⟨q, (Quotient.sound hrel).symm.trans hp₀, e, heL, heq⟩ hC_not_pin
      · exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Quotient.sound hrel).symm.trans hp₀⟩, g, hg, hqg⟩⟩
    -- Cannot have `(S_pure.filter (sign = true)).card = 1` (else 1 pure `+` and 1 pure `-` have EQUAL hub pairs by mod-2 boundary sum!):
    by_contra hlt4
    have h1_pos : (S_pure.filter (fun p => sign p = true)).card = 1 := by
      have := hSpure_ne.card_pos; omega
    have h1_neg : (S_pure.filter (fun p => sign p = false)).card = 1 := by omega
    obtain ⟨p₁, hp₁_eq⟩ := Finset.card_eq_one.mp h1_pos
    obtain ⟨p₂, hp₂_eq⟩ := Finset.card_eq_one.mp h1_neg
    have hp₁_in : p₁ ∈ S_pure.filter (fun p => sign p = true) := by rw [hp₁_eq]; simp
    have hp₂_in : p₂ ∈ S_pure.filter (fun p => sign p = false) := by rw [hp₂_eq]; simp
    have hne12 : p₁ ≠ p₂ := fun h => by
      have a := (Finset.mem_filter.mp hp₁_in).2; have b := (Finset.mem_filter.mp hp₂_in).2
      rw [h] at a; rw [a] at b; exact Bool.noConfusion b
    have hSpure_pair : S_pure = {p₁, p₂} := by
      ext p
      have hmem : p ∈ S_pure ↔ p ∈ S_pure.filter (fun r => sign r = true) ∨ p ∈ S_pure.filter (fun r => sign r = false) := by
        simp only [Finset.mem_filter]; cases sign p <;> simp
      rw [hmem, hp₁_eq, hp₂_eq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
    -- Compute `∑ p ∈ S_C, (if v ∈ hubs p then (1 : ZMod 2) else 0) = 0` for every `v : V`:
    have hbdry_zero : ∀ v : V, (if v ∈ hubs p₁ then (1 : ZMod 2) else 0) +
        (if v ∈ hubs p₂ then (1 : ZMod 2) else 0) = 0 := by
      intro v
      have htot0 : ∑ p ∈ S_C, (if v ∈ hubs p then (1 : ZMod 2) else 0) = 0 := by
        calc ∑ p ∈ S_C, (if v ∈ hubs p then (1 : ZMod 2) else 0)
            = ∑ p ∈ S_C, ∑ e ∈ pEdges p, if v ∈ e then (1 : ZMod 2) else 0 :=
              Finset.sum_congr rfl fun p _ => (hp_bdry p v).symm
          _ = ∑ p ∈ S_C, ∑ e ∈ E_C, if e ∈ pEdges p then (if v ∈ e then (1 : ZMod 2) else 0) else 0 :=
              Finset.sum_congr rfl fun p hp => by
                rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem pEdges hp)]
          _ = ∑ e ∈ E_C, ∑ p ∈ S_C, if e ∈ pEdges p then (if v ∈ e then (1 : ZMod 2) else 0) else 0 := Finset.sum_comm
          _ = 0 := by
              apply Finset.sum_eq_zero; intro e he
              rcases Finset.mem_biUnion.mp he with ⟨p₀, hp₀, hep₀⟩
              have heH : e ∈ E_H := hSC_sub_H p₀ hp₀ hep₀
              have hcard2 : (S_C.filter (fun p => e ∈ pEdges p)).card = 2 := by
                have hEq_f : S_C.filter (fun p => e ∈ pEdges p) = Finset.univ.filter (fun p : PIdx => e ∈ pEdges p) := by
                  ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_C]
                  refine ⟨fun h => h.2, fun hep => ⟨?_, hep⟩⟩
                  exact (Quotient.sound (Relation.ReflTransGen.single
                    ((haux_def p p₀).mpr (Or.inl ⟨e, Finset.mem_union_left _ heH, hep, hep₀⟩)))).trans
                    (Finset.mem_filter.mp hp₀).2
                rw [hEq_f]
                have hsplit : Finset.univ.filter (fun p : PIdx => e ∈ pEdges p) =
                    Finset.univ.filter (fun p : PIdx => sign p = true ∧ e ∈ pEdges p) ∪
                    Finset.univ.filter (fun p : PIdx => sign p = false ∧ e ∈ pEdges p) := by
                  ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                  cases sign p <;> simp
                have hd : Disjoint (Finset.univ.filter (fun p : PIdx => sign p = true ∧ e ∈ pEdges p))
                    (Finset.univ.filter (fun p : PIdx => sign p = false ∧ e ∈ pEdges p)) := by
                  rw [Finset.disjoint_left]; intro p h1 h2
                  have a := (Finset.mem_filter.mp h1).2.1; have b := (Finset.mem_filter.mp h2).2.1
                  rw [a] at b; exact Bool.noConfusion b
                rw [hsplit, Finset.card_union_of_disjoint hd, (hcov_H e heH).1, (hcov_H e heH).2]
              rw [← Finset.sum_filter, Finset.sum_const, hcard2]; by_cases hv : v ∈ e <;> simp [hv]; decide
      have hmix0 : ∑ p ∈ S_mix, (if v ∈ hubs p then (1 : ZMod 2) else 0) = 0 := by
        have hEq : S_mix = GM_C.biUnion id := by
          ext p; simp only [S_mix, S_C, GM_C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨hpC, g, hg, hpg⟩
            refine ⟨g, ⟨hg, fun q hqg => ?_⟩, hpg⟩
            exact (Quotient.sound (Relation.ReflTransGen.single ((haux_def q p).mpr (Or.inr ⟨g, hg, hqg, hpg⟩)))).trans hpC
          · rintro ⟨g, ⟨hg, hall⟩, hpg⟩; exact ⟨hall p hpg, g, hg, hpg⟩
        rw [hEq, Finset.sum_biUnion]
        · apply Finset.sum_eq_zero; intro g hg
          obtain ⟨q₁, q₂, hne, rfl, _, _, hhub⟩ := hG_mix_spec g (Finset.mem_filter.mp hg).1
          rw [id_eq, Finset.sum_pair hne, hhub]; by_cases hv : v ∈ hubs q₂ <;> simp [hv]; decide
        · intro g₁ h1 g₂ h2 hne
          exact hG_part.2 g₁ (Finset.mem_union_right _ (Finset.mem_filter.mp h1).1)
            g₂ (Finset.mem_union_right _ (Finset.mem_filter.mp h2).1) hne
      have hSC_split : S_C = S_pure ∪ S_mix := by
        ext p; simp only [S_pure, S_mix, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hpC; rcases hp_mem_G p with ⟨g, hg, hpg⟩
          rcases Finset.mem_union.mp hg with hP | hM
          · exact Or.inl ⟨hpC, g, hP, hpg⟩
          · exact Or.inr ⟨hpC, g, hM, hpg⟩
        · rintro (⟨hpC, _⟩ | ⟨hpC, _⟩) <;> exact hpC
      have hdisj_pm : Disjoint S_pure S_mix := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨g₁, hg₁, hp₁⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨g₂, hg₂, hp₂⟩
        have hEq := hp_uniq_G p (Finset.mem_union_left _ hg₁) (Finset.mem_union_right _ hg₂) hp₁ hp₂
        exact Finset.disjoint_left.mp hG_disj hg₁ (hEq ▸ hg₂)
      rw [hSC_split, Finset.sum_union hdisj_pm, hmix0, add_zero, hSpure_pair, Finset.sum_pair hne12] at htot0
      exact htot0
    have hhub_eq : hubs p₁ = hubs p₂ := by
      ext v; have h0 := hbdry_zero v
      by_cases h1 : v ∈ hubs p₁ <;> by_cases h2 : v ∈ hubs p₂ <;> simp [h1, h2] at h0 ⊢
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁_in).1).2 with ⟨g₁, hg₁, hp₁g⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂_in).1).2 with ⟨g₂, hg₂, hp₂g⟩
    have hsign_eq := hG_pure_no_opp g₁ hg₁ g₂ hg₂ p₁ hp₁g p₂ hp₂g hhub_eq
    have a := (Finset.mem_filter.mp hp₁_in).2; have b := (Finset.mem_filter.mp hp₂_in).2
    rw [a, b] at hsign_eq; exact Bool.noConfusion hsign_eq
  -- Step 6: Inject `ker Φ` into `ker A.mulVecLin` where `A : Matrix G_pure Unpin (ZMod 2) := fun g C => (w g C : ZMod 2)`!
  let A : Matrix G_pure Unpin (ZMod 2) := fun g C => (w g C : ZMod 2)
  have hkerΦ_le : Module.finrank (ZMod 2) (LinearMap.ker Φ) ≤
      Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by
    let rep (C : Unpin) : PIdx := (Quotient.exists_rep C.1).choose
    have hrep : ∀ C : Unpin, compOf (rep C) = C.1 := fun C => (Quotient.exists_rep C.1).choose_spec
    let ψ : LinearMap.ker Φ →ₗ[ZMod 2] LinearMap.ker A.mulVecLin :=
      { toFun := fun ⟨x, hx⟩ =>
          ⟨fun C => coeff x (rep C), by
            rw [LinearMap.mem_ker]; ext g
            rw [Matrix.mulVecLin_apply, Matrix.mulVec]; dsimp only [dotProduct, A]; simp only [Pi.zero_apply]
            have h0 := LinearMap.mem_ker.mp (x.1 g).2
            simp only [sumMap, zeroSumLin, LinearMap.coe_mk, AddHom.coe_mk] at h0
            have hsum_g : ∑ p ∈ g.1, coeff x p = 0 := by
              rw [← Finset.sum_coe_sort g.1 (fun p => coeff x p)]
              convert h0 using 1; apply Finset.sum_congr rfl; intro p _; exact hcoeff_pure x g p
            rw [← hsum_g]
            have hpart_g : ∑ p ∈ g.1, coeff x p =
                ∑ C : Unpin, ∑ p ∈ g.1.filter (fun p => compOf p = C.1), coeff x p := by
              have hU_sub : Finset.univ.biUnion (fun C : Unpin => g.1.filter (fun p => compOf p = C.1)) ⊆ g.1 := by
                intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨_, _, h2⟩; exact (Finset.mem_filter.mp h2).1
              rw [← Finset.sum_biUnion]
              · symm; refine Finset.sum_subset hU_sub fun p hpg hpNot => ?_
                have hpin : isPinned (compOf p) := by
                  by_contra hnot
                  exact hpNot (Finset.mem_biUnion.mpr ⟨⟨compOf p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩,
                    Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpg, rfl⟩⟩)
                exact hker_pin x hx p hpin
              · intro C₁ _ C₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
                exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
            rw [hpart_g]
            apply Finset.sum_congr rfl; intro C _
            have hconst_C : ∀ p ∈ g.1.filter (fun p => compOf p = C.1), coeff x p = coeff x (rep C) := fun p hp =>
              hker_comp x hx p (rep C) ((Finset.mem_filter.mp hp).2.trans (hrep C).symm)
            rw [Finset.sum_congr rfl hconst_C, Finset.sum_const, nsmul_eq_mul]⟩
        map_add' := fun ⟨x, _⟩ ⟨y, _⟩ => by ext C; exact hcoeff_add x y (rep C)
        map_smul' := fun c ⟨x, _⟩ => by ext C; exact hcoeff_smul c x (rep C) }
    have hψ_inj : Function.Injective ψ := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hEq
      have hcoeff_eq : ∀ p : PIdx, coeff x p = coeff y p := fun p => by
        by_cases hpin : isPinned (compOf p)
        · rw [hker_pin x hx p hpin, hker_pin y hy p hpin]
        · let C : Unpin := ⟨compOf p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpin⟩⟩
          have h1 := hker_comp x hx p (rep C) (hrep C).symm
          have h2 := hker_comp y hy p (rep C) (hrep C).symm
          have h3 : coeff x (rep C) = coeff y (rep C) := congrFun (congrArg Subtype.val hEq) C
          rw [h1, h2, h3]
      apply Subtype.ext; apply Prod.ext
      · funext g; apply Subtype.ext; funext p
        rw [← hcoeff_pure x g p, ← hcoeff_pure y g p]; exact hcoeff_eq p.1
      · funext g
        obtain ⟨p₁, _, _, hgEq, _, _, _⟩ := hG_mix_spec g.1 g.2
        have hp1 : p₁ ∈ g.1 := by rw [hgEq]; simp
        rw [← hcoeff_mix x g p₁ hp1, ← hcoeff_mix y g p₁ hp1]; exact hcoeff_eq p₁
    exact LinearMap.finrank_le_finrank_of_injective hψ_inj
  -- Step 7: Apply `k2t_t3_slot_kernel_bound` (`t = 3`) or `k2t_ge4_kernel_arith` (`t ≥ 4`)!
  have h2ker_le : 2 * Module.finrank (ZMod 2) (LinearMap.ker Φ) ≤ (t - 2) * G_pure.card := by
    by_cases ht3 : t = 3
    · subst ht3
      have h1 := k2t_t3_slot_kernel_bound w hw_row hw_col
      have h1' : 2 * Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) ≤ G_pure.card := by
        simpa [A, Fintype.card_coe] using h1
      omega
    · have ht4 : 4 ≤ t := by omega
      have h4c : 4 * Unpin.card ≤ t * G_pure.card := by
        calc 4 * Unpin.card = ∑ _C : Unpin, 4 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
          _ ≤ ∑ C : Unpin, ∑ g : G_pure, w g C := Finset.sum_le_sum fun C _ => hw_col C
          _ = ∑ g : G_pure, ∑ C : Unpin, w g C := Finset.sum_comm
          _ ≤ ∑ _g : G_pure, t := Finset.sum_le_sum fun g _ => hw_row g
          _ = t * G_pure.card := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
      have hkerA_le : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) ≤ Unpin.card := by
        have h1 := Submodule.finrank_le (LinearMap.ker A.mulVecLin)
        rwa [Module.finrank_pi, Fintype.card_coe] at h1
      have h2 := k2t_ge4_kernel_arith ht4 h4c
      omega
  -- Step 8: Final rank-nullity + `cycleSpace_finrank_le` algebra!
  have hEtot_ne : E_tot.Nonempty := Finset.card_pos.mp (by omega)
  have hcyc_le := cycleSpace_finrank_le hSimTot hEtot_ne hConn
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (incMatrixZ2 E_tot).mulVecLin) :=
    Submodule.finrank_mono hΦ_in_cyc
  have hrnΦ := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hDom_dim] at hrnΦ
  have hmul_id : 2 * ((t - 1) * G_pure.card) = t * G_pure.card + (t - 2) * G_pure.card := by
    have h1 : 2 * (t - 1) = t + (t - 2) := by omega
    calc 2 * ((t - 1) * G_pure.card) = (2 * (t - 1)) * G_pure.card := (mul_assoc _ _ _).symm
      _ = (t + (t - 2)) * G_pure.card := by rw [h1]
      _ = t * G_pure.card + (t - 2) * G_pure.card := Nat.add_mul _ _ _
  omega

/-- Partition two disjoint finite sets `A, B` with `A.card % t = B.card % t` (`t ≥ 1`) into
mixed `{a, b}` pairs (`a ∈ A, b ∈ B`) and monochromatic `t`-groups (all inside `A`, or all inside `B`). -/
private lemma finset_pair_and_chunk {α : Type*} [DecidableEq α] {t : ℕ} (ht : 1 ≤ t)
    (A B : Finset α) (hdisj : Disjoint A B) (hmod : A.card % t = B.card % t) :
    ∃ (GP GM : Finset (Finset α)),
      Disjoint GP GM ∧
      (GP ∪ GM).biUnion id = A ∪ B ∧
      (∀ g₁ ∈ GP ∪ GM, ∀ g₂ ∈ GP ∪ GM, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
      (∀ g ∈ GM, ∃ a ∈ A, ∃ b ∈ B, g = {a, b}) ∧
      ((∀ g ∈ GP, g.card = t ∧ g ⊆ A) ∨ (∀ g ∈ GP, g.card = t ∧ g ⊆ B)) := by
  classical
  -- Helper: chunk any finset `S` with `t ∣ S.card` into disjoint `t`-sets:
  have hchunk : ∀ (S : Finset α), t ∣ S.card →
      ∃ GP : Finset (Finset α), GP.biUnion id = S ∧
        (∀ g₁ ∈ GP, ∀ g₂ ∈ GP, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
        (∀ g ∈ GP, g.card = t ∧ g ⊆ S) := by
    intro S
    induction hn : S.card using Nat.strong_induction_on generalizing S with
    | _ n ih =>
      intro hdvd
      by_cases h0 : n = 0
      · subst h0
        have hS0 : S = ∅ := Finset.card_eq_zero.mp hn
        subst hS0; exact ⟨∅, by simp, by simp, by simp⟩
      · have hge : t ≤ S.card := by
          rcases hdvd with ⟨k, hk⟩
          have hk1 : 1 ≤ k := by rcases k with _ | k; simp at hk; omega; omega
          have := Nat.mul_le_mul_left t hk1; omega
        obtain ⟨g₀, hg0_sub, hg0_card⟩ := Finset.exists_subset_card_eq hge
        let S' := S \ g₀
        have hS'card : S'.card = n - t := by rw [Finset.card_sdiff_of_subset hg0_sub, hn, hg0_card]
        have hS'dvd : t ∣ S'.card := by
          rcases hdvd with ⟨k, hk⟩
          refine ⟨k - 1, ?_⟩
          have hk1 : 1 ≤ k := by rcases k with _ | k; simp at hk; omega; omega
          rw [hS'card, hk, Nat.mul_sub, mul_one]
        obtain ⟨GP', hU', hD', hSpec'⟩ := ih S'.card (by omega) S' rfl hS'dvd
        have hg0_not : g₀ ∉ GP' := fun hmem => by
          have hg0_ne : g₀.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨x, hx⟩ := hg0_ne
          have hxS' : x ∈ S' := (hSpec' g₀ hmem).2 hx
          exact (Finset.mem_sdiff.mp hxS').2 hx
        refine ⟨insert g₀ GP', ?_, ?_, ?_⟩
        · rw [Finset.biUnion_insert, id_eq, hU']; exact Finset.union_sdiff_of_subset hg0_sub
        · intro g₁ h1 g₂ h2 hne
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact Finset.disjoint_sdiff.mono_right (hSpec' g₂ h2').2
          · exact (Finset.disjoint_sdiff.mono_right (hSpec' g₁ h1').2).symm
          · exact hD' g₁ h1' g₂ h2' hne
        · intro g hg; rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact ⟨hg0_card, hg0_sub⟩
          · exact ⟨(hSpec' g hg').1, (hSpec' g hg').2.trans Finset.sdiff_subset⟩
  -- Strong induction on `A.card + B.card`:
  induction hsum : A.card + B.card using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
        let A' := A.erase a; let B' := B.erase b
        have hA'c : A'.card + 1 = A.card := Finset.card_erase_add_one ha
        have hB'c : B'.card + 1 = B.card := Finset.card_erase_add_one hb
        have hmod' : A'.card % t = B'.card % t := by
          have hsub1 : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → x % t = y % t → (x - 1) % t = (y - 1) % t := by
            intro x y hx hy hxy
            have hdx := Nat.div_add_mod x t; have hdy := Nat.div_add_mod y t
            by_cases hr0 : x % t = 0
            · have hy0 : y % t = 0 := hxy ▸ hr0
              have hqx : 1 ≤ x / t := by nlinarith
              have hqy : 1 ≤ y / t := by nlinarith
              have hx1 : x - 1 = t * (x / t - 1) + (t - 1) := by
                have := Nat.mul_le_mul_left t hqx; rw [Nat.mul_sub, mul_one]; omega
              have hy1 : y - 1 = t * (y / t - 1) + (t - 1) := by
                have := Nat.mul_le_mul_left t hqy; rw [Nat.mul_sub, mul_one]; omega
              rw [hx1, hy1, Nat.mul_add_mod, Nat.mul_add_mod]
            · have hx1 : x - 1 = t * (x / t) + (x % t - 1) := by omega
              have hy1 : y - 1 = t * (y / t) + (y % t - 1) := by omega
              rw [hx1, hy1, Nat.mul_add_mod, Nat.mul_add_mod, hxy]
          have h1 := hsub1 A.card B.card (by omega) (by omega) hmod
          have h2 : A'.card = A.card - 1 := by omega
          have h3 : B'.card = B.card - 1 := by omega
          rw [h2, h3]; exact h1
        have hdisj' : Disjoint A' B' := hdisj.mono (Finset.erase_subset a A) (Finset.erase_subset b B)
        obtain ⟨GP, GM', hD_PM', hU', hPart', hGM', hGP'⟩ :=
          ih (A'.card + B'.card) (by omega) A' B' hdisj' hmod' rfl
        have hab_disj : ∀ g ∈ GP ∪ GM', Disjoint ({a, b} : Finset α) g := by
          intro g hg
          have hg_sub : g ⊆ A' ∪ B' := by rw [← hU']; exact Finset.subset_biUnion_of_mem id hg
          rw [Finset.disjoint_left]; intro x hx hxg
          have hxAB := hg_sub hxg
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · rcases Finset.mem_union.mp hxAB with h1 | h2
            · exact (Finset.mem_erase.mp h1).1 rfl
            · exact Finset.disjoint_left.mp hdisj ha (Finset.erase_subset b B h2)
          · rcases Finset.mem_union.mp hxAB with h1 | h2
            · exact Finset.disjoint_left.mp hdisj (Finset.erase_subset a A h1) hb
            · exact (Finset.mem_erase.mp h2).1 rfl
        have hab_not_GP : ({a, b} : Finset α) ∉ GP := fun hm =>
          Finset.disjoint_left.mp (hab_disj _ (Finset.mem_union_left _ hm))
            (Finset.mem_insert_self a {b}) (Finset.mem_insert_self a {b})
        refine ⟨GP, insert {a, b} GM', Finset.disjoint_insert_right.mpr ⟨hab_not_GP, hD_PM'⟩, ?_, ?_, ?_, ?_⟩
        · rw [Finset.union_insert, Finset.biUnion_insert, id_eq, hU']
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, A', B']
          constructor
          · rintro ((rfl | rfl) | (⟨_, h⟩ | ⟨_, h⟩)) <;> [exact Or.inl ha; exact Or.inr hb; exact Or.inl h; exact Or.inr h]
          · rintro (hxA | hxB)
            · by_cases hxa : x = a
              · left; left; exact hxa
              · right; left; exact ⟨hxa, hxA⟩
            · by_cases hxb : x = b
              · left; right; exact hxb
              · right; right; exact ⟨hxb, hxB⟩
        · intro g₁ h1 g₂ h2 hne
          rw [Finset.union_insert] at h1 h2
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hab_disj g₂ h2'
          · exact (hab_disj g₁ h1').symm
          · exact hPart' g₁ h1' g₂ h2' hne
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg'
          · exact ⟨a, ha, b, hb, rfl⟩
          · obtain ⟨a', ha', b', hb', rfl⟩ := hGM' g hg'
            exact ⟨a', Finset.erase_subset a A ha', b', Finset.erase_subset b B hb', rfl⟩
        · rcases hGP' with h | h
          · left; intro g hg; exact ⟨(h g hg).1, (h g hg).2.trans (Finset.erase_subset a A)⟩
          · right; intro g hg; exact ⟨(h g hg).1, (h g hg).2.trans (Finset.erase_subset b B)⟩
      · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
        subst hB0
        have hAdvd : t ∣ A.card := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        obtain ⟨GP, hU, hD, hSpec⟩ := hchunk A hAdvd
        exact ⟨GP, ∅, Finset.disjoint_empty_right _, by simpa using hU, by simpa using hD,
          by simp, Or.inl hSpec⟩
    · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst hA0
      have hBdvd : t ∣ B.card := Nat.dvd_of_mod_eq_zero (by simpa using hmod.symm)
      obtain ⟨GP, hU, hD, hSpec⟩ := hchunk B hBdvd
      exact ⟨GP, ∅, Finset.disjoint_empty_right _, by simpa using hU, by simpa using hD,
        by simp, Or.inr hSpec⟩

set_option maxHeartbeats 800000 in
/-- **Unified Strict Density Barrier for ALL `K_{2,t}` (`t ≥ 2`, Both Even & Odd):**
For EVERY `t ≥ 2` and EVERY `K_{2,t}`-absorber `(E_A, B₁, B₂)` of a `4t`-cycle leave `E_L` on
`V_L = vertsOf E_L`, there is a subgraph `E_H ⊆ E_A` with `(vertsOf E_H \ V_L).Nonempty` and
`2 * (vertsOf E_H \ V_L).card + (2 * t - 2) ≤ E_H.card`! -/
theorem k2t_absorber_strict_barrier_all_t {V : Type*} [DecidableEq V] {t : ℕ} (ht : 2 ≤ t)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset (Finset V))}
    (hLcyc : IsCycle (4 * t) E_L) (hVL : V_L = vertsOf E_L)
    (hAbs : IsK2tAbsorber t E_L E_A V_L B₁ B₂) :
    ∃ E_H ⊆ E_A, (vertsOf E_H \ V_L).Nonempty ∧
      2 * (vertsOf E_H \ V_L).card + (2 * t - 2) ≤ E_H.card := by
  classical
  by_cases ht2 : t = 2
  · subst ht2
    exact k2t_even_absorber_strict_barrier (j := 1) le_rfl (by simpa using hLcyc) hVL hAbs
  have ht3 : 3 ≤ t := by omega
  rcases hAbs with ⟨hSimL, hSimA, hSubL, hNoVL, hDisjLA, hB1, hB2⟩
  -- Step 1: Choose `(u, v, M)` for each `K ∈ B₁ ∪ B₂`:
  have hK_ex : ∀ K : Finset (Finset V), K ∈ B₁ ∪ B₂ →
      ∃ (u v : V) (M : Finset V), u ≠ v ∧ u ∉ M ∧ v ∉ M ∧ M.card = t ∧ K = k2tEdges u v M := by
    intro K hK
    rcases Finset.mem_union.mp hK with h1 | h2
    · exact (hB1.1 K h1).2
    · exact (hB2.1 K h2).2
  let getU (K : {K // K ∈ B₁ ∪ B₂}) : V := (hK_ex K.1 K.2).choose
  let getV (K : {K // K ∈ B₁ ∪ B₂}) : V := (hK_ex K.1 K.2).choose_spec.choose
  let getM (K : {K // K ∈ B₁ ∪ B₂}) : Finset V := (hK_ex K.1 K.2).choose_spec.choose_spec.choose
  have hget : ∀ K : {K // K ∈ B₁ ∪ B₂},
      getU K ≠ getV K ∧ getU K ∉ getM K ∧ getV K ∉ getM K ∧ (getM K).card = t ∧
      K.1 = k2tEdges (getU K) (getV K) (getM K) := fun K =>
    (hK_ex K.1 K.2).choose_spec.choose_spec.choose_spec
  -- Step 2: Raw path occurrences `RawP`: `(s : Bool, K : B₁ ∪ B₂, m : allM)` with `(if s then K ∈ B₂ else K ∈ B₁) ∧ m ∈ getM K`!
  let allM : Finset V := (Finset.univ : Finset {K // K ∈ B₁ ∪ B₂}).biUnion getM
  have hmem_allM : ∀ (K : {K // K ∈ B₁ ∪ B₂}) {m : V}, m ∈ getM K → m ∈ allM := fun K _ hm =>
    Finset.mem_biUnion.mpr ⟨K, Finset.mem_univ _, hm⟩
  let RawP := {p : Bool × {K // K ∈ B₁ ∪ B₂} × {m // m ∈ allM} //
    (if p.1 then p.2.1.1 ∈ B₂ else p.2.1.1 ∈ B₁) ∧ p.2.2.1 ∈ getM p.2.1}
  let rsign (p : RawP) : Bool := p.1.1
  let rhubs (p : RawP) : Finset V := {getU p.1.2.1, getV p.1.2.1}
  let rmid (p : RawP) : V := p.1.2.2.1
  let rpEdges (p : RawP) : Finset (Finset V) := (rhubs p).image (fun u => ({u, rmid p} : Finset V))
  have hrhub_card : ∀ p : RawP, (rhubs p).card = 2 := fun p => Finset.card_pair (hget p.1.2.1).1
  have hrmid_not : ∀ p : RawP, rmid p ∉ rhubs p := fun p h => by
    simp only [rhubs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h1 | h2
    · exact (hget p.1.2.1).2.1 (h1 ▸ p.2.2)
    · exact (hget p.1.2.1).2.2.1 (h2 ▸ p.2.2)
  have hrpEdges_sub_K : ∀ p : RawP, rpEdges p ⊆ p.1.2.1.1 := by
    intro p e he
    rw [(hget p.1.2.1).2.2.2.2]
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    simp only [rhubs, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ p.2.2)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ p.2.2)
  -- Helper: every `e ∈ rpEdges p` determines `p` UNIQUELY among same-sign raw paths!
  have hraw_uniq_edge : ∀ (p q : RawP), rsign p = rsign q → ∀ e, e ∈ rpEdges p → e ∈ rpEdges q → p = q := by
    intro p q hsq e hep heq
    have hKeq : p.1.2.1 = q.1.2.1 := by
      apply Subtype.ext
      have hpK : e ∈ p.1.2.1.1 := hrpEdges_sub_K p hep
      have hqK : e ∈ q.1.2.1.1 := hrpEdges_sub_K q heq
      by_contra hne
      cases hs : p.1.1
      · have hp1 : p.1.2.1.1 ∈ B₁ := by simpa [hs] using p.2.1
        have hq1 : q.1.2.1.1 ∈ B₁ := by
          have hqf : q.1.1 = false := hsq.symm.trans hs
          simpa [hqf] using q.2.1
        exact Finset.disjoint_left.mp (hB1.2.2 _ hp1 _ hq1 hne) hpK hqK
      · have hp2 : p.1.2.1.1 ∈ B₂ := by simpa [hs] using p.2.1
        have hq2 : q.1.2.1.1 ∈ B₂ := by
          have hqt : q.1.1 = true := hsq.symm.trans hs
          simpa [hqt] using q.2.1
        exact Finset.disjoint_left.mp (hB2.2.2 _ hp2 _ hq2 hne) hpK hqK
    have hmeq : p.1.2.2 = q.1.2.2 := by
      apply Subtype.ext
      rcases Finset.mem_image.mp hep with ⟨u₁, _, hEq1⟩
      rcases Finset.mem_image.mp heq with ⟨u₂, hu2, hEq2⟩
      have hEq : ({u₁, p.1.2.2.1} : Finset V) = {u₂, q.1.2.2.1} := hEq1.trans hEq2.symm
      have hpm : p.1.2.2.1 ∈ getM q.1.2.1 := hKeq ▸ p.2.2
      have hu2_not : u₂ ∉ getM q.1.2.1 := by
        simp only [rhubs, Finset.mem_insert, Finset.mem_singleton] at hu2
        rcases hu2 with rfl | rfl; exact (hget q.1.2.1).2.1; exact (hget q.1.2.1).2.2.1
      have hp_in : p.1.2.2.1 ∈ ({u₂, q.1.2.2.1} : Finset V) := hEq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      exact hp_in.resolve_left (fun h => hu2_not (h ▸ hpm))
    exact Subtype.ext (Prod.ext hsq (Prod.ext hKeq hmeq))
  -- Exact raw edge coverage: `e ∈ E_A` has 1 `+` and 1 `-`; `e ∈ E_L` has 1 `+` and 0 `-`!
  have hraw_cov_pos : ∀ e ∈ E_A ∪ E_L,
      (Finset.univ.filter (fun p : RawP => rsign p = true ∧ e ∈ rpEdges p)).card = 1 := by
    intro e he
    have heB : e ∈ B₂.biUnion id := hB2.2.1.symm ▸ he
    rcases Finset.mem_biUnion.mp heB with ⟨K, hKB, heK⟩
    let Ks : {K // K ∈ B₁ ∪ B₂} := ⟨K, Finset.mem_union_right _ hKB⟩
    have heK' : e ∈ k2tEdges (getU Ks) (getV Ks) (getM Ks) := (hget Ks).2.2.2.2 ▸ heK
    have hex_m : ∃ m ∈ getM Ks, e ∈ ({getU Ks, getV Ks} : Finset V).image (fun u => ({u, m} : Finset V)) := by
      rcases Finset.mem_union.mp heK' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨m, hm, rfl⟩
        exact ⟨m, hm, Finset.mem_image.mpr ⟨getU Ks, by simp, rfl⟩⟩
      · rcases Finset.mem_image.mp h2 with ⟨m, hm, rfl⟩
        exact ⟨m, hm, Finset.mem_image.mpr ⟨getV Ks, by simp, rfl⟩⟩
    obtain ⟨m, hm, hem⟩ := hex_m
    let p₀ : RawP := ⟨(true, Ks, ⟨m, hmem_allM Ks hm⟩), ⟨by simpa using hKB, hm⟩⟩
    have hEq : Finset.univ.filter (fun p : RawP => rsign p = true ∧ e ∈ rpEdges p) = {p₀} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hs, hep⟩ => hraw_uniq_edge p p₀ hs e hep hem, fun h => h ▸ ⟨rfl, hem⟩⟩
    rw [hEq, Finset.card_singleton]
  have hraw_cov_neg_A : ∀ e ∈ E_A,
      (Finset.univ.filter (fun p : RawP => rsign p = false ∧ e ∈ rpEdges p)).card = 1 := by
    intro e he
    have heB : e ∈ B₁.biUnion id := hB1.2.1.symm ▸ he
    rcases Finset.mem_biUnion.mp heB with ⟨K, hKB, heK⟩
    let Ks : {K // K ∈ B₁ ∪ B₂} := ⟨K, Finset.mem_union_left _ hKB⟩
    have heK' : e ∈ k2tEdges (getU Ks) (getV Ks) (getM Ks) := (hget Ks).2.2.2.2 ▸ heK
    have hex_m : ∃ m ∈ getM Ks, e ∈ ({getU Ks, getV Ks} : Finset V).image (fun u => ({u, m} : Finset V)) := by
      rcases Finset.mem_union.mp heK' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨m, hm, rfl⟩
        exact ⟨m, hm, Finset.mem_image.mpr ⟨getU Ks, by simp, rfl⟩⟩
      · rcases Finset.mem_image.mp h2 with ⟨m, hm, rfl⟩
        exact ⟨m, hm, Finset.mem_image.mpr ⟨getV Ks, by simp, rfl⟩⟩
    obtain ⟨m, hm, hem⟩ := hex_m
    let p₀ : RawP := ⟨(false, Ks, ⟨m, hmem_allM Ks hm⟩), ⟨by simpa using hKB, hm⟩⟩
    have hEq : Finset.univ.filter (fun p : RawP => rsign p = false ∧ e ∈ rpEdges p) = {p₀} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hs, hep⟩ => hraw_uniq_edge p p₀ hs e hep hem, fun h => h ▸ ⟨rfl, hem⟩⟩
    rw [hEq, Finset.card_singleton]
  have hraw_cov_neg_L : ∀ e ∈ E_L,
      (Finset.univ.filter (fun p : RawP => rsign p = false ∧ e ∈ rpEdges p)).card = 0 := by
    intro e heL
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hs, hep⟩
    have hpB1 : p.1.2.1.1 ∈ B₁ := by simpa [rsign, hs] using p.2.1
    have heA : e ∈ E_A := hB1.2.1 ▸ Finset.mem_biUnion.mpr ⟨p.1.2.1.1, hpB1, hrpEdges_sub_K p hep⟩
    exact Finset.disjoint_left.mp hDisjLA heL heA
  -- Helper: `rpEdges p = rpEdges q` implies `rhubs p = rhubs q`!
  have hrpEdges_eq_hubs : ∀ p q : RawP, rpEdges p = rpEdges q → rhubs p = rhubs q := by
    intro p q hEq
    -- `rmid p` is the unique vertex belonging to BOTH edges of `rpEdges p`!
    have hmid_eq : rmid p = rmid q := by
      obtain ⟨u, w, huw, hpuw⟩ := edge_eq_pair (hrhub_card p)
      have hum : u ≠ rmid p := fun h => hrmid_not p (by rw [hpuw, h]; simp)
      have hwm : w ≠ rmid p := fun h => hrmid_not p (by rw [hpuw, h]; simp)
      have he1 : ({u, rmid p} : Finset V) ∈ rpEdges q := hEq ▸ Finset.mem_image.mpr ⟨u, by rw [hpuw]; simp, rfl⟩
      have he2 : ({w, rmid p} : Finset V) ∈ rpEdges q := hEq ▸ Finset.mem_image.mpr ⟨w, by rw [hpuw]; simp, rfl⟩
      rcases Finset.mem_image.mp he1 with ⟨a₁, ha1, h1⟩
      rcases Finset.mem_image.mp he2 with ⟨a₂, ha2, h2⟩
      have hmq1 : rmid q ∈ ({u, rmid p} : Finset V) := h1 ▸ by simp
      have hmq2 : rmid q ∈ ({w, rmid p} : Finset V) := h2 ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmq1 hmq2
      rcases hmq1 with h1' | h1' <;> rcases hmq2 with h2' | h2'
      · exact absurd (h1'.symm.trans h2') huw
      · exact h2'.symm
      · exact h1'.symm
      · exact h1'.symm
    have hverts : ∀ r : RawP, vertsOf (rpEdges r) = insert (rmid r) (rhubs r) := fun r => by
      ext x; simp only [mem_vertsOf_iff, rpEdges, Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx.elim (fun h => Or.inr (h ▸ hu)) Or.inl
      · rintro (rfl | hx)
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hrhub_card r]; omega)
          exact ⟨{u, rmid r}, ⟨u, hu, rfl⟩, by simp⟩
        · exact ⟨{x, rmid r}, ⟨x, hx, rfl⟩, by simp⟩
    have hVeq : insert (rmid p) (rhubs p) = insert (rmid q) (rhubs q) := by
      rw [← hverts p, ← hverts q, hEq]
    ext x
    have hx_iff : ∀ r : RawP, x ∈ rhubs r ↔ x ∈ insert (rmid r) (rhubs r) ∧ x ≠ rmid r := fun r => by
      simp only [Finset.mem_insert]
      exact ⟨fun hx => ⟨Or.inr hx, fun h => hrmid_not r (h ▸ hx)⟩, fun ⟨h, hne⟩ => h.resolve_left hne⟩
    rw [hx_iff p, hx_iff q, hVeq, hmid_eq]
  -- Step 3: Cancel identical opposite raw paths!
  let isCanc (p : RawP) : Prop := ∃ q : RawP, rsign q = !rsign p ∧ rpEdges q = rpEdges p
  let Alive : Finset RawP := Finset.univ.filter (fun p => ¬ isCanc p)
  -- Check: for each hub pair `h`, cancelled `+` and `-` paths have equal counts, so `a_h % t = b_h % t`!
  have halive_mod : ∀ h : Finset V,
      (Alive.filter (fun p => rsign p = true ∧ rhubs p = h)).card % t =
      (Alive.filter (fun p => rsign p = false ∧ rhubs p = h)).card % t := by
    intro h
    -- Cancelled `+` paths on `h` biject with cancelled `-` paths on `h` via `rpEdges`!
    let CP := Finset.univ.filter (fun p : RawP => isCanc p ∧ rsign p = true ∧ rhubs p = h)
    let CM := Finset.univ.filter (fun p : RawP => isCanc p ∧ rsign p = false ∧ rhubs p = h)
    have hCeq : CP.card = CM.card := by
      have himg : CP.image rpEdges = CM.image rpEdges := by
        ext E; simp only [CP, CM, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨p, ⟨⟨q, hqs, hqE⟩, hps, hph⟩, rfl⟩
          have hqf : rsign q = false := by rw [hps] at hqs; exact hqs
          refine ⟨q, ⟨⟨p, by simp [hps, hqf], hqE.symm⟩, hqf, (hrpEdges_eq_hubs q p hqE).trans hph⟩, hqE⟩
        · rintro ⟨q, ⟨⟨p, hps, hpE⟩, hqs, hqh⟩, rfl⟩
          have hpt : rsign p = true := by rw [hqs] at hps; exact hps
          refine ⟨p, ⟨⟨q, by simp [hpt, hqs], hpE.symm⟩, hpt, (hrpEdges_eq_hubs p q hpE).trans hqh⟩, hpE⟩
      have hinj : ∀ (b : Bool), Set.InjOn rpEdges ↑(Finset.univ.filter (fun p : RawP => isCanc p ∧ rsign p = b ∧ rhubs p = h)) := by
        intro b p₁ h1 p₂ h2 hEq
        have hs1 := (Finset.mem_filter.mp h1).2.2.1; have hs2 := (Finset.mem_filter.mp h2).2.2.1
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hrhub_card p₁]; omega)
        have he1 : ({u, rmid p₁} : Finset V) ∈ rpEdges p₁ := Finset.mem_image_of_mem _ hu
        exact hraw_uniq_edge p₁ p₂ (hs1.trans hs2.symm) _ he1 (hEq ▸ he1)
      rw [← Finset.card_image_of_injOn (hinj true), ← Finset.card_image_of_injOn (hinj false), himg]
    -- Raw count on `h` for each sign is a multiple of `t`!
    have hraw_dvd : ∀ b : Bool, t ∣ (Finset.univ.filter (fun p : RawP => rsign p = b ∧ rhubs p = h)).card := by
      intro b
      let Bsel := (if b then B₂ else B₁).filter (fun K =>
        ∃ hmem : K ∈ B₁ ∪ B₂, ({getU ⟨K, hmem⟩, getV ⟨K, hmem⟩} : Finset V) = h)
      have hcard_eq : (Finset.univ.filter (fun p : RawP => rsign p = b ∧ rhubs p = h)).card = t * Bsel.card := by
        let partK (K : Finset (Finset V)) := Finset.univ.filter (fun p : RawP => rsign p = b ∧ rhubs p = h ∧ p.1.2.1.1 = K)
        have hU : Finset.univ.filter (fun p : RawP => rsign p = b ∧ rhubs p = h) = Bsel.biUnion partK := by
          ext p; simp only [Bsel, partK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨hs, hh⟩
            refine ⟨p.1.2.1.1, ⟨?_, p.1.2.1.2, hh⟩, hs, hh, rfl⟩
            cases b
            · simpa [rsign, hs] using p.2.1
            · simpa [rsign, hs] using p.2.1
          · rintro ⟨_, _, hs, hh, _⟩; exact ⟨hs, hh⟩
        rw [hU, Finset.card_biUnion]
        · have hper : ∀ K ∈ Bsel, (partK K).card = t := fun K hK => by
            rcases Finset.mem_filter.mp hK with ⟨hKB, hmem, hhK⟩
            let Ks : {K // K ∈ B₁ ∪ B₂} := ⟨K, hmem⟩
            have hbij : (partK K).image rmid = getM Ks := by
              ext m; simp only [partK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨p, ⟨_, _, hpK⟩, rfl⟩
                have hKs : p.1.2.1 = Ks := Subtype.ext hpK
                exact hKs ▸ p.2.2
              · intro hm
                have hB : if b then Ks.1 ∈ B₂ else Ks.1 ∈ B₁ := by cases b <;> simpa using hKB
                exact ⟨⟨(b, Ks, ⟨m, hmem_allM Ks hm⟩), ⟨hB, hm⟩⟩, ⟨rfl, hhK, rfl⟩, rfl⟩
            have hinj : Set.InjOn rmid ↑(partK K) := by
              intro p₁ h1 p₂ h2 hmeq
              have h1' := (Finset.mem_filter.mp h1).2
              have h2' := (Finset.mem_filter.mp h2).2
              exact Subtype.ext (Prod.ext (h1'.1.trans h2'.1.symm)
                (Prod.ext (Subtype.ext (h1'.2.2.trans h2'.2.2.symm)) (Subtype.ext hmeq)))
            rw [← Finset.card_image_of_injOn hinj, hbij, (hget Ks).2.2.2.1]
          rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro K₁ _ K₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
      exact ⟨Bsel.card, hcard_eq⟩
    have hsplit : ∀ b : Bool,
        (Finset.univ.filter (fun p : RawP => rsign p = b ∧ rhubs p = h)).card =
        (Alive.filter (fun p => rsign p = b ∧ rhubs p = h)).card +
        (Finset.univ.filter (fun p : RawP => isCanc p ∧ rsign p = b ∧ rhubs p = h)).card := fun b => by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext p; simp only [Alive, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hc : isCanc p <;> simp [hc]
      · rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).2.1
    obtain ⟨k1, hk1⟩ := hraw_dvd true
    obtain ⟨k2, hk2⟩ := hraw_dvd false
    have h1 := hsplit true; have h2 := hsplit false
    change (Finset.univ.filter (fun p : RawP => rsign p = true ∧ rhubs p = h)).card =
      (Alive.filter (fun p => rsign p = true ∧ rhubs p = h)).card + CP.card at h1
    change (Finset.univ.filter (fun p : RawP => rsign p = false ∧ rhubs p = h)).card =
      (Alive.filter (fun p => rsign p = false ∧ rhubs p = h)).card + CM.card at h2
    have hsum1 : (Alive.filter (fun p => rsign p = true ∧ rhubs p = h)).card + CP.card = t * k1 := by omega
    have hsum2 : (Alive.filter (fun p => rsign p = false ∧ rhubs p = h)).card + CP.card = t * k2 := by omega
    have hmod_cancel : ∀ a b c : ℕ, (a + c) % t = (b + c) % t → a % t = b % t := by
      intro a b c hEq
      have h1' : (a % t + c % t) % t = (b % t + c % t) % t := by simpa [Nat.add_mod] using hEq
      have ha := Nat.mod_lt a (by omega : 0 < t); have hb := Nat.mod_lt b (by omega : 0 < t)
      have hc := Nat.mod_lt c (by omega : 0 < t)
      have hmod2 : ∀ x : ℕ, x < t → (x + c % t) % t = if x + c % t < t then x + c % t else x + c % t - t := by
        intro x hx; split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : x + c % t = (x + c % t - t) + t := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod2 (a % t) ha, hmod2 (b % t) hb] at h1'
      split_ifs at h1' <;> omega
    apply hmod_cancel _ _ CP.card
    rw [hsum1, hsum2, Nat.mul_mod_right, Nat.mul_mod_right]
  -- Step 4: Group `Alive` per hub pair `h ∈ Alive.image rhubs` into mixed pairs `GM_0` and pure `t`-groups `GP_0`!
  let hubSet := Alive.image rhubs
  have hgrp_ex : ∀ h ∈ hubSet,
      ∃ (GP GM : Finset (Finset RawP)),
        Disjoint GP GM ∧
        (GP ∪ GM).biUnion id = Alive.filter (fun p => rhubs p = h) ∧
        (∀ g₁ ∈ GP ∪ GM, ∀ g₂ ∈ GP ∪ GM, g₁ ≠ g₂ → Disjoint g₁ g₂) ∧
        (∀ g ∈ GM, ∃ p₁ ∈ Alive.filter (fun p => rsign p = true ∧ rhubs p = h),
          ∃ p₂ ∈ Alive.filter (fun p => rsign p = false ∧ rhubs p = h), g = {p₁, p₂}) ∧
        ((∀ g ∈ GP, g.card = t ∧ g ⊆ Alive.filter (fun p => rsign p = true ∧ rhubs p = h)) ∨
         (∀ g ∈ GP, g.card = t ∧ g ⊆ Alive.filter (fun p => rsign p = false ∧ rhubs p = h))) := by
    intro h _
    have hdisj : Disjoint (Alive.filter (fun p => rsign p = true ∧ rhubs p = h))
        (Alive.filter (fun p => rsign p = false ∧ rhubs p = h)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have a := (Finset.mem_filter.mp h1).2.1; have b := (Finset.mem_filter.mp h2).2.1
      rw [a] at b; exact Bool.noConfusion b
    obtain ⟨GP, GM, hD, hU, hP, hGM, hGP⟩ := finset_pair_and_chunk (by omega : 1 ≤ t) _ _ hdisj (halive_mod h)
    have hU' : Alive.filter (fun p => rsign p = true ∧ rhubs p = h) ∪
        Alive.filter (fun p => rsign p = false ∧ rhubs p = h) = Alive.filter (fun p => rhubs p = h) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; cases rsign p <;> simp
    rw [hU'] at hU
    exact ⟨GP, GM, hD, hU, hP, hGM, hGP⟩
  choose GP_h GM_h hD_h hU_h hP_h hGM_h hGP_h using fun h : hubSet => hgrp_ex h.1 h.2
  let GP_0 : Finset (Finset RawP) := Finset.univ.biUnion GP_h
  let GM_0 : Finset (Finset RawP) := Finset.univ.biUnion GM_h
  -- Basic partition facts for `GP_0, GM_0` over `Alive`:
  have hG0_sub_h : ∀ (h : hubSet) (g : Finset RawP), g ∈ GP_h h ∪ GM_h h →
      g.Nonempty ∧ ∀ p ∈ g, p ∈ Alive ∧ rhubs p = h.1 := by
    intro h g hg
    have hsub : g ⊆ Alive.filter (fun p => rhubs p = h.1) := by
      rw [← hU_h h]; exact Finset.subset_biUnion_of_mem id hg
    have hall : ∀ p ∈ g, p ∈ Alive ∧ rhubs p = h.1 := fun p hp => Finset.mem_filter.mp (hsub hp)
    have hne : g.Nonempty := by
      rcases Finset.mem_union.mp hg with hP | hM
      · rcases hGP_h h with h1 | h2
        · exact Finset.card_pos.mp (by rw [(h1 g hP).1]; omega)
        · exact Finset.card_pos.mp (by rw [(h2 g hP).1]; omega)
      · obtain ⟨p₁, _, _, _, rfl⟩ := hGM_h h g hM; exact ⟨p₁, by simp⟩
    exact ⟨hne, hall⟩
  have hG0_disj_h : ∀ (h₁ h₂ : hubSet), h₁ ≠ h₂ →
      ∀ g₁ ∈ GP_h h₁ ∪ GM_h h₁, ∀ g₂ ∈ GP_h h₂ ∪ GM_h h₂, Disjoint g₁ g₂ := by
    intro h₁ h₂ hne g₁ hg1 g₂ hg2
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact hne (Subtype.ext (((hG0_sub_h h₁ g₁ hg1).2 p hp1).2.symm.trans ((hG0_sub_h h₂ g₂ hg2).2 p hp2).2))
  have hGP0_GM0_disj : Disjoint GP_0 GM_0 := by
    rw [Finset.disjoint_left]; intro g h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨h₁, _, hg1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨h₂, _, hg2⟩
    by_cases hEq : h₁ = h₂
    · subst hEq; exact Finset.disjoint_left.mp (hD_h h₁) hg1 hg2
    · obtain ⟨p, hp⟩ := (hG0_sub_h h₁ g (Finset.mem_union_left _ hg1)).1
      exact Finset.disjoint_left.mp (hG0_disj_h h₁ h₂ hEq g (Finset.mem_union_left _ hg1)
        g (Finset.mem_union_right _ hg2)) hp hp
  have hG0_part : (GP_0 ∪ GM_0).biUnion id = Alive ∧
      ∀ g₁ ∈ GP_0 ∪ GM_0, ∀ g₂ ∈ GP_0 ∪ GM_0, g₁ ≠ g₂ → Disjoint g₁ g₂ := by
    constructor
    · ext p; simp only [GP_0, GM_0, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and, id_eq]
      constructor
      · rintro ⟨g, ⟨h, hg⟩ | ⟨h, hg⟩, hpg⟩
        · exact ((hG0_sub_h h g (Finset.mem_union_left _ hg)).2 p hpg).1
        · exact ((hG0_sub_h h g (Finset.mem_union_right _ hg)).2 p hpg).1
      · intro hpA
        let h : hubSet := ⟨rhubs p, Finset.mem_image_of_mem _ hpA⟩
        have hp_in : p ∈ (GP_h h ∪ GM_h h).biUnion id := by
          rw [hU_h h]; exact Finset.mem_filter.mpr ⟨hpA, rfl⟩
        rcases Finset.mem_biUnion.mp hp_in with ⟨g, hg, hpg⟩
        rcases Finset.mem_union.mp hg with hP | hM
        · exact ⟨g, Or.inl ⟨h, hP⟩, hpg⟩
        · exact ⟨g, Or.inr ⟨h, hM⟩, hpg⟩
    · intro g₁ h1 g₂ h2 hne
      have hmem_h : ∀ g ∈ GP_0 ∪ GM_0, ∃ h : hubSet, g ∈ GP_h h ∪ GM_h h := fun g hg => by
        rcases Finset.mem_union.mp hg with hP | hM
        · rcases Finset.mem_biUnion.mp hP with ⟨h, _, hg'⟩; exact ⟨h, Finset.mem_union_left _ hg'⟩
        · rcases Finset.mem_biUnion.mp hM with ⟨h, _, hg'⟩; exact ⟨h, Finset.mem_union_right _ hg'⟩
      obtain ⟨h₁, hg1⟩ := hmem_h g₁ h1; obtain ⟨h₂, hg2⟩ := hmem_h g₂ h2
      by_cases hEq : h₁ = h₂
      · subst hEq; exact hP_h h₁ g₁ hg1 g₂ hg2 hne
      · exact hG0_disj_h h₁ h₂ hEq g₁ hg1 g₂ hg2
  -- Step 5a: Discard unpinned pure-free auxiliary components!
  let auxAdj0 (p q : RawP) : Prop :=
    p ∈ Alive ∧ q ∈ Alive ∧ ((∃ e, e ∈ rpEdges p ∧ e ∈ rpEdges q) ∨ (∃ g ∈ GM_0, p ∈ g ∧ q ∈ g))
  have haux0_symm : ∀ {p q : RawP}, auxAdj0 p q → auxAdj0 q p := fun {p q} ⟨hp, hq, h⟩ =>
    ⟨hq, hp, h.elim (fun ⟨e, h1, h2⟩ => Or.inl ⟨e, h2, h1⟩) (fun ⟨g, hg, h1, h2⟩ => Or.inr ⟨g, hg, h2, h1⟩)⟩
  let keepAux (p : RawP) : Prop :=
    (∃ q ∈ Alive, Relation.ReflTransGen auxAdj0 p q ∧ ∃ e ∈ E_L, e ∈ rpEdges q) ∨
    (∃ q ∈ Alive, Relation.ReflTransGen auxAdj0 p q ∧ ∃ g ∈ GP_0, q ∈ g)
  let Alive₁ : Finset RawP := Alive.filter keepAux
  have hkeep_closed : ∀ p q : RawP, auxAdj0 p q → (p ∈ Alive₁ ↔ q ∈ Alive₁) := by
    intro p q hadj
    have hstep : ∀ a b : RawP, auxAdj0 a b → keepAux a → keepAux b := fun a b hab ha => by
      have hba : Relation.ReflTransGen auxAdj0 b a := Relation.ReflTransGen.single (haux0_symm hab)
      rcases ha with ⟨r, hr, har, hE⟩ | ⟨r, hr, har, hG⟩
      · exact Or.inl ⟨r, hr, hba.trans har, hE⟩
      · exact Or.inr ⟨r, hr, hba.trans har, hG⟩
    simp only [Alive₁, Finset.mem_filter]
    exact ⟨fun ⟨_, ha⟩ => ⟨hadj.2.1, hstep p q hadj ha⟩, fun ⟨_, hb⟩ => ⟨hadj.1, hstep q p (haux0_symm hadj) hb⟩⟩
  -- Step 5b: Take edge-connected component `E_comp` of `E₁ := Alive₁.biUnion rpEdges` containing `E_L`!
  let E₁ : Finset (Finset V) := Alive₁.biUnion rpEdges
  have hEL_sub_E1 : E_L ⊆ E₁ := by
    intro e heL
    have h1 := hraw_cov_pos e (Finset.mem_union_right _ heL)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun p : RawP => rsign p = true ∧ e ∈ rpEdges p)).card)
    rcases (Finset.mem_filter.mp hp).2 with ⟨hps, hep⟩
    have hpA : p ∈ Alive := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨q, hqs, hqE⟩ => ?_⟩
      have hqf : rsign q = false := by rw [hps] at hqs; exact hqs
      have h0 := hraw_cov_neg_L e heL
      have hpos : 0 < (Finset.univ.filter (fun r : RawP => rsign r = false ∧ e ∈ rpEdges r)).card :=
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqf, hqE.symm ▸ hep⟩⟩
      omega
    have hp1 : p ∈ Alive₁ := Finset.mem_filter.mpr ⟨hpA, Or.inl ⟨p, hpA, Relation.ReflTransGen.refl, e, heL, hep⟩⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp1, hep⟩
  have hE1_sub_all : E₁ ⊆ E_A ∪ E_L := by
    intro e he1
    rcases Finset.mem_biUnion.mp he1 with ⟨p, _, hep⟩
    have heK := hrpEdges_sub_K p hep
    cases hs : p.1.1
    · have hp1 : p.1.2.1.1 ∈ B₁ := by simpa [hs] using p.2.1
      exact Finset.mem_union_left _ (hB1.2.1 ▸ Finset.mem_biUnion.mpr ⟨_, hp1, heK⟩)
    · have hp2 : p.1.2.1.1 ∈ B₂ := by simpa [hs] using p.2.1
      exact hB2.2.1 ▸ Finset.mem_biUnion.mpr ⟨_, hp2, heK⟩
  have hE1_sim : IsSimpleEdgeSet E₁ := fun e he => (Finset.mem_union.mp (hE1_sub_all he)).elim (hSimA e) (hSimL e)
  obtain ⟨v₀, hv0L⟩ := Finset.card_pos.mp (by rw [hVL, isCycle_vertsOf_card hLcyc]; omega : 0 < V_L.card)
  let V_comp : Finset V := (vertsOf E₁).filter (fun v => Relation.ReflTransGen (edgeAdj E₁) v₀ v)
  let E_comp : Finset (Finset V) := E₁.filter (fun e => e ⊆ V_comp)
  have hEL_sub_comp : E_L ⊆ E_comp := by
    have hLconn := isCycle_connected hLcyc
    have hVL_sub : V_L ⊆ V_comp := by
      intro v hv
      have hreachL := hLconn v₀ (hVL ▸ hv0L) v (hVL ▸ hv)
      have hreach1 : Relation.ReflTransGen (edgeAdj E₁) v₀ v := by
        clear hv
        induction hreachL with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih => exact ih.tail (hEL_sub_E1 hab)
      exact Finset.mem_filter.mpr ⟨vertsOf_subset_of_subset hEL_sub_E1 (hVL ▸ hv), hreach1⟩
    intro e heL
    exact Finset.mem_filter.mpr ⟨hEL_sub_E1 heL, fun x hx => hVL_sub (hVL.symm ▸ mem_vertsOf_iff.mpr ⟨e, heL, hx⟩)⟩
  have hVcomp_eq : vertsOf E_comp = V_comp := by
    apply Finset.Subset.antisymm
    · intro v hv; rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩
      exact (Finset.mem_filter.mp he).2 hve
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hv1, hreach⟩
      rcases mem_vertsOf_iff.mp hv1 with ⟨e, he1, hve⟩
      obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (hE1_sim e he1)
      have hsub : ({a, b} : Finset V) ⊆ V_comp := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hve
        have hx1 : x ∈ vertsOf E₁ := mem_vertsOf_iff.mpr ⟨{a, b}, he1, by simp [hx]⟩
        refine Finset.mem_filter.mpr ⟨hx1, ?_⟩
        rcases hve with rfl | rfl <;> rcases hx with rfl | rfl
        · exact hreach
        · exact hreach.tail he1
        · exact hreach.tail (by unfold edgeAdj; rwa [Finset.pair_comm])
        · exact hreach
      exact mem_vertsOf_iff.mpr ⟨{a, b}, Finset.mem_filter.mpr ⟨he1, hsub⟩, hve⟩
  have hEcomp_conn : IsGraphConnectedOn E_comp (vertsOf E_comp) := by
    rw [hVcomp_eq]
    have hreach_in : ∀ v ∈ V_comp, Relation.ReflTransGen (edgeAdj E_comp) v₀ v := by
      intro v hv
      have h1 : Relation.ReflTransGen (edgeAdj E₁) v₀ v := (Finset.mem_filter.mp hv).2
      induction h1 with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y hrx hxy ih =>
        have hxV : x ∈ V_comp := Finset.mem_filter.mpr
          ⟨mem_vertsOf_iff.mpr ⟨{x, y}, hxy, by simp⟩, hrx⟩
        have hyV : y ∈ V_comp := Finset.mem_filter.mpr
          ⟨mem_vertsOf_iff.mpr ⟨{x, y}, hxy, by simp⟩, hrx.tail hxy⟩
        have hxy_comp : edgeAdj E_comp x y := Finset.mem_filter.mpr ⟨hxy, fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption⟩
        exact (ih hxV).tail hxy_comp
    have hsymm_c : ∀ {x y : V}, edgeAdj E_comp x y → edgeAdj E_comp y x := fun {x y} h => by
      unfold edgeAdj at *; rwa [Finset.pair_comm]
    have hrev_fn : ∀ u : V, Relation.ReflTransGen (edgeAdj E_comp) v₀ u →
        Relation.ReflTransGen (edgeAdj E_comp) u v₀ := fun u h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact Relation.ReflTransGen.head (hsymm_c hab) ih
    intro u hu v hv
    exact (hrev_fn u (hreach_in u hu)).trans (hreach_in v hv)
  -- Step 5c: Retain paths `Alive₂` lying in `E_comp`! Every path/group/aux-component touching `E_comp` lies wholly in `E_comp`!
  have hVcomp_closed : ∀ e ∈ E₁, ∀ x ∈ e, x ∈ V_comp → e ∈ E_comp := by
    intro e he1 x hxe hxV
    obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (hE1_sim e he1)
    refine Finset.mem_filter.mpr ⟨he1, fun y hy => Finset.mem_filter.mpr
      ⟨mem_vertsOf_iff.mpr ⟨{a, b}, he1, hy⟩, ?_⟩⟩
    have hxR := (Finset.mem_filter.mp hxV).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe hy
    rcases hxe with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxR
    · exact hxR.tail he1
    · exact hxR.tail (by unfold edgeAdj; rwa [Finset.pair_comm])
    · exact hxR
  let Alive₂ : Finset RawP := Alive₁.filter (fun p => rpEdges p ⊆ E_comp)
  have hpath_touch_comp : ∀ p ∈ Alive₁, (∃ e ∈ rpEdges p, e ∈ E_comp) ∨ (∃ v ∈ rhubs p, v ∈ V_comp) →
      p ∈ Alive₂ := by
    intro p hp1 htouch
    have hpe1 : rpEdges p ⊆ E₁ := Finset.subset_biUnion_of_mem rpEdges hp1
    have hmid_in : rmid p ∈ V_comp := by
      rcases htouch with ⟨e, hep, heC⟩ | ⟨v, hv, hvC⟩
      · have hsub := (Finset.mem_filter.mp heC).2
        rcases Finset.mem_image.mp hep with ⟨u, _, rfl⟩
        exact hsub (by simp)
      · have he_in : ({v, rmid p} : Finset V) ∈ E₁ := hpe1 (Finset.mem_image_of_mem _ hv)
        exact (Finset.mem_filter.mp (hVcomp_closed _ he_in v (by simp) hvC)).2 (by simp)
    refine Finset.mem_filter.mpr ⟨hp1, fun e hep => ?_⟩
    have hm_in_e : rmid p ∈ e := by rcases Finset.mem_image.mp hep with ⟨u, _, rfl⟩; simp
    exact hVcomp_closed e (hpe1 hep) (rmid p) hm_in_e hmid_in
  -- Define `E_H := E_comp \ E_L ⊆ E_A`, `G_pure`, `G_mix` lifted to `PIdx := Alive₂`, and call `k2t_path_system_cycle_rank_bound`!
  let E_H : Finset (Finset V) := E_comp \ E_L
  have hEH_sub_A : E_H ⊆ E_A := fun e he => by
    rcases Finset.mem_sdiff.mp he with ⟨heC, heNotL⟩
    exact (Finset.mem_union.mp (hE1_sub_all (Finset.mem_filter.mp heC).1)).resolve_right heNotL
  have hEtot_eq : E_H ∪ E_L = E_comp := Finset.sdiff_union_of_subset hEL_sub_comp
  have hgroup_whole : ∀ g ∈ GP_0 ∪ GM_0, (∃ p ∈ g, p ∈ Alive₂) → ∀ q ∈ g, q ∈ Alive₂ := by
    intro g hg ⟨p, hpg, hp2⟩ q hqg
    have hp1 : p ∈ Alive₁ := (Finset.mem_filter.mp hp2).1
    have hq1 : q ∈ Alive₁ := by
      rcases Finset.mem_union.mp hg with hP | hM
      · have hqA : q ∈ Alive := by rw [← hG0_part.1]; exact Finset.mem_biUnion.mpr ⟨g, hg, hqg⟩
        exact Finset.mem_filter.mpr ⟨hqA, Or.inr ⟨q, hqA, Relation.ReflTransGen.refl, g, hP, hqg⟩⟩
      · have hqA : q ∈ Alive := by rw [← hG0_part.1]; exact Finset.mem_biUnion.mpr ⟨g, hg, hqg⟩
        exact (hkeep_closed p q ⟨(Finset.mem_filter.mp hp1).1, hqA, Or.inr ⟨g, hM, hpg, hqg⟩⟩).mp hp1
    -- `p` and `q` have the SAME `rhubs`!
    have hhub_eq : rhubs p = rhubs q := by
      have hmem_h : ∃ h : hubSet, g ∈ GP_h h ∪ GM_h h := by
        rcases Finset.mem_union.mp hg with hP | hM
        · rcases Finset.mem_biUnion.mp hP with ⟨h, _, hg'⟩; exact ⟨h, Finset.mem_union_left _ hg'⟩
        · rcases Finset.mem_biUnion.mp hM with ⟨h, _, hg'⟩; exact ⟨h, Finset.mem_union_right _ hg'⟩
      obtain ⟨h, hgh⟩ := hmem_h
      exact ((hG0_sub_h h g hgh).2 p hpg).2.trans ((hG0_sub_h h g hgh).2 q hqg).2.symm
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hrhub_card p]; omega)
    have huC : u ∈ V_comp :=
      (Finset.mem_filter.mp ((Finset.mem_filter.mp hp2).2 (Finset.mem_image_of_mem _ hu))).2 (by simp)
    exact hpath_touch_comp q hq1 (Or.inr ⟨u, hhub_eq ▸ hu, huC⟩)
  -- Lift `g ⊆ Alive₂` to `Finset Alive₂`:
  let liftG (g : Finset RawP) : Finset Alive₂ := Finset.univ.filter (fun p : Alive₂ => p.1 ∈ g)
  let G_pure : Finset (Finset Alive₂) := (GP_0.filter (fun g => ∀ p ∈ g, p ∈ Alive₂)).image liftG
  let G_mix : Finset (Finset Alive₂) := (GM_0.filter (fun g => ∀ p ∈ g, p ∈ Alive₂)).image liftG
  have hlift_card : ∀ g : Finset RawP, (∀ p ∈ g, p ∈ Alive₂) → (liftG g).card = g.card := by
    intro g hall
    have himg : (liftG g).image Subtype.val = g := by
      ext p; simp only [liftG, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨q, hq, hEq⟩ => hEq ▸ hq, fun hpg => ⟨⟨p, hall p hpg⟩, hpg, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
  have hlift_inj : ∀ g₁ g₂ : Finset RawP, (∀ p ∈ g₁, p ∈ Alive₂) → (∀ p ∈ g₂, p ∈ Alive₂) →
      liftG g₁ = liftG g₂ → g₁ = g₂ := by
    intro g₁ g₂ h1 h2 hEq; ext p
    constructor
    · intro hp1; have : (⟨p, h1 p hp1⟩ : Alive₂) ∈ liftG g₂ := hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
      exact (Finset.mem_filter.mp this).2
    · intro hp2; have : (⟨p, h2 p hp2⟩ : Alive₂) ∈ liftG g₁ := hEq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩
      exact (Finset.mem_filter.mp this).2
  -- Coverage of `E_H` and `E_L` by `Alive₂`:
  have halive2_cov : ∀ e ∈ E_comp,
      (e ∈ E_H →
        (Finset.univ.filter (fun p : Alive₂ => rsign p.1 = true ∧ e ∈ rpEdges p.1)).card = 1 ∧
        (Finset.univ.filter (fun p : Alive₂ => rsign p.1 = false ∧ e ∈ rpEdges p.1)).card = 1) ∧
      (e ∈ E_L →
        (Finset.univ.filter (fun p : Alive₂ => rsign p.1 = true ∧ e ∈ rpEdges p.1)).card = 1 ∧
        (Finset.univ.filter (fun p : Alive₂ => rsign p.1 = false ∧ e ∈ rpEdges p.1)).card = 0) := by
    intro e heC
    have he1 : e ∈ E₁ := (Finset.mem_filter.mp heC).1
    rcases Finset.mem_biUnion.mp he1 with ⟨p₀, hp0_1, hep0⟩
    have hp0_A : p₀ ∈ Alive := (Finset.mem_filter.mp hp0_1).1
    -- Any raw path `p` with `e ∈ rpEdges p` is ALSO in `Alive₂`!
    have hraw_in_A2 : ∀ p : RawP, e ∈ rpEdges p → p ∈ Alive₂ := by
      intro p hep
      have hpA : p ∈ Alive := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨q, hqs, hqE⟩ => ?_⟩
        by_cases hsign : rsign p = rsign p₀
        · have hEq := hraw_uniq_edge p p₀ hsign e hep hep0
          exact (Finset.mem_filter.mp hp0_A).2 (hEq ▸ ⟨q, hqs, hqE⟩)
        · have hqs0 : rsign q = rsign p₀ := by
            cases h1 : rsign p <;> cases h2 : rsign p₀
            · exact absurd (h1.trans h2.symm) hsign
            · rw [hqs, h1]; rfl
            · rw [hqs, h1]; rfl
            · exact absurd (h1.trans h2.symm) hsign
          have hEq := hraw_uniq_edge q p₀ hqs0 e (hqE.symm ▸ hep) hep0
          exact (Finset.mem_filter.mp hp0_A).2 ⟨p, by rw [← hEq, hqs]; cases rsign p <;> rfl, hEq ▸ hqE.symm⟩
      have hp1 : p ∈ Alive₁ :=
        (hkeep_closed p₀ p ⟨hp0_A, hpA, Or.inl ⟨e, hep0, hep⟩⟩).mp hp0_1
      exact hpath_touch_comp p hp1 (Or.inl ⟨e, hep, heC⟩)
    have hcard_eq : ∀ b : Bool,
        (Finset.univ.filter (fun p : Alive₂ => rsign p.1 = b ∧ e ∈ rpEdges p.1)).card =
        (Finset.univ.filter (fun p : RawP => rsign p = b ∧ e ∈ rpEdges p)).card := fun b => by
      have himg : (Finset.univ.filter (fun p : Alive₂ => rsign p.1 = b ∧ e ∈ rpEdges p.1)).image Subtype.val =
          Finset.univ.filter (fun p : RawP => rsign p = b ∧ e ∈ rpEdges p) := by
        ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨q, hq, hEq⟩ => hEq ▸ hq, fun ⟨hb, hep⟩ => ⟨⟨p, hraw_in_A2 p hep⟩, ⟨hb, hep⟩, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
    exact ⟨fun heH => ⟨(hcard_eq true).trans (hraw_cov_pos e (Finset.mem_union_left _ (hEH_sub_A heH))),
                       (hcard_eq false).trans (hraw_cov_neg_A e (hEH_sub_A heH))⟩,
           fun heL => ⟨(hcard_eq true).trans (hraw_cov_pos e (Finset.mem_union_right _ heL)),
                       (hcard_eq false).trans (hraw_cov_neg_L e heL)⟩⟩
  -- Invoke `k2t_path_system_cycle_rank_bound`!
  let auxAdj2 (p q : Alive₂) : Prop :=
    (∃ e ∈ E_H ∪ E_L, e ∈ rpEdges p.1 ∧ e ∈ rpEdges q.1) ∨ (∃ g ∈ G_mix, p ∈ g ∧ q ∈ g)
  have hbound : 2 * (vertsOf E_H \ V_L).card + (2 * t - 2) ≤ E_H.card := by
    refine k2t_path_system_cycle_rank_bound ht3 hLcyc hVL
      (fun e he => hSimA e (hEH_sub_A he)) (hDisjLA.mono_right hEH_sub_A)
      (hEtot_eq.symm ▸ hEcomp_conn)
      (fun p : Alive₂ => rsign p.1) (fun p : Alive₂ => rhubs p.1) (fun p : Alive₂ => rmid p.1)
      (fun p => hrhub_card p.1) (fun p => hrmid_not p.1) (fun p : Alive₂ => rpEdges p.1)
      (fun _ => rfl) (fun p => hEtot_eq.symm ▸ (Finset.mem_filter.mp p.2).2)
      (fun e he => (halive2_cov e (hEtot_eq ▸ Finset.mem_union_left _ he)).1 he)
      (fun e he => (halive2_cov e (hEtot_eq ▸ Finset.mem_union_right _ he)).2 he)
      G_pure G_mix ?_ ?_ ?_ ?_ ?_ auxAdj2 (fun _ _ => Iff.rfl) ?_
    · rw [Finset.disjoint_left]; intro g h1 h2
      rcases Finset.mem_image.mp h1 with ⟨g₁, hg1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨g₂, hg2, hEq⟩
      have hge := hlift_inj g₁ g₂ (Finset.mem_filter.mp hg1).2 (Finset.mem_filter.mp hg2).2 hEq.symm
      exact Finset.disjoint_left.mp hGP0_GM0_disj (Finset.mem_filter.mp hg1).1 (hge ▸ (Finset.mem_filter.mp hg2).1)
    · intro g hg
      rcases Finset.mem_image.mp hg with ⟨g₀, hg0, rfl⟩
      rcases Finset.mem_filter.mp hg0 with ⟨hg0P, hall⟩
      rcases Finset.mem_biUnion.mp hg0P with ⟨h, _, hg0h⟩
      refine ⟨(hlift_card g₀ hall).trans ?_, ?_, h.1, fun p hp => ((hG0_sub_h h g₀ (Finset.mem_union_left _ hg0h)).2 p.1 (Finset.mem_filter.mp hp).2).2⟩
      · rcases hGP_h h with h1 | h2; exact (h1 g₀ hg0h).1; exact (h2 g₀ hg0h).1
      · rcases hGP_h h with h1 | h2
        · exact ⟨true, fun p hp => (Finset.mem_filter.mp ((h1 g₀ hg0h).2 (Finset.mem_filter.mp hp).2)).2.1⟩
        · exact ⟨false, fun p hp => (Finset.mem_filter.mp ((h2 g₀ hg0h).2 (Finset.mem_filter.mp hp).2)).2.1⟩
    · intro g₁ hg1 g₂ hg2 p₁ hp1 p₂ hp2 hhub
      rcases Finset.mem_image.mp hg1 with ⟨g₁₀, hg1₀, rfl⟩
      rcases Finset.mem_image.mp hg2 with ⟨g₂₀, hg2₀, rfl⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hg1₀).1 with ⟨h₁, _, hg1h⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hg2₀).1 with ⟨h₂, _, hg2h⟩
      have hh1 : rhubs p₁.1 = h₁.1 := ((hG0_sub_h h₁ g₁₀ (Finset.mem_union_left _ hg1h)).2 p₁.1 (Finset.mem_filter.mp hp1).2).2
      have hh2 : rhubs p₂.1 = h₂.1 := ((hG0_sub_h h₂ g₂₀ (Finset.mem_union_left _ hg2h)).2 p₂.1 (Finset.mem_filter.mp hp2).2).2
      have hheq : h₁ = h₂ := Subtype.ext (hh1.symm.trans (hhub.trans hh2))
      subst hheq
      rcases hGP_h h₁ with hT | hF
      · rw [(Finset.mem_filter.mp ((hT g₁₀ hg1h).2 (Finset.mem_filter.mp hp1).2)).2.1,
            (Finset.mem_filter.mp ((hT g₂₀ hg2h).2 (Finset.mem_filter.mp hp2).2)).2.1]
      · rw [(Finset.mem_filter.mp ((hF g₁₀ hg1h).2 (Finset.mem_filter.mp hp1).2)).2.1,
            (Finset.mem_filter.mp ((hF g₂₀ hg2h).2 (Finset.mem_filter.mp hp2).2)).2.1]
    · intro g hg
      rcases Finset.mem_image.mp hg with ⟨g₀, hg0, rfl⟩
      rcases Finset.mem_filter.mp hg0 with ⟨hg0M, hall⟩
      rcases Finset.mem_biUnion.mp hg0M with ⟨h, _, hg0h⟩
      obtain ⟨p₁, hp1, p₂, hp2, rfl⟩ := hGM_h h g₀ hg0h
      have hp1A2 : p₁ ∈ Alive₂ := hall p₁ (by simp)
      have hp2A2 : p₂ ∈ Alive₂ := hall p₂ (by simp)
      have hne12 : (⟨p₁, hp1A2⟩ : Alive₂) ≠ ⟨p₂, hp2A2⟩ := fun hEq => by
        have a := (Finset.mem_filter.mp hp1).2.1; have b := (Finset.mem_filter.mp hp2).2.1
        have hp12 : p₁ = p₂ := congrArg Subtype.val hEq
        rw [hp12] at a; rw [a] at b; exact Bool.noConfusion b
      refine ⟨⟨p₁, hp1A2⟩, ⟨p₂, hp2A2⟩, hne12, ?_, (Finset.mem_filter.mp hp1).2.1, (Finset.mem_filter.mp hp2).2.1,
        (Finset.mem_filter.mp hp1).2.2.trans (Finset.mem_filter.mp hp2).2.2.symm⟩
      ext q; simp only [liftG, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    · constructor
      · ext p; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, iff_true, id_eq]
        have hpA : p.1 ∈ Alive := (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).1
        have hpU : p.1 ∈ (GP_0 ∪ GM_0).biUnion id := hG0_part.1.symm ▸ hpA
        rcases Finset.mem_biUnion.mp hpU with ⟨g₀, hg0, hpg0⟩
        have hall : ∀ q ∈ g₀, q ∈ Alive₂ := hgroup_whole g₀ hg0 ⟨p.1, hpg0, p.2⟩
        rcases Finset.mem_union.mp hg0 with hP | hM
        · exact ⟨liftG g₀, Or.inl (Finset.mem_image.mpr ⟨g₀, Finset.mem_filter.mpr ⟨hP, hall⟩, rfl⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpg0⟩⟩
        · exact ⟨liftG g₀, Or.inr (Finset.mem_image.mpr ⟨g₀, Finset.mem_filter.mpr ⟨hM, hall⟩, rfl⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpg0⟩⟩
      · intro g₁ h1 g₂ h2 hne
        have hex : ∀ g ∈ G_pure ∪ G_mix, ∃ g₀ ∈ GP_0 ∪ GM_0, (∀ p ∈ g₀, p ∈ Alive₂) ∧ liftG g₀ = g := fun g hg => by
          rcases Finset.mem_union.mp hg with hP | hM
          · rcases Finset.mem_image.mp hP with ⟨g₀, hg0, rfl⟩
            exact ⟨g₀, Finset.mem_union_left _ (Finset.mem_filter.mp hg0).1, (Finset.mem_filter.mp hg0).2, rfl⟩
          · rcases Finset.mem_image.mp hM with ⟨g₀, hg0, rfl⟩
            exact ⟨g₀, Finset.mem_union_right _ (Finset.mem_filter.mp hg0).1, (Finset.mem_filter.mp hg0).2, rfl⟩
        obtain ⟨g₁₀, hg1₀, hall1, rfl⟩ := hex g₁ h1
        obtain ⟨g₂₀, hg2₀, hall2, rfl⟩ := hex g₂ h2
        have hne0 : g₁₀ ≠ g₂₀ := fun h => hne (h ▸ rfl)
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact Finset.disjoint_left.mp (hG0_part.2 g₁₀ hg1₀ g₂₀ hg2₀ hne0)
          (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    · -- `haux_keep`: lift `auxAdj0`-paths from `p.1 ∈ Alive₁` into `Alive₂`!
      intro p
      have hlift_step : ∀ {a : Alive₂} {b : RawP}, auxAdj0 a.1 b →
          ∃ hb : b ∈ Alive₂, auxAdj2 a ⟨b, hb⟩ := by
        intro a b hadj
        have hb1 : b ∈ Alive₁ := (hkeep_closed a.1 b hadj).mp (Finset.mem_filter.mp a.2).1
        rcases hadj.2.2 with ⟨e, hea, heb⟩ | ⟨g, hg, ha, hb⟩
        · have heC : e ∈ E_comp := (Finset.mem_filter.mp a.2).2 hea
          have hb2 : b ∈ Alive₂ := hpath_touch_comp b hb1 (Or.inl ⟨e, heb, heC⟩)
          exact ⟨hb2, Or.inl ⟨e, hEtot_eq.symm ▸ heC, hea, heb⟩⟩
        · have hall : ∀ r ∈ g, r ∈ Alive₂ := hgroup_whole g (Finset.mem_union_right _ hg) ⟨a.1, ha, a.2⟩
          have hb2 : b ∈ Alive₂ := hall b hb
          refine ⟨hb2, Or.inr ⟨liftG g, Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hall⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩⟩
      have hlift_path : ∀ {a : Alive₂} {b : RawP}, Relation.ReflTransGen auxAdj0 a.1 b →
          ∃ hb : b ∈ Alive₂, Relation.ReflTransGen auxAdj2 a ⟨b, hb⟩ := by
        intro a b hrel
        induction hrel with
        | refl => exact ⟨a.2, Relation.ReflTransGen.refl⟩
        | tail _ hxy ih =>
          obtain ⟨hx2, hpath⟩ := ih
          obtain ⟨hy2, hstep⟩ := hlift_step (a := ⟨_, hx2⟩) hxy
          exact ⟨hy2, hpath.tail hstep⟩
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp p.2).1).2 with ⟨q, _, hrel, e, heL, heq⟩ | ⟨q, _, hrel, g, hgP, hqg⟩
      · obtain ⟨hq2, hpath⟩ := hlift_path hrel
        exact Or.inl ⟨⟨q, hq2⟩, hpath, e, heL, heq⟩
      · obtain ⟨hq2, hpath⟩ := hlift_path hrel
        have hall := hgroup_whole g (Finset.mem_union_left _ hgP) ⟨q, hqg, hq2⟩
        exact Or.inr ⟨⟨q, hq2⟩, hpath, liftG g, Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hgP, hall⟩, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqg⟩⟩
  -- Deduce `(vertsOf E_H \ V_L).Nonempty` from `hNoVL` and `2 * t - 2 ≥ 4`:
  have hUne : (vertsOf E_H \ V_L).Nonempty := by
    by_contra hemp
    have hVsub : vertsOf E_H ⊆ V_L := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hEH0 : E_H = ∅ := by
      by_contra hne
      obtain ⟨e, heH⟩ := Finset.ne_empty_iff_nonempty.mp hne
      exact hNoVL e (hEH_sub_A heH) fun x hx => hVsub (mem_vertsOf_iff.mpr ⟨e, heH, hx⟩)
    rw [hEH0, Finset.card_empty] at hbound; omega
  exact ⟨E_H, hEH_sub_A, hUne, hbound⟩

/-- **Strict Non-Attainment for ALL `K_{2,t}` (`t ≥ 2`, Both Even & Odd):**
Every admissible density `r` for `K_{2,t}`-absorbers strictly exceeds `2`! -/
theorem admissibleK2t_gt_two {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (h : AdmissibleK2t t r) :
    2 < r := by
  classical
  let f : Fin (4 * t) ↪ ℕ := Fin.valEmbedding
  let E_L : Finset (Finset ℕ) := cycleEdgesEmb f
  let V_L : Finset ℕ := vertsOf E_L
  have hLcyc : IsCycle (4 * t) E_L := ⟨by omega, f, rfl⟩
  have hVL_card : V_L.card = 4 * t := isCycle_vertsOf_card hLcyc
  have hDiv : IsK2tDivisible t E_L V_L := by
    refine ⟨isCycle_simple hLcyc, Subset.rfl, ?_, ?_⟩
    · rw [isCycle_card hLcyc]; exact ⟨2, by ring⟩
    · intro v _
      have hgcd_dvd : Nat.gcd 2 t ∣ 2 := Nat.gcd_dvd_left 2 t
      obtain ⟨k, hk⟩ := isCycle_degOf_even hLcyc v
      exact hgcd_dvd.trans ⟨k, by omega⟩
  obtain ⟨_, hAdm⟩ := h
  obtain ⟨C₂, hC₂⟩ := hAdm (4 * t)
  obtain ⟨E_A, _, B₁, B₂, _, _, _, hAbs, hDens, _⟩ := hC₂ E_L V_L hVL_card.le hDiv
  obtain ⟨E_H, hHsub, hUne, hnat⟩ := k2t_absorber_strict_barrier_all_t ht hLcyc rfl hAbs
  have hu_pos : (0 : ℝ) < ((vertsOf E_H \ V_L).card : ℝ) := by exact_mod_cast hUne.card_pos
  have hle_r : (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) ≤ r := hDens E_H hHsub hUne
  have hstrict : (2 : ℝ) * ((vertsOf E_H \ V_L).card : ℝ) < (E_H.card : ℝ) := by
    have h1 : 2 * (vertsOf E_H \ V_L).card < E_H.card := by dsimp only [V_L] at hnat ⊢; omega
    exact_mod_cast h1
  have hlt : (2 : ℝ) < (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) :=
    (lt_div_iff₀ hu_pos).mpr hstrict
  linarith

/-- Lower bound `2 ≤ d_abs(K_{2,t})` for ALL `t ≥ 2`. -/
theorem dAbsK2t_ge_two {t : ℕ} (ht : 2 ≤ t) (hne : {r : ℝ | AdmissibleK2t t r}.Nonempty) :
    (2 : ℝ) ≤ dAbsK2t t :=
  le_csInf hne fun _ hr => (admissibleK2t_gt_two ht hr).le

end AllTLowerBound

/-! ### Part 3: Exact Upper Bound `d_abs(K_{2,t}) ≤ 2` and `d_abs(K_{2,t}) = 2` for ALL `t ≥ 2` -/

section AllTUpperBound

private lemma isK2tDecomp_simple {V : Type*} [DecidableEq V] {t : ℕ}
    {E : Finset (Finset V)} {B : Finset (Finset (Finset V))} (h : IsK2tDecomp t E B) :
    IsSimpleEdgeSet E := by
  intro e he
  rw [← h.2.1] at he
  rcases Finset.mem_biUnion.mp he with ⟨K, hKB, heK⟩
  rcases h.1 K hKB with ⟨_, u, v, M, _, hu, hv, _, rfl⟩
  exact k2tEdges_simple hu hv e heK

private lemma isK2tDecomp_card {V : Type*} [DecidableEq V] {t : ℕ}
    {E : Finset (Finset V)} {B : Finset (Finset (Finset V))} (h : IsK2tDecomp t E B) :
    E.card = 2 * t * B.card := by
  rw [← h.2.1, Finset.card_biUnion (s := B) (t := id) (fun K₁ h1 K₂ h2 hne => h.2.2 K₁ h1 K₂ h2 hne)]
  have hKc : ∀ K ∈ B, (id K).card = 2 * t := fun K hK => by
    rcases h.1 K hK with ⟨_, u, v, M, huv, hu, hv, hMc, rfl⟩
    simp only [id_eq, k2tEdges_card huv hu hv, hMc]
  rw [Finset.sum_congr rfl hKc, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Ranked 2-Degeneracy Bound (Simultaneous Rooted & Ordinary `2`-Density):**
If `E` is a finite simple graph on `V_tot`, `Old ⊆ V_tot`, and `rk : ℕ → ℕ` satisfies:
- `rk v = 0` for `v ∈ Old`, `0 < rk v` for `v ∈ V_tot \ Old`,
- `rk` is injective on `V_tot \ Old`,
- every edge `e = {a, b} ∈ E` has `rk a ≠ rk b`,
- every `v ∈ V_tot \ Old` has at most `2` edges in `E` whose other endpoint has smaller `rk`,
then for EVERY `H ⊆ E`:
1. `H.card ≤ 2 * (vertsOf H \ Old).card` (rooted), AND
2. if `H.Nonempty`, `H.card + 3 ≤ 2 * (vertsOf H).card` (ordinary `2`-density `≤ 2`)! -/
private lemma two_degenerate_card_bounds {E : Finset (Finset ℕ)} {V_tot Old : Finset ℕ}
    (hSim : IsSimpleEdgeSet E) (hVerts : vertsOf E ⊆ V_tot)
    (rk : ℕ → ℕ)
    (hrk_old : ∀ v ∈ Old, rk v = 0)
    (hrk_pos : ∀ v ∈ V_tot \ Old, 0 < rk v)
    (hrk_inj : Set.InjOn rk ↑(V_tot \ Old))
    (hrk_edge : ∀ e ∈ E, ∀ a b, e = {a, b} → a ≠ b → rk a ≠ rk b)
    (hback2 : ∀ v ∈ V_tot \ Old,
      (E.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u = v ∨ rk u < rk v)).card ≤ 2)
    {H : Finset (Finset ℕ)} (hH : H ⊆ E) :
    H.card ≤ 2 * (vertsOf H \ Old).card ∧
    (H.Nonempty → H.card + 3 ≤ 2 * (vertsOf H).card) := by
  classical
  -- Map each edge `e ∈ H` to its unique maximum-rank endpoint `hiV e`:
  let hiV (e : Finset ℕ) : ℕ :=
    if h : e.Nonempty then (Finset.exists_max_image e rk h).choose else 0
  have hhi_spec : ∀ e ∈ H, hiV e ∈ e ∧ (∀ u ∈ e, u = hiV e ∨ rk u < rk (hiV e)) ∧
      hiV e ∈ vertsOf H \ Old := by
    intro e heH
    have heE := hH heH
    obtain ⟨a, b, hab, hEq⟩ := edge_eq_pair (hSim e heE)
    have hne : e.Nonempty := ⟨a, hEq ▸ by simp⟩
    have hdef : hiV e = (Finset.exists_max_image e rk hne).choose := by
      dsimp only [hiV]; rw [dite_eq_left hne]
    have hspec := (Finset.exists_max_image e rk hne).choose_spec
    rw [← hdef] at hspec
    have hmax_in : hiV e ∈ e := hspec.1
    have hstrict : ∀ u ∈ e, u = hiV e ∨ rk u < rk (hiV e) := by
      intro u hue
      by_cases huv : u = hiV e
      · exact Or.inl huv
      · right
        have hle := hspec.2 u hue
        have hne_rk : rk u ≠ rk (hiV e) := by
          have hpair : e = {u, hiV e} := by
            rw [hEq] at hue hmax_in huv ⊢
            simp only [Finset.mem_insert, Finset.mem_singleton] at hue hmax_in
            rcases hue with h1 | h1 <;> rcases hmax_in with h2 | h2
            · exact absurd (h1.trans h2.symm) huv
            · rw [h1, h2]
            · rw [h1, h2, Finset.pair_comm]
            · exact absurd (h1.trans h2.symm) huv
          exact hrk_edge e heE u (hiV e) hpair huv
        omega
    -- Show `hiV e ∉ Old`: the OTHER endpoint `u` satisfies `rk u < rk (hiV e)`, so `0 < rk (hiV e)`!
    have hnotOld : hiV e ∉ Old := by
      intro hOld
      have h0 : rk (hiV e) = 0 := hrk_old _ hOld
      obtain ⟨u, hue, hune⟩ : ∃ u ∈ e, u ≠ hiV e := by
        rw [hEq] at hmax_in ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmax_in
        rcases hmax_in with h1 | h1
        · exact ⟨b, by simp, fun h => hab (h.trans h1).symm⟩
        · exact ⟨a, by simp, fun h => hab (h.trans h1)⟩
      rcases hstrict u hue with hEq' | hlt
      · exact hune hEq'
      · omega
    exact ⟨hmax_in, hstrict, Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨e, heH, hmax_in⟩, hnotOld⟩⟩
  -- Fiber cardinality: `H.card = ∑ v ∈ vertsOf H \ Old, (H.filter (hiV · = v)).card`!
  have hfib_sum : H.card = ∑ v ∈ vertsOf H \ Old, (H.filter (fun e => hiV e = v)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun heH => ⟨hiV e, (hhi_spec e heH).2.2, heH, rfl⟩, fun ⟨_, _, heH, _⟩ => heH⟩
    · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfib_le2 : ∀ v ∈ vertsOf H \ Old, (H.filter (fun e => hiV e = v)).card ≤ 2 := by
    intro v hv
    have hvV : v ∈ V_tot \ Old := Finset.mem_sdiff.mpr
      ⟨hVerts (vertsOf_subset_of_subset hH (Finset.mem_sdiff.mp hv).1), (Finset.mem_sdiff.mp hv).2⟩
    refine (Finset.card_le_card fun e he => ?_).trans (hback2 v hvV)
    rcases Finset.mem_filter.mp he with ⟨heH, hhi⟩
    have hs := hhi_spec e heH
    rw [hhi] at hs
    exact Finset.mem_filter.mpr ⟨hH heH, hs.1, hs.2.1⟩
  have hrooted : H.card ≤ 2 * (vertsOf H \ Old).card := by
    rw [hfib_sum]
    calc ∑ v ∈ vertsOf H \ Old, (H.filter (fun e => hiV e = v)).card
        ≤ ∑ _v ∈ vertsOf H \ Old, 2 := Finset.sum_le_sum hfib_le2
      _ = 2 * (vertsOf H \ Old).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨hrooted, fun hneH => ?_⟩
  -- Ordinary bound `H.card + 3 ≤ 2 * (vertsOf H).card` when `H.Nonempty`:
  have hVH_ge2 : 2 ≤ (vertsOf H).card := by
    obtain ⟨e₀, he0⟩ := hneH
    obtain ⟨a, b, hab, hEq⟩ := edge_eq_pair (hSim e₀ (hH he0))
    have hsub : ({a, b} : Finset ℕ) ⊆ vertsOf H := fun x hx => mem_vertsOf_iff.mpr ⟨e₀, he0, hEq ▸ hx⟩
    exact (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
  let S₀ := vertsOf H ∩ Old
  let Spos := vertsOf H \ Old
  have hpart_V : (vertsOf H).card = S₀.card + Spos.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [S₀, Spos, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  by_cases hS0_ge2 : 2 ≤ S₀.card
  · dsimp only [Spos] at hpart_V; omega
  · -- `S₀.card ≤ 1`, so `Spos` is nonempty!
    have hSpos_ne : Spos.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₁, hv1_mem, hv1_min⟩ := Finset.exists_min_image Spos rk hSpos_ne
    by_cases hS0_1 : S₀.card = 1
    · -- `S₀ = {v₀}`: any edge with `hiV e = v₁` must be `{v₀, v₁}`, so fiber of `v₁` has card `≤ 1`!
      obtain ⟨v₀, hv0_eq⟩ := Finset.card_eq_one.mp hS0_1
      have hfib1 : (H.filter (fun e => hiV e = v₁)).card ≤ 1 := by
        have hsub1 : H.filter (fun e => hiV e = v₁) ⊆ {{v₀, v₁}} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heH, hhi⟩
          have hs := hhi_spec e heH; rw [hhi] at hs
          obtain ⟨a, b, hab, hEq⟩ := edge_eq_pair (hSim e (hH heH))
          obtain ⟨u, hue, hune⟩ : ∃ u ∈ e, u ≠ v₁ := by
            have hv1e := hs.1; rw [hEq] at hv1e ⊢
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv1e
            rcases hv1e with rfl | rfl; exact ⟨b, by simp, hab.symm⟩; exact ⟨a, by simp, hab⟩
          have hlt : rk u < rk v₁ := (hs.2.1 u hue).resolve_left hune
          have hu_in_H : u ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨e, heH, hue⟩
          have hu_old : u ∈ Old := by
            by_contra hnot
            have hu_pos : u ∈ Spos := Finset.mem_sdiff.mpr ⟨hu_in_H, hnot⟩
            have := hv1_min u hu_pos; omega
          have hu_v0 : u = v₀ := Finset.mem_singleton.mp (hv0_eq ▸ Finset.mem_inter.mpr ⟨hu_in_H, hu_old⟩)
          refine Finset.mem_singleton.mpr ?_
          rw [hEq] at hue hs ⊢
          have hv1e := hs.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hue hv1e
          rcases hue with rfl | rfl <;> rcases hv1e with rfl | rfl
          · exact absurd rfl hune
          · rw [hu_v0]
          · rw [hu_v0, Finset.pair_comm]
          · exact absurd rfl hune
        exact (Finset.card_le_card hsub1).trans (by simp)
      rw [hfib_sum, ← Finset.add_sum_erase _ _ hv1_mem]
      have hrest : ∑ v ∈ Spos.erase v₁, (H.filter (fun e => hiV e = v)).card ≤ 2 * (Spos.erase v₁).card := by
        calc _ ≤ ∑ _v ∈ Spos.erase v₁, 2 := Finset.sum_le_sum fun v hv => hfib_le2 v (Finset.mem_of_mem_erase hv)
          _ = 2 * (Spos.erase v₁).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hce := Finset.card_erase_add_one hv1_mem
      omega
    · -- `S₀.card = 0`, so `2 ≤ Spos.card`: fiber of `v₁` is `0`, fiber of 2nd-min `v₂` is `≤ 1`!
      have hS0_0 : S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
      have hfib1 : (H.filter (fun e => hiV e = v₁)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e heH hhi
        have hs := hhi_spec e heH; rw [hhi] at hs
        obtain ⟨a, b, hab, hEq⟩ := edge_eq_pair (hSim e (hH heH))
        obtain ⟨u, hue, hune⟩ : ∃ u ∈ e, u ≠ v₁ := by
          have hv1e := hs.1; rw [hEq] at hv1e ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1e
          rcases hv1e with rfl | rfl; exact ⟨b, by simp, hab.symm⟩; exact ⟨a, by simp, hab⟩
        have hlt : rk u < rk v₁ := (hs.2.1 u hue).resolve_left hune
        have hu_in_H : u ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨e, heH, hue⟩
        have hu_notOld : u ∉ Old := fun hO => by
          have : u ∈ S₀ := Finset.mem_inter.mpr ⟨hu_in_H, hO⟩; rw [hS0_0] at this; exact Finset.notMem_empty _ this
        have := hv1_min u (Finset.mem_sdiff.mpr ⟨hu_in_H, hu_notOld⟩); omega
      have hS2_ne : (Spos.erase v₁).Nonempty := Finset.card_pos.mp (by have := Finset.card_erase_add_one hv1_mem; omega)
      obtain ⟨v₂, hv2_mem, hv2_min⟩ := Finset.exists_min_image (Spos.erase v₁) rk hS2_ne
      have hfib2 : (H.filter (fun e => hiV e = v₂)).card ≤ 1 := by
        have hsub1 : H.filter (fun e => hiV e = v₂) ⊆ {{v₁, v₂}} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heH, hhi⟩
          have hs := hhi_spec e heH; rw [hhi] at hs
          obtain ⟨a, b, hab, hEq⟩ := edge_eq_pair (hSim e (hH heH))
          obtain ⟨u, hue, hune⟩ : ∃ u ∈ e, u ≠ v₂ := by
            have hv2e := hs.1; rw [hEq] at hv2e ⊢
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv2e
            rcases hv2e with rfl | rfl; exact ⟨b, by simp, hab.symm⟩; exact ⟨a, by simp, hab⟩
          have hlt : rk u < rk v₂ := (hs.2.1 u hue).resolve_left hune
          have hu_in_H : u ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨e, heH, hue⟩
          have hu_notOld : u ∉ Old := fun hO => by
            have : u ∈ S₀ := Finset.mem_inter.mpr ⟨hu_in_H, hO⟩; rw [hS0_0] at this; exact Finset.notMem_empty _ this
          have hu_v1 : u = v₁ := by
            by_contra hne1
            have := hv2_min u (Finset.mem_erase.mpr ⟨hne1, Finset.mem_sdiff.mpr ⟨hu_in_H, hu_notOld⟩⟩); omega
          refine Finset.mem_singleton.mpr ?_
          rw [hEq] at hue hs ⊢
          have hv2e := hs.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hue hv2e
          rcases hue with rfl | rfl <;> rcases hv2e with rfl | rfl
          · exact absurd rfl hune
          · rw [hu_v1]
          · rw [hu_v1, Finset.pair_comm]
          · exact absurd rfl hune
        exact (Finset.card_le_card hsub1).trans (by simp)
      rw [hfib_sum, ← Finset.add_sum_erase _ _ hv1_mem, ← Finset.add_sum_erase _ _ hv2_mem]
      have hrest : ∑ v ∈ (Spos.erase v₁).erase v₂, (H.filter (fun e => hiV e = v)).card ≤
          2 * ((Spos.erase v₁).erase v₂).card := by
        calc _ ≤ ∑ _v ∈ (Spos.erase v₁).erase v₂, 2 :=
              Finset.sum_le_sum fun v hv => hfib_le2 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
          _ = 2 * ((Spos.erase v₁).erase v₂).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hce1 := Finset.card_erase_add_one hv1_mem
      have hce2 := Finset.card_erase_add_one hv2_mem
      have _ := hrk_pos; have _ := hrk_inj
      omega

/-- Helper: partition any even-cardinality finset `S` into pairwise disjoint `2`-element pairs. -/
private lemma exists_pair_partition {α : Type*} [DecidableEq α] (S : Finset α) (hEven : Even S.card) :
    ∃ P : Finset (Finset α),
      (∀ p ∈ P, p.card = 2) ∧
      P.biUnion id = S ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → Disjoint p₁ p₂ := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hn
      subst hS0; exact ⟨∅, by simp, by simp, by simp⟩
    · rcases hEven with ⟨k, hk⟩
      have hge2 : 2 ≤ S.card := by omega
      obtain ⟨p₀, hp0_sub, hp0_card⟩ := Finset.exists_subset_card_eq hge2
      let S' := S \ p₀
      have hS'card : S'.card = n - 2 := by rw [Finset.card_sdiff_of_subset hp0_sub, hn, hp0_card]
      have hS'even : Even S'.card := ⟨k - 1, by omega⟩
      obtain ⟨P', hcard', hcov', hdisj'⟩ := ih S'.card (by omega) S' hS'even rfl
      refine ⟨insert p₀ P', ?_, ?_, ?_⟩
      · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'; exact hp0_card; exact hcard' p hp'
      · rw [Finset.biUnion_insert, id_eq, hcov']; exact Finset.union_sdiff_of_subset hp0_sub
      · intro p₁ h1 p₂ h2 hne
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · have hp2_sub : p₂ ⊆ S' := by rw [← hcov']; exact Finset.subset_biUnion_of_mem id h2'
          exact Finset.disjoint_sdiff.mono_right hp2_sub
        · have hp1_sub : p₁ ⊆ S' := by rw [← hcov']; exact Finset.subset_biUnion_of_mem id h1'
          exact (Finset.disjoint_sdiff.mono_right hp1_sub).symm
        · exact hdisj' p₁ h1' p₂ h2' hne

/-- Helper: handshaking modulo `2`: the number of odd-degree vertices in any simple graph `E`
with `vertsOf E ⊆ V_L` is EVEN. -/
private lemma even_card_odd_deg {E : Finset (Finset ℕ)} {V_L : Finset ℕ}
    (hSim : IsSimpleEdgeSet E) (hSub : vertsOf E ⊆ V_L) :
    Even (V_L.filter (fun v => degOf E v % 2 = 1)).card := by
  classical
  have hhs : ∑ v ∈ V_L, degOf E v = 2 * E.card := by
    calc ∑ v ∈ V_L, degOf E v
        = ∑ v ∈ V_L, ∑ e ∈ E, if v ∈ e then 1 else 0 :=
          Finset.sum_congr rfl fun v _ => by unfold degOf; rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ e ∈ E, ∑ v ∈ V_L, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, e.card := Finset.sum_congr rfl fun e he => by
          rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
          have hsub : e ⊆ V_L := fun x hx => hSub (mem_vertsOf_iff.mpr ⟨e, he, hx⟩)
          rw [Finset.inter_eq_right.mpr hsub]
      _ = ∑ _e ∈ E, 2 := Finset.sum_congr rfl fun e he => hSim e he
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hmod2 : (∑ v ∈ V_L, degOf E v) % 2 = (V_L.filter (fun v => degOf E v % 2 = 1)).card % 2 := by
    have hsplit : ∑ v ∈ V_L, degOf E v =
        ∑ v ∈ V_L.filter (fun v => degOf E v % 2 = 1), degOf E v +
        ∑ v ∈ V_L.filter (fun v => ¬ degOf E v % 2 = 1), degOf E v :=
      (Finset.sum_filter_add_sum_filter_not V_L (fun v => degOf E v % 2 = 1) (degOf E)).symm
    have h2 : (∑ v ∈ V_L.filter (fun v => ¬ degOf E v % 2 = 1), degOf E v) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have hz : ∑ v ∈ V_L.filter (fun v => ¬ degOf E v % 2 = 1), degOf E v % 2 = 0 :=
        Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
      rw [hz]
    have h1 : (∑ v ∈ V_L.filter (fun v => degOf E v % 2 = 1), degOf E v) % 2 =
        (V_L.filter (fun v => degOf E v % 2 = 1)).card % 2 := by
      rw [Finset.sum_nat_mod]
      have ho : ∑ v ∈ V_L.filter (fun v => degOf E v % 2 = 1), degOf E v % 2 =
          (V_L.filter (fun v => degOf E v % 2 = 1)).card := by
        rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2, Finset.sum_const, smul_eq_mul, mul_one]
      rw [ho]
    rw [hsplit, Nat.add_mod, h1, h2, add_zero, Nat.mod_mod]
  rw [hhs, Nat.mul_mod_right] at hmod2
  exact Nat.even_iff.mpr hmod2.symm

/-- Helper: in any Euler tour `X : Fin M → V` with `M ≥ 3`, consecutive-by-2 vertices are distinct:
`X (finPrev i) ≠ X (finNext i)` (because the graph is simple and edges are injective)! -/
private lemma isEulerTour_prev_ne_next {V : Type*} [DecidableEq V] {E : Finset (Finset V)}
    {M : ℕ} (hM : 3 ≤ M) {X : Fin M → V} (hT : IsEulerTour E X) (i : Fin M) :
    X (finPrev i) ≠ X (finNext i) := by
  intro hEq
  have hEdge : ({X (finPrev i), X (finNext (finPrev i))} : Finset V) = {X i, X (finNext i)} := by
    rw [finNext_finPrev (by omega), hEq, Finset.pair_comm]
  have hiEq : finPrev i = i := hT.2.1 hEdge
  have hne : finNext (finPrev i) ≠ finPrev i := finNext_ne_self (by omega) (finPrev i)
  rw [finNext_finPrev (by omega)] at hne
  exact hne hiEq.symm

set_option maxHeartbeats 4000000 in
/-- **Unified `K_{2,t}`-Absorber Construction for ALL `t ≥ 2` (Both Even & Odd):**
For every `t ≥ 2`, every `h_half ≥ 3` (giving `h = 2 * h_half ≥ 6` alternating moves), and every
nonempty `K_{2,t}`-divisible simple graph `(E_L, V_L)` on `ℕ`, constructs a `K_{2,t}`-absorber
`(E_A, V_A, B₁, B₂)` with:
- `V_L ⊆ V_A`, `vertsOf E_A ⊆ V_A`,
- `V_A.card ≤ (V_L.card + 1) * (4 * t * (2 * h_half + 5) * (t + 2) + 10) + (E_L.card + 1) * (2 * h_half * t + 10)`,
- `DensLe E_A V_L (2 + 6 / ((2 * h_half - 3 : ℕ) : ℝ))`! -/
private theorem exists_k2t_absorber_all_t {t h_half : ℕ} (ht : 2 ≤ t) (hh : 3 ≤ h_half)
    {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ}
    (hDiv : IsK2tDivisible t E_L V_L) (hLne : E_L.Nonempty) :
    ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset (Finset ℕ))),
      V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧
      V_A.card ≤ (V_L.card + E_L.card + 1) * (12 * t * h_half * (t + 2) + 20) ∧
      IsK2tAbsorber t E_L E_A V_L B₁ B₂ ∧
      DensLe E_A V_L (2 + 6 / ((2 * h_half - 3 : ℕ) : ℝ)) := by
  classical
  rcases hDiv with ⟨hSimL, hSubL, hEdgeDiv, hDegDiv⟩
  have hVL_ge2 : 2 ≤ V_L.card := by
    obtain ⟨e₀, he0⟩ := hLne
    obtain ⟨a, b, hab, hEq⟩ := edge_eq_pair (hSimL e₀ he0)
    have hsub : ({a, b} : Finset ℕ) ⊆ V_L := fun x hx => hSubL (mem_vertsOf_iff.mpr ⟨e₀, he0, hEq ▸ hx⟩)
    exact (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
  -- =========================================================================
  -- STEP 1: Rooted 2-degenerate `K_{2,t}`-decomposable padding `E_Z`
  -- =========================================================================
  let baseZ : ℕ := V_L.sup id + 1
  have hlt_baseZ : ∀ v ∈ V_L, v < baseZ := fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
  -- Step 1a: Pair odd-degree vertices of `E_L` inside `V_L`:
  let OddV := V_L.filter (fun v => degOf E_L v % 2 = 1)
  obtain ⟨OddP, hOddP_card, hOddP_cov, hOddP_disj⟩ :=
    exists_pair_partition OddV (even_card_odd_deg hSimL hSubL)
  -- Index `OddP` by `Fin OddP.card`:
  let oddEquiv : Fin OddP.card ≃ OddP :=
    (Fin.castOrderIso (Fintype.card_coe OddP)).toEquiv.symm.trans (Fintype.equivFin OddP).symm
  let oddU (r : Fin OddP.card) : ℕ := (edge_eq_pair (hOddP_card (oddEquiv r).1 (oddEquiv r).2)).choose
  let oddW (r : Fin OddP.card) : ℕ := (edge_eq_pair (hOddP_card (oddEquiv r).1 (oddEquiv r).2)).choose_spec.choose
  have hodd_spec : ∀ r : Fin OddP.card,
      oddU r ≠ oddW r ∧ (oddEquiv r).1 = {oddU r, oddW r} := fun r =>
    (edge_eq_pair (hOddP_card (oddEquiv r).1 (oddEquiv r).2)).choose_spec.choose_spec
  have hodd_mem : ∀ r : Fin OddP.card, oddU r ∈ V_L ∧ oddW r ∈ V_L := fun r => by
    have hsub : (oddEquiv r).1 ⊆ OddV := by rw [← hOddP_cov]; exact Finset.subset_biUnion_of_mem id (oddEquiv r).2
    rw [(hodd_spec r).2] at hsub
    exact ⟨(Finset.mem_filter.mp (hsub (by simp))).1, (Finset.mem_filter.mp (hsub (by simp))).1⟩
  let midOdd (r : Fin OddP.card) (k : Fin t) : ℕ := freshVtx baseZ 0 (Nat.pair r.1 k.1)
  let K_odd (r : Fin OddP.card) : Finset (Finset ℕ) :=
    k2tEdges (oddU r) (oddW r) (Finset.univ.image (midOdd r))
  -- Step 1b: Connect every `v ∈ V_L` to fresh hub `c₀` via TWO `K_{2,t}` copies (even degree + connected!):
  let c₀ : ℕ := freshVtx baseZ 1 0
  let midC1 (v : ℕ) (k : Fin t) : ℕ := freshVtx baseZ 2 (Nat.pair v k.1)
  let midC2 (v : ℕ) (k : Fin t) : ℕ := freshVtx baseZ 3 (Nat.pair v k.1)
  let K_c1 (v : ℕ) : Finset (Finset ℕ) := k2tEdges v c₀ (Finset.univ.image (midC1 v))
  let K_c2 (v : ℕ) : Finset (Finset ℕ) := k2tEdges v c₀ (Finset.univ.image (midC2 v))
  let B_Z : Finset (Finset (Finset ℕ)) :=
    Finset.univ.image K_odd ∪ V_L.image K_c1 ∪ V_L.image K_c2
  let E_Z : Finset (Finset ℕ) := B_Z.biUnion id
  let V_Z_mid : Finset ℕ :=
    (Finset.univ.biUnion fun r : Fin OddP.card => Finset.univ.image (midOdd r)) ∪
    (V_L.biUnion fun v => Finset.univ.image (midC1 v)) ∪
    (V_L.biUnion fun v => Finset.univ.image (midC2 v))
  let V_Z : Finset ℕ := insert c₀ V_Z_mid
  have hmidOdd_inj : ∀ r, Function.Injective (midOdd r) := fun r _ _ h =>
    Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2
  have hmidC1_inj : ∀ v, Function.Injective (midC1 v) := fun v _ _ h =>
    Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2
  have hmidC2_inj : ∀ v, Function.Injective (midC2 v) := fun v _ _ h =>
    Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2
  have hKodd_k2t : ∀ r : Fin OddP.card, IsK2t t (K_odd r) := fun r => by
    refine ⟨ht, oddU r, oddW r, Finset.univ.image (midOdd r), (hodd_spec r).1, ?_, ?_, ?_, rfl⟩
    · intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩
      exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hEq ▸ hlt_baseZ _ (hodd_mem r).1)
    · intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩
      exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hEq ▸ hlt_baseZ _ (hodd_mem r).2)
    · rw [Finset.card_image_of_injective _ (hmidOdd_inj r), Finset.card_univ, Fintype.card_fin]
  have hKc1_k2t : ∀ v ∈ V_L, IsK2t t (K_c1 v) := fun v hv => by
    refine ⟨ht, v, c₀, Finset.univ.image (midC1 v),
      fun h => Nat.not_lt.mpr (freshVtx_ge baseZ 1 0) (by dsimp only [c₀] at h; rw [← h]; exact hlt_baseZ v hv),
      ?_, ?_, ?_, rfl⟩
    · intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩
      exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (hEq ▸ hlt_baseZ v hv)
    · intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩
      exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) hEq
    · rw [Finset.card_image_of_injective _ (hmidC1_inj v), Finset.card_univ, Fintype.card_fin]
  have hKc2_k2t : ∀ v ∈ V_L, IsK2t t (K_c2 v) := fun v hv => by
    refine ⟨ht, v, c₀, Finset.univ.image (midC2 v),
      fun h => Nat.not_lt.mpr (freshVtx_ge baseZ 1 0) (by dsimp only [c₀] at h; rw [← h]; exact hlt_baseZ v hv),
      ?_, ?_, ?_, rfl⟩
    · intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩
      exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (hEq ▸ hlt_baseZ v hv)
    · intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩
      exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) hEq
    · rw [Finset.card_image_of_injective _ (hmidC2_inj v), Finset.card_univ, Fintype.card_fin]
  -- Helper: any edge of `K_odd r` / `K_c1 v` / `K_c2 v` uniquely identifies its middle vertex (hence its copy!):
  have hEZ_edge_cls : ∀ e,
      (∀ r, e ∈ K_odd r → ∃ x ∈ V_L, ∃ k : Fin t, e = {x, midOdd r k}) ∧
      (∀ v ∈ V_L, e ∈ K_c1 v → ∃ x, (x = v ∨ x = c₀) ∧ ∃ k : Fin t, e = {x, midC1 v k}) ∧
      (∀ v ∈ V_L, e ∈ K_c2 v → ∃ x, (x = v ∨ x = c₀) ∧ ∃ k : Fin t, e = {x, midC2 v k}) := fun e => by
    refine ⟨fun r he => ?_, fun v _ he => ?_, fun v _ he => ?_⟩
    · rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩ <;>
        rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
      · exact ⟨oddU r, (hodd_mem r).1, k, rfl⟩
      · exact ⟨oddW r, (hodd_mem r).2, k, rfl⟩
    · rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩ <;>
        rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
      · exact ⟨v, Or.inl rfl, k, rfl⟩
      · exact ⟨c₀, Or.inr rfl, k, rfl⟩
    · rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩ <;>
        rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
      · exact ⟨v, Or.inl rfl, k, rfl⟩
      · exact ⟨c₀, Or.inr rfl, k, rfl⟩
  have hBZ_decomp : IsK2tDecomp t E_Z B_Z := by
    refine ⟨?_, rfl, ?_⟩
    · intro K hK
      simp only [B_Z, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hK
      rcases hK with (⟨r, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
      · exact hKodd_k2t r
      · exact hKc1_k2t v hv
      · exact hKc2_k2t v hv
    · intro K₁ h1 K₂ h2 hne
      rw [Finset.disjoint_left]; intro e he1 he2
      have htag_of : ∀ K ∈ B_Z, e ∈ K →
          (∃ r k, K = K_odd r ∧ midOdd r k ∈ e ∧ (∀ x ∈ e, x = midOdd r k ∨ x ∈ V_L)) ∨
          (∃ v ∈ V_L, ∃ k, K = K_c1 v ∧ midC1 v k ∈ e ∧ (∀ x ∈ e, x = midC1 v k ∨ x ∈ V_L ∨ x = c₀)) ∨
          (∃ v ∈ V_L, ∃ k, K = K_c2 v ∧ midC2 v k ∈ e ∧ (∀ x ∈ e, x = midC2 v k ∨ x ∈ V_L ∨ x = c₀)) := by
        intro K hK heK
        simp only [B_Z, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hK
        rcases hK with (⟨r, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
        · obtain ⟨x, hx, k, rfl⟩ := (hEZ_edge_cls e).1 r heK
          exact Or.inl ⟨r, k, rfl, by simp, fun y hy => by simp at hy; rcases hy with rfl | rfl; exact Or.inr hx; exact Or.inl rfl⟩
        · obtain ⟨x, hx, k, rfl⟩ := (hEZ_edge_cls e).2.1 v hv heK
          exact Or.inr (Or.inl ⟨v, hv, k, rfl, by simp, fun y hy => by
            simp at hy; rcases hy with rfl | rfl; exact Or.inr (hx.elim (fun h => Or.inl (h ▸ hv)) Or.inr); exact Or.inl rfl⟩)
        · obtain ⟨x, hx, k, rfl⟩ := (hEZ_edge_cls e).2.2 v hv heK
          exact Or.inr (Or.inr ⟨v, hv, k, rfl, by simp, fun y hy => by
            simp at hy; rcases hy with rfl | rfl; exact Or.inr (hx.elim (fun h => Or.inl (h ▸ hv)) Or.inr); exact Or.inl rfl⟩)
      have hbadV : ∀ (tg idx : ℕ) (x : ℕ), x ∈ V_L → freshVtx baseZ tg idx = x → False := fun tg idx x hx h =>
        Nat.not_lt.mpr (freshVtx_ge baseZ tg idx) (h ▸ hlt_baseZ x hx)
      rcases htag_of K₁ h1 he1 with ⟨r1, k1, rfl, hm1, hall1⟩ | ⟨v1, hv1, k1, rfl, hm1, hall1⟩ | ⟨v1, hv1, k1, rfl, hm1, hall1⟩ <;>
      rcases htag_of K₂ h2 he2 with ⟨r2, k2, rfl, hm2, hall2⟩ | ⟨v2, hv2, k2, rfl, hm2, hall2⟩ | ⟨v2, hv2, k2, rfl, hm2, hall2⟩
      · rcases hall2 _ hm1 with hEq | hV
        · exact hne (congrArg K_odd (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj hEq).2).1))
        · exact hbadV 0 _ _ hV rfl
      · rcases hall2 _ hm1 with hEq | hV | hc
        · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 2) hEq
        · exact hbadV 0 _ _ hV rfl
        · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) hc
      · rcases hall2 _ hm1 with hEq | hV | hc
        · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 3) hEq
        · exact hbadV 0 _ _ hV rfl
        · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) hc
      · rcases hall1 _ hm2 with hEq | hV | hc
        · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 2) hEq
        · exact hbadV 0 _ _ hV rfl
        · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) hc
      · rcases hall2 _ hm1 with hEq | hV | hc
        · exact hne (congrArg K_c1 (Nat.pair_eq_pair.mp (freshVtx_inj hEq).2).1)
        · exact hbadV 2 _ _ hV rfl
        · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) hc
      · rcases hall2 _ hm1 with hEq | hV | hc
        · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 3) hEq
        · exact hbadV 2 _ _ hV rfl
        · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) hc
      · rcases hall1 _ hm2 with hEq | hV | hc
        · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 3) hEq
        · exact hbadV 0 _ _ hV rfl
        · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) hc
      · rcases hall1 _ hm2 with hEq | hV | hc
        · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 3) hEq
        · exact hbadV 2 _ _ hV rfl
        · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) hc
      · rcases hall2 _ hm1 with hEq | hV | hc
        · exact hne (congrArg K_c2 (Nat.pair_eq_pair.mp (freshVtx_inj hEq).2).1)
        · exact hbadV 3 _ _ hV rfl
        · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) hc
  have hEZ_sim : IsSimpleEdgeSet E_Z := isK2tDecomp_simple hBZ_decomp
  have hEZ_verts : vertsOf E_Z ⊆ V_L ∪ V_Z := by
    intro x hx
    rcases mem_vertsOf_iff.mp hx with ⟨e, heZ, hxe⟩
    rcases Finset.mem_biUnion.mp heZ with ⟨K, hKB, heK⟩
    simp only [B_Z, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hKB
    rcases hKB with (⟨r, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
    · obtain ⟨y, hy, k, rfl⟩ := (hEZ_edge_cls e).1 r heK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact Finset.mem_union_left _ hy
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩))))
    · obtain ⟨y, hy, k, rfl⟩ := (hEZ_edge_cls e).2.1 v hv heK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · rcases hy with rfl | rfl
        · exact Finset.mem_union_left _ hv
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩))))
    · obtain ⟨y, hy, k, rfl⟩ := (hEZ_edge_cls e).2.2 v hv heK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · rcases hy with rfl | rfl
        · exact Finset.mem_union_left _ hv
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)))
  have hVZ_ge : ∀ v ∈ V_Z, baseZ ≤ v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvM
    · exact freshVtx_ge baseZ 1 0
    · rcases Finset.mem_union.mp hvM with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨r, _, hr⟩
          rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩; exact freshVtx_ge baseZ 0 _
        · rcases Finset.mem_biUnion.mp h2 with ⟨u, _, hu⟩
          rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; exact freshVtx_ge baseZ 2 _
      · rcases Finset.mem_biUnion.mp h3 with ⟨u, _, hu⟩
        rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; exact freshVtx_ge baseZ 3 _
  have hEZ_noVL : ∀ e ∈ E_Z, ¬ (e ⊆ V_L) := by
    intro e heZ hsub
    rcases Finset.mem_biUnion.mp heZ with ⟨K, hKB, heK⟩
    simp only [B_Z, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hKB
    rcases hKB with (⟨r, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
    · obtain ⟨_, _, k, rfl⟩ := (hEZ_edge_cls e).1 r heK
      have hm : midOdd r k ∈ V_L := hsub (by simp)
      exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hlt_baseZ _ hm)
    · obtain ⟨_, _, k, rfl⟩ := (hEZ_edge_cls e).2.1 v hv heK
      have hm : midC1 v k ∈ V_L := hsub (by simp)
      exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (hlt_baseZ _ hm)
    · obtain ⟨_, _, k, rfl⟩ := (hEZ_edge_cls e).2.2 v hv heK
      have hm : midC2 v k ∈ V_L := hsub (by simp)
      exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (hlt_baseZ _ hm)
  have hDisj_EL_EZ : Disjoint E_L E_Z := by
    rw [Finset.disjoint_left]; intro e heL heZ
    exact hEZ_noVL e heZ fun x hx => hSubL (mem_vertsOf_iff.mpr ⟨e, heL, hx⟩)
  -- Check `E_0 := E_L ∪ E_Z` is connected on `vertsOf E_0`, even-degree everywhere, and `M = E_0.card = K * (2 * t)` with `K ≥ 2`!
  let E_0 : Finset (Finset ℕ) := E_L ∪ E_Z
  have hE0_sim : IsSimpleEdgeSet E_0 := fun e he => (Finset.mem_union.mp he).elim (hSimL e) (hEZ_sim e)
  have hE0_ne : E_0.Nonempty := hLne.mono Finset.subset_union_left
  have hE0_conn : IsGraphConnectedOn E_0 (vertsOf E_0) := by
    -- Every vertex in `vertsOf E_0` reaches `c₀` in `≤ 2` steps!
    have hto_c0 : ∀ v ∈ vertsOf E_0, Relation.ReflTransGen (edgeAdj E_0) v c₀ := by
      have hvL_c0 : ∀ v ∈ V_L, Relation.ReflTransGen (edgeAdj E_0) v c₀ := fun v hv => by
        let k0 : Fin t := ⟨0, by omega⟩
        have he1 : ({v, midC1 v k0} : Finset ℕ) ∈ E_0 :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K_c1 v,
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)),
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k0)))⟩)
        have he2 : ({midC1 v k0, c₀} : Finset ℕ) ∈ E_0 := by
          rw [Finset.pair_comm]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K_c1 v,
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)),
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k0)))⟩)
        exact (Relation.ReflTransGen.single he1).tail he2
      intro v hv
      have hv_in : v ∈ V_L ∪ V_Z := by
        rw [vertsOf_union] at hv
        rcases Finset.mem_union.mp hv with hL | hZ
        · exact Finset.mem_union_left _ (hSubL hL)
        · exact hEZ_verts hZ
      rcases Finset.mem_union.mp hv_in with hvL | hvZ
      · exact hvL_c0 v hvL
      · rcases Finset.mem_insert.mp hvZ with rfl | hvM
        · exact Relation.ReflTransGen.refl
        · rcases Finset.mem_union.mp hvM with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · rcases Finset.mem_biUnion.mp h1 with ⟨r, _, hr⟩
              rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
              have he : ({midOdd r k, oddU r} : Finset ℕ) ∈ E_0 := by
                rw [Finset.pair_comm]
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K_odd r,
                  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))),
                  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩)
              exact Relation.ReflTransGen.head he (hvL_c0 (oddU r) (hodd_mem r).1)
            · rcases Finset.mem_biUnion.mp h2 with ⟨u, hu, hu2⟩
              rcases Finset.mem_image.mp hu2 with ⟨k, _, rfl⟩
              have he : ({midC1 u k, c₀} : Finset ℕ) ∈ E_0 := by
                rw [Finset.pair_comm]
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K_c1 u,
                  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)),
                  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩)
              exact Relation.ReflTransGen.single he
          · rcases Finset.mem_biUnion.mp h3 with ⟨u, hu, hu3⟩
            rcases Finset.mem_image.mp hu3 with ⟨k, _, rfl⟩
            have he : ({midC2 u k, c₀} : Finset ℕ) ∈ E_0 := by
              rw [Finset.pair_comm]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K_c2 u,
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu),
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩)
            exact Relation.ReflTransGen.single he
    have hsymm : ∀ {x y}, edgeAdj E_0 x y → edgeAdj E_0 y x := fun h => by unfold edgeAdj at *; rwa [Finset.pair_comm]
    have hrev : ∀ {x y}, Relation.ReflTransGen (edgeAdj E_0) x y → Relation.ReflTransGen (edgeAdj E_0) y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact Relation.ReflTransGen.head (hsymm hab) ih
    intro u hu v hv
    exact (hto_c0 u hu).trans (hrev (hto_c0 v hv))
  have hE0_even : ∀ v : ℕ, Even (degOf E_0 v) := by
    intro v
    -- Helper: degree of `v` in `E_Z` equals `∑ K ∈ B_Z, degOf K v`:
    have hdeg_disj : ∀ (A B : Finset (Finset ℕ)), Disjoint A B → degOf (A ∪ B) v = degOf A v + degOf B v := fun A B hd => by
      unfold degOf; rw [Finset.filter_union, Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hdeg_EZ : degOf E_Z v = ∑ K ∈ B_Z, degOf K v := by
      unfold degOf
      have hEq : E_Z.filter (v ∈ ·) = B_Z.biUnion (fun K => K.filter (v ∈ ·)) := by
        ext e; simp only [E_Z, Finset.mem_filter, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨K, hKB, heK⟩, hve⟩ => ⟨K, hKB, heK, hve⟩, fun ⟨K, hKB, heK, hve⟩ => ⟨⟨K, hKB, heK⟩, hve⟩⟩
      rw [hEq, Finset.card_biUnion]
      intro K₁ h1 K₂ h2 hne; change Disjoint _ _
      exact (hBZ_decomp.2.2 K₁ h1 K₂ h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdeg_k2t : ∀ {u w : ℕ} {M : Finset ℕ}, u ≠ w → u ∉ M → w ∉ M → M.card = t →
        degOf (k2tEdges u w M) v = if v = u ∨ v = w then t else if v ∈ M then 2 else 0 := by
      intro u w M huw huM hwM hMc
      have hd : Disjoint (M.image fun m => ({u, m} : Finset ℕ)) (M.image fun m => ({w, m} : Finset ℕ)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases Finset.mem_image.mp h1 with ⟨m1, hm1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨m2, hm2, hEq⟩
        have : u ∈ ({w, m2} : Finset ℕ) := hEq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.elim huw (fun h => huM (h ▸ hm2))
      have hinj : ∀ a : ℕ, a ∉ M → Set.InjOn (fun m => ({a, m} : Finset ℕ)) ↑M := fun a ha m1 hm1 m2 hm2 hEq => by
        dsimp only at hEq
        have : m1 ∈ ({a, m2} : Finset ℕ) := by rw [← hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left (fun h => ha (h ▸ hm1))
      rw [k2tEdges, hdeg_disj _ _ hd]
      have hside : ∀ a : ℕ, a ∉ M → degOf (M.image fun m => ({a, m} : Finset ℕ)) v =
          if v = a then t else if v ∈ M then 1 else 0 := fun a ha => by
        unfold degOf
        split_ifs with hva hvM
        · subst hva
          have hEq : (M.image fun m => ({v, m} : Finset ℕ)).filter (v ∈ ·) = M.image fun m => ({v, m} : Finset ℕ) :=
            Finset.filter_true_of_mem fun e he => by rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩; simp
          rw [hEq, Finset.card_image_of_injOn (hinj v ha), hMc]
        · have hEq : (M.image fun m => ({a, m} : Finset ℕ)).filter (v ∈ ·) = {{a, v}} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨m, hm, rfl⟩, hve⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hve
              rw [hve.resolve_left hva]
            · rintro rfl; exact ⟨⟨v, hvM, rfl⟩, by simp⟩
          rw [hEq, Finset.card_singleton]
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hve; rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          exact hve.elim hva (fun h => hvM (h ▸ hm))
      rw [hside u huM, hside w hwM]
      by_cases hvu : v = u
      · subst hvu; simp [huw, huM]
      · by_cases hvw : v = w
        · subst hvw; simp [Ne.symm huw, hwM]
        · by_cases hvM : v ∈ M <;> simp [hvu, hvw, hvM]
    -- Compute `degOf E_0 v = degOf E_L v + degOf E_Z v`:
    rw [hdeg_disj E_L E_Z hDisj_EL_EZ, hdeg_EZ]
    -- Split `B_Z` sum into its 3 disjoint parts:
    have hdisj_B12 : Disjoint (Finset.univ.image K_odd) (V_L.image K_c1) := by
      rw [Finset.disjoint_left]; intro K h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨u, hu, hEq⟩
      have he : ({oddU r, midOdd r ⟨0, by omega⟩} : Finset ℕ) ∈ K_c1 u :=
        hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls _).2.1 u hu he
      have hm_in : midOdd r ⟨0, by omega⟩ ∈ ({x, midC1 u k} : Finset ℕ) := hpeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with h1' | h2'
      · rcases hx with rfl | rfl
        · exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (h1' ▸ hlt_baseZ _ hu)
        · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) h1'
      · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 2) h2'
    have hdisj_B12_3 : Disjoint (Finset.univ.image K_odd ∪ V_L.image K_c1) (V_L.image K_c2) := by
      rw [Finset.disjoint_left]; intro K h1 h2
      rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
      have he : ({u, midC2 u ⟨0, by omega⟩} : Finset ℕ) ∈ K_c2 u :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      rcases Finset.mem_union.mp h1 with hO | hC1
      · rcases Finset.mem_image.mp hO with ⟨r, _, hEq⟩
        obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls _).1 r (hEq.symm ▸ he)
        have hm_in : midC2 u ⟨0, by omega⟩ ∈ ({x, midOdd r k} : Finset ℕ) := hpeq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
        rcases hm_in with h1' | h2'
        · exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (h1' ▸ hlt_baseZ x hx)
        · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 0) h2'
      · rcases Finset.mem_image.mp hC1 with ⟨w, hw, hEq⟩
        obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls _).2.1 w hw (hEq.symm ▸ he)
        have hm_in : midC2 u ⟨0, by omega⟩ ∈ ({x, midC1 w k} : Finset ℕ) := hpeq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
        rcases hm_in with h1' | h2'
        · rcases hx with rfl | rfl
          · exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (h1' ▸ hlt_baseZ _ hw)
          · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) h1'
        · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 2) h2'
    rw [Finset.sum_union hdisj_B12_3, Finset.sum_union hdisj_B12]
    have hKc1_inj : Set.InjOn K_c1 ↑V_L := fun u1 hu1 u2 hu2 hEq => by
      have he : ({u1, midC1 u1 ⟨0, by omega⟩} : Finset ℕ) ∈ K_c1 u2 :=
        hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls _).2.1 u2 hu2 he
      have hm_in : midC1 u1 ⟨0, by omega⟩ ∈ ({x, midC1 u2 k} : Finset ℕ) := hpeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with h1' | h2'
      · exfalso; rcases hx with rfl | rfl
        · exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (h1' ▸ hlt_baseZ _ hu2)
        · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) h1'
      · exact (Nat.pair_eq_pair.mp (freshVtx_inj h2').2).1
    have hKc2_inj : Set.InjOn K_c2 ↑V_L := fun u1 hu1 u2 hu2 hEq => by
      have he : ({u1, midC2 u1 ⟨0, by omega⟩} : Finset ℕ) ∈ K_c2 u2 :=
        hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls _).2.2 u2 hu2 he
      have hm_in : midC2 u1 ⟨0, by omega⟩ ∈ ({x, midC2 u2 k} : Finset ℕ) := hpeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with h1' | h2'
      · exfalso; rcases hx with rfl | rfl
        · exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (h1' ▸ hlt_baseZ _ hu2)
        · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) h1'
      · exact (Nat.pair_eq_pair.mp (freshVtx_inj h2').2).1
    have hKodd_inj : Function.Injective K_odd := fun r1 r2 hEq => by
      have he : ({oddU r1, midOdd r1 ⟨0, by omega⟩} : Finset ℕ) ∈ K_odd r2 :=
        hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls _).1 r2 he
      have hm_in : midOdd r1 ⟨0, by omega⟩ ∈ ({x, midOdd r2 k} : Finset ℕ) := hpeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with h1' | h2'
      · exact absurd (h1' ▸ hlt_baseZ x hx) (Nat.not_lt.mpr (freshVtx_ge baseZ 0 _))
      · exact Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h2').2).1
    rw [Finset.sum_image (fun _ _ _ _ h => hKodd_inj h),
        Finset.sum_image (fun u1 hu1 u2 hu2 h => hKc1_inj hu1 hu2 h),
        Finset.sum_image (fun u1 hu1 u2 hu2 h => hKc2_inj hu1 hu2 h)]
    -- Now check parity of each of the 4 terms depending on `v ∈ V_L` vs `v ∉ V_L`:
    by_cases hvL : v ∈ V_L
    · -- For `v ∈ V_L`: `K_c1` and `K_c2` together contribute `t + t = 2 * t` (EVEN!); `K_odd` contributes `t` iff `v ∈ OddV`!
      have hC_even : Even (∑ u ∈ V_L, degOf (K_c1 u) v + ∑ u ∈ V_L, degOf (K_c2 u) v) := by
        have h1 : ∀ u ∈ V_L, degOf (K_c1 u) v = if v = u then t else 0 := fun u hu => by
          have hne_c0 : v ≠ c₀ := fun h => Nat.not_lt.mpr (freshVtx_ge baseZ 1 0) (by dsimp only [c₀] at h; rw [← h]; exact hlt_baseZ v hvL)
          have hne_uc0 : u ≠ c₀ := fun h => Nat.not_lt.mpr (freshVtx_ge baseZ 1 0) (by dsimp only [c₀] at h; rw [← h]; exact hlt_baseZ u hu)
          have hnot_m : v ∉ Finset.univ.image (midC1 u) := fun hm => by
            rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩
            exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (hEq ▸ hlt_baseZ v hvL)
          rw [hdeg_k2t hne_uc0
            (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (hEq ▸ hlt_baseZ u hu))
            (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) hEq)
            (by rw [Finset.card_image_of_injective _ (hmidC1_inj u), Finset.card_univ, Fintype.card_fin])]
          simp [hne_c0, hnot_m]
        have h2 : ∀ u ∈ V_L, degOf (K_c2 u) v = if v = u then t else 0 := fun u hu => by
          have hne_c0 : v ≠ c₀ := fun h => Nat.not_lt.mpr (freshVtx_ge baseZ 1 0) (by dsimp only [c₀] at h; rw [← h]; exact hlt_baseZ v hvL)
          have hne_uc0 : u ≠ c₀ := fun h => Nat.not_lt.mpr (freshVtx_ge baseZ 1 0) (by dsimp only [c₀] at h; rw [← h]; exact hlt_baseZ u hu)
          have hnot_m : v ∉ Finset.univ.image (midC2 u) := fun hm => by
            rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩
            exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (hEq ▸ hlt_baseZ v hvL)
          rw [hdeg_k2t hne_uc0
            (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (hEq ▸ hlt_baseZ u hu))
            (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) hEq)
            (by rw [Finset.card_image_of_injective _ (hmidC2_inj u), Finset.card_univ, Fintype.card_fin])]
          simp [hne_c0, hnot_m]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
        exact ⟨∑ u ∈ V_L, if v = u then t else 0, by ring⟩
      have hOdd_val : ∑ r : Fin OddP.card, degOf (K_odd r) v = if degOf E_L v % 2 = 1 then t else 0 := by
        have hper : ∀ r : Fin OddP.card, degOf (K_odd r) v = if v ∈ (oddEquiv r).1 then t else 0 := fun r => by
          have hnot_m : v ∉ Finset.univ.image (midOdd r) := fun hm => by
            rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩
            exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hEq ▸ hlt_baseZ v hvL)
          rw [hdeg_k2t (hodd_spec r).1
            (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hEq ▸ hlt_baseZ _ (hodd_mem r).1))
            (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hEq ▸ hlt_baseZ _ (hodd_mem r).2))
            (by rw [Finset.card_image_of_injective _ (hmidOdd_inj r), Finset.card_univ, Fintype.card_fin]),
            (hodd_spec r).2]
          simp [hnot_m]
        rw [Finset.sum_congr rfl fun r _ => hper r]
        split_ifs with hodd
        · have hvOdd : v ∈ OddV := Finset.mem_filter.mpr ⟨hvL, hodd⟩
          rw [← hOddP_cov] at hvOdd
          rcases Finset.mem_biUnion.mp hvOdd with ⟨p, hpP, hvp⟩
          let r₀ : Fin OddP.card := oddEquiv.symm ⟨p, hpP⟩
          have hr0 : (oddEquiv r₀).1 = p := congrArg Subtype.val (oddEquiv.apply_symm_apply ⟨p, hpP⟩)
          rw [Finset.sum_eq_single r₀]
          · rw [hr0]; exact ite_eq_left_iff.mpr fun h => absurd hvp h
          · intro r _ hrne
            refine ite_eq_right_iff.mpr fun hvr => ?_
            have hneP : (oddEquiv r).1 ≠ (oddEquiv r₀).1 := fun h => hrne (oddEquiv.injective (Subtype.ext h))
            exact absurd hvp (Finset.disjoint_left.mp (hOddP_disj _ (oddEquiv r).2 _ (oddEquiv r₀).2 hneP) hvr |> fun h => hr0 ▸ h)
          · intro h; exact absurd (Finset.mem_univ r₀) h
        · refine Finset.sum_eq_zero fun r _ => ite_eq_right_iff.mpr fun hvr => ?_
          have hvOdd : v ∈ OddV := hOddP_cov ▸ Finset.mem_biUnion.mpr ⟨(oddEquiv r).1, (oddEquiv r).2, hvr⟩
          exact absurd (Finset.mem_filter.mp hvOdd).2 hodd
      rw [hOdd_val]
      -- Note: if `degOf E_L v % 2 = 1`, then `t` MUST be odd (since `gcd 2 t ∣ degOf E_L v`!) so `degOf E_L v + t` is EVEN!
      have hLO_even : Even (degOf E_L v + if degOf E_L v % 2 = 1 then t else 0) := by
        split_ifs with hodd
        · have ht_odd : t % 2 = 1 := by
            by_contra hev
            have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
            have h2g : 2 ∣ Nat.gcd 2 t := Nat.dvd_gcd dvd_rfl h2t
            have h2d : 2 ∣ degOf E_L v := h2g.trans (hDegDiv v hvL)
            omega
          exact Nat.even_iff.mpr (by omega)
        · exact Nat.even_iff.mpr (by omega)
      rcases hLO_even with ⟨a, ha⟩; rcases hC_even with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    · -- For `v ∉ V_L`: `degOf E_L v = 0`, `K_c1` and `K_c2` are even (`c₀` gets `t + t`, middles get `2` or `0`), `K_odd` gives `2` or `0`!
      have hL0 : degOf E_L v = 0 := by
        unfold degOf; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e heL hve; exact hvL (hSubL (mem_vertsOf_iff.mpr ⟨e, heL, hve⟩))
      have hOdd_ev : Even (∑ r : Fin OddP.card, degOf (K_odd r) v) := by
        refine Finset.even_sum _ fun r _ => ?_
        have hne1 : v ≠ oddU r := fun h => hvL (h ▸ (hodd_mem r).1)
        have hne2 : v ≠ oddW r := fun h => hvL (h ▸ (hodd_mem r).2)
        rw [hdeg_k2t (hodd_spec r).1
          (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hEq ▸ hlt_baseZ _ (hodd_mem r).1))
          (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hEq ▸ hlt_baseZ _ (hodd_mem r).2))
          (by rw [Finset.card_image_of_injective _ (hmidOdd_inj r), Finset.card_univ, Fintype.card_fin])]
        simp only [hne1, hne2, or_self, ↓reduceIte]
        split_ifs <;> decide
      have hC_ev : Even (∑ u ∈ V_L, degOf (K_c1 u) v + ∑ u ∈ V_L, degOf (K_c2 u) v) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.even_sum _ fun u hu => ?_
        have hneu : v ≠ u := fun h => hvL (h ▸ hu)
        have hne_uc0 : u ≠ c₀ := fun h => Nat.not_lt.mpr (freshVtx_ge baseZ 1 0) (by dsimp only [c₀] at h; rw [← h]; exact hlt_baseZ u hu)
        rw [hdeg_k2t hne_uc0
          (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (hEq ▸ hlt_baseZ u hu))
          (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) hEq)
          (by rw [Finset.card_image_of_injective _ (hmidC1_inj u), Finset.card_univ, Fintype.card_fin]),
          hdeg_k2t hne_uc0
          (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (hEq ▸ hlt_baseZ u hu))
          (fun hm => by rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) hEq)
          (by rw [Finset.card_image_of_injective _ (hmidC2_inj u), Finset.card_univ, Fintype.card_fin])]
        by_cases hvc0 : v = c₀
        · simp [hvc0]
        · simp only [hneu, hvc0, or_self, ↓reduceIte]
          split_ifs <;> decide
      rw [hL0, zero_add]
      rcases hOdd_ev with ⟨a, ha⟩; rcases hC_ev with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
  -- Check `E_0.card = K * (2 * t)` with `K ≥ 2` (so `M := E_0.card` is EVEN and `M ≥ 8`!):
  have hEZ_card : E_Z.card = 2 * t * B_Z.card := isK2tDecomp_card hBZ_decomp
  have hBZ_ge4 : 4 ≤ B_Z.card := by
    have hsub : V_L.image K_c1 ∪ V_L.image K_c2 ⊆ B_Z := fun K hK => by
      rcases Finset.mem_union.mp hK with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
      · exact Finset.mem_union_right _ h2
    have hdisj12 : Disjoint (V_L.image K_c1) (V_L.image K_c2) := by
      rw [Finset.disjoint_left]; intro K h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u1, hu1, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨u2, hu2, hEq⟩
      have he : ({u1, midC1 u1 ⟨0, by omega⟩} : Finset ℕ) ∈ K_c2 u2 :=
        hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls _).2.2 u2 hu2 he
      have hm_in : midC1 u1 ⟨0, by omega⟩ ∈ ({x, midC2 u2 k} : Finset ℕ) := hpeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with h1' | h2'
      · rcases hx with rfl | rfl
        · exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (h1' ▸ hlt_baseZ _ hu2)
        · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) h1'
      · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 3) h2'
    have hKc1_inj : Set.InjOn K_c1 ↑V_L := fun u1 hu1 u2 hu2 hEq => by
      have he : ({u1, midC1 u1 ⟨0, by omega⟩} : Finset ℕ) ∈ K_c1 u2 :=
        hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls _).2.1 u2 hu2 he
      have hm_in : midC1 u1 ⟨0, by omega⟩ ∈ ({x, midC1 u2 k} : Finset ℕ) := hpeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with h1' | h2'
      · exfalso; rcases hx with rfl | rfl
        · exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (h1' ▸ hlt_baseZ _ hu2)
        · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) h1'
      · exact (Nat.pair_eq_pair.mp (freshVtx_inj h2').2).1
    have hKc2_inj : Set.InjOn K_c2 ↑V_L := fun u1 hu1 u2 hu2 hEq => by
      have he : ({u1, midC2 u1 ⟨0, by omega⟩} : Finset ℕ) ∈ K_c2 u2 :=
        hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls _).2.2 u2 hu2 he
      have hm_in : midC2 u1 ⟨0, by omega⟩ ∈ ({x, midC2 u2 k} : Finset ℕ) := hpeq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with h1' | h2'
      · exfalso; rcases hx with rfl | rfl
        · exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (h1' ▸ hlt_baseZ _ hu2)
        · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) h1'
      · exact (Nat.pair_eq_pair.mp (freshVtx_inj h2').2).1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_image_of_injOn hKc1_inj, Finset.card_image_of_injOn hKc2_inj] at h1
    omega
  let M : ℕ := E_0.card
  obtain ⟨kL, hkL⟩ := hEdgeDiv
  let K : ℕ := kL + B_Z.card
  have hMK : M = 2 * t * K := by
    dsimp only [M, E_0, K]; rw [Finset.card_union_of_disjoint hDisj_EL_EZ, hkL, hEZ_card]; ring
  have hK_ge2 : 2 ≤ K := by omega
  have hM_even : M % 2 = 0 := by rw [hMK, mul_assoc]; exact Nat.mul_mod_right 2 _
  have hM_ge8 : 8 ≤ M := by rw [hMK]; nlinarith
  have hOdd_le : OddP.card ≤ V_L.card := by
    have hb := Finset.card_biUnion (s := OddP) (t := id) (fun p₁ h1 p₂ h2 hne => hOddP_disj p₁ h1 p₂ h2 hne)
    rw [hOddP_cov] at hb
    have h1 : 2 * OddP.card = OddV.card := by
      rw [hb, Finset.sum_congr rfl fun p hp => by simp only [id_eq]; exact hOddP_card p hp, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : OddV.card ≤ V_L.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hBZ_le : B_Z.card ≤ 3 * V_L.card := by
    have h1 : B_Z.card ≤ (Finset.univ.image K_odd).card + (V_L.image K_c1).card + (V_L.image K_c2).card := by
      have ha := Finset.card_union_le (Finset.univ.image K_odd ∪ V_L.image K_c1) (V_L.image K_c2)
      have hb := Finset.card_union_le (Finset.univ.image K_odd) (V_L.image K_c1)
      dsimp only [B_Z]; omega
    have h2 : (Finset.univ.image K_odd).card ≤ OddP.card := Finset.card_image_le.trans (by simp)
    have h3 : (V_L.image K_c1).card ≤ V_L.card := Finset.card_image_le
    have h4 : (V_L.image K_c2).card ≤ V_L.card := Finset.card_image_le
    omega
  have hM_le : M ≤ E_L.card + 6 * t * V_L.card := by
    dsimp only [M, E_0]; rw [Finset.card_union_of_disjoint hDisj_EL_EZ, hEZ_card]; nlinarith
  have hVZ_card_le : V_Z.card ≤ 1 + 3 * t * V_L.card := by
    have h1 : (Finset.univ.biUnion fun r : Fin OddP.card => Finset.univ.image (midOdd r)).card ≤ OddP.card * t := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ r : Fin OddP.card, (Finset.univ.image (midOdd r)).card
          ≤ ∑ _r : Fin OddP.card, t := Finset.sum_le_sum fun r _ => Finset.card_image_le.trans (by simp)
        _ = OddP.card * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : (V_L.biUnion fun v => Finset.univ.image (midC1 v)).card ≤ V_L.card * t := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ v ∈ V_L, (Finset.univ.image (midC1 v)).card
          ≤ ∑ _v ∈ V_L, t := Finset.sum_le_sum fun v _ => Finset.card_image_le.trans (by simp)
        _ = V_L.card * t := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : (V_L.biUnion fun v => Finset.univ.image (midC2 v)).card ≤ V_L.card * t := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ v ∈ V_L, (Finset.univ.image (midC2 v)).card
          ≤ ∑ _v ∈ V_L, t := Finset.sum_le_sum fun v _ => Finset.card_image_le.trans (by simp)
        _ = V_L.card * t := by rw [Finset.sum_const, smul_eq_mul]
    have hi : V_Z.card ≤ V_Z_mid.card + 1 := Finset.card_insert_le _ _
    have hu1 := Finset.card_union_le
      ((Finset.univ.biUnion fun r : Fin OddP.card => Finset.univ.image (midOdd r)) ∪
       (V_L.biUnion fun v => Finset.univ.image (midC1 v)))
      (V_L.biUnion fun v => Finset.univ.image (midC2 v))
    have hu2 := Finset.card_union_le
      (Finset.univ.biUnion fun r : Fin OddP.card => Finset.univ.image (midOdd r))
      (V_L.biUnion fun v => Finset.univ.image (midC1 v))
    nlinarith
  -- Step 1c: Euler tour `X₀ : Fin M → ℕ` of `E_0`:
  obtain ⟨_, X₀, hTour0⟩ := exists_euler_tour_of_connected_even hE0_sim hE0_ne hE0_conn hE0_even
  have hX0_mem : ∀ i : Fin M, X₀ i ∈ V_L ∪ V_Z := fun i => by
    have he : ({X₀ i, X₀ (finNext i)} : Finset ℕ) ∈ E_0 := by
      have hm : ({X₀ i, X₀ (finNext i)} : Finset ℕ) ∈
          Finset.univ.image (fun j : Fin E_0.card => ({X₀ j, X₀ (finNext j)} : Finset ℕ)) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ (i : Fin E_0.card))
      rwa [hTour0.2.2] at hm
    rcases Finset.mem_union.mp he with hL | hZ
    · exact Finset.mem_union_left _ (hSubL (mem_vertsOf_iff.mpr ⟨_, hL, by simp⟩))
    · exact hEZ_verts (mem_vertsOf_iff.mpr ⟨_, hZ, by simp⟩)
  -- =========================================================================
  -- STEP 2: Disjoint 2-degenerate `K_{2,t}`-decomposable final graph `E_F` of `K` copies + Euler tour `Y_F`
  -- =========================================================================
  let baseF : ℕ := (V_L ∪ V_Z).sup id + 1
  have hlt_baseF : ∀ v ∈ V_L ∪ V_Z, v < baseF := fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
  let hubF (r : Fin K) : ℕ := freshVtx baseF 0 r.1
  let midF (r : Fin K) (k : Fin t) : ℕ := freshVtx baseF 1 (Nat.pair r.1 k.1)
  have hhubF_inj : Function.Injective hubF := fun _ _ h => Fin.ext (freshVtx_inj h).2
  have hmidF_inj : ∀ r, Function.Injective (midF r) := fun r _ _ h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2
  let K_F (r : Fin K) : Finset (Finset ℕ) := k2tEdges (hubF r) (hubF (finNext r)) (Finset.univ.image (midF r))
  let B_F : Finset (Finset (Finset ℕ)) := Finset.univ.image K_F
  let E_F : Finset (Finset ℕ) := B_F.biUnion id
  let V_F_hub : Finset ℕ := Finset.univ.image hubF
  let V_F_mid : Finset ℕ := Finset.univ.biUnion fun r : Fin K => Finset.univ.image (midF r)
  let V_F : Finset ℕ := V_F_hub ∪ V_F_mid
  have hKF_k2t : ∀ r : Fin K, IsK2t t (K_F r) := fun r => by
    refine ⟨ht, hubF r, hubF (finNext r), Finset.univ.image (midF r),
      fun h => finNext_ne_self hK_ge2 r (hhubF_inj h).symm, ?_, ?_, ?_, rfl⟩
    · intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact freshVtx_ne_of_tag (by decide : (1 : ℕ) ≠ 0) hEq
    · intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact freshVtx_ne_of_tag (by decide : (1 : ℕ) ≠ 0) hEq
    · rw [Finset.card_image_of_injective _ (hmidF_inj r), Finset.card_univ, Fintype.card_fin]
  have hKF_edge_cls : ∀ r e, e ∈ K_F r → ∃ x, (x = hubF r ∨ x = hubF (finNext r)) ∧ ∃ k : Fin t, e = {x, midF r k} := by
    intro r e he
    rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩ <;>
      rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
    · exact ⟨hubF r, Or.inl rfl, k, rfl⟩
    · exact ⟨hubF (finNext r), Or.inr rfl, k, rfl⟩
  have hBF_decomp : IsK2tDecomp t E_F B_F := by
    refine ⟨fun K hK => by rcases Finset.mem_image.mp hK with ⟨r, _, rfl⟩; exact hKF_k2t r, rfl, ?_⟩
    intro K₁ h1 K₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨r1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨r2, _, rfl⟩
    rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨_, _, k1, rfl⟩ := hKF_edge_cls r1 e he1
    obtain ⟨x2, hx2, k2, hEq⟩ := hKF_edge_cls r2 _ he2
    have hm_in : midF r1 k1 ∈ ({x2, midF r2 k2} : Finset ℕ) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
    rcases hm_in with h1' | h2'
    · rcases hx2 with rfl | rfl <;> exact freshVtx_ne_of_tag (by decide : (1 : ℕ) ≠ 0) h1'
    · exact hne (congrArg K_F (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h2').2).1))
  have hKF_inj : Function.Injective K_F := fun r1 r2 hEq => by
    have he : ({hubF r1, midF r1 ⟨0, by omega⟩} : Finset ℕ) ∈ K_F r2 :=
      hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    obtain ⟨x2, hx2, k2, hpeq⟩ := hKF_edge_cls r2 _ he
    have hm_in : midF r1 ⟨0, by omega⟩ ∈ ({x2, midF r2 k2} : Finset ℕ) := hpeq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
    rcases hm_in with h1' | h2'
    · exfalso; rcases hx2 with rfl | rfl <;> exact freshVtx_ne_of_tag (by decide : (1 : ℕ) ≠ 0) h1'
    · exact Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h2').2).1
  have hEF_card : E_F.card = M := by
    rw [isK2tDecomp_card hBF_decomp, Finset.card_image_of_injective _ hKF_inj, Finset.card_univ, Fintype.card_fin, hMK]
  have hEF_sim : IsSimpleEdgeSet E_F := isK2tDecomp_simple hBF_decomp
  have hEF_verts : vertsOf E_F ⊆ V_F := by
    intro v hv; rcases mem_vertsOf_iff.mp hv with ⟨e, heF, hve⟩
    rcases Finset.mem_biUnion.mp heF with ⟨_, hKB, heK⟩
    rcases Finset.mem_image.mp hKB with ⟨r, _, rfl⟩
    obtain ⟨x, hx, k, rfl⟩ := hKF_edge_cls r e heK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl
    · rcases hx with rfl | rfl <;> exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
  have hVF_ge : ∀ v ∈ V_F, baseF ≤ v := by
    intro v hv; rcases Finset.mem_union.mp hv with hH | hM
    · rcases Finset.mem_image.mp hH with ⟨r, _, rfl⟩; exact freshVtx_ge baseF 0 _
    · rcases Finset.mem_biUnion.mp hM with ⟨r, _, hr⟩
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩; exact freshVtx_ge baseF 1 _
  have hEF_conn : IsGraphConnectedOn E_F (vertsOf E_F) := by
    let r0 : Fin K := ⟨0, by omega⟩
    have hstep_hub : ∀ r : Fin K, Relation.ReflTransGen (edgeAdj E_F) (hubF r) (hubF (finNext r)) := fun r => by
      let k0 : Fin t := ⟨0, by omega⟩
      have he1 : ({hubF r, midF r k0} : Finset ℕ) ∈ E_F :=
        Finset.mem_biUnion.mpr ⟨K_F r, Finset.mem_image_of_mem _ (Finset.mem_univ r),
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k0)))⟩
      have he2 : ({midF r k0, hubF (finNext r)} : Finset ℕ) ∈ E_F := by
        rw [Finset.pair_comm]
        exact Finset.mem_biUnion.mpr ⟨K_F r, Finset.mem_image_of_mem _ (Finset.mem_univ r),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k0)))⟩
      exact (Relation.ReflTransGen.single he1).tail he2
    have hhub_from0 : ∀ n : ℕ, ∀ hn : n < K, Relation.ReflTransGen (edgeAdj E_F) (hubF r0) (hubF ⟨n, hn⟩) := by
      intro n; induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hm
        have hnxt : finNext (⟨m, by omega⟩ : Fin K) = ⟨m + 1, hm⟩ := Fin.ext (by dsimp [finNext]; rw [Nat.mod_eq_of_lt hm])
        exact (ih (by omega)).trans (hnxt ▸ hstep_hub ⟨m, by omega⟩)
    have hfrom0 : ∀ v ∈ vertsOf E_F, Relation.ReflTransGen (edgeAdj E_F) (hubF r0) v := fun v hv => by
      rcases Finset.mem_union.mp (hEF_verts hv) with hH | hM
      · rcases Finset.mem_image.mp hH with ⟨r, _, rfl⟩; exact hhub_from0 r.1 r.2
      · rcases Finset.mem_biUnion.mp hM with ⟨r, _, hr⟩
        rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
        have he : ({hubF r, midF r k} : Finset ℕ) ∈ E_F :=
          Finset.mem_biUnion.mpr ⟨K_F r, Finset.mem_image_of_mem _ (Finset.mem_univ r),
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩
        exact (hhub_from0 r.1 r.2).tail he
    have hsymm : ∀ {x y}, edgeAdj E_F x y → edgeAdj E_F y x := fun h => by unfold edgeAdj at *; rwa [Finset.pair_comm]
    have hrev : ∀ u, Relation.ReflTransGen (edgeAdj E_F) (hubF r0) u → Relation.ReflTransGen (edgeAdj E_F) u (hubF r0) := fun u h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact Relation.ReflTransGen.head (hsymm hab) ih
    intro u hu v hv
    exact (hrev u (hfrom0 u hu)).trans (hfrom0 v hv)
  have hEF_even : ∀ v : ℕ, Even (degOf E_F v) := by
    intro v
    have hdeg_EF : degOf E_F v = ∑ r : Fin K, degOf (K_F r) v := by
      unfold degOf
      have hEq : E_F.filter (v ∈ ·) = Finset.univ.biUnion (fun r : Fin K => (K_F r).filter (v ∈ ·)) := by
        ext e; simp only [E_F, B_F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
        exact ⟨fun ⟨⟨_, ⟨r, rfl⟩, heK⟩, hve⟩ => ⟨r, heK, hve⟩, fun ⟨r, heK, hve⟩ => ⟨⟨K_F r, ⟨r, rfl⟩, heK⟩, hve⟩⟩
      rw [hEq, Finset.card_biUnion]
      intro r1 _ r2 _ hne; change Disjoint _ _
      exact (hBF_decomp.2.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ r1)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ r2)) (fun h => hne (hKF_inj h))).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hdeg_EF]
    have hdeg_r : ∀ r : Fin K, degOf (K_F r) v =
        (if v = hubF r then t else 0) + (if v = hubF (finNext r) then t else 0) +
        (if v ∈ Finset.univ.image (midF r) then 2 else 0) := fun r => by
      have hd : Disjoint ((Finset.univ.image (midF r)).image fun m => ({hubF r, m} : Finset ℕ))
          ((Finset.univ.image (midF r)).image fun m => ({hubF (finNext r), m} : Finset ℕ)) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        rcases Finset.mem_image.mp h1 with ⟨m1, hm1, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨m2, hm2, hEq⟩
        have h : hubF r ∈ ({hubF (finNext r), m2} : Finset ℕ) := hEq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h1' | h2'
        · exact finNext_ne_self hK_ge2 r (hhubF_inj h1').symm
        · rcases Finset.mem_image.mp hm2 with ⟨k, _, rfl⟩; exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) h2'
      have hside : ∀ a : Fin K, degOf ((Finset.univ.image (midF r)).image fun m => ({hubF a, m} : Finset ℕ)) v =
          (if v = hubF a then t else 0) + (if v ∈ Finset.univ.image (midF r) then 1 else 0) := fun a => by
        have hinj : Set.InjOn (fun m => ({hubF a, m} : Finset ℕ)) ↑(Finset.univ.image (midF r)) := by
          intro m1 hm1 m2 hm2 hEq
          dsimp only at hEq
          have : m1 ∈ ({hubF a, m2} : Finset ℕ) := by rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          refine this.resolve_left fun h => ?_
          rcases Finset.mem_image.mp hm1 with ⟨k, _, rfl⟩; exact freshVtx_ne_of_tag (by decide : (1 : ℕ) ≠ 0) h
        unfold degOf
        by_cases hva : v = hubF a
        · subst hva
          have hnm : hubF a ∉ Finset.univ.image (midF r) := fun hm => by
            rcases Finset.mem_image.mp hm with ⟨k, _, hEq⟩; exact freshVtx_ne_of_tag (by decide : (1 : ℕ) ≠ 0) hEq
          have hEq : ((Finset.univ.image (midF r)).image fun m => ({hubF a, m} : Finset ℕ)).filter (hubF a ∈ ·) =
              (Finset.univ.image (midF r)).image fun m => ({hubF a, m} : Finset ℕ) :=
            Finset.filter_true_of_mem fun e he => by rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩; simp
          rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_image_of_injective _ (hmidF_inj r),
            Finset.card_univ, Fintype.card_fin]
          simp [hnm]
        · by_cases hvM : v ∈ Finset.univ.image (midF r)
          · have hEq : ((Finset.univ.image (midF r)).image fun m => ({hubF a, m} : Finset ℕ)).filter (v ∈ ·) = {{hubF a, v}} := by
              ext e; rw [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨m, hm, rfl⟩, hve⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hve; rw [hve.resolve_left hva]
              · rintro rfl; exact ⟨⟨v, hvM, rfl⟩, by simp⟩
            rw [hEq, Finset.card_singleton]; simp [hva, hvM]
          · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he hve => by
              rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hve
              exact hve.elim hva (fun h => hvM (h ▸ hm)))]
            simp [hva, hvM]
      unfold K_F k2tEdges degOf
      rw [Finset.filter_union, Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have h1 := hside r; have h2 := hside (finNext r); unfold degOf at h1 h2
      rw [h1, h2]
      by_cases hM : v ∈ Finset.univ.image (midF r) <;> simp only [hM, ↓reduceIte] <;> omega
    rw [Finset.sum_congr rfl fun r _ => hdeg_r r, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hshift : ∑ r : Fin K, (if v = hubF (finNext r) then t else 0) =
        ∑ r : Fin K, (if v = hubF r then t else 0) :=
      Fintype.sum_bijective (@finNext K)
        ⟨finNext_inj (by omega), fun j => ⟨finPrev j, finNext_finPrev (by omega) j⟩⟩ _ _ fun _ => rfl
    rw [hshift]
    have hM_ev : Even (∑ r : Fin K, if v ∈ Finset.univ.image (midF r) then 2 else 0) :=
      Finset.even_sum _ fun r _ => by split_ifs <;> decide
    rcases hM_ev with ⟨c, hc⟩
    exact ⟨(∑ r : Fin K, if v = hubF r then t else 0) + c, by omega⟩
  obtain ⟨_, Y_F_raw, hTourF_raw⟩ :=
    exists_euler_tour_of_connected_even hEF_sim (Finset.card_pos.mp (by omega)) hEF_conn hEF_even
  let Y_F (i : Fin M) : ℕ := Y_F_raw ⟨i.1, hEF_card.symm ▸ i.2⟩
  have hTourF : IsEulerTour E_F Y_F := by
    have hfn : ∀ i : Fin M, finNext (⟨i.1, hEF_card.symm ▸ i.2⟩ : Fin E_F.card) =
        ⟨(finNext i).1, hEF_card.symm ▸ (finNext i).2⟩ := fun i => Fin.ext (by dsimp [finNext]; rw [hEF_card])
    refine ⟨fun i => by dsimp only [Y_F]; rw [← hfn i]; exact hTourF_raw.1 _, fun i j hEq => ?_, ?_⟩
    · dsimp only [Y_F] at hEq; rw [← hfn i, ← hfn j] at hEq
      have hraw := hTourF_raw.2.1 (a₁ := ⟨i.1, hEF_card.symm ▸ i.2⟩) (a₂ := ⟨j.1, hEF_card.symm ▸ j.2⟩) hEq
      exact Fin.ext (congrArg (Fin.val : Fin E_F.card → ℕ) hraw)
    · rw [← hTourF_raw.2.2]; ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, hEF_card.symm ▸ i.2⟩, by dsimp only [Y_F]; rw [← hfn i]⟩
      · rintro ⟨i, rfl⟩
        refine ⟨⟨i.1, hEF_card ▸ i.2⟩, ?_⟩
        dsimp only [Y_F]
        have h1 : finNext (⟨i.1, hEF_card ▸ i.2⟩ : Fin M) = ⟨(finNext i).1, hEF_card ▸ (finNext i).2⟩ :=
          Fin.ext (by dsimp [finNext]; exact congrArg (fun n => (i.1 + 1) % n) hEF_card.symm)
        rw [h1]
  have hYF_mem : ∀ i : Fin M, Y_F i ∈ V_F := fun i => by
    have he : ({Y_F i, Y_F (finNext i)} : Finset ℕ) ∈ E_F :=
      hTourF.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact hEF_verts (mem_vertsOf_iff.mpr ⟨_, he, by simp⟩)
  have hVF_card_le : V_F.card ≤ K * (t + 1) := by
    have h1 : V_F_hub.card ≤ K := Finset.card_image_le.trans (by simp)
    have h2 : V_F_mid.card ≤ K * t := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ r : Fin K, (Finset.univ.image (midF r)).card
          ≤ ∑ _r : Fin K, t := Finset.sum_le_sum fun r _ => Finset.card_image_le.trans (by simp)
        _ = K * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h3 := Finset.card_union_le V_F_hub V_F_mid
    nlinarith
  -- =========================================================================
  -- STEP 3: `h = 2 * h_half` alternating-position Euler-tour moves (`T_0 = X₀, ..., T_h = Y_F`)
  -- =========================================================================
  let h : ℕ := 2 * h_half
  let baseT : ℕ := (V_L ∪ V_Z ∪ V_F).sup id + 1
  have hlt_baseT : ∀ v ∈ V_L ∪ V_Z ∪ V_F, v < baseT := fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
  -- Vertex map `T s i` for stage `s : Fin (h + 1)` and tour index `i : Fin M`:
  let T (s : Fin (h + 1)) (i : Fin M) : ℕ :=
    if i.1 % 2 = 0 then
      let q := (s.1 + 1) / 2
      if q = 0 then X₀ i
      else if q < h_half then freshVtx baseT (2 * q) i.1
      else Y_F i
    else
      let q := s.1 / 2
      if q = 0 then X₀ i
      else if q < h_half then freshVtx baseT (2 * q + 1) i.1
      else Y_F i
  -- Key parity helpers for `finPrev i` and `finNext i` (since `M` is EVEN and `M ≥ 8`!):
  have hpar_next : ∀ i : Fin M, (finNext i).1 % 2 = 1 - i.1 % 2 := fun i => by
    dsimp only [finNext]
    by_cases hlast : i.1 + 1 < M
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · have hiM : i.1 + 1 = M := by omega
      rw [hiM, Nat.mod_self]; omega
  have hpar_prev : ∀ i : Fin M, (finPrev i).1 % 2 = 1 - i.1 % 2 := fun i => by
    have := hpar_next (finPrev i); rw [finNext_finPrev (by omega)] at this; omega
  have hprev_ne_next_idx : ∀ i : Fin M, finPrev i ≠ finNext i := fun i hEq => by
    have h1 := congrArg (fun j => (finNext j).1) hEq
    rw [finNext_finPrev (by omega)] at h1
    dsimp only [finNext] at h1
    by_cases hlt1 : i.1 + 1 < M
    · rw [Nat.mod_eq_of_lt hlt1] at h1
      by_cases hlt2 : i.1 + 2 < M
      · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      · have hEq2 : i.1 + 2 = M := by omega
        rw [show i.1 + 1 + 1 = M by omega, Nat.mod_self] at h1; omega
    · have hiM : i.1 + 1 = M := by omega
      rw [hiM, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < M)] at h1; omega
  -- Stage endpoints `T 0 = X₀` and `T h = Y_F`:
  have hT0 : ∀ i : Fin M, T ⟨0, by omega⟩ i = X₀ i := fun i => by dsimp only [T]; split_ifs <;> first | rfl | omega
  have hTh : ∀ i : Fin M, T ⟨h, by omega⟩ i = Y_F i := fun i => by dsimp only [T]; split_ifs <;> first | rfl | omega
  -- Unmoved positions stay FIXED at step `s : Fin h`:
  have hT_stay : ∀ (s : Fin h) (i : Fin M), i.1 % 2 ≠ s.1 % 2 → T s.succ i = T s.castSucc i := fun s i hne => by
    dsimp only [T, Fin.val_succ, Fin.val_castSucc]
    by_cases hi : i.1 % 2 = 0
    · have hs : s.1 % 2 = 1 := by omega
      have hq : (s.1 + 1 + 1) / 2 = (s.1 + 1) / 2 := by omega
      simp only [hi, ↓reduceIte, hq]
    · have hs : s.1 % 2 = 0 := by omega
      have hq : (s.1 + 1) / 2 = s.1 / 2 := by omega
      simp only [hi, ↓reduceIte, hq]
  -- Neighbors of any moved position `i` (`i.1 % 2 = s.1 % 2`) are DISTINCT:
  have hT_nbr_ne : ∀ (s : Fin h) (i : Fin M), i.1 % 2 = s.1 % 2 →
      T s.castSucc (finPrev i) ≠ T s.castSucc (finNext i) := by
    intro s i hpar
    have hp1 := hpar_prev i; have hp2 := hpar_next i
    dsimp only [T, Fin.val_castSucc]
    by_cases hi : i.1 % 2 = 0
    · have hne0_1 : ¬ (finPrev i).1 % 2 = 0 := by omega
      have hne0_2 : ¬ (finNext i).1 % 2 = 0 := by omega
      simp only [hne0_1, hne0_2, ↓reduceIte]
      split_ifs with hq0 hql
      · exact isEulerTour_prev_ne_next (by omega) hTour0 i
      · intro hEq; exact hprev_ne_next_idx i (Fin.ext (freshVtx_inj hEq).2)
      · exact isEulerTour_prev_ne_next (by omega) hTourF i
    · have h0_1 : (finPrev i).1 % 2 = 0 := by omega
      have h0_2 : (finNext i).1 % 2 = 0 := by omega
      simp only [h0_1, h0_2, ↓reduceIte]
      split_ifs with hq0 hql
      · exact isEulerTour_prev_ne_next (by omega) hTour0 i
      · intro hEq; exact hprev_ne_next_idx i (Fin.ext (freshVtx_inj hEq).2)
      · exact isEulerTour_prev_ne_next (by omega) hTourF i
  -- Every vertex of `T s i` (`1 ≤ s ≤ h - 1`) lies in a uniquely determined vertex class!
  have hT_adj_ne : ∀ (s : Fin (h + 1)) (i : Fin M), T s i ≠ T s (finNext i) := by
    intro s i
    by_cases hs0 : s.1 = 0
    · have hEq : s = ⟨0, by omega⟩ := Fin.ext hs0; rw [hEq, hT0, hT0]; exact hTour0.1 i
    · by_cases hsh : s.1 = h
      · have hEq : s = ⟨h, by omega⟩ := Fin.ext hsh; rw [hEq, hTh, hTh]; exact hTourF.1 i
      · have hp := hpar_next i
        dsimp only [T]
        by_cases hi : i.1 % 2 = 0
        · have hne0 : ¬ (finNext i).1 % 2 = 0 := by omega
          simp only [hi, hne0, ↓reduceIte]
          split_ifs with h1 h2 h3 h4 h5 h6
          · omega
          · omega
          · omega
          · intro hEq; exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (hEq ▸ hlt_baseT _ (Finset.mem_union_left _ (hX0_mem _)))
          · intro hEq; exact freshVtx_ne_of_tag (by omega) hEq
          · intro hEq; exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (hEq ▸ hlt_baseT _ (Finset.mem_union_right _ (hYF_mem _)))
          · omega
          · intro hEq; exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (hEq.symm ▸ hlt_baseT _ (Finset.mem_union_right _ (hYF_mem _)))
          · omega
        · have h0 : (finNext i).1 % 2 = 0 := by omega
          simp only [hi, h0, ↓reduceIte]
          split_ifs with h1 h2 h3 h4 h5 h6
          · omega
          · intro hEq; exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (hEq.symm ▸ hlt_baseT _ (Finset.mem_union_left _ (hX0_mem _)))
          · omega
          · omega
          · intro hEq; exact freshVtx_ne_of_tag (by omega) hEq
          · intro hEq; exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (hEq ▸ hlt_baseT _ (Finset.mem_union_right _ (hYF_mem _)))
          · omega
          · intro hEq; exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (hEq.symm ▸ hlt_baseT _ (Finset.mem_union_right _ (hYF_mem _)))
          · omega
  -- Define tour edge set `ET s := Finset.univ.image (fun i : Fin M => {T s i, T s (finNext i)})`:
  let ET (s : Fin (h + 1)) : Finset (Finset ℕ) :=
    Finset.univ.image (fun i : Fin M => ({T s i, T s (finNext i)} : Finset ℕ))
  have hET0 : ET ⟨0, by omega⟩ = E_0 := by
    rw [← hTour0.2.2]; ext e; simp only [ET, hT0]; rfl
  have hETh : ET ⟨h, by omega⟩ = E_F := by
    rw [← hTourF.2.2]; ext e; simp only [ET, hTh]
  -- Tag classification for `T s i`:
  -- Define class index `cls v : ℕ` on `V_L ∪ V_Z` (= `0`), `V_F` (= `2 * h_half`), and fresh tour tag `c ∈ [2, 2*h_half - 1]` (= `c`)!
  have hT_cls_edge : ∀ (s : Fin (h + 1)) (i : Fin M),
      (s.1 = 0 → T s i ∈ V_L ∪ V_Z ∧ T s (finNext i) ∈ V_L ∪ V_Z) ∧
      (s.1 = 1 → (∃ a ∈ V_L ∪ V_Z, ∃ k : Fin M, k.1 % 2 = 0 ∧ ({T s i, T s (finNext i)} : Finset ℕ) = {a, freshVtx baseT 2 k.1})) ∧
      (2 ≤ s.1 ∧ s.1 ≤ h - 2 →
        ∃ k1 k2 : Fin M, ({T s i, T s (finNext i)} : Finset ℕ) = {freshVtx baseT s.1 k1.1, freshVtx baseT (s.1 + 1) k2.1}) ∧
      (s.1 = h - 1 → (∃ a ∈ V_F, ∃ k : Fin M, k.1 % 2 = 1 ∧ ({T s i, T s (finNext i)} : Finset ℕ) = {a, freshVtx baseT (h - 1) k.1})) ∧
      (s.1 = h → T s i ∈ V_F ∧ T s (finNext i) ∈ V_F) := by
    intro s i
    refine ⟨fun hs0 => by
        have hEq : s = ⟨0, by omega⟩ := Fin.ext hs0; rw [hEq, hT0, hT0]; exact ⟨hX0_mem i, hX0_mem _⟩,
      fun hs1 => ?_, fun ⟨h2, h3⟩ => ?_, fun hsh1 => ?_, fun hsh => by
        have hEq : s = ⟨h, by omega⟩ := Fin.ext hsh; rw [hEq, hTh, hTh]; exact ⟨hYF_mem i, hYF_mem _⟩⟩
    · have hp := hpar_next i
      by_cases hi : i.1 % 2 = 0
      · have hne0 : ¬ (finNext i).1 % 2 = 0 := by omega
        have h1 : T s i = freshVtx baseT 2 i.1 := by
          dsimp only [T]; simp only [hi, hs1, ↓reduceIte]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        have h2 : T s (finNext i) = X₀ (finNext i) := by
          dsimp only [T]; simp only [hne0, hs1, ↓reduceIte]
        exact ⟨X₀ (finNext i), hX0_mem _, i, hi, by rw [h1, h2, Finset.pair_comm]⟩
      · have h0 : (finNext i).1 % 2 = 0 := by omega
        have h1 : T s i = X₀ i := by dsimp only [T]; simp only [hi, hs1, ↓reduceIte]
        have h2 : T s (finNext i) = freshVtx baseT 2 (finNext i).1 := by
          dsimp only [T]; simp only [h0, hs1, ↓reduceIte]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        exact ⟨X₀ i, hX0_mem _, finNext i, h0, by rw [h1, h2]⟩
    · have hp := hpar_next i
      by_cases hse : s.1 % 2 = 0
      · -- `s` even: even pos has tag `s`, odd pos has tag `s + 1`!
        have hqE : 2 * ((s.1 + 1) / 2) = s.1 := by omega
        have hqO : 2 * (s.1 / 2) + 1 = s.1 + 1 := by omega
        by_cases hi : i.1 % 2 = 0
        · have hne0 : ¬ (finNext i).1 % 2 = 0 := by omega
          have h1 : T s i = freshVtx baseT s.1 i.1 := by
            dsimp only [T]; simp only [hi, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqE]
          have h2 : T s (finNext i) = freshVtx baseT (s.1 + 1) (finNext i).1 := by
            dsimp only [T]; simp only [hne0, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqO]
          exact ⟨i, finNext i, by rw [h1, h2]⟩
        · have h0 : (finNext i).1 % 2 = 0 := by omega
          have h1 : T s i = freshVtx baseT (s.1 + 1) i.1 := by
            dsimp only [T]; simp only [hi, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqO]
          have h2 : T s (finNext i) = freshVtx baseT s.1 (finNext i).1 := by
            dsimp only [T]; simp only [h0, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqE]
          exact ⟨finNext i, i, by rw [h1, h2, Finset.pair_comm]⟩
      · -- `s` odd: even pos has tag `s + 1`, odd pos has tag `s`!
        have hqE : 2 * ((s.1 + 1) / 2) = s.1 + 1 := by omega
        have hqO : 2 * (s.1 / 2) + 1 = s.1 := by omega
        by_cases hi : i.1 % 2 = 0
        · have hne0 : ¬ (finNext i).1 % 2 = 0 := by omega
          have h1 : T s i = freshVtx baseT (s.1 + 1) i.1 := by
            dsimp only [T]; simp only [hi, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqE]
          have h2 : T s (finNext i) = freshVtx baseT s.1 (finNext i).1 := by
            dsimp only [T]; simp only [hne0, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqO]
          exact ⟨finNext i, i, by rw [h1, h2, Finset.pair_comm]⟩
        · have h0 : (finNext i).1 % 2 = 0 := by omega
          have h1 : T s i = freshVtx baseT s.1 i.1 := by
            dsimp only [T]; simp only [hi, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqO]
          have h2 : T s (finNext i) = freshVtx baseT (s.1 + 1) (finNext i).1 := by
            dsimp only [T]; simp only [h0, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqE]
          exact ⟨i, finNext i, by rw [h1, h2]⟩
    · have hp := hpar_next i
      have hqE : (s.1 + 1) / 2 = h_half := by omega
      have hqO : 2 * (s.1 / 2) + 1 = h - 1 := by omega
      by_cases hi : i.1 % 2 = 0
      · have hne0 : ¬ (finNext i).1 % 2 = 0 := by omega
        have h1 : T s i = Y_F i := by
          dsimp only [T]; simp only [hi, ↓reduceIte, hqE]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        have h2 : T s (finNext i) = freshVtx baseT (h - 1) (finNext i).1 := by
          dsimp only [T]; simp only [hne0, ↓reduceIte]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqO]
        exact ⟨Y_F i, hYF_mem _, finNext i, by omega, by rw [h1, h2]⟩
      · have h0 : (finNext i).1 % 2 = 0 := by omega
        have h1 : T s i = freshVtx baseT (h - 1) i.1 := by
          dsimp only [T]; simp only [hi, ↓reduceIte]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hqO]
        have h2 : T s (finNext i) = Y_F (finNext i) := by
          dsimp only [T]; simp only [h0, ↓reduceIte, hqE]
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        exact ⟨Y_F (finNext i), hYF_mem _, i, by omega, by rw [h1, h2, Finset.pair_comm]⟩
  -- Pairwise disjointness of ALL `h + 1` tour edge sets `ET 0, ..., ET h`:
  have hET_disj : ∀ s₁ s₂ : Fin (h + 1), s₁ ≠ s₂ → Disjoint (ET s₁) (ET s₂) := by
    -- Helper: assign to any vertex `v` its "level signature" `{0 (V_L ∪ V_Z), 1 (V_F), 2..h-1 (fresh tag)}`:
    have htag_of_pair : ∀ (s : Fin (h + 1)) (e : Finset ℕ), e ∈ ET s →
        (s.1 = 0 ∧ ∀ x ∈ e, x ∈ V_L ∪ V_Z) ∨
        (s.1 = 1 ∧ (∃ x ∈ e, x ∈ V_L ∪ V_Z) ∧ (∃ x ∈ e, ∃ k, x = freshVtx baseT 2 k)) ∨
        (2 ≤ s.1 ∧ s.1 ≤ h - 2 ∧ (∃ x ∈ e, ∃ k, x = freshVtx baseT s.1 k) ∧ (∃ x ∈ e, ∃ k, x = freshVtx baseT (s.1 + 1) k)) ∨
        (s.1 = h - 1 ∧ (∃ x ∈ e, x ∈ V_F) ∧ (∃ x ∈ e, ∃ k, x = freshVtx baseT (h - 1) k)) ∨
        (s.1 = h ∧ ∀ x ∈ e, x ∈ V_F) := by
      intro s e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      have hcls := hT_cls_edge s i
      by_cases h0 : s.1 = 0
      · exact Or.inl ⟨h0, fun x hx => by simp at hx; rcases hx with rfl | rfl; exact (hcls.1 h0).1; exact (hcls.1 h0).2⟩
      · by_cases h1 : s.1 = 1
        · obtain ⟨a, ha, k, _, hEq⟩ := hcls.2.1 h1
          exact Or.inr (Or.inl ⟨h1, ⟨a, hEq ▸ by simp, ha⟩, ⟨freshVtx baseT 2 k.1, hEq ▸ by simp, k.1, rfl⟩⟩)
        · by_cases hm : s.1 ≤ h - 2
          · obtain ⟨k1, k2, hEq⟩ := hcls.2.2.1 ⟨by omega, hm⟩
            exact Or.inr (Or.inr (Or.inl ⟨by omega, hm, ⟨_, hEq ▸ by simp, k1.1, rfl⟩, ⟨_, hEq ▸ by simp, k2.1, rfl⟩⟩))
          · by_cases hh1 : s.1 = h - 1
            · obtain ⟨a, ha, k, _, hEq⟩ := hcls.2.2.2.1 hh1
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hh1, ⟨a, hEq ▸ by simp, ha⟩, ⟨_, hEq ▸ by simp, k.1, rfl⟩⟩)))
            · have hsh : s.1 = h := by omega
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hsh, fun x hx => by simp at hx; rcases hx with rfl | rfl; exact (hcls.2.2.2.2 hsh).1; exact (hcls.2.2.2.2 hsh).2⟩)))
    have hLZ_VF : ∀ x, x ∈ V_L ∪ V_Z → x ∈ V_F → False := fun x h1 h2 =>
      Nat.not_lt.mpr (hVF_ge x h2) (hlt_baseF x h1)
    have hLZ_T : ∀ x tg k, x ∈ V_L ∪ V_Z → x = freshVtx baseT tg k → False := fun x tg k h1 h2 =>
      Nat.not_lt.mpr (freshVtx_ge baseT tg k) (h2 ▸ hlt_baseT x (Finset.mem_union_left _ h1))
    have hVF_T : ∀ x tg k, x ∈ V_F → x = freshVtx baseT tg k → False := fun x tg k h1 h2 =>
      Nat.not_lt.mpr (freshVtx_ge baseT tg k) (h2 ▸ hlt_baseT x (Finset.mem_union_right _ h1))
    intro s₁ s₂ hne; rw [Finset.disjoint_left]; intro e he1 he2
    have hcard2 : e.card = 2 := by
      rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩; exact Finset.card_pair (hT_adj_ne s₁ i)
    obtain ⟨u, w, huw, hEq⟩ := edge_eq_pair hcard2
    have hc1 := htag_of_pair s₁ e he1; have hc2 := htag_of_pair s₂ e he2
    have hmem_pair : ∀ x ∈ e, x = u ∨ x = w := fun x hx => by rw [hEq] at hx; simpa using hx
    -- Extract the multiset/set of class labels of `e` (size 2!):
    -- Define `lbl x : ℕ`: `0` if `x ∈ V_L ∪ V_Z`, `h` if `x ∈ V_F`, else if `x = freshVtx baseT tg k` then `tg`!
    -- Even simpler: case-split on the 5×5 cases of `hc1` and `hc2` (all immediate since `e = {u, w}`!):
    have hpair_tags : ∀ {t1 t2 t3 t4 : ℕ}, t1 ≠ t2 → t3 ≠ t4 →
        (∃ x ∈ e, ∃ k, x = freshVtx baseT t1 k) → (∃ x ∈ e, ∃ k, x = freshVtx baseT t2 k) →
        (∃ x ∈ e, ∃ k, x = freshVtx baseT t3 k) → (∃ x ∈ e, ∃ k, x = freshVtx baseT t4 k) →
        (t1 = t3 ∧ t2 = t4) ∨ (t1 = t4 ∧ t2 = t3) := by
      rintro t1 t2 t3 t4 h12 h34 ⟨x1, hx1, k1, rfl⟩ ⟨x2, hx2, k2, rfl⟩ ⟨x3, hx3, k3, rfl⟩ ⟨x4, hx4, k4, rfl⟩
      rcases hmem_pair _ hx1 with h1 | h1 <;> rcases hmem_pair _ hx2 with h2 | h2
      · exact absurd (freshVtx_inj (h1.trans h2.symm)).1 h12
      · rcases hmem_pair _ hx3 with h3 | h3 <;> rcases hmem_pair _ hx4 with h4 | h4
        · exact absurd (freshVtx_inj (h3.trans h4.symm)).1 h34
        · exact Or.inl ⟨(freshVtx_inj (h1.trans h3.symm)).1, (freshVtx_inj (h2.trans h4.symm)).1⟩
        · exact Or.inr ⟨(freshVtx_inj (h1.trans h4.symm)).1, (freshVtx_inj (h2.trans h3.symm)).1⟩
        · exact absurd (freshVtx_inj (h3.trans h4.symm)).1 h34
      · rcases hmem_pair _ hx3 with h3 | h3 <;> rcases hmem_pair _ hx4 with h4 | h4
        · exact absurd (freshVtx_inj (h3.trans h4.symm)).1 h34
        · exact Or.inr ⟨(freshVtx_inj (h1.trans h4.symm)).1, (freshVtx_inj (h2.trans h3.symm)).1⟩
        · exact Or.inl ⟨(freshVtx_inj (h1.trans h3.symm)).1, (freshVtx_inj (h2.trans h4.symm)).1⟩
        · exact absurd (freshVtx_inj (h3.trans h4.symm)).1 h34
      · exact absurd (freshVtx_inj (h1.trans h2.symm)).1 h12
    rcases hc1 with ⟨h1_0, ha1⟩ | ⟨h1_1, ⟨a1, ha1e, ha1⟩, ⟨b1, hb1e, k1, rfl⟩⟩ |
      ⟨h1_l, h1_u, ht1a, ht1b⟩ | ⟨h1_h1, ⟨a1, ha1e, ha1⟩, ⟨b1, hb1e, k1, rfl⟩⟩ | ⟨h1_h, ha1⟩ <;>
    rcases hc2 with ⟨h2_0, ha2⟩ | ⟨h2_1, ⟨a2, ha2e, ha2⟩, ⟨b2, hb2e, k2, rfl⟩⟩ |
      ⟨h2_l, h2_u, ht2a, ht2b⟩ | ⟨h2_h1, ⟨a2, ha2e, ha2⟩, ⟨b2, hb2e, k2, rfl⟩⟩ | ⟨h2_h, ha2⟩
    · exact hne (Fin.ext (by omega))
    · exact hLZ_T _ _ _ (ha1 _ hb2e) rfl
    · rcases ht2a with ⟨x, hxe, k, rfl⟩; exact hLZ_T _ _ _ (ha1 _ hxe) rfl
    · exact hLZ_T _ _ _ (ha1 _ hb2e) rfl
    · exact hLZ_VF u (ha1 u (hEq ▸ by simp)) (ha2 u (hEq ▸ by simp))
    · exact hLZ_T _ _ _ (ha2 _ hb1e) rfl
    · exact hne (Fin.ext (by omega))
    · rcases ht2a with ⟨x, hxe, k, rfl⟩; rcases ht2b with ⟨y, hye, k', rfl⟩
      rcases hmem_pair _ ha1e with hA | hA
      · rcases hmem_pair _ hxe with hX | hX
        · exact hLZ_T _ _ _ ha1 (hA.trans hX.symm)
        · rcases hmem_pair _ hye with hY | hY
          · exact hLZ_T _ _ _ ha1 (hA.trans hY.symm)
          · exact absurd (freshVtx_inj (hX.trans hY.symm)).1 (by omega)
      · rcases hmem_pair _ hxe with hX | hX
        · rcases hmem_pair _ hye with hY | hY
          · exact absurd (freshVtx_inj (hX.trans hY.symm)).1 (by omega)
          · exact hLZ_T _ _ _ ha1 (hA.trans hY.symm)
        · exact hLZ_T _ _ _ ha1 (hA.trans hX.symm)
    · rcases hmem_pair _ ha1e with hA1 | hA1 <;> rcases hmem_pair _ ha2e with hA2 | hA2
      · exact hLZ_VF _ ha1 (hA1.trans hA2.symm ▸ ha2)
      · rcases hmem_pair _ hb1e with hB1 | hB1
        · exact hLZ_T _ _ _ ha1 (hA1.trans hB1.symm)
        · exact hVF_T _ _ _ ha2 (hA2.trans hB1.symm)
      · rcases hmem_pair _ hb1e with hB1 | hB1
        · exact hVF_T _ _ _ ha2 (hA2.trans hB1.symm)
        · exact hLZ_T _ _ _ ha1 (hA1.trans hB1.symm)
      · exact hLZ_VF _ ha1 (hA1.trans hA2.symm ▸ ha2)
    · exact hVF_T _ _ _ (ha2 _ hb1e) rfl
    · rcases ht1a with ⟨x, hxe, k, rfl⟩; exact hLZ_T _ _ _ (ha2 _ hxe) rfl
    · rcases ht1a with ⟨x, hxe, k, rfl⟩; rcases ht1b with ⟨y, hye, k', rfl⟩
      rcases hmem_pair _ ha2e with hA | hA
      · rcases hmem_pair _ hxe with hX | hX
        · exact hLZ_T _ _ _ ha2 (hA.trans hX.symm)
        · rcases hmem_pair _ hye with hY | hY
          · exact hLZ_T _ _ _ ha2 (hA.trans hY.symm)
          · exact absurd (freshVtx_inj (hX.trans hY.symm)).1 (by omega)
      · rcases hmem_pair _ hxe with hX | hX
        · rcases hmem_pair _ hye with hY | hY
          · exact absurd (freshVtx_inj (hX.trans hY.symm)).1 (by omega)
          · exact hLZ_T _ _ _ ha2 (hA.trans hY.symm)
        · exact hLZ_T _ _ _ ha2 (hA.trans hX.symm)
    · rcases hpair_tags (by omega) (by omega) ht1a ht1b ht2a ht2b with ⟨hA, _⟩ | ⟨hA, hB⟩
      · exact hne (Fin.ext hA)
      · omega
    · rcases ht1a with ⟨x, hxe, k, rfl⟩; rcases ht1b with ⟨y, hye, k', rfl⟩
      rcases hmem_pair _ ha2e with hA | hA
      · rcases hmem_pair _ hxe with hX | hX
        · exact hVF_T _ _ _ ha2 (hA.trans hX.symm)
        · rcases hmem_pair _ hye with hY | hY
          · exact hVF_T _ _ _ ha2 (hA.trans hY.symm)
          · exact absurd (freshVtx_inj (hX.trans hY.symm)).1 (by omega)
      · rcases hmem_pair _ hxe with hX | hX
        · rcases hmem_pair _ hye with hY | hY
          · exact absurd (freshVtx_inj (hX.trans hY.symm)).1 (by omega)
          · exact hVF_T _ _ _ ha2 (hA.trans hY.symm)
        · exact hVF_T _ _ _ ha2 (hA.trans hX.symm)
    · rcases ht1a with ⟨x, hxe, k, rfl⟩; exact hVF_T _ _ _ (ha2 _ hxe) rfl
    · exact hLZ_T _ _ _ (ha2 _ hb1e) rfl
    · rcases hmem_pair _ ha1e with hA1 | hA1 <;> rcases hmem_pair _ ha2e with hA2 | hA2
      · exact hLZ_VF _ ha2 (hA2.trans hA1.symm ▸ ha1)
      · rcases hmem_pair _ hb2e with hB2 | hB2
        · exact hVF_T _ _ _ ha1 (hA1.trans hB2.symm)
        · exact hLZ_T _ _ _ ha2 (hA2.trans hB2.symm)
      · rcases hmem_pair _ hb2e with hB2 | hB2
        · exact hLZ_T _ _ _ ha2 (hA2.trans hB2.symm)
        · exact hVF_T _ _ _ ha1 (hA1.trans hB2.symm)
      · exact hLZ_VF _ ha2 (hA2.trans hA1.symm ▸ ha1)
    · rcases ht2a with ⟨x, hxe, k, rfl⟩; rcases ht2b with ⟨y, hye, k', rfl⟩
      rcases hmem_pair _ ha1e with hA | hA
      · rcases hmem_pair _ hxe with hX | hX
        · exact hVF_T _ _ _ ha1 (hA.trans hX.symm)
        · rcases hmem_pair _ hye with hY | hY
          · exact hVF_T _ _ _ ha1 (hA.trans hY.symm)
          · exact absurd (freshVtx_inj (hX.trans hY.symm)).1 (by omega)
      · rcases hmem_pair _ hxe with hX | hX
        · rcases hmem_pair _ hye with hY | hY
          · exact absurd (freshVtx_inj (hX.trans hY.symm)).1 (by omega)
          · exact hVF_T _ _ _ ha1 (hA.trans hY.symm)
        · exact hVF_T _ _ _ ha1 (hA.trans hX.symm)
    · exact hne (Fin.ext (by omega))
    · exact hVF_T _ _ _ (ha2 _ hb1e) rfl
    · exact hLZ_VF u (ha2 u (hEq ▸ by simp)) (ha1 u (hEq ▸ by simp))
    · exact hVF_T _ _ _ (ha1 _ hb2e) rfl
    · rcases ht2a with ⟨x, hxe, k, rfl⟩; exact hVF_T _ _ _ (ha1 _ hxe) rfl
    · exact hVF_T _ _ _ (ha1 _ hb2e) rfl
    · exact hne (Fin.ext (by omega))
  -- Private `(t - 1)`-sets `privM s i` for each step `s : Fin h` and moved `i : Fin M` (`i.1 % 2 = s.1 % 2`):
  let privV (s : Fin h) (i : Fin M) (j : Fin (t - 1)) : ℕ :=
    freshVtx baseT (h + 10 + s.1) (Nat.pair i.1 j.1)
  have hprivV_inj : ∀ s i, Function.Injective (privV s i) := fun s i _ _ h =>
    Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2
  let privM (s : Fin h) (i : Fin M) : Finset ℕ := Finset.univ.image (privV s i)
  let privE (s : Fin h) (i : Fin M) : Finset (Finset ℕ) :=
    k2tEdges (T s.castSucc (finPrev i)) (T s.castSucc (finNext i)) (privM s i)
  -- The `K_{2,t}` copies at step `s` and moved `i`: OLD uses `T s.castSucc i`, NEW uses `T s.succ i`!
  let K_old (s : Fin h) (i : Fin M) : Finset (Finset ℕ) :=
    k2tEdges (T s.castSucc (finPrev i)) (T s.castSucc (finNext i)) (insert (T s.castSucc i) (privM s i))
  let K_new (s : Fin h) (i : Fin M) : Finset (Finset ℕ) :=
    k2tEdges (T s.castSucc (finPrev i)) (T s.castSucc (finNext i)) (insert (T s.succ i) (privM s i))
  -- Helper: every `T s i` has tag `< h` (or `< baseT`), hence NEVER equals any `privV s' i' j` (tag `≥ h + 10`)!
  have hT_ne_priv : ∀ (s : Fin (h + 1)) (i : Fin M) (s' : Fin h) (i' : Fin M) (j : Fin (t - 1)),
      T s i ≠ privV s' i' j := fun s i s' i' j h => by
    dsimp only [T] at h
    split_ifs at h
    · exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (h ▸ hlt_baseT _ (Finset.mem_union_left _ (hX0_mem i)))
    · exact freshVtx_ne_of_tag (by omega) h
    · exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (h ▸ hlt_baseT _ (Finset.mem_union_right _ (hYF_mem i)))
    · exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (h ▸ hlt_baseT _ (Finset.mem_union_left _ (hX0_mem i)))
    · exact freshVtx_ne_of_tag (by omega) h
    · exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (h ▸ hlt_baseT _ (Finset.mem_union_right _ (hYF_mem i)))
  have hKold_k2t : ∀ (s : Fin h) (i : Fin M), i.1 % 2 = s.1 % 2 → IsK2t t (K_old s i) := by
    intro s i hpar
    have hnot1 : T s.castSucc (finPrev i) ∉ insert (T s.castSucc i) (privM s i) := by
      simp only [Finset.mem_insert, privM, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      refine ⟨?_, fun j h => hT_ne_priv _ _ _ _ j h.symm⟩
      have h1 := hT_adj_ne s.castSucc (finPrev i); rw [finNext_finPrev (by omega)] at h1; exact h1
    have hnot2 : T s.castSucc (finNext i) ∉ insert (T s.castSucc i) (privM s i) := by
      simp only [Finset.mem_insert, privM, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨(hT_adj_ne s.castSucc i).symm, fun j h => hT_ne_priv _ _ _ _ j h.symm⟩
    have hnotP : T s.castSucc i ∉ privM s i := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨j, _, hEq⟩; exact hT_ne_priv _ _ _ _ j hEq.symm
    refine ⟨ht, _, _, _, hT_nbr_ne s i hpar, hnot1, hnot2, ?_, rfl⟩
    rw [Finset.card_insert_of_notMem hnotP, Finset.card_image_of_injective _ (hprivV_inj s i),
      Finset.card_univ, Fintype.card_fin]; omega
  have hKnew_k2t : ∀ (s : Fin h) (i : Fin M), i.1 % 2 = s.1 % 2 → IsK2t t (K_new s i) := by
    intro s i hpar
    have hp1 := hT_stay s (finPrev i) (by have := hpar_prev i; omega)
    have hp2 := hT_stay s (finNext i) (by have := hpar_next i; omega)
    have hnot1 : T s.castSucc (finPrev i) ∉ insert (T s.succ i) (privM s i) := by
      simp only [Finset.mem_insert, privM, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      refine ⟨?_, fun j h => hT_ne_priv _ _ _ _ j h.symm⟩
      rw [← hp1]; have h1 := hT_adj_ne s.succ (finPrev i); rw [finNext_finPrev (by omega)] at h1; exact h1
    have hnot2 : T s.castSucc (finNext i) ∉ insert (T s.succ i) (privM s i) := by
      simp only [Finset.mem_insert, privM, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨by rw [← hp2]; exact (hT_adj_ne s.succ i).symm, fun j h => hT_ne_priv _ _ _ _ j h.symm⟩
    have hnotP : T s.succ i ∉ privM s i := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨j, _, hEq⟩; exact hT_ne_priv _ _ _ _ j hEq.symm
    refine ⟨ht, _, _, _, hT_nbr_ne s i hpar, hnot1, hnot2, ?_, rfl⟩
    rw [Finset.card_insert_of_notMem hnotP, Finset.card_image_of_injective _ (hprivV_inj s i),
      Finset.card_univ, Fintype.card_fin]; omega
  -- Helper: `K_old s i = {{T s (finPrev i), T s i}, {T s i, T s (finNext i)}} ∪ privE s i`, and similarly for `K_new`!
  have hKold_eq : ∀ (s : Fin h) (i : Fin M),
      K_old s i = {{T s.castSucc (finPrev i), T s.castSucc i}, {T s.castSucc i, T s.castSucc (finNext i)}} ∪ privE s i := by
    intro s i; dsimp only [K_old, privE, k2tEdges]
    rw [Finset.image_insert, Finset.image_insert, Finset.pair_comm (T s.castSucc (finNext i))]
    ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hKnew_eq : ∀ (s : Fin h) (i : Fin M), i.1 % 2 = s.1 % 2 →
      K_new s i = {{T s.succ (finPrev i), T s.succ i}, {T s.succ i, T s.succ (finNext i)}} ∪ privE s i := by
    intro s i hpar
    have hp1 := hT_stay s (finPrev i) (by have := hpar_prev i; omega)
    have hp2 := hT_stay s (finNext i) (by have := hpar_next i; omega)
    dsimp only [K_new, privE, k2tEdges]
    rw [Finset.image_insert, Finset.image_insert, ← hp1, ← hp2, Finset.pair_comm (T s.succ (finNext i))]
    ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  -- Check that for EVERY `s : Fin (h + 1)`, the map `i ↦ {T s i, T s (finNext i)}` is INJECTIVE on `Fin M`!
  have hT_edge_inj : ∀ s : Fin (h + 1), Function.Injective (fun i : Fin M => ({T s i, T s (finNext i)} : Finset ℕ)) := by
    intro s i₁ i₂ hEq
    dsimp only at hEq
    have hT_prev_ne_next : ∀ j : Fin M, T s (finPrev j) ≠ T s (finNext j) := fun j => by
      have hp1 := hpar_prev j; have hp2 := hpar_next j
      dsimp only [T]
      by_cases h0 : (finPrev j).1 % 2 = 0
      · have h0' : (finNext j).1 % 2 = 0 := by omega
        simp only [h0, h0', ↓reduceIte]
        split_ifs
        · exact isEulerTour_prev_ne_next (by omega) hTour0 j
        · intro hF; exact hprev_ne_next_idx j (Fin.ext (freshVtx_inj hF).2)
        · exact isEulerTour_prev_ne_next (by omega) hTourF j
      · have h0' : ¬ (finNext j).1 % 2 = 0 := by omega
        simp only [h0, h0', ↓reduceIte]
        split_ifs
        · exact isEulerTour_prev_ne_next (by omega) hTour0 j
        · intro hF; exact hprev_ne_next_idx j (Fin.ext (freshVtx_inj hF).2)
        · exact isEulerTour_prev_ne_next (by omega) hTourF j
    by_cases h0 : s.1 = 0
    · have hs0 : s = ⟨0, by omega⟩ := Fin.ext h0; rw [hs0] at hEq; simp only [hT0] at hEq; exact hTour0.2.1 hEq
    · by_cases hh' : s.1 = h
      · have hsh : s = ⟨h, by omega⟩ := Fin.ext hh'; rw [hsh] at hEq; simp only [hTh] at hEq; exact hTourF.2.1 hEq
      · -- For `1 ≤ s ≤ h - 1`, one of the two parities is strictly fresh at `baseT`, uniquely identifying its index!
        have hp1 := hpar_next i₁; have hp2 := hpar_next i₂
        have hstep_inj : ∀ (p : ℕ), p = 0 ∨ p = 1 →
            (∀ j : Fin M, j.1 % 2 = p → ∃ tg, T s j = freshVtx baseT tg j.1 ∧
              ∀ k : Fin M, k.1 % 2 ≠ p → ∀ idx, T s k ≠ freshVtx baseT tg idx) →
            i₁ = i₂ := by
          intro p hp hfresh
          by_cases h1 : i₁.1 % 2 = p
          · obtain ⟨tg, hT1, hnot⟩ := hfresh i₁ h1
            have hm : freshVtx baseT tg i₁.1 ∈ ({T s i₂, T s (finNext i₂)} : Finset ℕ) := by
              rw [← hEq, hT1]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            by_cases h2 : i₂.1 % 2 = p
            · obtain ⟨tg2, hT2, _⟩ := hfresh i₂ h2
              rcases hm with hA | hB
              · exact Fin.ext (freshVtx_inj (hA.trans hT2)).2
              · exact absurd hB.symm (hnot (finNext i₂) (by omega) i₁.1)
            · have h2n : (finNext i₂).1 % 2 = p := by omega
              obtain ⟨tg2, hT2, _⟩ := hfresh (finNext i₂) h2n
              rcases hm with hA | hB
              · exact absurd hA.symm (hnot i₂ h2 i₁.1)
              · have hEqIdx : i₁ = finNext i₂ := Fin.ext (freshVtx_inj (hB.trans hT2)).2
                have hi2 : i₂ = finPrev i₁ := by rw [hEqIdx, finPrev_finNext (by omega : 0 < M)]
                have hfn1 : finNext (finPrev i₁) = i₁ := finNext_finPrev (by omega) i₁
                rw [hi2, hfn1] at hEq
                have hOther : T s (finNext i₁) = T s (finPrev i₁) := by
                  have hmem : T s (finNext i₁) ∈ ({T s (finPrev i₁), T s i₁} : Finset ℕ) := hEq ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  exact hmem.resolve_right (hT_adj_ne s i₁).symm
                exact absurd hOther.symm (hT_prev_ne_next i₁)
          · have h1n : (finNext i₁).1 % 2 = p := by omega
            obtain ⟨tg, hT1, hnot⟩ := hfresh (finNext i₁) h1n
            have hm : freshVtx baseT tg (finNext i₁).1 ∈ ({T s i₂, T s (finNext i₂)} : Finset ℕ) := by
              rw [← hEq, hT1]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            by_cases h2 : i₂.1 % 2 = p
            · obtain ⟨tg2, hT2, _⟩ := hfresh i₂ h2
              rcases hm with hA | hB
              · have hEqIdx : finNext i₁ = i₂ := Fin.ext (freshVtx_inj (hA.trans hT2)).2
                have hi1 : i₁ = finPrev i₂ := by rw [← hEqIdx, finPrev_finNext (by omega : 0 < M)]
                have hfn2 : finNext (finPrev i₂) = i₂ := finNext_finPrev (by omega) i₂
                rw [hi1, hfn2] at hEq
                have hOther : T s (finPrev i₂) = T s (finNext i₂) := by
                  have hmem : T s (finPrev i₂) ∈ ({T s i₂, T s (finNext i₂)} : Finset ℕ) := hEq ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  have hne_i2 : T s (finPrev i₂) ≠ T s i₂ := by
                    have := hT_adj_ne s (finPrev i₂); rwa [finNext_finPrev (by omega)] at this
                  exact hmem.resolve_left hne_i2
                exact absurd hOther (hT_prev_ne_next i₂)
              · exact absurd hB.symm (hnot (finNext i₂) (by omega) _)
            · have h2n : (finNext i₂).1 % 2 = p := by omega
              obtain ⟨tg2, hT2, _⟩ := hfresh (finNext i₂) h2n
              rcases hm with hA | hB
              · exact absurd hA.symm (hnot i₂ h2 _)
              · exact finNext_inj (by omega) (Fin.ext (freshVtx_inj (hB.trans hT2)).2)
        by_cases hsh1 : s.1 = h - 1
        · refine hstep_inj 1 (Or.inr rfl) fun j hj => ⟨h - 1, ?_, fun k hk idx h => ?_⟩
          · dsimp only [T]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
            congr 1; omega
          · dsimp only [T] at h; rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at h
            exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (h ▸ hlt_baseT _ (Finset.mem_union_right _ (hYF_mem k)))
        · refine hstep_inj 0 (Or.inl rfl) fun j hj => ⟨2 * ((s.1 + 1) / 2), ?_, fun k hk idx h => ?_⟩
          · dsimp only [T]; simp only [hj, ↓reduceIte]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
          · dsimp only [T] at h; simp only [hk, ↓reduceIte] at h
            split_ifs at h
            · exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (h ▸ hlt_baseT _ (Finset.mem_union_left _ (hX0_mem k)))
            · exact freshVtx_ne_of_tag (by omega) h
            · exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (h ▸ hlt_baseT _ (Finset.mem_union_right _ (hYF_mem k)))
  -- Assemble the absorber `E_A`, `B₁`, `B₂`!
  let movedIdx (s : Fin h) : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => i.1 % 2 = s.1 % 2)
  let E_tours_pos : Finset (Finset ℕ) := (Finset.univ.filter (fun s : Fin (h + 1) => 0 < s.1)).biUnion ET
  let E_priv : Finset (Finset ℕ) := Finset.univ.biUnion fun s : Fin h => (movedIdx s).biUnion (privE s)
  let E_A : Finset (Finset ℕ) := E_Z ∪ E_tours_pos ∪ E_priv
  let B₁ : Finset (Finset (Finset ℕ)) :=
    B_Z ∪ Finset.univ.biUnion fun s : Fin h => (movedIdx s).image (K_new s)
  let B₂ : Finset (Finset (Finset ℕ)) :=
    B_F ∪ Finset.univ.biUnion fun s : Fin h => (movedIdx s).image (K_old s)
  -- Helper: every `e ∈ privE s i` has a unique private middle `privV s i j`, hence disjoint from all `ET s'` and all other `privE s' i'`!
  have hpriv_cls : ∀ s i e, e ∈ privE s i → ∃ x j, (x = T s.castSucc (finPrev i) ∨ x = T s.castSucc (finNext i)) ∧ e = {x, privV s i j} := by
    intro s i e he
    rcases Finset.mem_union.mp he with h | h <;> rcases Finset.mem_image.mp h with ⟨m, hm, rfl⟩ <;>
      rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
    · exact ⟨T s.castSucc (finPrev i), j, Or.inl rfl, rfl⟩
    · exact ⟨T s.castSucc (finNext i), j, Or.inr rfl, rfl⟩
  have hpriv_disj_priv : ∀ s₁ i₁ s₂ i₂, (s₁ ≠ s₂ ∨ i₁ ≠ i₂) → Disjoint (privE s₁ i₁) (privE s₂ i₂) := by
    intro s₁ i₁ s₂ i₂ hne; rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨_, j1, _, rfl⟩ := hpriv_cls s₁ i₁ e he1
    obtain ⟨x2, j2, hx2, hEq⟩ := hpriv_cls s₂ i₂ _ he2
    have hm : privV s₁ i₁ j1 ∈ ({x2, privV s₂ i₂ j2} : Finset ℕ) := hEq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · rcases hx2 with rfl | rfl <;> exact hT_ne_priv _ _ _ _ _ h1.symm
    · obtain ⟨htg, hidx⟩ := freshVtx_inj h2
      have hs : s₁ = s₂ := Fin.ext (by omega)
      have hi : i₁ = i₂ := Fin.ext (Nat.pair_eq_pair.mp hidx).1
      exact hne.elim (fun h => h hs) (fun h => h hi)
  have hpriv_disj_ET : ∀ s i s', Disjoint (privE s i) (ET s') := by
    intro s i s'; rw [Finset.disjoint_left]; intro e heP heT
    obtain ⟨_, j, _, rfl⟩ := hpriv_cls s i e heP
    rcases Finset.mem_image.mp heT with ⟨k, _, hEq⟩
    have hm : privV s i j ∈ ({T s' k, T s' (finNext k)} : Finset ℕ) := hEq.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim (fun h => hT_ne_priv _ _ _ _ _ h.symm) (fun h => hT_ne_priv _ _ _ _ _ h.symm)
  -- Partition of `ET s` by moved indices of step `s` (for `K_old`) or step `s - 1` (for `K_new`)!
  have hET_part_by_par : ∀ (s : Fin (h + 1)) (p : ℕ), p = 0 ∨ p = 1 →
      ET s = (Finset.univ.filter (fun i : Fin M => i.1 % 2 = p)).biUnion
        (fun i => {{T s (finPrev i), T s i}, {T s i, T s (finNext i)}}) := by
    intro s p hp; ext e
    simp only [ET, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 % 2 = p
      · exact ⟨i, hi, Or.inr rfl⟩
      · refine ⟨finNext i, by have := hpar_next i; omega, Or.inl ?_⟩
        rw [finPrev_finNext (by omega)]
    · rintro ⟨i, _, rfl | rfl⟩
      · refine ⟨finPrev i, ?_⟩; rw [finNext_finPrev (by omega)]
      · exact ⟨i, rfl⟩
  -- Helper: two moved indices `i₁ ≠ i₂` of the SAME parity have edge-disjoint 2-paths in `ET s`!
  have h2path_disj : ∀ (s : Fin (h + 1)) (i₁ i₂ : Fin M), i₁.1 % 2 = i₂.1 % 2 → i₁ ≠ i₂ →
      Disjoint ({{T s (finPrev i₁), T s i₁}, {T s i₁, T s (finNext i₁)}} : Finset (Finset ℕ))
               {{T s (finPrev i₂), T s i₂}, {T s i₂, T s (finNext i₂)}} := by
    intro s i₁ i₂ hpar hne; rw [Finset.disjoint_left]; intro e h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hstep : ∀ a b : Fin M, ({T s a, T s (finNext a)} : Finset ℕ) = {T s b, T s (finNext b)} → a = b :=
      fun a b h => hT_edge_inj s h
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · have h' : ({T s (finPrev i₁), T s (finNext (finPrev i₁))} : Finset ℕ) =
          {T s (finPrev i₂), T s (finNext (finPrev i₂))} := by rw [finNext_finPrev (by omega), finNext_finPrev (by omega)]; exact h
      have := hstep _ _ h'
      exact hne (by rw [← finNext_finPrev (by omega) i₁, ← finNext_finPrev (by omega) i₂, this])
    · have h' : ({T s (finPrev i₁), T s (finNext (finPrev i₁))} : Finset ℕ) = {T s i₂, T s (finNext i₂)} := by
        rw [finNext_finPrev (by omega)]; exact h
      have hEq1 := hstep _ _ h'; have hp1 := hpar_prev i₁; rw [hEq1] at hp1; omega
    · have h' : ({T s i₁, T s (finNext i₁)} : Finset ℕ) = {T s (finPrev i₂), T s (finNext (finPrev i₂))} := by
        rw [finNext_finPrev (by omega)]; exact h
      have hEq1 := hstep _ _ h'; have hp2 := hpar_prev i₂; rw [← hEq1] at hp2; omega
    · exact hne (hstep _ _ h)
  -- Verify `IsK2tDecomp t E_A B₁`:
  have hB1_decomp : IsK2tDecomp t E_A B₁ := by
    refine ⟨?_, ?_, ?_⟩
    · intro K hK; rcases Finset.mem_union.mp hK with hZ | hN
      · exact hBZ_decomp.1 K hZ
      · rcases Finset.mem_biUnion.mp hN with ⟨s, _, hs⟩
        rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
        exact hKnew_k2t s i (Finset.mem_filter.mp hi).2
    · -- `B₁.biUnion id = E_A`:
      rw [Finset.union_biUnion, hBZ_decomp.2.1]
      have hN_eq : (Finset.univ.biUnion fun s : Fin h => (movedIdx s).image (K_new s)).biUnion id = E_tours_pos ∪ E_priv := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
          Finset.mem_union, E_tours_pos, E_priv, movedIdx, Finset.mem_filter]
        constructor
        · rintro ⟨_, ⟨s, i, hi, rfl⟩, he⟩
          rw [hKnew_eq s i hi] at he
          rcases Finset.mem_union.mp he with h2 | hP
          · left; refine ⟨s.succ, Nat.succ_pos _, ?_⟩
            rw [hET_part_by_par s.succ (s.1 % 2) (by omega)]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, h2⟩
          · right; exact ⟨s, i, hi, hP⟩
        · rintro (⟨s', hs', heT⟩ | ⟨s, i, hi, heP⟩)
          · let s : Fin h := ⟨s'.1 - 1, by omega⟩
            have hsEq : s.succ = s' := Fin.ext (by dsimp [s]; omega)
            rw [← hsEq, hET_part_by_par s.succ (s.1 % 2) (by omega)] at heT
            rcases Finset.mem_biUnion.mp heT with ⟨i, hi, he2⟩
            refine ⟨K_new s i, ⟨s, i, (Finset.mem_filter.mp hi).2, rfl⟩, ?_⟩
            rw [hKnew_eq s i (Finset.mem_filter.mp hi).2]; exact Finset.mem_union_left _ he2
          · refine ⟨K_new s i, ⟨s, i, hi, rfl⟩, ?_⟩
            rw [hKnew_eq s i hi]; exact Finset.mem_union_right _ heP
      rw [hN_eq]; dsimp only [E_A]; rw [Finset.union_assoc]
    · -- Pairwise edge-disjointness of `B₁`:
      intro K₁ h1 K₂ h2 hne
      have hEZ_sub_ET0 : E_Z ⊆ ET ⟨0, by omega⟩ := hET0.symm ▸ Finset.subset_union_right
      rcases Finset.mem_union.mp h1 with h1Z | h1N <;> rcases Finset.mem_union.mp h2 with h2Z | h2N
      · exact hBZ_decomp.2.2 K₁ h1Z K₂ h2Z hne
      · rcases Finset.mem_biUnion.mp h2N with ⟨s, _, hs⟩; rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
        have hK1_sub : K₁ ⊆ ET ⟨0, by omega⟩ := (hBZ_decomp.2.1 ▸ Finset.subset_biUnion_of_mem id h1Z).trans hEZ_sub_ET0
        rw [hKnew_eq s i (Finset.mem_filter.mp hi).2, Finset.disjoint_union_right]
        refine ⟨(hET_disj ⟨0, by omega⟩ s.succ (fun h => Nat.succ_ne_zero s.1 (congrArg Fin.val h).symm)).mono hK1_sub ?_,
                (hpriv_disj_ET s i ⟨0, by omega⟩).symm.mono_left hK1_sub⟩
        rw [hET_part_by_par s.succ (s.1 % 2) (by omega)]
        exact Finset.subset_biUnion_of_mem (fun j : Fin M => ({{T s.succ (finPrev j), T s.succ j}, {T s.succ j, T s.succ (finNext j)}} : Finset (Finset ℕ)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      · rcases Finset.mem_biUnion.mp h1N with ⟨s, _, hs⟩; rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
        have hK2_sub : K₂ ⊆ ET ⟨0, by omega⟩ := (hBZ_decomp.2.1 ▸ Finset.subset_biUnion_of_mem id h2Z).trans hEZ_sub_ET0
        rw [hKnew_eq s i (Finset.mem_filter.mp hi).2, Finset.disjoint_union_left]
        refine ⟨(hET_disj s.succ ⟨0, by omega⟩ (fun h => Nat.succ_ne_zero s.1 (congrArg Fin.val h))).mono ?_ hK2_sub,
                (hpriv_disj_ET s i ⟨0, by omega⟩).mono_right hK2_sub⟩
        rw [hET_part_by_par s.succ (s.1 % 2) (by omega)]
        exact Finset.subset_biUnion_of_mem (fun j : Fin M => ({{T s.succ (finPrev j), T s.succ j}, {T s.succ j, T s.succ (finNext j)}} : Finset (Finset ℕ)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      · rcases Finset.mem_biUnion.mp h1N with ⟨s₁, _, hs1⟩; rcases Finset.mem_image.mp hs1 with ⟨i₁, hi1, rfl⟩
        rcases Finset.mem_biUnion.mp h2N with ⟨s₂, _, hs2⟩; rcases Finset.mem_image.mp hs2 with ⟨i₂, hi2, rfl⟩
        have hp1 := (Finset.mem_filter.mp hi1).2; have hp2 := (Finset.mem_filter.mp hi2).2
        have hne_si : s₁ ≠ s₂ ∨ i₁ ≠ i₂ := by by_contra h; push Not at h; exact hne (by rw [h.1, h.2])
        rw [hKnew_eq s₁ i₁ hp1, hKnew_eq s₂ i₂ hp2, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        have hsub1 : ({{T s₁.succ (finPrev i₁), T s₁.succ i₁}, {T s₁.succ i₁, T s₁.succ (finNext i₁)}} : Finset (Finset ℕ)) ⊆ ET s₁.succ := by
          rw [hET_part_by_par s₁.succ (s₁.1 % 2) (by omega)]
          exact Finset.subset_biUnion_of_mem (fun j : Fin M => ({{T s₁.succ (finPrev j), T s₁.succ j}, {T s₁.succ j, T s₁.succ (finNext j)}} : Finset (Finset ℕ)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩)
        have hsub2 : ({{T s₂.succ (finPrev i₂), T s₂.succ i₂}, {T s₂.succ i₂, T s₂.succ (finNext i₂)}} : Finset (Finset ℕ)) ⊆ ET s₂.succ := by
          rw [hET_part_by_par s₂.succ (s₂.1 % 2) (by omega)]
          exact Finset.subset_biUnion_of_mem (fun j : Fin M => ({{T s₂.succ (finPrev j), T s₂.succ j}, {T s₂.succ j, T s₂.succ (finNext j)}} : Finset (Finset ℕ)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩)
        refine ⟨⟨?_, (hpriv_disj_ET s₂ i₂ s₁.succ).symm.mono_left hsub1⟩,
                ⟨(hpriv_disj_ET s₁ i₁ s₂.succ).mono_right hsub2, hpriv_disj_priv s₁ i₁ s₂ i₂ hne_si⟩⟩
        by_cases hss : s₁ = s₂
        · subst hss; exact h2path_disj s₁.succ i₁ i₂ (hp1.trans hp2.symm) (hne_si.resolve_left (not_not.mpr rfl))
        · exact (hET_disj s₁.succ s₂.succ (fun h => hss (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))).mono hsub1 hsub2
  -- Verify `IsK2tDecomp t (E_A ∪ E_L) B₂`:
  have hB2_decomp : IsK2tDecomp t (E_A ∪ E_L) B₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro K hK; rcases Finset.mem_union.mp hK with hF | hO
      · exact hBF_decomp.1 K hF
      · rcases Finset.mem_biUnion.mp hO with ⟨s, _, hs⟩
        rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
        exact hKold_k2t s i (Finset.mem_filter.mp hi).2
    · rw [Finset.union_biUnion, hBF_decomp.2.1]
      have hO_eq : (Finset.univ.biUnion fun s : Fin h => (movedIdx s).image (K_old s)).biUnion id =
          (Finset.univ.filter (fun s : Fin (h + 1) => s.1 < h)).biUnion ET ∪ E_priv := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
          Finset.mem_union, E_priv, movedIdx, Finset.mem_filter]
        constructor
        · rintro ⟨_, ⟨s, i, hi, rfl⟩, he⟩
          rw [hKold_eq s i] at he
          rcases Finset.mem_union.mp he with h2 | hP
          · left; refine ⟨s.castSucc, s.2, ?_⟩
            rw [hET_part_by_par s.castSucc (s.1 % 2) (by omega)]
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, h2⟩
          · right; exact ⟨s, i, hi, hP⟩
        · rintro (⟨s', hs', heT⟩ | ⟨s, i, hi, heP⟩)
          · let s : Fin h := ⟨s'.1, hs'⟩
            have hsEq : s.castSucc = s' := Fin.ext rfl
            rw [← hsEq, hET_part_by_par s.castSucc (s.1 % 2) (by omega)] at heT
            rcases Finset.mem_biUnion.mp heT with ⟨i, hi, he2⟩
            refine ⟨K_old s i, ⟨s, i, (Finset.mem_filter.mp hi).2, rfl⟩, ?_⟩
            rw [hKold_eq s i]; exact Finset.mem_union_left _ he2
          · refine ⟨K_old s i, ⟨s, i, hi, rfl⟩, ?_⟩
            rw [hKold_eq s i]; exact Finset.mem_union_right _ heP
      rw [hO_eq]
      ext e; simp only [E_A, E_tours_pos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (heF | ⟨s, hs, heT⟩ | heP)
        · left; left; right; exact ⟨⟨h, by omega⟩, by dsimp only; omega, by rw [hETh]; exact heF⟩
        · by_cases hs0 : s.1 = 0
          · have h0 : s = ⟨0, by omega⟩ := Fin.ext hs0; rw [h0, hET0] at heT
            rcases Finset.mem_union.mp heT with hL | hZ
            · exact Or.inr hL
            · exact Or.inl (Or.inl (Or.inl hZ))
          · exact Or.inl (Or.inl (Or.inr ⟨s, by omega, heT⟩))
        · exact Or.inl (Or.inr heP)
      · rintro (((heZ | ⟨s, hs, heT⟩) | heP) | heL)
        · right; left; exact ⟨⟨0, by omega⟩, by dsimp only; omega, by rw [hET0]; exact Finset.mem_union_right _ heZ⟩
        · by_cases hsh : s.1 = h
          · left; have hh' : s = ⟨h, by omega⟩ := Fin.ext hsh; rwa [hh', hETh] at heT
          · right; left; exact ⟨s, by omega, heT⟩
        · right; right; exact heP
        · right; left; exact ⟨⟨0, by omega⟩, by dsimp only; omega, by rw [hET0]; exact Finset.mem_union_left _ heL⟩
    · intro K₁ h1 K₂ h2 hne
      rcases Finset.mem_union.mp h1 with h1F | h1O <;> rcases Finset.mem_union.mp h2 with h2F | h2O
      · exact hBF_decomp.2.2 K₁ h1F K₂ h2F hne
      · rcases Finset.mem_biUnion.mp h2O with ⟨s, _, hs⟩; rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
        have hK1_sub : K₁ ⊆ ET ⟨h, by omega⟩ := hETh.symm ▸ (hBF_decomp.2.1 ▸ Finset.subset_biUnion_of_mem id h1F)
        rw [hKold_eq s i, Finset.disjoint_union_right]
        refine ⟨(hET_disj ⟨h, by omega⟩ s.castSucc (fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega)).mono hK1_sub ?_,
                (hpriv_disj_ET s i ⟨h, by omega⟩).symm.mono_left hK1_sub⟩
        rw [hET_part_by_par s.castSucc (s.1 % 2) (by omega)]
        exact Finset.subset_biUnion_of_mem (fun j : Fin M => ({{T s.castSucc (finPrev j), T s.castSucc j}, {T s.castSucc j, T s.castSucc (finNext j)}} : Finset (Finset ℕ)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      · rcases Finset.mem_biUnion.mp h1O with ⟨s, _, hs⟩; rcases Finset.mem_image.mp hs with ⟨i, hi, rfl⟩
        have hK2_sub : K₂ ⊆ ET ⟨h, by omega⟩ := hETh.symm ▸ (hBF_decomp.2.1 ▸ Finset.subset_biUnion_of_mem id h2F)
        rw [hKold_eq s i, Finset.disjoint_union_left]
        refine ⟨(hET_disj s.castSucc ⟨h, by omega⟩ (fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega)).mono ?_ hK2_sub,
                (hpriv_disj_ET s i ⟨h, by omega⟩).mono_right hK2_sub⟩
        rw [hET_part_by_par s.castSucc (s.1 % 2) (by omega)]
        exact Finset.subset_biUnion_of_mem (fun j : Fin M => ({{T s.castSucc (finPrev j), T s.castSucc j}, {T s.castSucc j, T s.castSucc (finNext j)}} : Finset (Finset ℕ)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      · rcases Finset.mem_biUnion.mp h1O with ⟨s₁, _, hs1⟩; rcases Finset.mem_image.mp hs1 with ⟨i₁, hi1, rfl⟩
        rcases Finset.mem_biUnion.mp h2O with ⟨s₂, _, hs2⟩; rcases Finset.mem_image.mp hs2 with ⟨i₂, hi2, rfl⟩
        have hp1 := (Finset.mem_filter.mp hi1).2; have hp2 := (Finset.mem_filter.mp hi2).2
        have hne_si : s₁ ≠ s₂ ∨ i₁ ≠ i₂ := by by_contra h; push Not at h; exact hne (by rw [h.1, h.2])
        rw [hKold_eq s₁ i₁, hKold_eq s₂ i₂, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        have hsub1 : ({{T s₁.castSucc (finPrev i₁), T s₁.castSucc i₁}, {T s₁.castSucc i₁, T s₁.castSucc (finNext i₁)}} : Finset (Finset ℕ)) ⊆ ET s₁.castSucc := by
          rw [hET_part_by_par s₁.castSucc (s₁.1 % 2) (by omega)]
          exact Finset.subset_biUnion_of_mem (fun j : Fin M => ({{T s₁.castSucc (finPrev j), T s₁.castSucc j}, {T s₁.castSucc j, T s₁.castSucc (finNext j)}} : Finset (Finset ℕ)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩)
        have hsub2 : ({{T s₂.castSucc (finPrev i₂), T s₂.castSucc i₂}, {T s₂.castSucc i₂, T s₂.castSucc (finNext i₂)}} : Finset (Finset ℕ)) ⊆ ET s₂.castSucc := by
          rw [hET_part_by_par s₂.castSucc (s₂.1 % 2) (by omega)]
          exact Finset.subset_biUnion_of_mem (fun j : Fin M => ({{T s₂.castSucc (finPrev j), T s₂.castSucc j}, {T s₂.castSucc j, T s₂.castSucc (finNext j)}} : Finset (Finset ℕ)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩)
        refine ⟨⟨?_, (hpriv_disj_ET s₂ i₂ s₁.castSucc).symm.mono_left hsub1⟩,
                ⟨(hpriv_disj_ET s₁ i₁ s₂.castSucc).mono_right hsub2, hpriv_disj_priv s₁ i₁ s₂ i₂ hne_si⟩⟩
        by_cases hss : s₁ = s₂
        · subst hss; exact h2path_disj s₁.castSucc i₁ i₂ (hp1.trans hp2.symm) (hne_si.resolve_left (not_not.mpr rfl))
        · exact (hET_disj s₁.castSucc s₂.castSucc (fun hEq => hss (Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)))).mono hsub1 hsub2
  have hEA_sim : IsSimpleEdgeSet E_A := isK2tDecomp_simple hB1_decomp
  have hEA_noVL : ∀ e ∈ E_A, ¬ (e ⊆ V_L) := by
    intro e heA hsub
    rcases Finset.mem_union.mp heA with hZT | hP
    · rcases Finset.mem_union.mp hZT with hZ | hT
      · exact hEZ_noVL e hZ hsub
      · rcases Finset.mem_biUnion.mp hT with ⟨s, hs, heS⟩
        have hspos : 0 < s.1 := (Finset.mem_filter.mp hs).2
        rcases Finset.mem_image.mp heS with ⟨i, _, rfl⟩
        have hcls := hT_cls_edge s i
        by_cases hs1 : s.1 = 1
        · obtain ⟨_, _, k, _, hEq⟩ := hcls.2.1 hs1
          exact Nat.not_lt.mpr (freshVtx_ge baseT 2 k.1)
            (hlt_baseT _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hsub (hEq ▸ by simp)))))
        · by_cases hsm : s.1 ≤ h - 2
          · obtain ⟨k1, _, hEq⟩ := hcls.2.2.1 ⟨by omega, hsm⟩
            exact Nat.not_lt.mpr (freshVtx_ge baseT s.1 k1.1)
              (hlt_baseT _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hsub (hEq ▸ by simp)))))
          · by_cases hsh1 : s.1 = h - 1
            · obtain ⟨_, _, k, _, hEq⟩ := hcls.2.2.2.1 hsh1
              exact Nat.not_lt.mpr (freshVtx_ge baseT (h - 1) k.1)
                (hlt_baseT _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hsub (hEq ▸ by simp)))))
            · have hsh : s.1 = h := by omega
              exact Nat.not_lt.mpr (hVF_ge _ (hcls.2.2.2.2 hsh).1)
                (hlt_baseF _ (Finset.mem_union_left _ (hsub (by simp))))
    · rcases Finset.mem_biUnion.mp hP with ⟨s, _, hs⟩
      rcases Finset.mem_biUnion.mp hs with ⟨i, _, heP⟩
      obtain ⟨_, j, _, rfl⟩ := hpriv_cls s i e heP
      have hm : privV s i j ∈ V_L := hsub (by simp)
      exact Nat.not_lt.mpr (freshVtx_ge baseT _ _)
        (hlt_baseT _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
  have hDisj_EL_EA : Disjoint E_L E_A := by
    rw [Finset.disjoint_left]; intro e heL heA
    exact hEA_noVL e heA fun x hx => hSubL (mem_vertsOf_iff.mpr ⟨e, heL, hx⟩)
  have hAbs : IsK2tAbsorber t E_L E_A V_L B₁ B₂ :=
    ⟨hSimL, hEA_sim, hSubL, hEA_noVL, hDisj_EL_EA, hB1_decomp, hB2_decomp⟩
  -- =========================================================================
  -- STEP 4: Vertex set `V_A`, vertex count bound, and `DensLe E_A V_L (2 + 6 / (h - 3))`!
  -- =========================================================================
  let V_midT (c : ℕ) : Finset ℕ := Finset.univ.image (fun i : Fin M => freshVtx baseT c i.1)
  let V_freshT : Finset ℕ := (Finset.range h).biUnion (fun c => if 2 ≤ c then V_midT c else ∅)
  let V_priv : Finset ℕ := Finset.univ.biUnion fun s : Fin h => (movedIdx s).biUnion (privM s)
  let V_A : Finset ℕ := V_L ∪ V_Z ∪ V_F ∪ V_freshT ∪ V_priv
  have hT_in_VA : ∀ (s : Fin (h + 1)) (i : Fin M), T s i ∈ V_L ∪ V_Z ∪ V_F ∪ V_freshT := fun s i => by
    dsimp only [T]
    split_ifs with hi hq1 hq2 hq3 hq4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hX0_mem i))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨2 * ((s.1 + 1) / 2), Finset.mem_range.mpr (by omega), ?_⟩)
      rw [ite_eq_left_iff.mpr (by omega)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hYF_mem i))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hX0_mem i))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨2 * (s.1 / 2) + 1, Finset.mem_range.mpr (by omega), ?_⟩)
      rw [ite_eq_left_iff.mpr (by omega)]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hYF_mem i))
  have hEA_verts : vertsOf E_A ⊆ V_A := by
    intro v hv; rcases mem_vertsOf_iff.mp hv with ⟨e, heA, hve⟩
    rcases Finset.mem_union.mp heA with hZT | hP
    · rcases Finset.mem_union.mp hZT with hZ | hT
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hEZ_verts (mem_vertsOf_iff.mpr ⟨e, hZ, hve⟩))))
      · rcases Finset.mem_biUnion.mp hT with ⟨s, _, heS⟩
        rcases Finset.mem_image.mp heS with ⟨i, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact Finset.mem_union_left _ (hT_in_VA s i)
        · exact Finset.mem_union_left _ (hT_in_VA s (finNext i))
    · rcases Finset.mem_biUnion.mp hP with ⟨s, _, hs⟩
      rcases Finset.mem_biUnion.mp hs with ⟨i, hi, heP⟩
      obtain ⟨x, j, hx, rfl⟩ := hpriv_cls s i e heP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · rcases hx with rfl | rfl
        · exact Finset.mem_union_left _ (hT_in_VA s.castSucc (finPrev i))
        · exact Finset.mem_union_left _ (hT_in_VA s.castSucc (finNext i))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩)
  have hVA_card_le : V_A.card ≤ (V_L.card + E_L.card + 1) * (12 * t * h_half * (t + 2) + 20) := by
    have hFT_le : V_freshT.card ≤ h * M := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ c ∈ Finset.range h, (if 2 ≤ c then V_midT c else ∅).card
          ≤ ∑ _c ∈ Finset.range h, M := Finset.sum_le_sum fun c _ => by
            split_ifs
            · exact Finset.card_image_le.trans (by simp)
            · simp
        _ = h * M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hP_le : V_priv.card ≤ h * M * t := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ s : Fin h, ((movedIdx s).biUnion (privM s)).card
          ≤ ∑ _s : Fin h, M * t := Finset.sum_le_sum fun s _ => by
            refine Finset.card_biUnion_le.trans ?_
            calc ∑ i ∈ movedIdx s, (privM s i).card
                ≤ ∑ _i ∈ movedIdx s, t := Finset.sum_le_sum fun i _ =>
                  Finset.card_image_le.trans (by simp)
              _ = (movedIdx s).card * t := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ M * t := Nat.mul_le_mul_right t ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
        _ = h * (M * t) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = h * M * t := by ring
    have hK_le : K ≤ E_L.card + 3 * V_L.card := by
      have hkL_le : kL ≤ E_L.card := by rw [hkL]; nlinarith
      dsimp only [K]; omega
    have hVF_le' : V_F.card ≤ (E_L.card + 3 * V_L.card) * (t + 1) :=
      hVF_card_le.trans (Nat.mul_le_mul_right _ hK_le)
    have hu1 := Finset.card_union_le (V_L ∪ V_Z ∪ V_F ∪ V_freshT) V_priv
    have hu2 := Finset.card_union_le (V_L ∪ V_Z ∪ V_F) V_freshT
    have hu3 := Finset.card_union_le (V_L ∪ V_Z) V_F
    have hu4 := Finset.card_union_le V_L V_Z
    have hVA_sum : V_A.card ≤ V_L.card + V_Z.card + V_F.card + V_freshT.card + V_priv.card := by
      dsimp only [V_A]; omega
    dsimp only [h] at hFT_le hP_le
    have hstep1 : V_A.card ≤ (1 + 3 * t + 3 * (t + 1) + 12 * h_half * t * (t + 1)) * V_L.card +
        (t + 1 + 2 * h_half * (t + 1)) * E_L.card + 1 := by
      have hM1 : 2 * h_half * M ≤ 2 * h_half * (E_L.card + 6 * t * V_L.card) := Nat.mul_le_mul_left _ hM_le
      have hM2 : 2 * h_half * M * t ≤ 2 * h_half * (E_L.card + 6 * t * V_L.card) * t :=
        Nat.mul_le_mul_right t hM1
      nlinarith
    have hc1 : 1 + 3 * t + 3 * (t + 1) + 12 * h_half * t * (t + 1) ≤ 12 * t * h_half * (t + 2) + 20 := by nlinarith
    have hc2 : t + 1 + 2 * h_half * (t + 1) ≤ 12 * t * h_half * (t + 2) + 20 := by nlinarith
    nlinarith
  -- =========================================================================
  -- STEP 5: `DensLe E_A V_L (2 + 6 / (h - 3))` via averaging over `T_2, ..., T_{h-2}` + `two_degenerate_card_bounds`!
  -- =========================================================================
  -- For any `cut : ℕ` with `2 ≤ cut ≤ h - 2`, `E_A \ ET ⟨cut, _⟩` is 2-degenerate on `V_A` rooted at `V_L`!
  have hrest_2deg : ∀ (cut : ℕ) (hcut1 : 2 ≤ cut) (hcut2 : cut ≤ h - 2) (H : Finset (Finset ℕ)),
      H ⊆ E_A \ ET ⟨cut, by omega⟩ →
      H.card ≤ 2 * (vertsOf H \ V_L).card ∧
      (H.Nonempty → H.card + 3 ≤ 2 * (vertsOf H).card) := by
    intro cut hcut1 hcut2 H hH
    -- Define block number `blk v : ℕ` for every `v ∈ V_A`:
    let M_max : ℕ := V_A.sup id + 1
    have hlt_Mmax : ∀ v ∈ V_A, v < M_max := fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
    let blk (v : ℕ) : ℕ :=
      if v ∈ V_L then 0
      else if v = c₀ then 1
      else if v ∈ V_Z_mid then 2
      else if v ∈ V_F_hub then 3
      else if v ∈ V_F_mid then 4
      else if hT : ∃ c : ℕ, 2 ≤ c ∧ c < h ∧ v ∈ V_midT c then
        if hT.choose ≤ cut then 3 + hT.choose
        else 4 + cut + (h - hT.choose)
      else 10 + 3 * h
    let rk (v : ℕ) : ℕ := if v ∈ V_L then 0 else blk v * M_max + v + 1
    -- Exact `blk` values on each vertex class:
    have hblk_c0 : blk c₀ = 1 := by
      dsimp only [blk]
      have hnotL : c₀ ∉ V_L := fun hL => Nat.not_lt.mpr (freshVtx_ge baseZ 1 0) (hlt_baseZ c₀ hL)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnotL), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hblk_Zmid : ∀ v ∈ V_Z_mid, blk v = 2 := fun v hv => by
      dsimp only [blk]
      have hnotL : v ∉ V_L := fun hL => Nat.not_lt.mpr (hVZ_ge v (Finset.mem_insert_of_mem hv)) (hlt_baseZ v hL)
      have hnec0 : v ≠ c₀ := by
        intro hEq; subst hEq
        rcases Finset.mem_union.mp hv with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨r, _, hr⟩; rcases Finset.mem_image.mp hr with ⟨k, _, h⟩
            exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) h
          · rcases Finset.mem_biUnion.mp h2 with ⟨u, _, hu⟩; rcases Finset.mem_image.mp hu with ⟨k, _, h⟩
            exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) h
        · rcases Finset.mem_biUnion.mp h3 with ⟨u, _, hu⟩; rcases Finset.mem_image.mp hu with ⟨k, _, h⟩
          exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) h
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnotL), ite_eq_right_iff.mpr (fun h => absurd h hnec0),
          ite_eq_left_iff.mpr (fun h => absurd hv h)]
    have hblk_Fhub : ∀ v ∈ V_F_hub, blk v = 3 := fun v hv => by
      dsimp only [blk]
      have hge : baseF ≤ v := hVF_ge v (Finset.mem_union_left _ hv)
      have hnotLZ : v ∉ V_L ∪ V_Z := fun h => Nat.not_lt.mpr hge (hlt_baseF v h)
      have hnotL : v ∉ V_L := fun h => hnotLZ (Finset.mem_union_left _ h)
      have hnec0 : v ≠ c₀ := fun h => hnotLZ (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))
      have hnotZm : v ∉ V_Z_mid := fun h => hnotLZ (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnotL), ite_eq_right_iff.mpr (fun h => absurd h hnec0),
          ite_eq_right_iff.mpr (fun h => absurd h hnotZm), ite_eq_left_iff.mpr (fun h => absurd hv h)]
    have hblk_Fmid : ∀ v ∈ V_F_mid, blk v = 4 := fun v hv => by
      dsimp only [blk]
      have hge : baseF ≤ v := hVF_ge v (Finset.mem_union_right _ hv)
      have hnotLZ : v ∉ V_L ∪ V_Z := fun h => Nat.not_lt.mpr hge (hlt_baseF v h)
      have hnotL : v ∉ V_L := fun h => hnotLZ (Finset.mem_union_left _ h)
      have hnec0 : v ≠ c₀ := fun h => hnotLZ (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))
      have hnotZm : v ∉ V_Z_mid := fun h => hnotLZ (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
      have hnotFh : v ∉ V_F_hub := fun h => by
        rcases Finset.mem_image.mp h with ⟨r1, _, h1⟩
        rcases Finset.mem_biUnion.mp hv with ⟨r2, _, hr2⟩; rcases Finset.mem_image.mp hr2 with ⟨k2, _, h2⟩
        exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) (h1.trans h2.symm)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnotL), ite_eq_right_iff.mpr (fun h => absurd h hnec0),
          ite_eq_right_iff.mpr (fun h => absurd h hnotZm), ite_eq_right_iff.mpr (fun h => absurd h hnotFh),
          ite_eq_left_iff.mpr (fun h => absurd hv h)]
    have hblk_midT : ∀ (c : ℕ), 2 ≤ c → c < h → ∀ i : Fin M,
        blk (freshVtx baseT c i.1) = if c ≤ cut then 3 + c else 4 + cut + (h - c) := fun c hc1 hc2 i => by
      let v := freshVtx baseT c i.1
      have hge : baseT ≤ v := freshVtx_ge baseT c i.1
      have hnotOld : v ∉ V_L ∪ V_Z ∪ V_F := fun h => Nat.not_lt.mpr hge (hlt_baseT v h)
      have hnotL : v ∉ V_L := fun h => hnotOld (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnec0 : v ≠ c₀ := fun h => hnotOld (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _)))
      have hnotZm : v ∉ V_Z_mid := fun h => hnotOld (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem h)))
      have hnotFh : v ∉ V_F_hub := fun h => hnotOld (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hnotFm : v ∉ V_F_mid := fun h => hnotOld (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      have hex : ∃ c' : ℕ, 2 ≤ c' ∧ c' < h ∧ v ∈ V_midT c' := ⟨c, hc1, hc2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      have hch_eq : hex.choose = c := by
        rcases Finset.mem_image.mp hex.choose_spec.2.2 with ⟨j, _, hEq⟩
        exact (freshVtx_inj hEq).1
      dsimp only [blk]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnotL), ite_eq_right_iff.mpr (fun h => absurd h hnec0),
          ite_eq_right_iff.mpr (fun h => absurd h hnotZm), ite_eq_right_iff.mpr (fun h => absurd h hnotFh),
          ite_eq_right_iff.mpr (fun h => absurd h hnotFm), dite_eq_left hex, hch_eq]
    have hblk_priv : ∀ (s : Fin h) (i : Fin M) (j : Fin (t - 1)), blk (privV s i j) = 10 + 3 * h := fun s i j => by
      let v := privV s i j
      have hge : baseT ≤ v := freshVtx_ge baseT _ _
      have hnotOld : v ∉ V_L ∪ V_Z ∪ V_F := fun h => Nat.not_lt.mpr hge (hlt_baseT v h)
      have hnotL : v ∉ V_L := fun h => hnotOld (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnec0 : v ≠ c₀ := fun h => hnotOld (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _)))
      have hnotZm : v ∉ V_Z_mid := fun h => hnotOld (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem h)))
      have hnotFh : v ∉ V_F_hub := fun h => hnotOld (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      have hnotFm : v ∉ V_F_mid := fun h => hnotOld (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      have hnotT : ¬ ∃ c' : ℕ, 2 ≤ c' ∧ c' < h ∧ v ∈ V_midT c' := by
        rintro ⟨c', _, hc2, hvT⟩; rcases Finset.mem_image.mp hvT with ⟨k, _, hEq⟩
        exact freshVtx_ne_of_tag (by omega) hEq
      dsimp only [blk]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnotL), ite_eq_right_iff.mpr (fun h => absurd h hnec0),
          ite_eq_right_iff.mpr (fun h => absurd h hnotZm), ite_eq_right_iff.mpr (fun h => absurd h hnotFh),
          ite_eq_right_iff.mpr (fun h => absurd h hnotFm), dite_eq_right hnotT]
    -- Helper: `blk u < blk v → rk u < rk v` for `u, v ∈ V_A`!
    have hrk_mono_blk : ∀ u ∈ V_A, ∀ v ∈ V_A, blk u < blk v → rk u < rk v := fun u hu v hv hlt => by
      dsimp only [rk]
      by_cases huL : u ∈ V_L
      · have hvL : v ∉ V_L := fun h => by
          have : blk v = 0 := by dsimp only [blk]; rw [ite_eq_left_iff.mpr (fun h' => absurd h h')]
          omega
        rw [ite_eq_left_iff.mpr (fun h => absurd huL h), ite_eq_right_iff.mpr (fun h => absurd h hvL)]; omega
      · have hvL : v ∉ V_L := fun h => by
          have : blk v = 0 := by dsimp only [blk]; rw [ite_eq_left_iff.mpr (fun h' => absurd h h')]
          omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h huL), ite_eq_right_iff.mpr (fun h => absurd h hvL)]
        have h1 := hlt_Mmax u hu; have h2 := hlt_Mmax v hv
        have h3 : (blk u + 1) * M_max ≤ blk v * M_max := Nat.mul_le_mul_right M_max hlt
        rw [Nat.add_mul, one_mul] at h3; omega
    have hrk_inj : Set.InjOn rk ↑(V_A \ V_L) := fun u hu v hv hEq => by
      have huA := (Finset.mem_sdiff.mp hu).1; have huL := (Finset.mem_sdiff.mp hu).2
      have hvA := (Finset.mem_sdiff.mp hv).1; have hvL := (Finset.mem_sdiff.mp hv).2
      dsimp only [rk] at hEq
      rw [ite_eq_right_iff.mpr (fun h => absurd h huL), ite_eq_right_iff.mpr (fun h => absurd h hvL)] at hEq
      have h1 := hlt_Mmax u huA; have h2 := hlt_Mmax v hvA
      by_cases hb : blk u = blk v
      · rw [hb] at hEq; omega
      · rcases Nat.lt_or_gt_of_ne hb with hlt | hgt
        · have h1' := Nat.mul_le_mul_right M_max (Nat.succ_le_of_lt hlt); rw [Nat.succ_mul] at h1'; omega
        · have h1' := Nat.mul_le_mul_right M_max (Nat.succ_le_of_lt hgt); rw [Nat.succ_mul] at h1'; omega
    -- Invoke `two_degenerate_card_bounds` on `E_rest := E_A \ ET ⟨cut, _⟩`!
    let E_rest := E_A \ ET ⟨cut, by omega⟩
    have hrest_sub : E_rest ⊆ E_A := Finset.sdiff_subset
    refine two_degenerate_card_bounds (fun e he => hEA_sim e (hrest_sub he))
      ((vertsOf_subset_of_subset hrest_sub).trans hEA_verts) rk
      (fun v hv => by dsimp only [rk]; rw [ite_eq_left_iff.mpr (fun h => absurd hv h)])
      (fun v hv => by dsimp only [rk]; rw [ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_sdiff.mp hv).2)]; omega)
      hrk_inj
      (fun e he a b hEq hab => by
        intro hrkEq
        have heA := hrest_sub he
        by_cases haL : a ∈ V_L <;> by_cases hbL : b ∈ V_L
        · exact hEA_noVL e heA (by rw [hEq]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        · have h0 : rk a = 0 := by dsimp only [rk]; rw [ite_eq_left_iff.mpr (fun h => absurd haL h)]
          have hpos : 0 < rk b := by dsimp only [rk]; rw [ite_eq_right_iff.mpr (fun h => absurd h hbL)]; omega
          omega
        · have h0 : rk b = 0 := by dsimp only [rk]; rw [ite_eq_left_iff.mpr (fun h => absurd hbL h)]
          have hpos : 0 < rk a := by dsimp only [rk]; rw [ite_eq_right_iff.mpr (fun h => absurd h haL)]; omega
          omega
        · have haA : a ∈ V_A \ V_L := Finset.mem_sdiff.mpr ⟨hEA_verts (mem_vertsOf_iff.mpr ⟨e, heA, hEq ▸ by simp⟩), haL⟩
          have hbA : b ∈ V_A \ V_L := Finset.mem_sdiff.mpr ⟨hEA_verts (mem_vertsOf_iff.mpr ⟨e, heA, hEq ▸ by simp⟩), hbL⟩
          exact hab (hrk_inj haA hbA hrkEq))
      ?_ hH
    -- Verify backward degree `≤ 2` for every `v ∈ V_A \ V_L`!
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvA, hvNotL⟩
    have hlt_blk_of_rk : ∀ u ∈ V_A, rk u < rk v → blk u ≤ blk v := fun u hu hlt => by
      by_contra hgt; push Not at hgt
      have := hrk_mono_blk v hvA u hu hgt; omega
    -- Helper: if every backward edge at `v` lies in a set of size `≤ 2`, we're done!
    have hcheck_in_pair : ∀ (x y : ℕ),
        (∀ e ∈ E_rest, v ∈ e → (∀ u ∈ e, u = v ∨ rk u < rk v) → e = {x, v} ∨ e = {y, v}) →
        (E_rest.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u = v ∨ rk u < rk v)).card ≤ 2 := by
      intro x y hall
      have hsub : E_rest.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u = v ∨ rk u < rk v) ⊆ {{x, v}, {y, v}} := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨heR, hve, hback⟩
        rcases hall e heR hve hback with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
    -- Helper: any edge `e ∈ E_A` touching `v` has its other endpoint `u` classified by which part of `E_A` contains `e`!
    have hother_of : ∀ e ∈ E_rest, v ∈ e → (∀ u ∈ e, u = v ∨ rk u < rk v) →
        ∃ u ∈ V_A, e = {u, v} ∧ blk u ≤ blk v := fun e heR hve hback => by
      obtain ⟨a, b, hab, hEq⟩ := edge_eq_pair (hEA_sim e (hrest_sub heR))
      rw [hEq] at hve
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · have hbA : b ∈ V_A := hEA_verts (mem_vertsOf_iff.mpr ⟨e, hrest_sub heR, hEq ▸ by simp⟩)
        have hlt : rk b < rk v := (hback b (hEq ▸ by simp)).resolve_left hab.symm
        exact ⟨b, hbA, by rw [hEq, Finset.pair_comm], hlt_blk_of_rk b hbA hlt⟩
      · have haA : a ∈ V_A := hEA_verts (mem_vertsOf_iff.mpr ⟨e, hrest_sub heR, hEq ▸ by simp⟩)
        have hlt : rk a < rk v := (hback a (hEq ▸ by simp)).resolve_left hab
        exact ⟨a, haA, hEq, hlt_blk_of_rk a haA hlt⟩
    -- Classify `v ∈ V_A \ V_L` into its 6 vertex classes:
    simp only [V_A, Finset.mem_union] at hvA
    rcases hvA with (((hvL | hvZ) | hvF) | hvFT) | hvP
    · exact absurd hvL hvNotL
    · rcases Finset.mem_insert.mp hvZ with rfl | hvZm
      · -- Class 1: `v = c₀` (`blk c₀ = 1`): ZERO backward edges! (Every edge of `E_A` at `c₀` goes to `V_Z_mid` (`blk 2`), `V_midT 2` (`blk ≥ 5`), or `V_priv`!)
        suffices hemp : E_rest.filter (fun e => c₀ ∈ e ∧ ∀ u ∈ e, u = c₀ ∨ rk u < rk c₀) = ∅ by rw [hemp]; simp
        rw [Finset.filter_eq_empty_iff]; intro e heR ⟨hve, hback⟩
        obtain ⟨u, huA, hEq, hblk_le⟩ := hother_of e heR hve hback
        rw [hblk_c0] at hblk_le
        rcases Finset.mem_union.mp (hrest_sub heR) with hZT | hP
        · rcases Finset.mem_union.mp hZT with hZ | hT
          · rcases Finset.mem_biUnion.mp hZ with ⟨K, hKB, heK⟩
            simp only [B_Z, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hKB
            rcases hKB with (⟨r, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
            · obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls e).1 r heK
              have hc : c₀ ∈ ({x, midOdd r k} : Finset ℕ) := hpeq ▸ hve
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with h1 | h2
              · dsimp only [c₀] at h1; exact Nat.not_lt.mpr (freshVtx_ge baseZ 1 0) (by rw [h1]; exact hlt_baseZ x hx)
              · exact freshVtx_ne_of_tag (by decide : (1 : ℕ) ≠ 0) h2
            · obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls e).2.1 w hw heK
              have hu_m : u = midC1 w k := by
                have h1 : midC1 w k ∈ ({u, c₀} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                exact (h1.resolve_right (freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1))).symm
              have hbm := hblk_Zmid u (hu_m ▸ Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)))
              omega
            · obtain ⟨x, hx, k, hpeq⟩ := (hEZ_edge_cls e).2.2 w hw heK
              have hu_m : u = midC2 w k := by
                have h1 : midC2 w k ∈ ({u, c₀} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                exact (h1.resolve_right (freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1))).symm
              have hbm := hblk_Zmid u (hu_m ▸ Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩))
              omega
          · rcases Finset.mem_biUnion.mp hT with ⟨s, hs, heS⟩
            have hspos : 0 < s.1 := (Finset.mem_filter.mp hs).2
            rcases Finset.mem_image.mp heS with ⟨i, _, rfl⟩
            have hcls := hT_cls_edge s i
            by_cases hs1 : s.1 = 1
            · obtain ⟨_, _, k, _, hpeq⟩ := hcls.2.1 hs1
              have hu_m : u = freshVtx baseT 2 k.1 := by
                have h1 : freshVtx baseT 2 k.1 ∈ ({u, c₀} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                exact (h1.resolve_right fun h => Nat.not_lt.mpr (freshVtx_ge baseT 2 k.1)
                  (h ▸ hlt_baseT c₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))).symm
              have hbm := hblk_midT 2 (by omega) (by omega) k; rw [← hu_m] at hbm; simp only [hcut1, ↓reduceIte] at hbm; omega
            · by_cases hsm : s.1 ≤ h - 2
              · obtain ⟨k1, k2, hpeq⟩ := hcls.2.2.1 ⟨by omega, hsm⟩
                have hc : c₀ ∈ ({freshVtx baseT s.1 k1.1, freshVtx baseT (s.1 + 1) k2.1} : Finset ℕ) := hpeq ▸ hve
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with h1 | h2
                · exact Nat.not_lt.mpr (freshVtx_ge baseT s.1 k1.1) (by rw [← h1]; exact hlt_baseT c₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
                · exact Nat.not_lt.mpr (freshVtx_ge baseT (s.1 + 1) k2.1) (by rw [← h2]; exact hlt_baseT c₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
              · by_cases hsh1 : s.1 = h - 1
                · obtain ⟨a, ha, k, _, hpeq⟩ := hcls.2.2.2.1 hsh1
                  have hc : c₀ ∈ ({a, freshVtx baseT (h - 1) k.1} : Finset ℕ) := hpeq ▸ hve
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                  rcases hc with h1 | h2
                  · exact Nat.not_lt.mpr (hVF_ge a ha) (h1 ▸ hlt_baseF c₀ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
                  · exact Nat.not_lt.mpr (freshVtx_ge baseT (h - 1) k.1) (by rw [← h2]; exact hlt_baseT c₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
                · have hsh : s.1 = h := by
                    by_contra hne
                    have h1 : s.1 ≤ h - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2) hne)
                    exact hsm (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne h1 hsh1))
                  have hc : c₀ ∈ V_F := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
                    rcases hve with h1 | h2; exact h1 ▸ (hcls.2.2.2.2 hsh).1; exact h2 ▸ (hcls.2.2.2.2 hsh).2
                  exact Nat.not_lt.mpr (hVF_ge c₀ hc) (hlt_baseF c₀ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
        · rcases Finset.mem_biUnion.mp hP with ⟨s, _, hs⟩; rcases Finset.mem_biUnion.mp hs with ⟨i, _, heP⟩
          obtain ⟨_, j, _, hpeq⟩ := hpriv_cls s i e heP
          have hu_m : u = privV s i j := by
            have h1 : privV s i j ∈ ({u, c₀} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            exact (h1.resolve_right fun h => Nat.not_lt.mpr (freshVtx_ge baseT _ _)
              (h ▸ hlt_baseT c₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))).symm
          have hbp := hblk_priv s i j; rw [← hu_m] at hbp; omega
      · -- Class 2: `v ∈ V_Z_mid` (`blk v = 2`): only its 2 edges in `E_Z` can be backward (all `T_1`/`E_priv` edges go to `blk ≥ 5`)!
        have hbv : blk v = 2 := hblk_Zmid v hvZm
        have hnot_tour_or_priv : ∀ e ∈ E_rest, v ∈ e → (∀ u ∈ e, u = v ∨ rk u < rk v) → e ∈ E_Z := by
          intro e heR hve hback
          obtain ⟨u, _, hEq, hblk_le⟩ := hother_of e heR hve hback
          rw [hbv] at hblk_le
          rcases Finset.mem_union.mp (hrest_sub heR) with hZT | hP
          · rcases Finset.mem_union.mp hZT with hZ | hT
            · exact hZ
            · exfalso
              rcases Finset.mem_biUnion.mp hT with ⟨s, hs, heS⟩
              have hspos : 0 < s.1 := (Finset.mem_filter.mp hs).2
              rcases Finset.mem_image.mp heS with ⟨i, _, rfl⟩
              have hcls := hT_cls_edge s i
              have hv_in_LZ : v ∈ V_L ∪ V_Z := Finset.mem_union_right _ (Finset.mem_insert_of_mem hvZm)
              by_cases hs1 : s.1 = 1
              · obtain ⟨_, _, k, _, hpeq⟩ := hcls.2.1 hs1
                have hu_m : u = freshVtx baseT 2 k.1 := by
                  have h1 : freshVtx baseT 2 k.1 ∈ ({u, v} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                  exact (h1.resolve_right fun h => Nat.not_lt.mpr (freshVtx_ge baseT 2 k.1)
                    (h ▸ hlt_baseT v (Finset.mem_union_left _ hv_in_LZ))).symm
                have hbm := hblk_midT 2 (by omega) (by omega) k; rw [← hu_m] at hbm; simp only [hcut1, ↓reduceIte] at hbm; omega
              · by_cases hsm : s.1 ≤ h - 2
                · obtain ⟨k1, k2, hpeq⟩ := hcls.2.2.1 ⟨by omega, hsm⟩
                  have hv1 : v ∈ ({freshVtx baseT s.1 k1.1, freshVtx baseT (s.1 + 1) k2.1} : Finset ℕ) := hpeq ▸ hve
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                  rcases hv1 with h1 | h2
                  · exact Nat.not_lt.mpr (freshVtx_ge baseT s.1 k1.1) (by rw [← h1]; exact hlt_baseT v (Finset.mem_union_left _ hv_in_LZ))
                  · exact Nat.not_lt.mpr (freshVtx_ge baseT (s.1 + 1) k2.1) (by rw [← h2]; exact hlt_baseT v (Finset.mem_union_left _ hv_in_LZ))
                · by_cases hsh1 : s.1 = h - 1
                  · obtain ⟨a, ha, k, _, hpeq⟩ := hcls.2.2.2.1 hsh1
                    have hv1 : v ∈ ({a, freshVtx baseT (h - 1) k.1} : Finset ℕ) := hpeq ▸ hve
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                    rcases hv1 with h1 | h2
                    · exact Nat.not_lt.mpr (hVF_ge a ha) (h1 ▸ hlt_baseF v hv_in_LZ)
                    · exact Nat.not_lt.mpr (freshVtx_ge baseT (h - 1) k.1) (by rw [← h2]; exact hlt_baseT v (Finset.mem_union_left _ hv_in_LZ))
                  · have hsh : s.1 = h := by
                      by_contra hne
                      have h1 : s.1 ≤ h - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2) hne)
                      exact hsm (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne h1 hsh1))
                    have hvF' : v ∈ V_F := by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
                      rcases hve with h1 | h2; exact h1 ▸ (hcls.2.2.2.2 hsh).1; exact h2 ▸ (hcls.2.2.2.2 hsh).2
                    exact Nat.not_lt.mpr (hVF_ge v hvF') (hlt_baseF v hv_in_LZ)
          · exfalso
            rcases Finset.mem_biUnion.mp hP with ⟨s, _, hs⟩; rcases Finset.mem_biUnion.mp hs with ⟨i, _, heP⟩
            obtain ⟨_, j, _, hpeq⟩ := hpriv_cls s i e heP
            have hv_in_LZ : v ∈ V_L ∪ V_Z := Finset.mem_union_right _ (Finset.mem_insert_of_mem hvZm)
            have hu_m : u = privV s i j := by
              have h1 : privV s i j ∈ ({u, v} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1
              exact (h1.resolve_right fun h => Nat.not_lt.mpr (freshVtx_ge baseT _ _)
                (h ▸ hlt_baseT v (Finset.mem_union_left _ hv_in_LZ))).symm
            have hbp := hblk_priv s i j; rw [← hu_m] at hbp; omega
        -- Every `v ∈ V_Z_mid` has degree `≤ 2` in `E_Z`:
        rcases Finset.mem_union.mp hvZm with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨r, _, hr⟩; rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
            refine hcheck_in_pair (oddU r) (oddW r) fun e heR hve hback => ?_
            have heZ := hnot_tour_or_priv e heR hve hback
            rcases Finset.mem_biUnion.mp heZ with ⟨K, hKB, heK⟩
            simp only [B_Z, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hKB
            rcases hKB with (⟨r', rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
            · obtain ⟨x, hx, k', rfl⟩ := (hEZ_edge_cls e).1 r' heK
              simp only [Finset.mem_insert, Finset.mem_singleton] at hve
              rcases hve with hA | hB
              · exact absurd (hA ▸ hlt_baseZ x hx) (Nat.not_lt.mpr (freshVtx_ge baseZ 0 _))
              · have hr' : r = r' := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj hB).2).1
                have hk' : k = k' := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj hB).2).2
                subst hr'; subst hk'
                rcases Finset.mem_union.mp heK with hU | hW
                · rcases Finset.mem_image.mp hU with ⟨m, _, hEq⟩
                  have hxEq : x = oddU r := by
                    have h1' : oddU r ∈ ({x, midOdd r k} : Finset ℕ) := by rw [← hEq]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
                    exact (h1'.resolve_right fun h => Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (h ▸ hlt_baseZ _ (hodd_mem r).1)).symm
                  exact Or.inl (by rw [hxEq])
                · rcases Finset.mem_image.mp hW with ⟨m, _, hEq⟩
                  have hxEq : x = oddW r := by
                    have h1' : oddW r ∈ ({x, midOdd r k} : Finset ℕ) := by rw [← hEq]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h1'
                    exact (h1'.resolve_right fun h => Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (h ▸ hlt_baseZ _ (hodd_mem r).2)).symm
                  exact Or.inr (by rw [hxEq])
            · exfalso; obtain ⟨x, hx, k', rfl⟩ := (hEZ_edge_cls e).2.1 w hw heK
              simp only [Finset.mem_insert, Finset.mem_singleton] at hve
              rcases hve with hA | hB
              · rcases hx with rfl | rfl
                · exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hA ▸ hlt_baseZ _ hw)
                · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) hA
              · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 2) hB
            · exfalso; obtain ⟨x, hx, k', rfl⟩ := (hEZ_edge_cls e).2.2 w hw heK
              simp only [Finset.mem_insert, Finset.mem_singleton] at hve
              rcases hve with hA | hB
              · rcases hx with rfl | rfl
                · exact Nat.not_lt.mpr (freshVtx_ge baseZ 0 _) (hA ▸ hlt_baseZ _ hw)
                · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 1) hA
              · exact freshVtx_ne_of_tag (by decide : (0 : ℕ) ≠ 3) hB
          · rcases Finset.mem_biUnion.mp h2 with ⟨w, hw, hw2⟩; rcases Finset.mem_image.mp hw2 with ⟨k, _, rfl⟩
            refine hcheck_in_pair w c₀ fun e heR hve hback => ?_
            have heZ := hnot_tour_or_priv e heR hve hback
            rcases Finset.mem_biUnion.mp heZ with ⟨K, hKB, heK⟩
            simp only [B_Z, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hKB
            rcases hKB with (⟨r', rfl⟩ | ⟨w', hw', rfl⟩) | ⟨w', hw', rfl⟩
            · exfalso; obtain ⟨x, hx, k', rfl⟩ := (hEZ_edge_cls e).1 r' heK
              simp only [Finset.mem_insert, Finset.mem_singleton] at hve
              rcases hve with hA | hB
              · exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (hA ▸ hlt_baseZ x hx)
              · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 0) hB
            · obtain ⟨x, hx, k', rfl⟩ := (hEZ_edge_cls e).2.1 w' hw' heK
              simp only [Finset.mem_insert, Finset.mem_singleton] at hve
              rcases hve with hA | hB
              · exfalso; rcases hx with rfl | rfl
                · exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (hA ▸ hlt_baseZ _ hw')
                · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) hA
              · have hwEq : w = w' := (Nat.pair_eq_pair.mp (freshVtx_inj hB).2).1
                have hkEq : k = k' := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj hB).2).2
                subst hwEq; subst hkEq
                rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
            · exfalso; obtain ⟨x, hx, k', rfl⟩ := (hEZ_edge_cls e).2.2 w' hw' heK
              simp only [Finset.mem_insert, Finset.mem_singleton] at hve
              rcases hve with hA | hB
              · rcases hx with rfl | rfl
                · exact Nat.not_lt.mpr (freshVtx_ge baseZ 2 _) (hA ▸ hlt_baseZ _ hw')
                · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 1) hA
              · exact freshVtx_ne_of_tag (by decide : (2 : ℕ) ≠ 3) hB
        · rcases Finset.mem_biUnion.mp h3 with ⟨w, hw, hw3⟩; rcases Finset.mem_image.mp hw3 with ⟨k, _, rfl⟩
          refine hcheck_in_pair w c₀ fun e heR hve hback => ?_
          have heZ := hnot_tour_or_priv e heR hve hback
          rcases Finset.mem_biUnion.mp heZ with ⟨K, hKB, heK⟩
          simp only [B_Z, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hKB
          rcases hKB with (⟨r', rfl⟩ | ⟨w', hw', rfl⟩) | ⟨w', hw', rfl⟩
          · exfalso; obtain ⟨x, hx, k', rfl⟩ := (hEZ_edge_cls e).1 r' heK
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with hA | hB
            · exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (hA ▸ hlt_baseZ x hx)
            · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 0) hB
          · exfalso; obtain ⟨x, hx, k', rfl⟩ := (hEZ_edge_cls e).2.1 w' hw' heK
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with hA | hB
            · rcases hx with rfl | rfl
              · exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (hA ▸ hlt_baseZ _ hw')
              · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) hA
            · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 2) hB
          · obtain ⟨x, hx, k', rfl⟩ := (hEZ_edge_cls e).2.2 w' hw' heK
            simp only [Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with hA | hB
            · exfalso; rcases hx with rfl | rfl
              · exact Nat.not_lt.mpr (freshVtx_ge baseZ 3 _) (hA ▸ hlt_baseZ _ hw')
              · exact freshVtx_ne_of_tag (by decide : (3 : ℕ) ≠ 1) hA
            · have hwEq : w = w' := (Nat.pair_eq_pair.mp (freshVtx_inj hB).2).1
              have hkEq : k = k' := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj hB).2).2
              subst hwEq; subst hkEq
              rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
    · -- Class 3 & 4: `v ∈ V_F = V_F_hub ∪ V_F_mid`:
      have hVF_not_EZ : ∀ e ∈ E_Z, v ∉ e := fun e heZ hve =>
        Nat.not_lt.mpr (hVF_ge v hvF) (hlt_baseF v (hEZ_verts (mem_vertsOf_iff.mpr ⟨e, heZ, hve⟩)))
      rcases Finset.mem_union.mp hvF with hvFh | hvFm
      · -- Class 3: `v ∈ V_F_hub` (`blk v = 3`): ZERO backward edges! (All edges go to `V_F_mid` (`blk 4`), `V_midT (h-1)` (`blk ≥ 5`), or `V_priv`!)
        suffices hemp : E_rest.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u = v ∨ rk u < rk v) = ∅ by rw [hemp]; simp
        rw [Finset.filter_eq_empty_iff]; intro e heR ⟨hve, hback⟩
        obtain ⟨u, _, hEq, hblk_le⟩ := hother_of e heR hve hback
        rw [hblk_Fhub v hvFh] at hblk_le
        rcases Finset.mem_union.mp (hrest_sub heR) with hZT | hP
        · rcases Finset.mem_union.mp hZT with hZ | hT
          · exact hVF_not_EZ e hZ hve
          · rcases Finset.mem_biUnion.mp hT with ⟨s, hs, heS⟩
            have hspos : 0 < s.1 := (Finset.mem_filter.mp hs).2
            rcases Finset.mem_image.mp heS with ⟨i, _, rfl⟩
            have hcls := hT_cls_edge s i
            by_cases hs1 : s.1 = 1
            · obtain ⟨a, ha, k, _, hpeq⟩ := hcls.2.1 hs1
              have hv1 : v ∈ ({a, freshVtx baseT 2 k.1} : Finset ℕ) := hpeq ▸ hve
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
              rcases hv1 with h1 | h2
              · exact Nat.not_lt.mpr (hVF_ge v (Finset.mem_union_left _ hvFh)) (h1 ▸ hlt_baseF a ha)
              · exact Nat.not_lt.mpr (freshVtx_ge baseT 2 k.1) (h2 ▸ hlt_baseT v (Finset.mem_union_right _ (Finset.mem_union_left _ hvFh)))
            · by_cases hsm : s.1 ≤ h - 2
              · obtain ⟨k1, k2, hpeq⟩ := hcls.2.2.1 ⟨by omega, hsm⟩
                have hv1 : v ∈ ({freshVtx baseT s.1 k1.1, freshVtx baseT (s.1 + 1) k2.1} : Finset ℕ) := hpeq ▸ hve
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                rcases hv1 with h1 | h2
                · exact Nat.not_lt.mpr (freshVtx_ge baseT s.1 k1.1) (by rw [← h1]; exact hlt_baseT v (Finset.mem_union_right _ (Finset.mem_union_left _ hvFh)))
                · exact Nat.not_lt.mpr (freshVtx_ge baseT (s.1 + 1) k2.1) (by rw [← h2]; exact hlt_baseT v (Finset.mem_union_right _ (Finset.mem_union_left _ hvFh)))
              · by_cases hsh1 : s.1 = h - 1
                · obtain ⟨_, _, k, _, hpeq⟩ := hcls.2.2.2.1 hsh1
                  have hu_m : u = freshVtx baseT (h - 1) k.1 := by
                    have h1 : freshVtx baseT (h - 1) k.1 ∈ ({u, v} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                    exact (h1.resolve_right fun h' => Nat.not_lt.mpr (freshVtx_ge baseT (h - 1) k.1)
                      (by rw [h']; exact hlt_baseT v (Finset.mem_union_right _ (Finset.mem_union_left _ hvFh)))).symm
                  have hbm := hblk_midT (h - 1) (by omega) (by omega) k; rw [← hu_m] at hbm; split_ifs at hbm <;> omega
                · have hsh : s.1 = h := by
                    by_contra hne
                    have h1 : s.1 ≤ h - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2) hne)
                    exact hsm (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne h1 hsh1))
                  have heF : ({T s i, T s (finNext i)} : Finset ℕ) ∈ E_F := by
                    have hsEq : s = ⟨h, by omega⟩ := Fin.ext hsh; rw [← hETh, ← hsEq]; exact heS
                  rcases Finset.mem_biUnion.mp heF with ⟨K, hKB, heK⟩; rcases Finset.mem_image.mp hKB with ⟨r, _, rfl⟩
                  obtain ⟨_, _, k, hpeq⟩ := hKF_edge_cls r _ heK
                  have hu_m : u = midF r k := by
                    have h1 : midF r k ∈ ({u, v} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                    rcases Finset.mem_image.mp hvFh with ⟨r0, _, rfl⟩
                    exact (h1.resolve_right (freshVtx_ne_of_tag (by decide : (1 : ℕ) ≠ 0))).symm
                  have hbm := hblk_Fmid u (hu_m ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
                  omega
        · rcases Finset.mem_biUnion.mp hP with ⟨s, _, hs⟩; rcases Finset.mem_biUnion.mp hs with ⟨i, _, heP⟩
          obtain ⟨_, j, _, hpeq⟩ := hpriv_cls s i e heP
          have hu_m : u = privV s i j := by
            have h1 : privV s i j ∈ ({u, v} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            exact (h1.resolve_right fun h' => Nat.not_lt.mpr (freshVtx_ge baseT _ _)
              (h' ▸ hlt_baseT v (Finset.mem_union_right _ (Finset.mem_union_left _ hvFh)))).symm
          have hbp := hblk_priv s i j; rw [← hu_m] at hbp; omega
      · -- Class 4: `v ∈ V_F_mid` (`blk v = 4`): only its 2 edges in `E_F` can be backward!
        rcases Finset.mem_biUnion.mp hvFm with ⟨r, _, hr⟩; rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
        refine hcheck_in_pair (hubF r) (hubF (finNext r)) fun e heR hve hback => ?_
        obtain ⟨u, _, hEq, hblk_le⟩ := hother_of e heR hve hback
        rw [hblk_Fmid _ hvFm] at hblk_le
        rcases Finset.mem_union.mp (hrest_sub heR) with hZT | hP
        · rcases Finset.mem_union.mp hZT with hZ | hT
          · exact absurd hve (hVF_not_EZ e hZ)
          · rcases Finset.mem_biUnion.mp hT with ⟨s, hs, heS⟩
            have hspos : 0 < s.1 := (Finset.mem_filter.mp hs).2
            rcases Finset.mem_image.mp heS with ⟨i, _, rfl⟩
            have hcls := hT_cls_edge s i
            by_cases hs1 : s.1 = 1
            · exfalso; obtain ⟨a, ha, k', _, hpeq⟩ := hcls.2.1 hs1
              have hv1 : midF r k ∈ ({a, freshVtx baseT 2 k'.1} : Finset ℕ) := hpeq ▸ hve
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
              rcases hv1 with h1 | h2
              · exact Nat.not_lt.mpr (hVF_ge _ (Finset.mem_union_right _ hvFm)) (h1 ▸ hlt_baseF a ha)
              · exact Nat.not_lt.mpr (freshVtx_ge baseT 2 k'.1) (h2 ▸ hlt_baseT _ (Finset.mem_union_right _ (Finset.mem_union_right _ hvFm)))
            · by_cases hsm : s.1 ≤ h - 2
              · exfalso; obtain ⟨k1, k2, hpeq⟩ := hcls.2.2.1 ⟨by omega, hsm⟩
                have hv1 : midF r k ∈ ({freshVtx baseT s.1 k1.1, freshVtx baseT (s.1 + 1) k2.1} : Finset ℕ) := hpeq ▸ hve
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                rcases hv1 with h1 | h2
                · exact Nat.not_lt.mpr (freshVtx_ge baseT s.1 k1.1) (by rw [← h1]; exact hlt_baseT _ (Finset.mem_union_right _ (Finset.mem_union_right _ hvFm)))
                · exact Nat.not_lt.mpr (freshVtx_ge baseT (s.1 + 1) k2.1) (by rw [← h2]; exact hlt_baseT _ (Finset.mem_union_right _ (Finset.mem_union_right _ hvFm)))
              · by_cases hsh1 : s.1 = h - 1
                · exfalso; obtain ⟨_, _, k', _, hpeq⟩ := hcls.2.2.2.1 hsh1
                  have hu_m : u = freshVtx baseT (h - 1) k'.1 := by
                    have h1 : freshVtx baseT (h - 1) k'.1 ∈ ({u, midF r k} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                    exact (h1.resolve_right fun h' => Nat.not_lt.mpr (freshVtx_ge baseT (h - 1) k'.1)
                      (by rw [h']; exact hlt_baseT _ (Finset.mem_union_right _ (Finset.mem_union_right _ hvFm)))).symm
                  have hbm := hblk_midT (h - 1) (by omega) (by omega) k'; rw [← hu_m] at hbm; split_ifs at hbm <;> omega
                · have hsh : s.1 = h := by
                    by_contra hne
                    have h1 : s.1 ≤ h - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2) hne)
                    exact hsm (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne h1 hsh1))
                  have heF : ({T s i, T s (finNext i)} : Finset ℕ) ∈ E_F := by
                    have hsEq : s = ⟨h, by omega⟩ := Fin.ext hsh; rw [← hETh, ← hsEq]; exact heS
                  rcases Finset.mem_biUnion.mp heF with ⟨K, hKB, heK⟩; rcases Finset.mem_image.mp hKB with ⟨r', _, rfl⟩
                  obtain ⟨x, hx, k', hpeq⟩ := hKF_edge_cls r' _ heK
                  rw [hpeq] at hve ⊢
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hve
                  rcases hve with h1 | h2
                  · exfalso; rcases hx with rfl | rfl <;> exact freshVtx_ne_of_tag (by decide : (1 : ℕ) ≠ 0) h1
                  · have hrEq : r = r' := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h2).2).1
                    have hkEq : k = k' := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h2).2).2
                    subst hrEq; subst hkEq
                    rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
        · exfalso; rcases Finset.mem_biUnion.mp hP with ⟨s, _, hs⟩; rcases Finset.mem_biUnion.mp hs with ⟨i, _, heP⟩
          obtain ⟨_, j, _, hpeq⟩ := hpriv_cls s i e heP
          have hu_m : u = privV s i j := by
            have h1 : privV s i j ∈ ({u, midF r k} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            exact (h1.resolve_right fun h' => Nat.not_lt.mpr (freshVtx_ge baseT _ _)
              (h' ▸ hlt_baseT _ (Finset.mem_union_right _ (Finset.mem_union_right _ hvFm)))).symm
          have hbp := hblk_priv s i j; rw [← hu_m] at hbp; omega
    · -- Class 5: `v ∈ V_freshT`, so `v = freshVtx baseT c i.1` (`2 ≤ c < h`)!
      -- If `c ≤ cut`, ONLY its 2 edges in `ET (c - 1)` go to a smaller block (`ET c` goes to `c + 1` which is larger, or is DELETED when `c = cut`!).
      -- If `cut < c`, ONLY its 2 edges in `ET c` go to a smaller block (`ET (c - 1)` goes to `c - 1` which is larger, or is DELETED when `c = cut + 1`!).
      rcases Finset.mem_biUnion.mp hvFT with ⟨c, hc_rng, hvc⟩
      have hc_lt : c < h := Finset.mem_range.mp hc_rng
      have hc_ge2 : 2 ≤ c := by by_contra hlt; rw [ite_eq_right_iff.mpr (fun h' => absurd h' hlt)] at hvc; exact Finset.notMem_empty _ hvc
      rw [ite_eq_left_iff.mpr (fun h' => absurd hc_ge2 h')] at hvc
      rcases Finset.mem_image.mp hvc with ⟨i, _, rfl⟩
      let sBack : Fin (h + 1) := if c ≤ cut then ⟨c - 1, by omega⟩ else ⟨c, by omega⟩
      -- Every backward edge of `E_rest` at `freshVtx baseT c i.1` MUST lie in `ET sBack`, and in fact is `{T sBack (finPrev i), v}` or `{T sBack (finNext i), v}`!
      refine hcheck_in_pair (T sBack (finPrev i)) (T sBack (finNext i)) fun e heR hve hback => ?_
      obtain ⟨u, _, hEq, hblk_le⟩ := hother_of e heR hve hback
      have hbv := hblk_midT c hc_ge2 hc_lt i
      rw [hbv] at hblk_le
      have hnot_old : ∀ w ∈ V_L ∪ V_Z ∪ V_F, freshVtx baseT c i.1 ≠ w := fun w hw h =>
        Nat.not_lt.mpr (freshVtx_ge baseT c i.1) (h ▸ hlt_baseT w hw)
      rcases Finset.mem_union.mp (hrest_sub heR) with hZT | hP
      · rcases Finset.mem_union.mp hZT with hZ | hT
        · exfalso; exact hnot_old _ (Finset.mem_union_left _ (hEZ_verts (mem_vertsOf_iff.mpr ⟨e, hZ, hve⟩))) rfl
        · rcases Finset.mem_biUnion.mp hT with ⟨s, hs, heS⟩
          have hspos : 0 < s.1 := (Finset.mem_filter.mp hs).2
          have hs_ne_cut : s.1 ≠ cut := fun hEqCut => by
            have hsEq : s = ⟨cut, by omega⟩ := Fin.ext hEqCut
            exact (Finset.mem_sdiff.mp heR).2 (hsEq ▸ heS)
          -- Show `s = sBack`!
          have hs_eq : s = sBack := by
            rcases Finset.mem_image.mp heS with ⟨k, _, rfl⟩
            have hcls := hT_cls_edge s k
            by_cases hs1 : s.1 = 1
            · obtain ⟨a, ha, k', _, hpeq⟩ := hcls.2.1 hs1
              have hv1 : freshVtx baseT c i.1 ∈ ({a, freshVtx baseT 2 k'.1} : Finset ℕ) := hpeq ▸ hve
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
              rcases hv1 with h1 | h2
              · exact absurd h1 (hnot_old a (Finset.mem_union_left _ ha))
              · have hc2 : c = 2 := (freshVtx_inj h2).1
                apply Fin.ext; dsimp only [sBack]; rw [ite_eq_left_iff.mpr (by omega)]; dsimp only; omega
            · by_cases hsm : s.1 ≤ h - 2
              · obtain ⟨k1, k2, hpeq⟩ := hcls.2.2.1 ⟨by omega, hsm⟩
                have hv1 : freshVtx baseT c i.1 ∈ ({freshVtx baseT s.1 k1.1, freshVtx baseT (s.1 + 1) k2.1} : Finset ℕ) := hpeq ▸ hve
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                rcases hv1 with h1 | h2
                · -- `c = s.1`, so the OTHER endpoint `u` is `freshVtx baseT (s.1 + 1) k2.1`!
                  have hcs : c = s.1 := (freshVtx_inj h1).1
                  have hu_eq : u = freshVtx baseT (s.1 + 1) k2.1 := by
                    have hmem : freshVtx baseT (s.1 + 1) k2.1 ∈ ({u, freshVtx baseT c i.1} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                    exact (hmem.resolve_right (freshVtx_ne_of_tag (by linarith))).symm
                  have hbu := hblk_midT (s.1 + 1) (by linarith) (Nat.lt_of_le_of_lt (Nat.add_le_add_right hsm 1) (by dsimp [h]; omega)) k2; rw [← hu_eq] at hbu
                  apply Fin.ext; dsimp only [sBack]
                  split_ifs at hblk_le hbu ⊢ <;> (dsimp only; omega)
                · -- `c = s.1 + 1`, so the OTHER endpoint `u` is `freshVtx baseT s.1 k1.1`!
                  have hcs : c = s.1 + 1 := (freshVtx_inj h2).1
                  have hu_eq : u = freshVtx baseT s.1 k1.1 := by
                    have hmem : freshVtx baseT s.1 k1.1 ∈ ({u, freshVtx baseT c i.1} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                    exact (hmem.resolve_right (freshVtx_ne_of_tag (by linarith))).symm
                  have hbu := hblk_midT s.1 (by omega) (Nat.lt_of_le_of_lt hsm (by dsimp [h]; omega)) k1; rw [← hu_eq] at hbu
                  apply Fin.ext; dsimp only [sBack]
                  by_cases hcc : c ≤ cut
                  · simp only [hcc, ↓reduceIte]; exact Nat.eq_sub_of_add_eq hcs.symm
                  · exfalso
                    have hns : ¬ s.1 ≤ cut := fun hle => hcc (by
                      have hlt : s.1 < cut := Nat.lt_of_le_of_ne hle hs_ne_cut
                      linarith)
                    simp only [hcc, hns, ↓reduceIte] at hblk_le hbu
                    have hsub_lt : h - c < h - s.1 := by
                      have : s.1 + 1 ≤ h := by have := hc_lt; linarith
                      rw [hcs]; exact Nat.sub_lt_sub_left (by linarith) (Nat.lt_succ_self s.1)
                    linarith
              · by_cases hsh1 : s.1 = h - 1
                · obtain ⟨a, ha, k', _, hpeq⟩ := hcls.2.2.2.1 hsh1
                  have hv1 : freshVtx baseT c i.1 ∈ ({a, freshVtx baseT (h - 1) k'.1} : Finset ℕ) := hpeq ▸ hve
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                  rcases hv1 with h1 | h2
                  · exact absurd h1 (hnot_old a (Finset.mem_union_right _ ha))
                  · have hch1 : c = h - 1 := (freshVtx_inj h2).1
                    apply Fin.ext; dsimp only [sBack]; rw [ite_eq_right_iff.mpr (by omega)]; dsimp only; omega
                · exfalso; have hsh : s.1 = h := by
                    by_contra hne
                    have h1 : s.1 ≤ h - 1 := Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2) hne)
                    exact hsm (Nat.le_sub_one_of_lt (Nat.lt_of_le_of_ne h1 hsh1))
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hve
                  rcases hve with h1 | h2
                  · exact hnot_old _ (Finset.mem_union_right _ (hcls.2.2.2.2 hsh).1) h1
                  · exact hnot_old _ (Finset.mem_union_right _ (hcls.2.2.2.2 hsh).2) h2
          -- Now `e ∈ ET sBack` and `freshVtx baseT c i.1 ∈ e` ⇒ `e` is `{T sBack (finPrev i), v}` or `{T sBack (finNext i), v}`!
          rw [hs_eq] at heS
          rcases Finset.mem_image.mp heS with ⟨k, _, rfl⟩
          -- Show `T sBack k = freshVtx baseT c i.1 → k = i` and `T sBack (finNext k) = freshVtx baseT c i.1 → finNext k = i`:
          have hT_at_c : ∀ m : Fin M, T sBack m = freshVtx baseT c i.1 → m = i := fun m hm => by
            dsimp only [T] at hm
            split_ifs at hm
            · exact absurd hm.symm (hnot_old _ (Finset.mem_union_left _ (hX0_mem m)))
            · exact Fin.ext (freshVtx_inj hm).2
            · exact absurd hm.symm (hnot_old _ (Finset.mem_union_right _ (hYF_mem m)))
            · exact absurd hm.symm (hnot_old _ (Finset.mem_union_left _ (hX0_mem m)))
            · exact Fin.ext (freshVtx_inj hm).2
            · exact absurd hm.symm (hnot_old _ (Finset.mem_union_right _ (hYF_mem m)))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with h1 | h2
          · have hki : k = i := hT_at_c k h1.symm
            subst hki; right; rw [← h1, Finset.pair_comm]
          · have hki : finNext k = i := hT_at_c (finNext k) h2.symm
            have hk_prev : k = finPrev i := by rw [← hki, finPrev_finNext (by omega)]
            subst hk_prev; left; rw [← h2]
      · exfalso; rcases Finset.mem_biUnion.mp hP with ⟨s, _, hs⟩; rcases Finset.mem_biUnion.mp hs with ⟨i', _, heP⟩
        obtain ⟨_, j, _, hpeq⟩ := hpriv_cls s i' e heP
        have hu_m : u = privV s i' j := by
          have h1 : privV s i' j ∈ ({u, freshVtx baseT c i.1} : Finset ℕ) := hEq ▸ (hpeq ▸ by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          exact (h1.resolve_right (freshVtx_ne_of_tag (by omega))).symm
        have hbp := hblk_priv s i' j; rw [← hu_m] at hbp; split_ifs at hblk_le <;> omega
    · -- Class 6: `v ∈ V_priv`, so `v = privV s i j`: ONLY its 2 edges in `privE s i` exist in ALL of `E_A`!
      rcases Finset.mem_biUnion.mp hvP with ⟨s, _, hs⟩
      rcases Finset.mem_biUnion.mp hs with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      refine hcheck_in_pair (T s.castSucc (finPrev i)) (T s.castSucc (finNext i)) fun e heR hve _ => ?_
      rcases Finset.mem_union.mp (hrest_sub heR) with hZT | hP
      · exfalso; rcases Finset.mem_union.mp hZT with hZ | hT
        · exact Nat.not_lt.mpr (freshVtx_ge baseT _ _)
            (hlt_baseT _ (Finset.mem_union_left _ (hEZ_verts (mem_vertsOf_iff.mpr ⟨e, hZ, hve⟩))))
        · rcases Finset.mem_biUnion.mp hT with ⟨s', _, heS⟩
          rcases Finset.mem_image.mp heS with ⟨k, _, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          exact hve.elim (fun h => hT_ne_priv _ _ _ _ _ h.symm) (fun h => hT_ne_priv _ _ _ _ _ h.symm)
      · rcases Finset.mem_biUnion.mp hP with ⟨s', _, hs'⟩
        rcases Finset.mem_biUnion.mp hs' with ⟨i', _, heP⟩
        obtain ⟨x, j', hx, rfl⟩ := hpriv_cls s' i' e heP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with h1 | h2
        · exfalso; rcases hx with rfl | rfl <;> exact hT_ne_priv _ _ _ _ _ h1.symm
        · obtain ⟨htg, hidx⟩ := freshVtx_inj h2
          have hsEq : s = s' := Fin.ext (by omega)
          have hiEq : i = i' := Fin.ext (Nat.pair_eq_pair.mp hidx).1
          have hjEq : j = j' := Fin.ext (Nat.pair_eq_pair.mp hidx).2
          subst hsEq; subst hiEq; subst hjEq
          rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
  -- Helper: for any `cut` (`2 ≤ cut ≤ h - 2`), every edge of `ET ⟨cut, _⟩` lies on `V_cut := V_midT cut ∪ V_midT (cut + 1)`,
  -- and any subgraph `F ⊆ ET ⟨cut, _⟩` has `F.card ≤ (vertsOf F).card` (since `ET ⟨cut, _⟩` is 2-regular / injective cycle)!
  have hET_mid_card_le : ∀ (cut : ℕ) (hc1 : 2 ≤ cut) (hc2 : cut ≤ h - 2) (F : Finset (Finset ℕ)),
      F ⊆ ET ⟨cut, by omega⟩ → F.card ≤ (vertsOf F).card ∧ vertsOf F ⊆ V_midT cut ∪ V_midT (cut + 1) := by
    intro cut hc1 hc2 F hF
    have hVsub : vertsOf F ⊆ V_midT cut ∪ V_midT (cut + 1) := by
      intro v hv; rcases mem_vertsOf_iff.mp hv with ⟨e, heF, hve⟩
      rcases Finset.mem_image.mp (hF heF) with ⟨i, _, rfl⟩
      obtain ⟨k1, k2, hEq⟩ := (hT_cls_edge ⟨cut, by omega⟩ i).2.2.1 ⟨hc1, hc2⟩
      rw [hEq] at hve; simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k1))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k2))
    -- Show `F.card ≤ (vertsOf F).card` by mapping each edge `{T s i, T s (finNext i)} ∈ F` to `T s i ∈ vertsOf F` (injective since `T s` is injective for `2 ≤ s ≤ h - 2`!)
    have hT_cut_inj : Function.Injective (T ⟨cut, by omega⟩) := by
      intro i₁ i₂ hEq
      dsimp only [T] at hEq
      by_cases h1 : i₁.1 % 2 = 0 <;> by_cases h2 : i₂.1 % 2 = 0
      · simp only [h1, h2, show (cut + 1) / 2 ≠ 0 by omega, show (cut + 1) / 2 < h_half by omega, ↓reduceIte] at hEq
        exact Fin.ext (freshVtx_inj hEq).2
      · simp only [h1, h2, show (cut + 1) / 2 ≠ 0 by omega, show (cut + 1) / 2 < h_half by omega,
          show cut / 2 ≠ 0 by omega, show cut / 2 < h_half by omega, ↓reduceIte] at hEq
        exact absurd (freshVtx_inj hEq).1 (by omega)
      · simp only [h1, h2, show (cut + 1) / 2 ≠ 0 by omega, show (cut + 1) / 2 < h_half by omega,
          show cut / 2 ≠ 0 by omega, show cut / 2 < h_half by omega, ↓reduceIte] at hEq
        exact absurd (freshVtx_inj hEq).1 (by omega)
      · simp only [h1, h2, show cut / 2 ≠ 0 by omega, show cut / 2 < h_half by omega, ↓reduceIte] at hEq
        exact Fin.ext (freshVtx_inj hEq).2
    let idxSet := Finset.univ.filter (fun i : Fin M => ({T ⟨cut, by omega⟩ i, T ⟨cut, by omega⟩ (finNext i)} : Finset ℕ) ∈ F)
    have hF_img : idxSet.image (fun i : Fin M => ({T ⟨cut, by omega⟩ i, T ⟨cut, by omega⟩ (finNext i)} : Finset ℕ)) = F := by
      ext e; simp only [idxSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun heF => by rcases Finset.mem_image.mp (hF heF) with ⟨i, _, rfl⟩; exact ⟨i, heF, rfl⟩⟩
    have hV_sup : idxSet.image (T ⟨cut, by omega⟩) ⊆ vertsOf F := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      exact mem_vertsOf_iff.mpr ⟨_, (Finset.mem_filter.mp hi).2, by simp⟩
    have hcard_le : F.card ≤ (vertsOf F).card := by
      calc F.card = idxSet.card := by rw [← hF_img, Finset.card_image_of_injective _ (hT_edge_inj _)]
        _ = (idxSet.image (T ⟨cut, by omega⟩)).card := (Finset.card_image_of_injective _ hT_cut_inj).symm
        _ ≤ (vertsOf F).card := Finset.card_le_card hV_sup
    exact ⟨hcard_le, hVsub⟩
  -- Averaging over `cut ∈ {2, ..., h - 2}` (`h - 3 = 2 * h_half - 3` layers!):
  -- For any `H ⊆ E_A`, `∃ cut ∈ [2, h - 2]` with `(h - 3) * (H ∩ ET ⟨cut, _⟩).card ≤ 2 * (vertsOf H \ V_L).card`!
  have havg_cut : ∀ H ⊆ E_A, ∃ (cut : ℕ) (hcut : 2 ≤ cut ∧ cut ≤ h - 2),
      (h - 3) * (H ∩ ET ⟨cut, by omega⟩).card ≤ 2 * (vertsOf H \ V_L).card := by
    intro H _
    let cutSet : Finset (Fin (h - 3)) := Finset.univ
    have hne_c : cutSet.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨cStar, _, hcStar_min⟩ :=
      Finset.exists_min_image cutSet (fun s => (vertsOf H ∩ (V_midT (s.1 + 2) ∪ V_midT (s.1 + 3))).card) hne_c
    have hsum_le : ∑ s : Fin (h - 3), (vertsOf H ∩ (V_midT (s.1 + 2) ∪ V_midT (s.1 + 3))).card ≤
        2 * (vertsOf H \ V_L).card := by
      have hdisj_mid : ∀ a b : ℕ, a ≠ b → Disjoint (V_midT a) (V_midT b) := fun a b hab => by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨i2, _, hEq⟩
        exact freshVtx_ne_of_tag hab hEq.symm
      have hstep1 : ∑ s : Fin (h - 3), (vertsOf H ∩ (V_midT (s.1 + 2) ∪ V_midT (s.1 + 3))).card =
          ∑ s : Fin (h - 3), (vertsOf H ∩ V_midT (s.1 + 2)).card +
          ∑ s : Fin (h - 3), (vertsOf H ∩ V_midT (s.1 + 3)).card := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint
          ((hdisj_mid (s.1 + 2) (s.1 + 3) (by omega)).mono Finset.inter_subset_right Finset.inter_subset_right)]
      have hpart_le : ∀ shift : ℕ, (∀ s : Fin (h - 3), 2 ≤ s.1 + shift) →
          ∑ s : Fin (h - 3), (vertsOf H ∩ V_midT (s.1 + shift)).card ≤ (vertsOf H \ V_L).card := fun shift hsh => by
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun v hv => ?_
          rcases Finset.mem_biUnion.mp hv with ⟨s, _, hvs⟩
          rcases Finset.mem_inter.mp hvs with ⟨hvH, hvM⟩
          refine Finset.mem_sdiff.mpr ⟨hvH, fun hvL => ?_⟩
          rcases Finset.mem_image.mp hvM with ⟨i, _, rfl⟩
          exact Nat.not_lt.mpr (freshVtx_ge baseT _ _)
            (hlt_baseT _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvL)))
        · intro s1 _ s2 _ hne; change Disjoint _ _
          exact (hdisj_mid _ _ (fun hEq => hne (Fin.ext (by omega)))).mono
            Finset.inter_subset_right Finset.inter_subset_right
      rw [hstep1]
      have ha := hpart_le 2 (fun _ => by omega)
      have hb := hpart_le 3 (fun _ => by omega)
      omega
    refine ⟨cStar.1 + 2, ⟨by omega, by omega⟩, ?_⟩
    have hF := hET_mid_card_le (cStar.1 + 2) (by omega) (by omega) (H ∩ ET ⟨cStar.1 + 2, by omega⟩) Finset.inter_subset_right
    have hV_le : (vertsOf (H ∩ ET ⟨cStar.1 + 2, by omega⟩)).card ≤
        (vertsOf H ∩ (V_midT (cStar.1 + 2) ∪ V_midT (cStar.1 + 3))).card :=
      Finset.card_le_card (Finset.subset_inter (vertsOf_subset_of_subset Finset.inter_subset_left) hF.2)
    calc (h - 3) * (H ∩ ET ⟨cStar.1 + 2, by omega⟩).card
        ≤ (h - 3) * (vertsOf H ∩ (V_midT (cStar.1 + 2) ∪ V_midT (cStar.1 + 3))).card :=
          Nat.mul_le_mul_left _ (hF.1.trans hV_le)
      _ = ∑ _s : Fin (h - 3), (vertsOf H ∩ (V_midT (cStar.1 + 2) ∪ V_midT (cStar.1 + 3))).card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ s : Fin (h - 3), (vertsOf H ∩ (V_midT (s.1 + 2) ∪ V_midT (s.1 + 3))).card :=
          Finset.sum_le_sum fun s _ => hcStar_min s (Finset.mem_univ s)
      _ ≤ 2 * (vertsOf H \ V_L).card := hsum_le
  -- Prove `DensLe E_A V_L (2 + 6 / (2 * h_half - 3))`!
  have hDens : DensLe E_A V_L (2 + 6 / ((2 * h_half - 3 : ℕ) : ℝ)) := by
    have hden_pos : (0 : ℝ) < ((2 * h_half - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * h_half - 3)
    constructor
    · intro H hH hUne
      obtain ⟨cut, ⟨hc1, hc2⟩, hcut_le⟩ := havg_cut H hH
      have hrest := (hrest_2deg cut hc1 hc2 (H \ ET ⟨cut, by omega⟩) (Finset.sdiff_subset_sdiff hH Subset.rfl)).1
      have hsplit : H.card = (H \ ET ⟨cut, by omega⟩).card + (H ∩ ET ⟨cut, by omega⟩).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hV_sub : (vertsOf (H \ ET ⟨cut, by omega⟩) \ V_L).card ≤ (vertsOf H \ V_L).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (vertsOf_subset_of_subset Finset.sdiff_subset) Subset.rfl)
      have hnat : (2 * h_half - 3) * H.card ≤ (2 * (2 * h_half - 3) + 6) * (vertsOf H \ V_L).card := by
        dsimp only [h] at hcut_le
        have h1 : (2 * h_half - 3) * (H \ ET ⟨cut, by omega⟩).card ≤ (2 * h_half - 3) * (2 * (vertsOf H \ V_L).card) :=
          Nat.mul_le_mul_left _ (hrest.trans (Nat.mul_le_mul_left 2 hV_sub))
        have h2 : (2 * h_half - 3) * H.card = (2 * h_half - 3) * (H \ ET ⟨cut, by omega⟩).card +
            (2 * h_half - 3) * (H ∩ ET ⟨cut, by omega⟩).card := by rw [hsplit, Nat.mul_add]
        nlinarith
      have hR : ((2 * h_half - 3 : ℕ) : ℝ) * (H.card : ℝ) ≤
          (2 * ((2 * h_half - 3 : ℕ) : ℝ) + 6) * ((vertsOf H \ V_L).card : ℝ) := by exact_mod_cast hnat
      have hu_pos : (0 : ℝ) < ((vertsOf H \ V_L).card : ℝ) := by exact_mod_cast hUne.card_pos
      rw [div_le_iff₀ hu_pos]
      have hEq_r : (2 + 6 / ((2 * h_half - 3 : ℕ) : ℝ)) * ((vertsOf H \ V_L).card : ℝ) =
          ((2 * ((2 * h_half - 3 : ℕ) : ℝ) + 6) * ((vertsOf H \ V_L).card : ℝ)) / ((2 * h_half - 3 : ℕ) : ℝ) := by
        field_simp
      rw [hEq_r, le_div_iff₀ hden_pos]; linarith
    · intro H hH hV3
      obtain ⟨cut, ⟨hc1, hc2⟩, hcut_le⟩ := havg_cut H hH
      have hv_pos : (0 : ℝ) < ((vertsOf H).card : ℝ) - 2 := by
        have : (3 : ℝ) ≤ ((vertsOf H).card : ℝ) := by exact_mod_cast hV3
        linarith
      have hsplit : H.card = (H \ ET ⟨cut, by omega⟩).card + (H ∩ ET ⟨cut, by omega⟩).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        · rw [Finset.disjoint_left]; intro e h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hnat : (2 * h_half - 3) * (H.card - 1) ≤ (2 * (2 * h_half - 3) + 6) * ((vertsOf H).card - 2) := by
        by_cases hRne : (H \ ET ⟨cut, by omega⟩).Nonempty
        · have hrest := (hrest_2deg cut hc1 hc2 (H \ ET ⟨cut, by omega⟩) (Finset.sdiff_subset_sdiff hH Subset.rfl)).2 hRne
          have hV_sub : (vertsOf (H \ ET ⟨cut, by omega⟩)).card ≤ (vertsOf H).card :=
            Finset.card_le_card (vertsOf_subset_of_subset Finset.sdiff_subset)
          have hV_sdiff : (vertsOf H \ V_L).card ≤ (vertsOf H).card := Finset.card_le_card Finset.sdiff_subset
          have h3v : (vertsOf H).card ≤ 3 * ((vertsOf H).card - 2) := by omega
          dsimp only [h] at hcut_le
          have h1 : (H \ ET ⟨cut, by omega⟩).card - 1 ≤ 2 * ((vertsOf H).card - 2) := by omega
          have h2 : H.card - 1 = ((H \ ET ⟨cut, by omega⟩).card - 1) + (H ∩ ET ⟨cut, by omega⟩).card := by
            have := hRne.card_pos; omega
          have h3 : (2 * h_half - 3) * (H.card - 1) = (2 * h_half - 3) * ((H \ ET ⟨cut, by omega⟩).card - 1) +
              (2 * h_half - 3) * (H ∩ ET ⟨cut, by omega⟩).card := by rw [h2, Nat.mul_add]
          nlinarith
        · have hR0 : (H \ ET ⟨cut, by omega⟩).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hRne)
          have hF := (hET_mid_card_le cut hc1 hc2 (H ∩ ET ⟨cut, by omega⟩) Finset.inter_subset_right).1
          have hV_sub : (vertsOf (H ∩ ET ⟨cut, by omega⟩)).card ≤ (vertsOf H).card :=
            Finset.card_le_card (vertsOf_subset_of_subset Finset.inter_subset_left)
          have hle : H.card - 1 ≤ 2 * ((vertsOf H).card - 2) := by omega
          nlinarith
      by_cases hH0 : H.card = 0
      · rw [hH0]; simp only [Nat.cast_zero, zero_sub]
        have hneg : (-1 : ℝ) / (((vertsOf H).card : ℝ) - 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hv_pos.le
        have hpos2 : (0 : ℝ) ≤ 2 + 6 / ((2 * h_half - 3 : ℕ) : ℝ) := by positivity
        linarith
      · have hR : ((2 * h_half - 3 : ℕ) : ℝ) * ((H.card : ℝ) - 1) ≤
            (2 * ((2 * h_half - 3 : ℕ) : ℝ) + 6) * (((vertsOf H).card : ℝ) - 2) := by
          have h1 : ((2 * h_half - 3 : ℕ) : ℝ) * (((H.card - 1 : ℕ) : ℝ)) ≤
              (2 * ((2 * h_half - 3 : ℕ) : ℝ) + 6) * ((((vertsOf H).card - 2 : ℕ) : ℝ)) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : 1 ≤ H.card), Nat.cast_sub (by omega : 2 ≤ (vertsOf H).card)] at h1
          simpa using h1
        rw [div_le_iff₀ hv_pos]
        have hEq_r : (2 + 6 / ((2 * h_half - 3 : ℕ) : ℝ)) * (((vertsOf H).card : ℝ) - 2) =
            ((2 * ((2 * h_half - 3 : ℕ) : ℝ) + 6) * (((vertsOf H).card : ℝ) - 2)) / ((2 * h_half - 3 : ℕ) : ℝ) := by
          field_simp
        rw [hEq_r, le_div_iff₀ hden_pos]; linarith
  refine ⟨E_A, V_A, B₁, B₂, ?_, hEA_verts, hVA_card_le, hAbs, hDens⟩
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))

/-- **Admissibility of `2 + ε` for ALL `K_{2,t}` (`t ≥ 2`, Both Even & Odd):** -/
theorem admissibleK2t_add_eps {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    AdmissibleK2t t (2 + ε) := by
  refine ⟨by linarith, fun C₁ => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / ε)
  let h_half : ℕ := m + 3
  have hh : 3 ≤ h_half := by omega
  have h6_le : (6 : ℝ) / ((2 * h_half - 3 : ℕ) : ℝ) ≤ ε := by
    have hden_pos : (0 : ℝ) < ((2 * h_half - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * h_half - 3)
    have hgt : (6 : ℝ) / ε < ((2 * h_half - 3 : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ ((2 * h_half - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * h_half - 3)
      linarith
    rw [div_le_iff₀ hden_pos]
    have h1 := (div_lt_iff₀ hε).mp hgt
    linarith
  refine ⟨(C₁ + C₁ * C₁ + 1) * (12 * t * h_half * (t + 2) + 20), fun E_L V_L hVL hDiv => ?_⟩
  by_cases hLne : E_L.Nonempty
  · obtain ⟨E_A, V_A, B₁, B₂, hsubA, hvertsA, hcardA, hAbs, hDens⟩ :=
      exists_k2t_absorber_all_t ht hh hDiv hLne
    have hEL_le : E_L.card ≤ V_L.card * V_L.card := by
      have hsub : E_L ⊆ V_L.powersetCard 2 := fun e he =>
        Finset.mem_powersetCard.mpr ⟨fun x hx => hDiv.2.1 (mem_vertsOf_iff.mpr ⟨e, he, hx⟩), hDiv.1 e he⟩
      calc E_L.card ≤ (V_L.powersetCard 2).card := Finset.card_le_card hsub
        _ = V_L.card.choose 2 := Finset.card_powersetCard 2 V_L
        _ ≤ V_L.card * V_L.card := by
          have := Nat.choose_two_right V_L.card
          rw [this]; exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have hcard_le : V_A.card ≤ (C₁ + C₁ * C₁ + 1) * (12 * t * h_half * (t + 2) + 20) := by
      have h1 : V_L.card + E_L.card + 1 ≤ C₁ + C₁ * C₁ + 1 := by nlinarith
      exact hcardA.trans (Nat.mul_le_mul_right _ h1)
    refine ⟨E_A, V_A, B₁, B₂, hsubA, hvertsA, hcard_le, hAbs, ?_, ?_⟩
    · intro H hH hUne; exact (hDens.1 H hH hUne).trans (by linarith)
    · intro H hH hV3; exact (hDens.2 H hH hV3).trans (by linarith)
  · -- Empty leave `E_L = ∅`: trivial empty absorber `E_A = ∅`, `V_A = V_L`, `B₁ = B₂ = ∅`!
    have hEL0 : E_L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLne
    subst hEL0
    refine ⟨∅, V_L, ∅, ∅, Subset.rfl, by simp [vertsOf],
      by have hpos : 1 ≤ 12 * t * h_half * (t + 2) + 20 := by omega
         have h1 : V_L.card ≤ C₁ + C₁ * C₁ + 1 := by omega
         exact h1.trans (Nat.le_mul_of_pos_right _ hpos),
      ⟨hDiv.1, by simp [IsSimpleEdgeSet], by simp [vertsOf], by simp, Finset.disjoint_empty_left _,
       ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩⟩, ?_, ?_⟩
    · intro H hH hUne; rw [Finset.subset_empty.mp hH] at hUne; simp [vertsOf] at hUne
    · intro H hH hV3; rw [Finset.subset_empty.mp hH] at hV3; simp [vertsOf] at hV3

/-- Upper bound `d_abs(K_{2,t}) ≤ 2` for ALL `t ≥ 2` (both even and odd!). -/
theorem dAbsK2t_le_two {t : ℕ} (ht : 2 ≤ t) : dAbsK2t t ≤ 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hmem : 2 + ε ∈ {r : ℝ | AdmissibleK2t t r} := admissibleK2t_add_eps ht hε
  have hbdd : BddBelow {r : ℝ | AdmissibleK2t t r} := ⟨0, fun _ hr => hr.1.le⟩
  exact csInf_le hbdd hmem

/-- **Main Exact Theorem (All `t ≥ 2`):**
For EVERY `t ≥ 2` (both even `K_{2,2j}` AND odd `K_{2,2j+1}`), the exact absorber density
threshold is `d_abs(K_{2,t}) = 2`, with strict non-attainment (`AdmissibleK2t t r → 2 < r`)! -/
theorem dAbsK2t_eq_two {t : ℕ} (ht : 2 ≤ t) : dAbsK2t t = 2 := by
  have hne : {r : ℝ | AdmissibleK2t t r}.Nonempty := ⟨2 + 1, admissibleK2t_add_eps ht (ε := 1) one_pos⟩
  exact le_antisymm (dAbsK2t_le_two ht) (dAbsK2t_ge_two ht hne)

/-- Specialization to all even complete bipartite graphs `K_{2,2j}` (`j ≥ 1`). -/
theorem dAbsK2t_even_eq_two {j : ℕ} (hj : 1 ≤ j) : dAbsK2t (2 * j) = 2 :=
  dAbsK2t_eq_two (by omega)

end AllTUpperBound

end DKPAbsorberBarrier.EvenBipartiteBarrier

end
