module

public import DKPAbsorberBarrier.UpperBoundAllQ
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exact Cycle Absorber Density Barrier `d_abs(C_ℓ) = ℓ / (ℓ - 2)` for All `ℓ ≥ 3`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Establishes the complete exact absorber density barrier for all simple cycles `C_ℓ` (`ℓ ≥ 3`):
1. **Binary Cycle-Space Rank Engine (`cycleSpace_finrank_le`):** Over `ZMod 2`, any nonempty
   connected simple graph `E` satisfies `finrank (ker ∂) + |V(E)| ≤ |E| + 1`.
2. **Sharp Closed `C_ℓ`-Trade Bound (`closed_cycle_trade_sharp_bound`):** Every simple
   edge-connected closed `C_ℓ`-trade `(T₁, T₂)` satisfies `ℓ * |V(E)| ≤ (ℓ - 2) * |E| + 2 * ℓ`.
3. **Direct Active-Absorber Strict Barrier (`cycle_absorber_strict_barrier`):** For every `ℓ ≥ 3`,
   `k ≥ 2`, and `C_{kℓ}` leave `L`, every `C_ℓ`-absorber `(E_A, B₁, B₂)` contains an active
   subgraph `E_H ⊆ E_A` with nonempty `U = V(E_H) \ V(L)` satisfying
   `ℓ * |U| + (k - 1) * ℓ ≤ (ℓ - 2) * |E_H|`, proving strict non-attainment
   `AdmissibleCycle ℓ r → ℓ / (ℓ - 2) < r` for all `ℓ ≥ 3`.
4. **Self-Contained Euler-Tour Existence (`exists_euler_tour_of_connected_even`) & Exact Upper
   Bound (`admissibleCycle_add_eps`, `dAbsCycle_eq_all_l`):**
   - For `ℓ = 3`, directly from `UpperBoundAllQ.admissible_q_add_eps`.
   - For `ℓ ≥ 4`, via two-cycle padding `Z`, Euler tours, the 4-residue transformer chain, and
     averaging over the final transformer, giving `AdmissibleCycle ℓ (ℓ / (ℓ - 2) + ε)` for all
     `ε > 0` with linear-in-`m` size `O_ℓ(m (1 + 1 / ε))`, and hence unconditionally
     `dAbsCycle ℓ = (ℓ : ℝ) / ((ℓ : ℝ) - 2)` for all `ℓ ≥ 3`!
-/

@[expose] public section

namespace DKPAbsorberBarrier.CycleDensityBarrier

open Finset Matrix

/-! ### Part 1: Self-Contained Cycle, Absorber, Trade, and Threshold Definitions -/

section CycleDefs

variable {V : Type*} [DecidableEq V]

/-- Cyclic successor on `Fin ℓ`. -/
def finNext {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Cyclic predecessor on `Fin ℓ`. -/
def finPrev {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.1 + ℓ - 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

/-- Edge set of the simple `ℓ`-cycle traced by an injection `f : Fin ℓ ↪ V`. -/
def cycleEdgesEmb {ℓ : ℕ} (f : Fin ℓ ↪ V) : Finset (Finset V) :=
  (Finset.univ : Finset (Fin ℓ)).image (fun i => ({f i, f (finNext i)} : Finset V))

/-- `C` is the edge set of a simple `ℓ`-cycle (`ℓ ≥ 3`). -/
def IsCycle (ℓ : ℕ) (C : Finset (Finset V)) : Prop :=
  3 ≤ ℓ ∧ ∃ f : Fin ℓ ↪ V, C = cycleEdgesEmb f

/-- `B` is an edge-disjoint `C_ℓ`-decomposition of edge set `E`. -/
def IsCycleDecomp (ℓ : ℕ) (E : Finset (Finset V)) (B : Finset (Finset (Finset V))) : Prop :=
  (∀ C ∈ B, IsCycle ℓ C) ∧
  B.biUnion id = E ∧
  ∀ C₁ ∈ B, ∀ C₂ ∈ B, C₁ ≠ C₂ → Disjoint C₁ C₂

/-- `C_ℓ`-divisibility of a simple leave `(E_L, V_L)`: `ℓ ∣ |E_L|` and every vertex has even degree. -/
def IsCycleDivisible (ℓ : ℕ) (E_L : Finset (Finset V)) (V_L : Finset V) : Prop :=
  IsSimpleEdgeSet E_L ∧
  vertsOf E_L ⊆ V_L ∧
  (ℓ ∣ E_L.card) ∧
  (∀ v ∈ V_L, 2 ∣ degOf E_L v)

/-- `C_ℓ`-absorber `(E_A, B₁, B₂)` for `(E_L, V_L)` with independent root set `V_L`. -/
def IsCycleAbsorber (ℓ : ℕ) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset (Finset V))) : Prop :=
  IsSimpleEdgeSet E_L ∧
  IsSimpleEdgeSet E_A ∧
  vertsOf E_L ⊆ V_L ∧
  (∀ e ∈ E_A, ¬ (e ⊆ V_L)) ∧
  Disjoint E_L E_A ∧
  IsCycleDecomp ℓ E_A B₁ ∧
  IsCycleDecomp ℓ (E_A ∪ E_L) B₂

/-- Simple closed `C_ℓ`-trade: two disjoint nonempty `C_ℓ`-decompositions of the same edge set. -/
def IsClosedCycleTrade (ℓ : ℕ) (T₁ T₂ : Finset (Finset (Finset V))) : Prop :=
  T₁.Nonempty ∧
  Disjoint T₁ T₂ ∧
  ∃ E : Finset (Finset V), IsCycleDecomp ℓ E T₁ ∧ IsCycleDecomp ℓ E T₂

/-- Cycle-edge adjacency in `T₁ ∪ T₂`: two cycles are adjacent when they share an edge. -/
def cycleAdj (T₁ T₂ : Finset (Finset (Finset V))) (C₁ C₂ : Finset (Finset V)) : Prop :=
  C₁ ∈ T₁ ∪ T₂ ∧ C₂ ∈ T₁ ∪ T₂ ∧ ¬ Disjoint C₁ C₂

/-- Edge-connectedness of a `C_ℓ`-trade `(T₁, T₂)`. -/
def IsCycleEdgeConnected (T₁ T₂ : Finset (Finset (Finset V))) : Prop :=
  ∀ C₁ ∈ T₁ ∪ T₂, ∀ C₂ ∈ T₁ ∪ T₂, Relation.ReflTransGen (cycleAdj T₁ T₂) C₁ C₂

end CycleDefs

/-- Admissibility of density `r > 0` for `C_ℓ`-absorbers (natural DKP extension). -/
def AdmissibleCycle (ℓ : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ C₁ : ℕ, ∃ C₂ : ℕ, ∀ (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ),
    V_L.card ≤ C₁ → IsCycleDivisible ℓ E_L V_L →
    ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset (Finset ℕ))),
      V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧ V_A.card ≤ C₂ ∧
      IsCycleAbsorber ℓ E_L E_A V_L B₁ B₂ ∧ DensLe E_A V_L r

/-- The `C_ℓ`-absorber density threshold `d_abs(C_ℓ)`. -/
noncomputable def dAbsCycle (ℓ : ℕ) : ℝ := sInf {r | AdmissibleCycle ℓ r}

/-! ### Part 2: Basic Structural Lemmas for Simple Cycles -/

section CycleLemmas

variable {V : Type*} [DecidableEq V]

lemma finNext_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : finNext i ≠ i := by
  intro h
  have hv : (i.1 + 1) % ℓ = i.1 := congrArg Fin.val h
  by_cases hlast : i.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have : i.1 + 1 = ℓ := by omega
    rw [this, Nat.mod_self] at hv; omega

lemma finNext_finPrev {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : Fin ℓ) : finNext (finPrev i) = i := by
  apply Fin.ext; dsimp [finNext, finPrev]
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
    have : ℓ - 1 + 1 = ℓ := by omega
    rw [this, Nat.mod_self]
  · have hlt : i.1 - 1 < ℓ := by omega
    have h1 : (i.1 + ℓ - 1) % ℓ = i.1 - 1 := by
      have : i.1 + ℓ - 1 = (i.1 - 1) + ℓ := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

lemma finPrev_finNext {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : Fin ℓ) : finPrev (finNext i) = i := by
  apply Fin.ext; dsimp [finNext, finPrev]
  by_cases hlast : i.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlast]
    have : i.1 + 1 + ℓ - 1 = i.1 + ℓ := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have hi : i.1 + 1 = ℓ := by omega
    rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
    omega

lemma finNext_inj {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : Function.Injective (@finNext ℓ) :=
  fun i j h => by have := congrArg finPrev h; rwa [finPrev_finNext hℓ, finPrev_finNext hℓ] at this

lemma finNext_edge_inj {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (f : Fin ℓ ↪ V) :
    Function.Injective (fun i : Fin ℓ => ({f i, f (finNext i)} : Finset V)) := by
  intro i j hij
  dsimp only at hij
  have hi_mem : f i ∈ ({f j, f (finNext j)} : Finset V) := by rw [← hij]; simp
  have hni_mem : f (finNext i) ∈ ({f j, f (finNext j)} : Finset V) := by rw [← hij]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hni_mem
  rcases hi_mem with h1 | h1
  · exact f.injective h1
  · rcases hni_mem with h2 | h2
    · have he1 : i = finNext j := f.injective h1
      have he2 : finNext i = j := f.injective h2
      have h2step : finNext (finNext j) = j := he1 ▸ he2
      exfalso
      have hv : ((j.1 + 1) % ℓ + 1) % ℓ = j.1 := congrArg Fin.val h2step
      by_cases hj1 : j.1 + 2 < ℓ
      · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < ℓ), Nat.mod_eq_of_lt hj1] at hv; omega
      · by_cases hj2 : j.1 + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hj2, show j.1 + 1 + 1 = ℓ by omega, Nat.mod_self] at hv; omega
        · rw [show j.1 + 1 = ℓ by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < ℓ)] at hv; omega
    · exact finNext_inj (by omega) (f.injective h2)

lemma cycleEdgesEmb_simple {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (f : Fin ℓ ↪ V) :
    IsSimpleEdgeSet (cycleEdgesEmb f) := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  exact Finset.card_pair fun h => finNext_ne_self (by omega) i (f.injective h).symm

lemma cycleEdgesEmb_card {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (f : Fin ℓ ↪ V) :
    (cycleEdgesEmb f).card = ℓ := by
  unfold cycleEdgesEmb
  rw [Finset.card_image_of_injective _ (finNext_edge_inj hℓ f), Finset.card_univ, Fintype.card_fin]

lemma cycleEdgesEmb_vertsOf {ℓ : ℕ} (_hℓ : 3 ≤ ℓ) (f : Fin ℓ ↪ V) :
    vertsOf (cycleEdgesEmb f) = Finset.univ.image f := by
  ext v; simp only [mem_vertsOf_iff, cycleEdgesEmb, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨finNext i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨{f i, f (finNext i)}, ⟨i, rfl⟩, by simp⟩

lemma cycleEdgesEmb_degOf {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (f : Fin ℓ ↪ V) (v : V) :
    degOf (cycleEdgesEmb f) v = if v ∈ Finset.univ.image f then 2 else 0 := by
  unfold degOf cycleEdgesEmb
  rw [Finset.filter_image, Finset.card_image_of_injective _ (finNext_edge_inj hℓ f)]
  split_ifs with hv
  · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    have hfilt : (Finset.univ : Finset (Fin ℓ)).filter
        (fun j => f i ∈ ({f j, f (finNext j)} : Finset V)) = {i, finPrev i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f.injective.eq_iff]
      constructor
      · rintro (rfl | h)
        · left; rfl
        · right; rw [← finPrev_finNext (by omega) j, ← h]
      · rintro (rfl | rfl)
        · left; rfl
        · right; exact (finNext_finPrev (by omega) i).symm
    rw [hfilt, Finset.card_pair]
    intro h
    have h1 : finNext i = i := by
      conv_lhs => rw [h]
      exact finNext_finPrev (by omega) i
    exact finNext_ne_self (by omega) i h1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> exact hv (Finset.mem_image_of_mem f (Finset.mem_univ _))

lemma isCycle_simple {ℓ : ℕ} {C : Finset (Finset V)} (hC : IsCycle ℓ C) : IsSimpleEdgeSet C := by
  rcases hC with ⟨hℓ, f, rfl⟩; exact cycleEdgesEmb_simple hℓ f

lemma isCycle_card {ℓ : ℕ} {C : Finset (Finset V)} (hC : IsCycle ℓ C) : C.card = ℓ := by
  rcases hC with ⟨hℓ, f, rfl⟩; exact cycleEdgesEmb_card hℓ f

lemma isCycle_degOf_even {ℓ : ℕ} {C : Finset (Finset V)} (hC : IsCycle ℓ C) (v : V) :
    Even (degOf C v) := by
  rcases hC with ⟨hℓ, f, rfl⟩
  rw [cycleEdgesEmb_degOf hℓ f v]
  split_ifs <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]

lemma isCycle_vertsOf_card {ℓ : ℕ} {C : Finset (Finset V)} (hC : IsCycle ℓ C) :
    (vertsOf C).card = ℓ := by
  rcases hC with ⟨hℓ, f, rfl⟩
  rw [cycleEdgesEmb_vertsOf hℓ f, Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]

lemma isCycle_connected {ℓ : ℕ} {C : Finset (Finset V)} (hC : IsCycle ℓ C) :
    IsGraphConnectedOn C (vertsOf C) := by
  rcases hC with ⟨hℓ, f, rfl⟩
  rw [cycleEdgesEmb_vertsOf hℓ f]
  have hstep : ∀ i : Fin ℓ, edgeAdj (cycleEdgesEmb f) (f i) (f (finNext i)) := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hreach0 : ∀ k : ℕ, (hk : k < ℓ) →
      Relation.ReflTransGen (edgeAdj (cycleEdgesEmb f)) (f ⟨0, by omega⟩) (f ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine Relation.ReflTransGen.tail (ih (by omega)) ?_
      have hnext : finNext ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        apply Fin.ext; dsimp [finNext]; exact Nat.mod_eq_of_lt hk
      rw [← hnext]; exact hstep ⟨k, by omega⟩
  have hsymm : ∀ x y, edgeAdj (cycleEdgesEmb f) x y → edgeAdj (cycleEdgesEmb f) y x :=
    fun x y h => by unfold edgeAdj at *; rwa [Finset.pair_comm]
  intro u hu v hv
  rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
  have hrev : Relation.ReflTransGen (edgeAdj (cycleEdgesEmb f)) (f i) (f ⟨0, by omega⟩) := by
    have h := hreach0 i.1 i.2
    have hgen : ∀ x, Relation.ReflTransGen (edgeAdj (cycleEdgesEmb f)) (f ⟨0, by omega⟩) x →
        Relation.ReflTransGen (edgeAdj (cycleEdgesEmb f)) x (f ⟨0, by omega⟩) := by
      intro x hp; induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hxy ih' => exact Relation.ReflTransGen.head (hsymm _ _ hxy) ih'
    exact hgen (f i) h
  exact hrev.trans (hreach0 j.1 j.2)

/-- A simple cycle has no proper nonempty even-degree subgraph. -/
lemma isCycle_no_proper_nonempty_even_sub {m : ℕ} {L L' : Finset (Finset V)}
    (hL : IsCycle m L) (hsub : L' ⊆ L) (hne : L'.Nonempty) (heven : ∀ v, Even (degOf L' v)) :
    L' = L := by
  rcases hL with ⟨hm, f, rfl⟩
  rcases hne with ⟨e₀, he₀⟩
  rcases Finset.mem_image.mp (hsub he₀) with ⟨i₀, _, rfl⟩
  have hstep : ∀ i : Fin m, ({f i, f (finNext i)} : Finset V) ∈ L' →
      ({f (finNext i), f (finNext (finNext i))} : Finset V) ∈ L' := by
    intro i hi
    set w := f (finNext i)
    -- Only `{f i, w}` and `{w, f (finNext (finNext i))}` in `cycleEdgesEmb f` contain `w`.
    have hfilt_sub : L'.filter (w ∈ ·) ⊆
        {{f i, w}, {w, f (finNext (finNext i))}} := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heL', hwe⟩
      rcases Finset.mem_image.mp (hsub heL') with ⟨j, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
      rcases hwe with h1 | h1
      · rw [Finset.mem_insert, Finset.mem_singleton]; right
        have hji : j = finNext i := (f.injective h1).symm
        rw [hji]
      · rw [Finset.mem_insert, Finset.mem_singleton]; left
        have hji : j = i := finNext_inj (by omega) (f.injective h1).symm
        rw [hji]
    have hne_pair : ({f i, w} : Finset V) ≠ {w, f (finNext (finNext i))} := fun h => by
      have : i = finNext i := finNext_edge_inj hm f h
      exact finNext_ne_self (by omega) i this.symm
    have hcard_le2 : degOf L' w ≤ 2 :=
      (Finset.card_le_card hfilt_sub).trans (by rw [Finset.card_pair hne_pair])
    have hpos : 1 ≤ degOf L' w := Finset.card_pos.mpr ⟨{f i, w}, Finset.mem_filter.mpr ⟨hi, by simp⟩⟩
    obtain ⟨k, hk⟩ := heven w
    have hdeg2 : degOf L' w = 2 := by omega
    have hEq := Finset.eq_of_subset_of_card_le hfilt_sub (by rw [Finset.card_pair hne_pair]; exact hdeg2.ge)
    have hmem : ({w, f (finNext (finNext i))} : Finset V) ∈ L'.filter (w ∈ ·) := by rw [hEq]; simp
    exact (Finset.mem_filter.mp hmem).1
  have hall_k : ∀ k : ℕ, ({f ⟨(i₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩,
      f (finNext ⟨(i₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩)} : Finset V) ∈ L' := by
    intro k; induction k with
    | zero => simpa [Nat.mod_eq_of_lt i₀.2] using he₀
    | succ k ih =>
      have h1 := hstep _ ih
      have hnext_eq : finNext ⟨(i₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ =
          ⟨(i₀.1 + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [finNext]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← add_assoc]
      rwa [hnext_eq] at h1
  apply Finset.Subset.antisymm hsub
  intro e he
  rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
  let k := (j.1 + m - i₀.1) % m
  have hk_eq : ⟨(i₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ = j := by
    apply Fin.ext; dsimp only [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i₀.1 + (j.1 + m - i₀.1) = j.1 + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have h := hall_k k
  rwa [hk_eq] at h

lemma card_edges_of_cycleDecomp {ℓ : ℕ} {E : Finset (Finset V)} {B : Finset (Finset (Finset V))}
    (hB : IsCycleDecomp ℓ E B) : E.card = B.card * ℓ := by
  rw [← hB.2.1]
  change (B.biUnion (fun C => C)).card = B.card * ℓ
  rw [Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => hB.2.2 C₁ h1 C₂ h2 hne)]
  rw [Finset.sum_congr rfl fun C hC => isCycle_card (hB.1 C hC), Finset.sum_const, smul_eq_mul]

end CycleLemmas

/-! ### Part 3: Binary Cycle-Space Rank Engine (`ZMod 2`) and Exact Lower Bounds -/

section BinaryCycleSpace

variable {V : Type*} [DecidableEq V]

/-- Vertex–edge incidence matrix over `ZMod 2` for a simple edge set `E`. -/
def incMatrixZ2 (E : Finset (Finset V)) : Matrix (vertsOf E) E (ZMod 2) :=
  fun v e => if v.1 ∈ e.1 then 1 else 0

/-- **Binary Cycle-Space Dimension Bound:**
For any nonempty simple edge set `E` that is vertex-connected on `vertsOf E`,
`finrank (ZMod 2) (ker (incMatrixZ2 E).mulVecLin) + |V(E)| ≤ |E| + 1`. -/
theorem cycleSpace_finrank_le {E : Finset (Finset V)}
    (hSim : IsSimpleEdgeSet E) (hne : E.Nonempty) (hConn : IsGraphConnectedOn E (vertsOf E)) :
    Module.finrank (ZMod 2) (LinearMap.ker (incMatrixZ2 E).mulVecLin) + (vertsOf E).card ≤
      E.card + 1 := by
  classical
  let B := incMatrixZ2 E
  -- Step 1: Every `f ∈ ker (Bᵀ)` is constant along every edge `{u, v} ∈ E`.
  have hkerT_edge : ∀ f : vertsOf E → ZMod 2, Bᵀ.mulVec f = 0 →
      ∀ u v : vertsOf E, edgeAdj E u.1 v.1 → f u = f v := by
    intro f hf u v huv
    have hne_uv : u.1 ≠ v.1 := by
      have h2 := hSim {u.1, v.1} huv
      intro hEq; rw [hEq] at h2; simp at h2
    have h0 := congrFun hf ⟨{u.1, v.1}, huv⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, B, incMatrixZ2] at h0
    have hpair : ({u, v} : Finset (vertsOf E)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair] at h0
    · rw [Finset.sum_pair (fun h => hne_uv (congrArg Subtype.val h))] at h0
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte, one_mul] at h0
      -- In `ZMod 2`, `f u + f v = 0 ↔ f u = f v`!
      have h2 : f u + f u = 0 := CharTwo.add_self_eq_zero (f u)
      calc f u = f u + (f u + f v) := by rw [h0, add_zero]
        _ = (f u + f u) + f v := (add_assoc _ _ _).symm
        _ = f v := by rw [h2, zero_add]
    · intro w _ hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      have hw1 : w.1 ≠ u.1 := fun h => hw.1 (Subtype.ext h)
      have hw2 : w.1 ≠ v.1 := fun h => hw.2 (Subtype.ext h)
      simp [hw1, hw2]
  -- Step 2: By connectivity on nonempty `vertsOf E`, `finrank (ker Bᵀ) ≤ 1`.
  have hVne : (vertsOf E).Nonempty := by
    rcases hne with ⟨e, he⟩
    obtain ⟨u, _, _, rfl⟩ := edge_eq_pair (hSim e he)
    exact ⟨u, mem_vertsOf_iff.mpr ⟨{u, _}, he, by simp⟩⟩
  obtain ⟨v₀, hv₀⟩ := hVne
  have hkerT_le1 : Module.finrank (ZMod 2) (LinearMap.ker Bᵀ.mulVecLin) ≤ 1 := by
    let eval₀ : LinearMap.ker Bᵀ.mulVecLin →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun f => f.1 ⟨v₀, hv₀⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective eval₀ := by
      intro ⟨f, hf⟩ ⟨g, hg⟩ heq
      ext u
      have hconst : ∀ h : vertsOf E → ZMod 2, Bᵀ.mulVec h = 0 → ∀ w : vertsOf E, h w = h ⟨v₀, hv₀⟩ := by
        intro h hh w
        have hpath := hConn v₀ hv₀ w.1 w.2
        have hmem_path : ∀ x : V, Relation.ReflTransGen (edgeAdj E) v₀ x →
            ∀ hx : x ∈ vertsOf E, h ⟨x, hx⟩ = h ⟨v₀, hv₀⟩ := by
          intro x hp
          induction hp with
          | refl => intro _; rfl
          | @tail y z hp' hyz ih =>
            intro hz
            have hy : y ∈ vertsOf E := mem_vertsOf_iff.mpr ⟨{y, z}, hyz, by simp⟩
            exact (hkerT_edge h hh ⟨y, hy⟩ ⟨z, hz⟩ hyz).symm.trans (ih hy)
        exact hmem_path w.1 hpath w.2
      exact (hconst f (LinearMap.mem_ker.mp hf) u).trans
        ((show f ⟨v₀, hv₀⟩ = g ⟨v₀, hv₀⟩ from heq).trans (hconst g (LinearMap.mem_ker.mp hg) u).symm)
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj
  -- Step 3: Rank-nullity on `B` and `Bᵀ` (`rank B = rank Bᵀ`)!
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrnBT := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  rw [Module.finrank_pi, Fintype.card_coe] at hrnB hrnBT
  have hrank_eq : Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range Bᵀ.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  change Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) + (vertsOf E).card ≤ E.card + 1
  omega

/-- Indicator vector of an even-degree subgraph `C ⊆ E` lies in `ker (incMatrixZ2 E).mulVecLin`. -/
lemma even_subgraph_mem_ker {E C : Finset (Finset V)} (hsub : C ⊆ E)
    (heven : ∀ v, Even (degOf C v)) :
    (fun e : E => if e.1 ∈ C then (1 : ZMod 2) else 0) ∈ LinearMap.ker (incMatrixZ2 E).mulVecLin := by
  rw [LinearMap.mem_ker]
  ext ⟨v, hv⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, incMatrixZ2, Pi.zero_apply]
  have hsum : (∑ e : E, (if v ∈ e.1 then (1 : ZMod 2) else 0) * (if e.1 ∈ C then 1 else 0)) =
      ((degOf C v : ℕ) : ZMod 2) := by
    calc (∑ e : E, (if v ∈ e.1 then (1 : ZMod 2) else 0) * (if e.1 ∈ C then 1 else 0))
        = ∑ e : E, if e.1 ∈ C ∧ v ∈ e.1 then (1 : ZMod 2) else 0 :=
          Finset.sum_congr rfl fun e _ => by by_cases h1 : v ∈ e.1 <;> by_cases h2 : e.1 ∈ C <;> simp [h1, h2]
      _ = ((Finset.univ.filter (fun e : E => e.1 ∈ C ∧ v ∈ e.1)).card : ZMod 2) := by
          rw [Finset.sum_boole]
      _ = ((degOf C v : ℕ) : ZMod 2) := by
          congr 1; unfold degOf
          have hbij : (Finset.univ.filter (fun e : E => e.1 ∈ C ∧ v ∈ e.1)).image Subtype.val =
              C.filter (v ∈ ·) := by
            ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
            exact ⟨fun ⟨e', _, ⟨h1, h2⟩, hEq⟩ => hEq ▸ ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨e, hsub h1, ⟨h1, h2⟩, rfl⟩⟩
          rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hsum]
  obtain ⟨k, hk⟩ := heven v
  rw [hk]; push_cast; exact CharTwo.add_self_eq_zero _

/-- Helper: edge-connectedness of a family of cycles implies vertex-connectedness of their union! -/
lemma graphConnected_of_cycleEdgeConnected {ℓ : ℕ} {E : Finset (Finset V)}
    {T₁ T₂ : Finset (Finset (Finset V))}
    (hAllCyc : ∀ C ∈ T₁ ∪ T₂, IsCycle ℓ C)
    (hCov : (T₁ ∪ T₂).biUnion id = E)
    (hConn : IsCycleEdgeConnected T₁ T₂) :
    IsGraphConnectedOn E (vertsOf E) := by
  intro u hu v hv
  rcases mem_vertsOf_iff.mp hu with ⟨eu, heu, hue⟩
  rcases mem_vertsOf_iff.mp hv with ⟨ev, hev, hve⟩
  rw [← hCov, Finset.mem_biUnion] at heu hev
  rcases heu with ⟨Cu, hCu, heuC⟩
  rcases hev with ⟨Cv, hCv, hevC⟩
  have hCu_sub : Cu ⊆ E := fun e he => hCov ▸ Finset.mem_biUnion.mpr ⟨Cu, hCu, he⟩
  have hreach_in : ∀ C ∈ T₁ ∪ T₂, ∀ x ∈ vertsOf C, ∀ y ∈ vertsOf C,
      Relation.ReflTransGen (edgeAdj E) x y := by
    intro C hC x hx y hy
    have hsubC : C ⊆ E := fun e he => hCov ▸ Finset.mem_biUnion.mpr ⟨C, hC, he⟩
    have hmono : ∀ a b, Relation.ReflTransGen (edgeAdj C) a b → Relation.ReflTransGen (edgeAdj E) a b := by
      intro a b hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact Relation.ReflTransGen.tail ih (hsubC hab)
    exact hmono x y (isCycle_connected (hAllCyc C hC) x hx y hy)
  have hpath := hConn Cu hCu Cv hCv
  have htrans : ∀ C, Relation.ReflTransGen (cycleAdj T₁ T₂) Cu C →
      C ∈ T₁ ∪ T₂ → ∀ y ∈ vertsOf C, Relation.ReflTransGen (edgeAdj E) u y := by
    intro C hp
    induction hp with
    | refl => intro _ y hy; exact hreach_in Cu hCu u (mem_vertsOf_iff.mpr ⟨eu, heuC, hue⟩) y hy
    | @tail C₁ C₂ _ hstep ih =>
      intro hC2 y hy
      rcases hstep with ⟨hC1, _, hnd⟩
      rcases Finset.not_disjoint_iff.mp hnd with ⟨e, he1, he2⟩
      obtain ⟨w, _, _, rfl⟩ := edge_eq_pair (isCycle_simple (hAllCyc C₁ hC1) e he1)
      have hw1 : w ∈ vertsOf C₁ := mem_vertsOf_iff.mpr ⟨_, he1, by simp⟩
      have hw2 : w ∈ vertsOf C₂ := mem_vertsOf_iff.mpr ⟨_, he2, by simp⟩
      exact (ih hC1 w hw1).trans (hreach_in C₂ hC2 w hw2 y hy)
  exact htrans Cv hpath hCv v (mem_vertsOf_iff.mpr ⟨ev, hevC, hve⟩)

/-- **Sharp Closed `C_ℓ`-Trade Bound (`∀ ℓ ≥ 3`):**
Every simple edge-connected closed `C_ℓ`-trade `(T₁, T₂)` on edge set `E` satisfies
`ℓ * |V(E)| ≤ (ℓ - 2) * |E| + 2 * ℓ`. -/
theorem closed_cycle_trade_sharp_bound {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {E : Finset (Finset V)} {T₁ T₂ : Finset (Finset (Finset V))}
    (hT₁ : IsCycleDecomp ℓ E T₁) (hT₂ : IsCycleDecomp ℓ E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsCycleEdgeConnected T₁ T₂) :
    ℓ * (vertsOf E).card ≤ (ℓ - 2) * E.card + 2 * ℓ := by
  classical
  let U := T₁ ∪ T₂
  have hSim : IsSimpleEdgeSet E := fun e he => by
    rw [← hT₁.2.1, Finset.mem_biUnion] at he
    rcases he with ⟨C, hC, heC⟩; exact isCycle_simple (hT₁.1 C hC) e heC
  have hEne : E.Nonempty := by
    rcases hne with ⟨C, hC⟩
    have hCne : C.Nonempty := Finset.card_pos.mp (by rw [isCycle_card (hT₁.1 C hC)]; omega)
    rcases hCne with ⟨e, he⟩
    exact ⟨e, hT₁.2.1 ▸ Finset.mem_biUnion.mpr ⟨C, hC, he⟩⟩
  have hCovU : U.biUnion id = E := by rw [Finset.union_biUnion, hT₁.2.1, hT₂.2.1, Finset.union_self]
  have hAllCyc : ∀ C ∈ U, IsCycle ℓ C := fun C hC =>
    (Finset.mem_union.mp hC).elim (hT₁.1 C) (hT₂.1 C)
  have hGconn : IsGraphConnectedOn E (vertsOf E) := graphConnected_of_cycleEdgeConnected hAllCyc hCovU hconn
  have hCS := cycleSpace_finrank_le hSim hEne hGconn
  -- Define `M : (U → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2)` sending `c ↦ (e ↦ ∑_{C ∈ U, e ∈ C} c C)`.
  let M : Matrix E U (ZMod 2) := fun e C => if e.1 ∈ C.1 then 1 else 0
  -- Every column of `M` lies in `ker (incMatrixZ2 E).mulVecLin`, so `range M ≤ ker ∂`.
  have hrange_le : LinearMap.range M.mulVecLin ≤ LinearMap.ker (incMatrixZ2 E).mulVecLin := by
    rintro _ ⟨c, rfl⟩
    have hlin : M.mulVecLin c = ∑ C : U, c C • (fun e : E => if e.1 ∈ C.1 then (1 : ZMod 2) else 0) := by
      ext e
      change (∑ C : U, M e C * c C) = _
      simp only [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun C _ => by by_cases h : e.1 ∈ C.1 <;> simp [h]
    rw [hlin]
    refine Submodule.sum_mem _ fun C _ => Submodule.smul_mem _ _ ?_
    have hCsub : C.1 ⊆ E := fun e he => hCovU ▸ Finset.mem_biUnion.mpr ⟨C.1, C.2, he⟩
    exact even_subgraph_mem_ker hCsub (isCycle_degOf_even (hAllCyc C.1 C.2))
  -- Every `c ∈ ker M` is constant across shared edges, so `finrank (ker M) ≤ 1`!
  have hkerM_adj : ∀ c : U → ZMod 2, M.mulVec c = 0 →
      ∀ C₁ C₂ : U, cycleAdj T₁ T₂ C₁.1 C₂.1 → c C₁ = c C₂ := by
    intro c hc C₁ C₂ hadj
    by_cases hEq : C₁ = C₂
    · rw [hEq]
    · rcases hadj with ⟨_, _, hnd⟩
      rcases Finset.not_disjoint_iff.mp hnd with ⟨e, he1, he2⟩
      have heE : e ∈ E := hCovU ▸ Finset.mem_biUnion.mpr ⟨C₁.1, C₁.2, he1⟩
      -- Every edge `e ∈ E` lies in EXACTLY two cycles of `U`: one in `T₁` and one in `T₂`, namely `C₁` and `C₂`!
      have huniq : ∀ C : U, e ∈ C.1 → C = C₁ ∨ C = C₂ := by
        intro C heC
        have hnotBoth1 : ¬ (C₁.1 ∈ T₁ ∧ C₂.1 ∈ T₁) := fun ⟨h1, h2⟩ =>
          Finset.disjoint_left.mp (hT₁.2.2 C₁.1 h1 C₂.1 h2 (fun h => hEq (Subtype.ext h))) he1 he2
        have hnotBoth2 : ¬ (C₁.1 ∈ T₂ ∧ C₂.1 ∈ T₂) := fun ⟨h1, h2⟩ =>
          Finset.disjoint_left.mp (hT₂.2.2 C₁.1 h1 C₂.1 h2 (fun h => hEq (Subtype.ext h))) he1 he2
        rcases Finset.mem_union.mp C.2 with hCT1 | hCT2
        · rcases Finset.mem_union.mp C₁.2 with h1 | h1
          · left; apply Subtype.ext; by_contra hne'
            exact Finset.disjoint_left.mp (hT₁.2.2 C.1 hCT1 C₁.1 h1 hne') heC he1
          · have h2 : C₂.1 ∈ T₁ := (Finset.mem_union.mp C₂.2).resolve_right (fun h => hnotBoth2 ⟨h1, h⟩)
            right; apply Subtype.ext; by_contra hne'
            exact Finset.disjoint_left.mp (hT₁.2.2 C.1 hCT1 C₂.1 h2 hne') heC he2
        · rcases Finset.mem_union.mp C₁.2 with h1 | h1
          · have h2 : C₂.1 ∈ T₂ := (Finset.mem_union.mp C₂.2).resolve_left (fun h => hnotBoth1 ⟨h1, h⟩)
            right; apply Subtype.ext; by_contra hne'
            exact Finset.disjoint_left.mp (hT₂.2.2 C.1 hCT2 C₂.1 h2 hne') heC he2
          · left; apply Subtype.ext; by_contra hne'
            exact Finset.disjoint_left.mp (hT₂.2.2 C.1 hCT2 C₁.1 h1 hne') heC he1
      have h0 := congrFun hc ⟨e, heE⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at h0
      rw [← Finset.sum_subset (Finset.subset_univ ({C₁, C₂} : Finset U))] at h0
      · rw [Finset.sum_pair hEq] at h0
        simp only [he1, he2, ↓reduceIte, one_mul] at h0
        have h2 := CharTwo.add_self_eq_zero (c C₁)
        calc c C₁ = c C₁ + (c C₁ + c C₂) := by rw [h0, add_zero]
          _ = (c C₁ + c C₁) + c C₂ := (add_assoc _ _ _).symm
          _ = c C₂ := by rw [h2, zero_add]
      · intro C _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hnotIn : e ∉ C.1 := fun heC => (huniq C heC).elim hnot.1 hnot.2
        simp [hnotIn]
  obtain ⟨C₀, hC₀⟩ := hne
  have hC₀U : C₀ ∈ U := Finset.mem_union_left _ hC₀
  have hkerM_le1 : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) ≤ 1 := by
    let eval₀ : LinearMap.ker M.mulVecLin →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun c => c.1 ⟨C₀, hC₀U⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective eval₀ := by
      intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
      ext C
      have hconst : ∀ c : U → ZMod 2, M.mulVec c = 0 → ∀ D : U, c D = c ⟨C₀, hC₀U⟩ := by
        intro c hc D
        have hpath := hconn C₀ hC₀U D.1 D.2
        have haux : ∀ X, Relation.ReflTransGen (cycleAdj T₁ T₂) C₀ X → ∀ hX : X ∈ U,
            c ⟨X, hX⟩ = c ⟨C₀, hC₀U⟩ := by
          intro X hp; induction hp with
          | refl => intro _; rfl
          | @tail Y Z _ hstep ih =>
            intro hZ
            exact (hkerM_adj c hc ⟨Y, hstep.1⟩ ⟨Z, hZ⟩ hstep).symm.trans (ih hstep.1)
        exact haux D.1 hpath D.2
      exact (hconst c₁ (LinearMap.mem_ker.mp hc₁) C).trans
        ((show c₁ ⟨C₀, hC₀U⟩ = c₂ ⟨C₀, hC₀U⟩ from heq).trans (hconst c₂ (LinearMap.mem_ker.mp hc₂) C).symm)
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj
  -- Rank-nullity on `M` + `hrange_le` + `hCS`:
  have hrnM := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_coe] at hrnM
  have hle_rk := Submodule.finrank_mono hrange_le
  have hE1 := card_edges_of_cycleDecomp hT₁
  have hE2 := card_edges_of_cycleDecomp hT₂
  have hT12 : T₁.card = T₂.card := Nat.eq_of_mul_eq_mul_right (by omega : 0 < ℓ) (hE1.symm.trans hE2)
  have hUcard : U.card = 2 * T₁.card := by
    rw [Finset.card_union_of_disjoint hdisj, hT12]; ring
  have hlin : U.card + (vertsOf E).card ≤ E.card + 2 := by omega
  have hmul : ℓ * (U.card + (vertsOf E).card) ≤ ℓ * (E.card + 2) := Nat.mul_le_mul_left ℓ hlin
  have h2E : ℓ * U.card = 2 * E.card := by rw [hUcard, hE1]; ring
  have hsubE : (ℓ - 2) * E.card + 2 * E.card = ℓ * E.card := by
    rw [← add_mul, show ℓ - 2 + 2 = ℓ by omega]
  nlinarith

/-- **Direct Active-Absorber Strict Barrier for `C_ℓ` (`∀ ℓ ≥ 3, ∀ k ≥ 2`):**
For any simple `(k * ℓ)`-cycle leave `L` on `V_L = vertsOf L`, every `C_ℓ`-absorber `(E_A, B₁, B₂)`
contains an active subgraph `E_H ⊆ E_A` with nonempty `U = vertsOf E_H \ V_L` satisfying
`ℓ * |U| + (k - 1) * ℓ ≤ (ℓ - 2) * |E_H|`. -/
theorem cycle_absorber_strict_barrier {ℓ k : ℕ} (hℓ : 3 ≤ ℓ) (hk : 2 ≤ k)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset (Finset V))}
    (hLcyc : IsCycle (k * ℓ) E_L) (hVL : V_L = vertsOf E_L)
    (hAbs : IsCycleAbsorber ℓ E_L E_A V_L B₁ B₂) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      ℓ * (vertsOf E_H \ V_L).card + (k - 1) * ℓ ≤ (ℓ - 2) * E_H.card := by
  classical
  rcases hAbs with ⟨hSimL, hSimA, hVLsub, hInd, hDisjLA, hD1, hD2⟩
  -- Cancel common cycles `B₁ ∩ B₂`:
  let B₁' := B₁ \ B₂
  let B₂' := B₂ \ B₁
  have hdisj' : Disjoint B₁' B₂' := Finset.disjoint_left.mpr fun C h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  -- Pick a leave edge `e₀ ∈ E_L` and the unique cycle `C₀ ∈ B₂'` covering `e₀`.
  have hLne : E_L.Nonempty := Finset.card_pos.mp (by rw [isCycle_card hLcyc]; nlinarith)
  obtain ⟨e₀, he₀L⟩ := hLne
  have he₀_cov : e₀ ∈ B₂.biUnion id := by rw [hD2.2.1]; exact Finset.mem_union_right _ he₀L
  obtain ⟨C₀, hC₀B2, he₀C₀⟩ := Finset.mem_biUnion.mp he₀_cov
  have hC₀_notB1 : C₀ ∉ B₁ := fun hC₀B1 => by
    have he₀A : e₀ ∈ E_A := hD1.2.1 ▸ Finset.mem_biUnion.mpr ⟨C₀, hC₀B1, he₀C₀⟩
    exact Finset.disjoint_left.mp hDisjLA he₀L he₀A
  have hC₀B2' : C₀ ∈ B₂' := Finset.mem_sdiff.mpr ⟨hC₀B2, hC₀_notB1⟩
  -- Take the cycle-edge-adjacency connected component `K ⊆ B₁' ∪ B₂'` of `C₀`!
  let K := (B₁' ∪ B₂').filter (fun C => Relation.ReflTransGen (cycleAdj B₁' B₂') C₀ C)
  let K₁ := K ∩ B₁'
  let K₂ := K ∩ B₂'
  have hK_eq : K = K₁ ∪ K₂ := by
    ext C; simp only [K, K₁, K₂, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]; tauto
  have hK_disj : Disjoint K₁ K₂ := Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj'
  have hC₀K2 : C₀ ∈ K₂ := Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hC₀B2', Relation.ReflTransGen.refl⟩, hC₀B2'⟩
  -- Every `e ∈ E_A` covered by `K₁` is also covered by `K₂`, and conversely for `e ∈ E_A` covered by `K₂`!
  let E_H := K₁.biUnion id
  let E_K2 := K₂.biUnion id
  have hEH_sub_A : E_H ⊆ E_A := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨C, hC, heC⟩
    exact hD1.2.1 ▸ Finset.mem_biUnion.mpr ⟨C, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hC).2).1, heC⟩
  have hEK2_sub : E_K2 ⊆ E_A ∪ E_L := fun e he => by
    rcases Finset.mem_biUnion.mp he with ⟨C, hC, heC⟩
    exact hD2.2.1 ▸ Finset.mem_biUnion.mpr ⟨C, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hC).2).1, heC⟩
  have hstep_symm : ∀ C₁ C₂, cycleAdj B₁' B₂' C₁ C₂ → cycleAdj B₁' B₂' C₂ C₁ :=
    fun C₁ C₂ ⟨h1, h2, hnd⟩ => ⟨h2, h1, fun h => hnd h.symm⟩
  have hEH_eq_inter : E_H = E_K2 ∩ E_A := by
    ext e; simp only [E_H, E_K2, Finset.mem_inter, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C₁, hC₁, heC1⟩
      have hC1B1' : C₁ ∈ B₁' := (Finset.mem_inter.mp hC₁).2
      have hC1K : C₁ ∈ K := (Finset.mem_inter.mp hC₁).1
      have heA : e ∈ E_A := hD1.2.1 ▸ Finset.mem_biUnion.mpr ⟨C₁, (Finset.mem_sdiff.mp hC1B1').1, heC1⟩
      have heU : e ∈ B₂.biUnion id := hD2.2.1.symm ▸ Finset.mem_union_left _ heA
      obtain ⟨C₂, hC₂B2, heC2⟩ := Finset.mem_biUnion.mp heU
      have hC₂_notB1 : C₂ ∉ B₁ := fun hC2B1 => by
        have hEq : C₁ = C₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hD1.2.2 C₁ (Finset.mem_sdiff.mp hC1B1').1 C₂ hC2B1 hne) heC1 heC2
        exact (Finset.mem_sdiff.mp hC1B1').2 (hEq ▸ hC₂B2)
      have hC2B2' : C₂ ∈ B₂' := Finset.mem_sdiff.mpr ⟨hC₂B2, hC₂_notB1⟩
      have hadj : cycleAdj B₁' B₂' C₁ C₂ :=
        ⟨Finset.mem_union_left _ hC1B1', Finset.mem_union_right _ hC2B2',
          Finset.not_disjoint_iff.mpr ⟨e, heC1, heC2⟩⟩
      have hC2K : C₂ ∈ K := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ hC2B2', (Finset.mem_filter.mp hC1K).2.tail hadj⟩
      exact ⟨⟨C₂, Finset.mem_inter.mpr ⟨hC2K, hC2B2'⟩, heC2⟩, heA⟩
    · rintro ⟨⟨C₂, hC₂, heC2⟩, heA⟩
      have hC2B2' : C₂ ∈ B₂' := (Finset.mem_inter.mp hC₂).2
      have hC2K : C₂ ∈ K := (Finset.mem_inter.mp hC₂).1
      have he1 : e ∈ B₁.biUnion id := hD1.2.1.symm ▸ heA
      obtain ⟨C₁, hC₁B1, heC1⟩ := Finset.mem_biUnion.mp he1
      have hC₁_notB2 : C₁ ∉ B₂ := fun hC1B2 => by
        have hEq : C₁ = C₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hD2.2.2 C₁ hC1B2 C₂ (Finset.mem_sdiff.mp hC2B2').1 hne) heC1 heC2
        exact (Finset.mem_sdiff.mp hC2B2').2 (hEq ▸ hC₁B1)
      have hC1B1' : C₁ ∈ B₁' := Finset.mem_sdiff.mpr ⟨hC₁B1, hC₁_notB2⟩
      have hadj : cycleAdj B₁' B₂' C₂ C₁ :=
        ⟨Finset.mem_union_right _ hC2B2', Finset.mem_union_left _ hC1B1',
          Finset.not_disjoint_iff.mpr ⟨e, heC2, heC1⟩⟩
      have hC1K : C₁ ∈ K := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ hC1B1', (Finset.mem_filter.mp hC2K).2.tail hadj⟩
      exact ⟨C₁, Finset.mem_inter.mpr ⟨hC1K, hC1B1'⟩, heC1⟩
  -- Let `L' = E_K2 \ E_H`: then `L' ⊆ E_L`, `e₀ ∈ L'`, and every vertex has even degree in `L'`, so `L' = E_L`!
  let L' := E_K2 \ E_H
  have hL'_sub : L' ⊆ E_L := fun e he => by
    rcases Finset.mem_sdiff.mp he with ⟨heK2, heNotH⟩
    rcases Finset.mem_union.mp (hEK2_sub heK2) with heA | heL
    · exact absurd (hEH_eq_inter ▸ Finset.mem_inter.mpr ⟨heK2, heA⟩) heNotH
    · exact heL
  have hL'_ne : L'.Nonempty := ⟨e₀, Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨C₀, hC₀K2, he₀C₀⟩, fun h => Finset.disjoint_left.mp hDisjLA he₀L (hEH_sub_A h)⟩⟩
  have hD_K1 : IsCycleDecomp ℓ E_H K₁ :=
    ⟨fun C hC => hD1.1 C (Finset.mem_sdiff.mp (Finset.mem_inter.mp hC).2).1, rfl,
     fun C₁ h1 C₂ h2 => hD1.2.2 C₁ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1
       C₂ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1⟩
  have hD_K2 : IsCycleDecomp ℓ E_K2 K₂ :=
    ⟨fun C hC => hD2.1 C (Finset.mem_sdiff.mp (Finset.mem_inter.mp hC).2).1, rfl,
     fun C₁ h1 C₂ h2 => hD2.2.2 C₁ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1
       C₂ (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1⟩
  have hdeg_decomp : ∀ {E' : Finset (Finset V)} {B' : Finset (Finset (Finset V))},
      IsCycleDecomp ℓ E' B' → ∀ v, Even (degOf E' v) := by
    intro E' B' hDB v
    have hsplit : E'.filter (v ∈ ·) = B'.biUnion (fun C => C.filter (v ∈ ·)) := by
      ext e; simp only [← hDB.2.1, Finset.mem_filter, Finset.mem_biUnion, id_eq]; tauto
    unfold degOf; rw [hsplit, Finset.card_biUnion]
    · exact Finset.even_sum _ fun C hC => isCycle_degOf_even (hDB.1 C hC) v
    · intro C₁ h1 C₂ h2 hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hDB.2.2 C₁ h1 C₂ h2 hne)
  have hL'_even : ∀ v, Even (degOf L' v) := by
    intro v
    have hEH_sub_K2 : E_H ⊆ E_K2 := by rw [hEH_eq_inter]; exact Finset.inter_subset_left
    have hEq : E_H ∪ L' = E_K2 := Finset.union_sdiff_of_subset hEH_sub_K2
    have hd : Disjoint E_H L' := Finset.disjoint_sdiff
    have hadd : degOf E_H v + degOf L' v = degOf E_K2 v := by
      rw [← degOf_union_disjoint hd, hEq]
    obtain ⟨a, ha⟩ := hdeg_decomp hD_K1 v
    obtain ⟨b, hb⟩ := hdeg_decomp hD_K2 v
    refine ⟨b - a, ?_⟩; omega
  have hL'_eq : L' = E_L := isCycle_no_proper_nonempty_even_sub hLcyc hL'_sub hL'_ne hL'_even
  have hEK2_eq : E_K2 = E_H ∪ E_L := by
    have hEH_sub_K2 : E_H ⊆ E_K2 := by rw [hEH_eq_inter]; exact Finset.inter_subset_left
    rw [← hL'_eq]; exact (Finset.union_sdiff_of_subset hEH_sub_K2).symm
  have hDisj_HL : Disjoint E_H E_L := Disjoint.mono_left hEH_sub_A hDisjLA.symm
  -- Nonemptiness of `U = vertsOf E_H \ V_L`: `C₀` has length `ℓ < k * ℓ`, so `C₀ ⊈ E_L`, giving an edge of `E_H`!
  have hU_ne : (vertsOf E_H \ V_L).Nonempty := by
    have hC0_not_sub : ¬ (C₀ ⊆ E_L) := by
      intro hsub
      have hC0_ne : C₀.Nonempty := Finset.card_pos.mp (by rw [isCycle_card (hD_K2.1 C₀ hC₀K2)]; omega)
      have hEq := isCycle_no_proper_nonempty_even_sub hLcyc hsub hC0_ne (isCycle_degOf_even (hD_K2.1 C₀ hC₀K2))
      have hc1 := isCycle_card (hD_K2.1 C₀ hC₀K2)
      have hc2 := isCycle_card hLcyc
      rw [hEq] at hc1; nlinarith
    obtain ⟨eA, heAC0, heAnotL⟩ := Finset.not_subset.mp hC0_not_sub
    have heAK2 : eA ∈ E_K2 := Finset.mem_biUnion.mpr ⟨C₀, hC₀K2, heAC0⟩
    rw [hEK2_eq, Finset.mem_union] at heAK2
    have heAH : eA ∈ E_H := heAK2.resolve_right heAnotL
    have hnotSubVL := hInd eA (hEH_sub_A heAH)
    obtain ⟨u, huA, huNotVL⟩ := Finset.not_subset.mp hnotSubVL
    exact ⟨u, Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨eA, heAH, huA⟩, huNotVL⟩⟩
  -- `K` is cycle-edge-connected!
  have hK_conn : IsCycleEdgeConnected K₁ K₂ := by
    intro C₁ h1 C₂ h2
    rw [← hK_eq] at h1 h2
    have hreach : ∀ C ∈ K, Relation.ReflTransGen (cycleAdj K₁ K₂) C₀ C := by
      intro C hC
      have hp := (Finset.mem_filter.mp hC).2
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail X Y hpX hstep ih =>
        have hXK : X ∈ K := Finset.mem_filter.mpr ⟨hstep.1, hpX⟩
        have hYK : Y ∈ K := Finset.mem_filter.mpr ⟨hstep.2.1, hpX.tail hstep⟩
        exact (ih hXK).tail ⟨hK_eq ▸ hXK, hK_eq ▸ hYK, hstep.2.2⟩
    have hrev : Relation.ReflTransGen (cycleAdj K₁ K₂) C₁ C₀ := by
      have hp := hreach C₁ h1
      have hsym : ∀ X, Relation.ReflTransGen (cycleAdj K₁ K₂) C₀ X →
          Relation.ReflTransGen (cycleAdj K₁ K₂) X C₀ := by
        intro X hpx; induction hpx with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, fun h => hstep.2.2 h.symm⟩ ih
      exact hsym C₁ hp
    exact hrev.trans (hreach C₂ h2)
  -- Vertex-connectedness and vertex count of `E_K2 = E_H ∪ E_L`:
  have hCovK : (K₁ ∪ K₂).biUnion id = E_K2 := by
    rw [Finset.union_biUnion, hD_K1.2.1, hD_K2.2.1, hEK2_eq]
    exact Finset.union_eq_right.mpr Finset.subset_union_left
  have hAllCycK : ∀ C ∈ K₁ ∪ K₂, IsCycle ℓ C := fun C hC =>
    (Finset.mem_union.mp hC).elim (hD_K1.1 C) (hD_K2.1 C)
  have hSimK2 : IsSimpleEdgeSet E_K2 := fun e he => by
    rw [hEK2_eq, Finset.mem_union] at he
    exact he.elim (fun h => hSimA e (hEH_sub_A h)) (hSimL e)
  have hK2ne : E_K2.Nonempty := ⟨e₀, hEK2_eq ▸ Finset.mem_union_right _ he₀L⟩
  have hGconn := graphConnected_of_cycleEdgeConnected hAllCycK hCovK hK_conn
  have hCS := cycleSpace_finrank_le hSimK2 hK2ne hGconn
  -- Binary matrix `M : Matrix E_K2 K (ZMod 2)` has `range M ≤ ker ∂` AND `ker M = ⊥` (pinned by `e₀ ∈ E_L`)!
  let M : Matrix E_K2 K (ZMod 2) := fun e C => if e.1 ∈ C.1 then 1 else 0
  have hrange_le : LinearMap.range M.mulVecLin ≤ LinearMap.ker (incMatrixZ2 E_K2).mulVecLin := by
    rintro _ ⟨c, rfl⟩
    have hlin : M.mulVecLin c = ∑ C : K, c C • (fun e : E_K2 => if e.1 ∈ C.1 then (1 : ZMod 2) else 0) := by
      ext e
      change (∑ C : K, M e C * c C) = _
      simp only [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun C _ => by by_cases h : e.1 ∈ C.1 <;> simp [h]
    rw [hlin]
    refine Submodule.sum_mem _ fun C _ => Submodule.smul_mem _ _ ?_
    have hCsub : C.1 ⊆ E_K2 := fun e he => hCovK ▸ Finset.mem_biUnion.mpr ⟨C.1, hK_eq ▸ C.2, he⟩
    exact even_subgraph_mem_ker hCsub (isCycle_degOf_even (hAllCycK C.1 (hK_eq ▸ C.2)))
  have hkerM_zero : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hc' : M.mulVec c = 0 := LinearMap.mem_ker.mp hc
    -- First `c C₀ = 0` because `e₀ ∈ E_L` lies ONLY in `C₀` among all cycles in `K`!
    have hcC0 : c ⟨C₀, hK_eq ▸ Finset.mem_union_right _ hC₀K2⟩ = 0 := by
      have he0K2 : e₀ ∈ E_K2 := hEK2_eq ▸ Finset.mem_union_right _ he₀L
      have h0 := congrFun hc' ⟨e₀, he0K2⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at h0
      rw [Finset.sum_eq_single (⟨C₀, hK_eq ▸ Finset.mem_union_right _ hC₀K2⟩ : K)] at h0
      · have he₀C₀' : e₀ ∈ C₀ := he₀C₀
        simpa [he₀C₀'] using h0
      · intro C _ hCne
        have he0Not : e₀ ∉ C.1 := by
          intro he0C
          have hCU : C.1 ∈ K₁ ∪ K₂ := by rw [← hK_eq]; exact C.2
          rcases Finset.mem_union.mp hCU with hCK1 | hCK2
          · exact Finset.disjoint_left.mp hDisj_HL (Finset.mem_biUnion.mpr ⟨C.1, hCK1, he0C⟩) he₀L
          · exact Finset.disjoint_left.mp (hD_K2.2.2 C.1 hCK2 C₀ hC₀K2
              (fun h => hCne (Subtype.ext h))) he0C he₀C₀
        simp [he0Not]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Second, along every `cycleAdj K₁ K₂`, `c` is constant (any shared edge lies in `K₁` and `K₂` uniquely)!
    have hkerM_adj : ∀ C₁ C₂ : K, cycleAdj K₁ K₂ C₁.1 C₂.1 → c C₁ = c C₂ := by
      intro C₁ C₂ hadj
      by_cases hEq : C₁ = C₂
      · rw [hEq]
      · rcases hadj with ⟨_, _, hnd⟩
        rcases Finset.not_disjoint_iff.mp hnd with ⟨e, he1, he2⟩
        have hC1U : C₁.1 ∈ K₁ ∪ K₂ := by rw [← hK_eq]; exact C₁.2
        have hC2U : C₂.1 ∈ K₁ ∪ K₂ := by rw [← hK_eq]; exact C₂.2
        have heK2 : e ∈ E_K2 := hCovK ▸ Finset.mem_biUnion.mpr ⟨C₁.1, hC1U, he1⟩
        have huniq : ∀ C : K, e ∈ C.1 → C = C₁ ∨ C = C₂ := by
          intro C heC
          have hCU : C.1 ∈ K₁ ∪ K₂ := by rw [← hK_eq]; exact C.2
          have hnotBoth1 : ¬ (C₁.1 ∈ K₁ ∧ C₂.1 ∈ K₁) := fun ⟨h1, h2⟩ =>
            Finset.disjoint_left.mp (hD_K1.2.2 C₁.1 h1 C₂.1 h2 (fun h => hEq (Subtype.ext h))) he1 he2
          have hnotBoth2 : ¬ (C₁.1 ∈ K₂ ∧ C₂.1 ∈ K₂) := fun ⟨h1, h2⟩ =>
            Finset.disjoint_left.mp (hD_K2.2.2 C₁.1 h1 C₂.1 h2 (fun h => hEq (Subtype.ext h))) he1 he2
          rcases Finset.mem_union.mp hCU with hCK1 | hCK2
          · rcases Finset.mem_union.mp hC1U with h1 | h1
            · left; apply Subtype.ext; by_contra hne'
              exact Finset.disjoint_left.mp (hD_K1.2.2 C.1 hCK1 C₁.1 h1 hne') heC he1
            · have h2 : C₂.1 ∈ K₁ := (Finset.mem_union.mp hC2U).resolve_right (fun h => hnotBoth2 ⟨h1, h⟩)
              right; apply Subtype.ext; by_contra hne'
              exact Finset.disjoint_left.mp (hD_K1.2.2 C.1 hCK1 C₂.1 h2 hne') heC he2
          · rcases Finset.mem_union.mp hC1U with h1 | h1
            · have h2 : C₂.1 ∈ K₂ := (Finset.mem_union.mp hC2U).resolve_left (fun h => hnotBoth1 ⟨h1, h⟩)
              right; apply Subtype.ext; by_contra hne'
              exact Finset.disjoint_left.mp (hD_K2.2.2 C.1 hCK2 C₂.1 h2 hne') heC he2
            · left; apply Subtype.ext; by_contra hne'
              exact Finset.disjoint_left.mp (hD_K2.2.2 C.1 hCK2 C₁.1 h1 hne') heC he1
        have h0 := congrFun hc' ⟨e, heK2⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at h0
        rw [← Finset.sum_subset (Finset.subset_univ ({C₁, C₂} : Finset K))] at h0
        · rw [Finset.sum_pair hEq] at h0
          simp only [he1, he2, ↓reduceIte, one_mul] at h0
          have h2 := CharTwo.add_self_eq_zero (c C₁)
          calc c C₁ = c C₁ + (c C₁ + c C₂) := by rw [h0, add_zero]
            _ = (c C₁ + c C₁) + c C₂ := (add_assoc _ _ _).symm
            _ = c C₂ := by rw [h2, zero_add]
        · intro C _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hnotIn : e ∉ C.1 := fun heC => (huniq C heC).elim hnot.1 hnot.2
          simp [hnotIn]
    ext C
    have hp := hK_conn C₀ (Finset.mem_union_right _ hC₀K2) C.1 (by rw [← hK_eq]; exact C.2)
    have haux : ∀ X, Relation.ReflTransGen (cycleAdj K₁ K₂) C₀ X → ∀ hX : X ∈ K, c ⟨X, hX⟩ = 0 := by
      intro X hpx; induction hpx with
      | refl => intro _; exact hcC0
      | @tail Y Z _ hstep ih =>
        intro hZ
        exact (hkerM_adj ⟨Y, hK_eq ▸ hstep.1⟩ ⟨Z, hZ⟩ hstep).symm.trans (ih (hK_eq ▸ hstep.1))
    exact haux C.1 hp C.2
  -- Combine rank-nullity on `M` with `hCS`:
  have hrnM := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi, Fintype.card_coe, hkerM_zero, finrank_bot, add_zero] at hrnM
  have hle_rk := Submodule.finrank_mono hrange_le
  have hK_le : K.card + (vertsOf E_K2).card ≤ E_K2.card + 1 := by omega
  -- Exact vertex & edge counts: `|V(E_K2)| = |U| + k*ℓ`, `|E_K2| = |E_H| + k*ℓ`, `ℓ * |K| = 2|E_H| + k*ℓ`!
  have hVK2_card : (vertsOf E_K2).card = (vertsOf E_H \ V_L).card + k * ℓ := by
    rw [hEK2_eq, vertsOf_union, ← hVL]
    have hEq : vertsOf E_H ∪ V_L = (vertsOf E_H \ V_L) ∪ V_L := (Finset.sdiff_union_self_eq_union).symm
    rw [hEq, Finset.card_union_of_disjoint Finset.sdiff_disjoint, hVL, isCycle_vertsOf_card hLcyc]
  have hEK2_card : E_K2.card = E_H.card + k * ℓ := by
    rw [hEK2_eq, Finset.card_union_of_disjoint hDisj_HL, isCycle_card hLcyc]
  have hK_card_eq : ℓ * K.card = 2 * E_H.card + k * ℓ := by
    have h1 := card_edges_of_cycleDecomp hD_K1
    have h2 := card_edges_of_cycleDecomp hD_K2
    rw [hK_eq, Finset.card_union_of_disjoint hK_disj, hEK2_card] at *
    linarith
  have hmul : ℓ * (K.card + (vertsOf E_K2).card) ≤ ℓ * (E_K2.card + 1) := Nat.mul_le_mul_left ℓ hK_le
  refine ⟨E_H, hEH_sub_A, hU_ne, ?_⟩
  rw [hVK2_card, hEK2_card] at hmul
  have hsub : (k - 1) * ℓ + ℓ = k * ℓ := by
    have : k = (k - 1) + 1 := by omega
    conv_rhs => rw [this]
    ring
  have hsubE : (ℓ - 2) * E_H.card + 2 * E_H.card = ℓ * E_H.card := by
    rw [← add_mul, show ℓ - 2 + 2 = ℓ by omega]
  nlinarith

/-- **Strict Non-Attainment for All Cycles `C_ℓ` (`∀ ℓ ≥ 3`):**
Every admissible `C_ℓ`-absorber density satisfies `ℓ / (ℓ - 2) < r`. -/
theorem admissibleCycle_gt_all_l {ℓ : ℕ} {r : ℝ} (hℓ : 3 ≤ ℓ) (h : AdmissibleCycle ℓ r) :
    (ℓ : ℝ) / ((ℓ : ℝ) - 2) < r := by
  -- Use the explicit `2ℓ`-cycle leave `C_{2ℓ}` on `Fin (2 * ℓ)` embedded into `ℕ` via `Fin.val`.
  let f : Fin (2 * ℓ) ↪ ℕ := Fin.valEmbedding
  let E_L : Finset (Finset ℕ) := cycleEdgesEmb f
  let V_L : Finset ℕ := vertsOf E_L
  have hLcyc : IsCycle (2 * ℓ) E_L := ⟨by omega, f, rfl⟩
  have hVL_card : V_L.card = 2 * ℓ := isCycle_vertsOf_card hLcyc
  have hDiv : IsCycleDivisible ℓ E_L V_L := by
    refine ⟨isCycle_simple hLcyc, Subset.rfl, ?_, ?_⟩
    · rw [isCycle_card hLcyc]; exact ⟨2, by ring⟩
    · intro v _; obtain ⟨t, ht⟩ := isCycle_degOf_even hLcyc v; exact ⟨t, by omega⟩
  obtain ⟨_, hAdm⟩ := h
  obtain ⟨C₂, hC₂⟩ := hAdm (2 * ℓ)
  obtain ⟨E_A, _, B₁, B₂, _, _, _, hAbs, hDens, _⟩ := hC₂ E_L V_L hVL_card.le hDiv
  obtain ⟨E_H, hHsub, hUne, hnat⟩ := cycle_absorber_strict_barrier hℓ (k := 2) le_rfl hLcyc rfl hAbs
  have hu_pos : (0 : ℝ) < ((vertsOf E_H \ V_L).card : ℝ) := by exact_mod_cast hUne.card_pos
  have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hnatR : (ℓ : ℝ) * ((vertsOf E_H \ V_L).card : ℝ) + (ℓ : ℝ) ≤
      ((ℓ : ℝ) - 2) * (E_H.card : ℝ) := by
    have hnat' : ℓ * (vertsOf E_H \ V_L).card + ℓ ≤ (ℓ - 2) * E_H.card := by
      simpa using hnat
    have hcast : ((ℓ * (vertsOf E_H \ V_L).card + ℓ : ℕ) : ℝ) ≤
        (((ℓ - 2) * E_H.card : ℕ) : ℝ) := by exact_mod_cast hnat'
    push_cast at hcast
    rw [Nat.cast_sub (by omega : 2 ≤ ℓ)] at hcast; push_cast at hcast; linarith
  have hle_r : (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) ≤ r := hDens E_H hHsub hUne
  have hlt : (ℓ : ℝ) / ((ℓ : ℝ) - 2) < (E_H.card : ℝ) / ((vertsOf E_H \ V_L).card : ℝ) := by
    rw [div_lt_div_iff₀ hℓ2_pos hu_pos]; linarith
  linarith

/-- Lower bound `ℓ / (ℓ - 2) ≤ d_abs(C_ℓ)` for all `ℓ ≥ 3` (given nonemptiness). -/
theorem dAbsCycle_ge_all_l {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hne : ∃ r, AdmissibleCycle ℓ r) :
    (ℓ : ℝ) / ((ℓ : ℝ) - 2) ≤ dAbsCycle ℓ :=
  le_csInf hne fun _ hr => (admissibleCycle_gt_all_l hℓ hr).le

end BinaryCycleSpace

/-! ### Part 4: Self-Contained Euler Tour Existence & Path Potential Lemma -/

section EulerAndPaths

variable {V : Type*} [DecidableEq V]

/-- **Path Potential Lemma (`CYCLES.md` §3):**
For any simple path of length `j ≥ 1` with `j` distinct edges `e_0, ..., e_{j-1}` and `j - 1`
distinct internal vertices `w_1, ..., w_{j-1}` (with `w_k ∈ e_{k-1} ∩ e_k` for `1 ≤ k ≤ j - 1`),
for any edge subset `H` of the path edges and `v_int = |vertsOf H ∩ internals|`:
- If `H.card < j`, then `H.card ≤ v_int` (hence `(ℓ - 2) * H.card ≤ ℓ * v_int`);
- If `H.card = j`, then `v_int = j - 1` (hence `(ℓ - 2) * H.card - ℓ * v_int = ℓ - 2 * j`). -/
lemma path_potential_bound {ℓ j : ℕ} (hℓ : 3 ≤ ℓ) (hj : 1 ≤ j)
    (eP : Fin j ↪ Finset V) (wP : Fin (j - 1) ↪ V)
    (hincL : ∀ k : Fin (j - 1), wP k ∈ eP ⟨k.1, by omega⟩)
    (hincR : ∀ k : Fin (j - 1), wP k ∈ eP ⟨k.1 + 1, by omega⟩)
    {H : Finset (Finset V)} (hH : H ⊆ Finset.univ.image eP) :
    let vInt := (vertsOf H ∩ Finset.univ.image wP).card
    (H.card < j → (ℓ - 2) * H.card ≤ ℓ * vInt) ∧
    (H.card = j → (ℓ - 2) * H.card + 2 * j ≤ ℓ * vInt + ℓ) := by
  classical
  intro vInt
  have hcard_all : (Finset.univ.image eP).card = j := by
    rw [Finset.card_image_of_injective _ eP.injective, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro hlt
    -- There exists a missing edge index `r : Fin j` with `eP r ∉ H`!
    have hex_miss : ∃ r : Fin j, eP r ∉ H := by
      by_contra hall; push Not at hall
      have hsub : Finset.univ.image eP ⊆ H := fun e he => by
        rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩; exact hall r
      have := Finset.card_le_card hsub; rw [hcard_all] at this; omega
    obtain ⟨r, hr_miss⟩ := hex_miss
    -- Map each `i : Fin j` with `eP i ∈ H` to `wP ⟨i, _⟩` if `i < r` else `wP ⟨i - 1, _⟩`!
    let idxH : Finset (Fin j) := Finset.univ.filter (fun i => eP i ∈ H)
    have hidx_card : idxH.card = H.card := by
      have himg : idxH.image eP = H := by
        ext e; simp only [idxH, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hEq⟩ => hEq ▸ hi, fun he => by
          rcases Finset.mem_image.mp (hH he) with ⟨i, _, rfl⟩; exact ⟨i, he, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ eP.injective]
    by_cases hj1 : j = 1
    · have hH0 : H.card = 0 := by omega
      rw [hH0, mul_zero]; exact Nat.zero_le _
    · have hjm1 : 1 ≤ j - 1 := by omega
      let psi (i : Fin j) : Fin (j - 1) :=
        if h1 : i.1 < r.1 then ⟨i.1, by omega⟩
        else if h2 : r.1 < i.1 then ⟨i.1 - 1, by omega⟩
        else ⟨0, by omega⟩
      have hpsi_inj : Set.InjOn psi ↑idxH := by
        intro i₁ h1 i₂ h2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
        have hne1 : i₁ ≠ r := fun h => hr_miss (h ▸ h1.2)
        have hne2 : i₂ ≠ r := fun h => hr_miss (h ▸ h2.2)
        have h1v : i₁.1 < r.1 ∨ r.1 < i₁.1 := Nat.lt_or_gt_of_ne (fun h => hne1 (Fin.ext h))
        have h2v : i₂.1 < r.1 ∨ r.1 < i₂.1 := Nat.lt_or_gt_of_ne (fun h => hne2 (Fin.ext h))
        have hv := congrArg Fin.val heq
        rcases h1v with h1lt | h1gt <;> rcases h2v with h2lt | h2gt
        · simp only [psi, h1lt, h2lt, ↓reduceDIte] at hv; exact Fin.ext hv
        · simp only [psi, h1lt, h2gt, Nat.not_lt.mpr (le_of_lt h2gt), ↓reduceDIte] at hv; omega
        · simp only [psi, h1gt, h2lt, Nat.not_lt.mpr (le_of_lt h1gt), ↓reduceDIte] at hv; omega
        · simp only [psi, h1gt, h2gt, Nat.not_lt.mpr (le_of_lt h1gt), Nat.not_lt.mpr (le_of_lt h2gt), ↓reduceDIte] at hv
          exact Fin.ext (by omega)
      have hpsi_mem : idxH.image (wP ∘ psi) ⊆ vertsOf H ∩ Finset.univ.image wP := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨_, heiH⟩
        refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem wP (Finset.mem_univ _)⟩
        have hne : i ≠ r := fun h => hr_miss (h ▸ heiH)
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt' | hgt'
        · refine mem_vertsOf_iff.mpr ⟨eP i, heiH, ?_⟩
          simp only [Function.comp_apply, psi, hlt', ↓reduceDIte]
          exact hincL ⟨i.1, by omega⟩
        · refine mem_vertsOf_iff.mpr ⟨eP i, heiH, ?_⟩
          simp only [Function.comp_apply, psi, Nat.not_lt.mpr (le_of_lt hgt'), hgt', ↓reduceDIte]
          have hidx_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin j) = i := Fin.ext (by dsimp only; omega)
          have hmem := hincR ⟨i.1 - 1, by omega⟩
          rwa [hidx_eq] at hmem
      have hle_v : H.card ≤ vInt := by
        rw [← hidx_card, ← Finset.card_image_of_injOn (wP.injective.injOn.comp hpsi_inj (fun _ _ => Set.mem_univ _))]
        exact Finset.card_le_card hpsi_mem
      have h1 : (ℓ - 2) * H.card ≤ ℓ * H.card := Nat.mul_le_mul_right H.card (by omega)
      exact h1.trans (Nat.mul_le_mul_left ℓ hle_v)
  · intro heq
    have hH_eq : H = Finset.univ.image eP :=
      Finset.eq_of_subset_of_card_le hH (by rw [hcard_all, heq])
    have hsub_all : Finset.univ.image wP ⊆ vertsOf H ∩ Finset.univ.image wP := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      have hk : k.1 < j := Nat.lt_of_lt_of_le k.2 (Nat.sub_le j 1)
      have he_in : eP ⟨k.1, hk⟩ ∈ H := by
        rw [hH_eq]; exact Finset.mem_image_of_mem eP (Finset.mem_univ _)
      exact Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨eP ⟨k.1, hk⟩, he_in, hincL k⟩, hv⟩
    have hv_ge : j - 1 ≤ vInt := by
      have := Finset.card_le_card hsub_all
      rwa [Finset.card_image_of_injective _ wP.injective, Finset.card_univ, Fintype.card_fin] at this
    rw [heq]
    have hmul : ℓ * (j - 1) ≤ ℓ * vInt := Nat.mul_le_mul_left ℓ hv_ge
    have hsub_l : ℓ * (j - 1) + ℓ = ℓ * j := by
      have : j - 1 + 1 = j := by omega
      calc ℓ * (j - 1) + ℓ = ℓ * (j - 1 + 1) := by ring
        _ = ℓ * j := by rw [this]
    have hsub_l2 : (ℓ - 2) * j + 2 * j = ℓ * j := by
      rw [← add_mul, show ℓ - 2 + 2 = ℓ by omega]
    nlinarith

/-- Circular Euler tour of a simple edge set `E`: a map `X : Fin M → V` whose consecutive pairs
`{X i, X (finNext i)}` form a bijection from `Fin M` onto `E` (with `X i ≠ X (finNext i)`). -/
def IsEulerTour (E : Finset (Finset V)) {M : ℕ} (X : Fin M → V) : Prop :=
  (∀ i : Fin M, X i ≠ X (finNext i)) ∧
  Function.Injective (fun i : Fin M => ({X i, X (finNext i)} : Finset V)) ∧
  (Finset.univ : Finset (Fin M)).image (fun i => ({X i, X (finNext i)} : Finset V)) = E

set_option maxHeartbeats 800000 in
/-- **Self-Contained Hierholzer Euler-Tour Theorem:**
Every nonempty finite simple graph `E` that is connected on `vertsOf E` and has even degree at
every vertex admits an Euler tour `X : Fin E.card → V` (with `3 ≤ E.card`). -/
theorem exists_euler_tour_of_connected_even {E : Finset (Finset V)}
    (hSim : IsSimpleEdgeSet E) (hne : E.Nonempty)
    (hConn : IsGraphConnectedOn E (vertsOf E)) (hEven : ∀ v, Even (degOf E v)) :
    3 ≤ E.card ∧ ∃ X : Fin E.card → V, IsEulerTour E X := by
  classical
  -- Helper 1: Given any even-degree simple graph `F` and an edge `{u, v} ∈ F`, there exists a
  -- nonempty closed trail `(u :: xs)` (`xs ≠ []`) with `last = u` and distinct edges in `F`!
  have hex_closed_trail : ∀ (F : Finset (Finset V)), IsSimpleEdgeSet F →
      (∀ x, Even (degOf F x)) → ∀ {u v : V}, ({u, v} : Finset V) ∈ F →
      ∃ (L : List V), 3 ≤ L.length ∧
        (∀ i : Fin L.length, L[i] ≠ L[finNext i]) ∧
        (List.ofFn (fun i : Fin L.length => ({L[i], L[finNext i]} : Finset V))).Nodup ∧
        (∀ i : Fin L.length, ({L[i], L[finNext i]} : Finset V) ∈ F) ∧
        u ∈ L := by
    intro F hSimF hEvenF u v huv
    -- Greedy trail extension: maintain a list `p = [x_k, ..., x_1, u]` (reversed!) of visited vertices
    -- with `x_k ≠ u`, distinct edges `E_p ⊆ F`, and induct on `(F \ E_p).card`!
    -- Even simpler: prove by strong induction on `n = (F \ E_p).card` that any simple edge-disjoint
    -- open trail `p` from `u` to `cur ≠ u` in `F` can be completed to a closed trail at `u`!
    have hcomplete : ∀ (n : ℕ) (p : List V) (E_p : Finset (Finset V)),
        (F \ E_p).card ≤ n →
        E_p ⊆ F →
        2 ≤ p.length →
        p.head? = some u →
        (∃ cur, p.getLast? = some cur ∧ cur ≠ u ∧
          (∀ w, Even (degOf (F \ E_p) w) ↔ (w ≠ u ∧ w ≠ cur))) →
        (∀ i : Fin (p.length - 1), ({p[i.1]'(by omega), p[i.1 + 1]'(by omega)} : Finset V) ∈ E_p) →
        (∀ i : Fin (p.length - 1), p[i.1]'(by omega) ≠ p[i.1 + 1]'(by omega)) →
        (List.ofFn (fun i : Fin (p.length - 1) =>
          ({p[i.1]'(by omega), p[i.1 + 1]'(by omega)} : Finset V))).Nodup →
        E_p.card = p.length - 1 →
        ∃ (L : List V), 3 ≤ L.length ∧
          (∀ i : Fin L.length, L[i] ≠ L[finNext i]) ∧
          (List.ofFn (fun i : Fin L.length => ({L[i], L[finNext i]} : Finset V))).Nodup ∧
          (∀ i : Fin L.length, ({L[i], L[finNext i]} : Finset V) ∈ F) ∧
          u ∈ L := by
      intro n; induction n with
      | zero =>
        intro p E_p hrem _ _ _ ⟨cur, _, hne_cu, hpar⟩ _ _ _ _
        have h0 : F \ E_p = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
        have hev : Even (degOf (F \ E_p) cur) := by rw [h0]; simp [degOf]
        exact absurd ((hpar cur).mp hev).2 (not_not.mpr rfl)
      | succ n ih =>
        intro p E_p hrem hsub hp2 hhead ⟨cur, hlast, hne_cu, hpar⟩ hmem hne_step hnd hcard
        -- `degOf (F \ E_p) cur` is ODD, hence `≥ 1`! Pick an unused edge `{cur, nxt} ∈ F \ E_p`!
        have hcur_odd : ¬ Even (degOf (F \ E_p) cur) := fun h => ((hpar cur).mp h).2 rfl
        have hcur_pos : 0 < degOf (F \ E_p) cur := by
          by_contra h0; apply hcur_odd; rw [show degOf (F \ E_p) cur = 0 by omega]; exact ⟨0, rfl⟩
        obtain ⟨e_nxt, he_filt⟩ := Finset.card_pos.mp hcur_pos
        rcases Finset.mem_filter.mp he_filt with ⟨he_sdiff, hcur_in⟩
        rcases Finset.mem_sdiff.mp he_sdiff with ⟨heF, heNotEp⟩
        obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair (hSimF e_nxt heF)
        have hex_nxt : ∃ nxt, nxt ≠ cur ∧ ({cur, nxt} : Finset V) = {a, b} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcur_in
          rcases hcur_in with rfl | rfl
          · exact ⟨b, hab.symm, rfl⟩
          · exact ⟨a, hab, Finset.pair_comm _ _⟩
        obtain ⟨nxt, hnxt_ne, hpair_eq⟩ := hex_nxt
        have he_in_F : ({cur, nxt} : Finset V) ∈ F := hpair_eq ▸ heF
        have he_not_Ep : ({cur, nxt} : Finset V) ∉ E_p := hpair_eq ▸ heNotEp
        have hlast_val : p[p.length - 1]'(by omega) = cur := by
          rw [List.getLast?_eq_getElem?] at hlast
          rw [List.getElem?_eq_getElem (by omega)] at hlast
          exact Option.some.inj hlast
        have hhead_val : p[0]'(by omega) = u := by
          cases p with
          | nil => simp at hp2
          | cons a' r' => simp at hhead; exact hhead
        by_cases hclose : nxt = u
        · -- Closed the trail back to `u`! `L = p`!
          subst nxt
          have hp3 : 3 ≤ p.length := by
            by_contra hlt
            have hp2eq : p.length = 2 := by omega
            have h0_mem := hmem ⟨0, by omega⟩
            have hp0 : p[0]'(by omega) = u := hhead_val
            have hp1 : p[1]'(by omega) = cur := by simpa [hp2eq] using hlast_val
            rw [hp0, hp1] at h0_mem
            exact he_not_Ep (by rwa [Finset.pair_comm])
          have hp_at : ∀ (k : Fin p.length) (m : ℕ) (hm : m < p.length), k.1 = m → p[k] = p[m]'hm := by
            intro k m hm h; cases k; simp_all
          refine ⟨p, hp3, ?_, ?_, ?_, ?_⟩
          · intro i
            by_cases hlast_i : i.1 + 1 < p.length
            · rw [hp_at i i.1 i.2 rfl, hp_at (finNext i) (i.1 + 1) hlast_i (Nat.mod_eq_of_lt hlast_i)]
              exact hne_step ⟨i.1, by omega⟩
            · have hi_eq : i.1 = p.length - 1 := by omega
              have hnext : (finNext i).1 = 0 := by
                dsimp [finNext]; rw [show i.1 + 1 = p.length by omega, Nat.mod_self]
              rw [hp_at i (p.length - 1) (by omega) hi_eq, hp_at (finNext i) 0 (by omega) hnext,
                hlast_val, hhead_val]
              exact hnxt_ne.symm
          · rw [List.nodup_ofFn]
            intro i j hij
            dsimp only at hij
            by_cases hi : i.1 + 1 < p.length <;> by_cases hj : j.1 + 1 < p.length
            · rw [hp_at i i.1 i.2 rfl, hp_at (finNext i) (i.1 + 1) hi (Nat.mod_eq_of_lt hi),
                hp_at j j.1 j.2 rfl, hp_at (finNext j) (j.1 + 1) hj (Nat.mod_eq_of_lt hj)] at hij
              have h := (List.nodup_ofFn.mp hnd) (a₁ := (⟨i.1, by omega⟩ : Fin (p.length - 1)))
                (a₂ := (⟨j.1, by omega⟩ : Fin (p.length - 1))) hij
              exact Fin.ext (Fin.mk.inj h)
            · exfalso
              have hj_eq : j.1 = p.length - 1 := by omega
              have hnj : (finNext j).1 = 0 := by dsimp [finNext]; rw [show j.1 + 1 = p.length by omega, Nat.mod_self]
              rw [hp_at i i.1 i.2 rfl, hp_at (finNext i) (i.1 + 1) hi (Nat.mod_eq_of_lt hi),
                hp_at j (p.length - 1) (by omega) hj_eq, hp_at (finNext j) 0 (by omega) hnj,
                hlast_val, hhead_val] at hij
              exact he_not_Ep (hij ▸ hmem ⟨i.1, by omega⟩)
            · exfalso
              have hi_eq : i.1 = p.length - 1 := by omega
              have hni : (finNext i).1 = 0 := by dsimp [finNext]; rw [show i.1 + 1 = p.length by omega, Nat.mod_self]
              rw [hp_at i (p.length - 1) (by omega) hi_eq, hp_at (finNext i) 0 (by omega) hni,
                hp_at j j.1 j.2 rfl, hp_at (finNext j) (j.1 + 1) hj (Nat.mod_eq_of_lt hj),
                hlast_val, hhead_val] at hij
              exact he_not_Ep (hij.symm ▸ hmem ⟨j.1, by omega⟩)
            · exact Fin.ext (by omega)
          · intro i
            by_cases hi : i.1 + 1 < p.length
            · rw [hp_at i i.1 i.2 rfl, hp_at (finNext i) (i.1 + 1) hi (Nat.mod_eq_of_lt hi)]
              exact hsub (hmem ⟨i.1, by omega⟩)
            · have hi_eq : i.1 = p.length - 1 := by omega
              have hni : (finNext i).1 = 0 := by dsimp [finNext]; rw [show i.1 + 1 = p.length by omega, Nat.mod_self]
              rw [hp_at i (p.length - 1) (by omega) hi_eq, hp_at (finNext i) 0 (by omega) hni,
                hlast_val, hhead_val]
              exact he_in_F
          · rw [← hhead_val]; exact List.getElem_mem (by omega)
        · -- Extend trail: `p' = p ++ [nxt]`, `E_p' = insert {cur, nxt} E_p`!
          let p' := p ++ [nxt]
          let E_p' := insert ({cur, nxt} : Finset V) E_p
          have hsub' : E_p' ⊆ F := Finset.insert_subset_iff.mpr ⟨he_in_F, hsub⟩
          have hrem' : (F \ E_p').card ≤ n := by
            have hEq : F \ E_p' = (F \ E_p).erase {cur, nxt} := by
              ext x; simp [E_p', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
            rw [hEq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨he_in_F, he_not_Ep⟩)]; omega
          have hp'_len : p'.length = p.length + 1 := by simp [p']
          have hpar' : ∀ w, Even (degOf (F \ E_p') w) ↔ (w ≠ u ∧ w ≠ nxt) := by
            intro w
            have hEq : F \ E_p' = (F \ E_p).erase {cur, nxt} := by
              ext x; simp [E_p', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
            have hdeg_rel : degOf (F \ E_p) w = degOf (F \ E_p') w + if w ∈ ({cur, nxt} : Finset V) then 1 else 0 := by
              unfold degOf; rw [hEq]
              have hm : ({cur, nxt} : Finset V) ∈ F \ E_p := Finset.mem_sdiff.mpr ⟨he_in_F, he_not_Ep⟩
              by_cases hw : w ∈ ({cur, nxt} : Finset V)
              · rw [ite_eq_left_iff.mpr (fun h => absurd hw h), Finset.filter_erase,
                  Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hm, hw⟩)]
                have hpos : 1 ≤ ((F \ E_p).filter (w ∈ ·)).card :=
                  Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hm, hw⟩⟩
                omega
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hw), add_zero]; congr 1
                ext e; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun h => hw (h ▸ h2), h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
            have hp_w := hpar w
            by_cases hw_c : w = cur
            · subst hw_c
              have : w ∈ ({w, nxt} : Finset V) := by simp
              rw [ite_eq_left_iff.mpr (fun h => absurd this h)] at hdeg_rel
              have hnotEv : ¬ Even (degOf (F \ E_p) w) := fun h => (hp_w.mp h).2 rfl
              have hEv' : Even (degOf (F \ E_p') w) := by
                rcases Nat.even_or_odd (degOf (F \ E_p') w) with h | ⟨k, hk⟩
                · exact h
                · exfalso; apply hnotEv; exact ⟨k + 1, by omega⟩
              exact ⟨fun _ => ⟨hne_cu, hnxt_ne.symm⟩, fun _ => hEv'⟩
            · by_cases hw_n : w = nxt
              · subst hw_n
                have : w ∈ ({cur, w} : Finset V) := by simp
                rw [ite_eq_left_iff.mpr (fun h => absurd this h)] at hdeg_rel
                have hEv : Even (degOf (F \ E_p) w) := hp_w.mpr ⟨hclose, hw_c⟩
                have hnotEv' : ¬ Even (degOf (F \ E_p') w) := by
                  rintro ⟨a, ha⟩; rcases hEv with ⟨b, hb⟩; omega
                exact ⟨fun h => absurd h hnotEv', fun h => absurd rfl h.2⟩
              · have hnot : w ∉ ({cur, nxt} : Finset V) := by simp [hw_c, hw_n]
                rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), add_zero] at hdeg_rel
                rw [← hdeg_rel, hp_w]
                exact ⟨fun ⟨h1, _⟩ => ⟨h1, hw_n⟩, fun ⟨h1, _⟩ => ⟨h1, hw_c⟩⟩
          have hp'_lt : ∀ (m : ℕ) (hm : m < p.length), p'[m]'(by omega) = p[m]'hm := fun m hm =>
            List.getElem_append_left hm
          have hp'_last : p'[p.length]'(by omega) = nxt := by
            dsimp only [p']; rw [List.getElem_append_right le_rfl]; simp
          apply ih p' E_p' hrem' hsub' (by omega)
          · cases p with
            | nil => simp at hp2
            | cons a' r' => simpa [p'] using hhead
          · refine ⟨nxt, by simp [p'], hclose, hpar'⟩
          · intro i
            by_cases hi : i.1 < p.length - 1
            · rw [hp'_lt i.1 (by omega), hp'_lt (i.1 + 1) (by omega)]
              exact Finset.mem_insert_of_mem (hmem ⟨i.1, hi⟩)
            · have hi_eq : i.1 = p.length - 1 := by omega
              have h1 : p'[i.1]'(by omega) = cur := by rw [hp'_lt i.1 (by omega)]; simpa [hi_eq] using hlast_val
              have h2 : p'[i.1 + 1]'(by omega) = nxt := by
                have heq : i.1 + 1 = p.length := by omega
                simpa [heq] using hp'_last
              rw [h1, h2]; exact Finset.mem_insert_self _ _
          · intro i
            by_cases hi : i.1 < p.length - 1
            · rw [hp'_lt i.1 (by omega), hp'_lt (i.1 + 1) (by omega)]
              exact hne_step ⟨i.1, hi⟩
            · have hi_eq : i.1 = p.length - 1 := by omega
              have h1 : p'[i.1]'(by omega) = cur := by rw [hp'_lt i.1 (by omega)]; simpa [hi_eq] using hlast_val
              have h2 : p'[i.1 + 1]'(by omega) = nxt := by
                have heq : i.1 + 1 = p.length := by omega
                simpa [heq] using hp'_last
              rw [h1, h2]; exact hnxt_ne.symm
          · rw [List.nodup_ofFn]; intro i j hij
            dsimp only at hij
            by_cases hi : i.1 < p.length - 1 <;> by_cases hj : j.1 < p.length - 1
            · rw [hp'_lt i.1 (by omega), hp'_lt (i.1 + 1) (by omega),
                hp'_lt j.1 (by omega), hp'_lt (j.1 + 1) (by omega)] at hij
              have h := (List.nodup_ofFn.mp hnd) (a₁ := (⟨i.1, hi⟩ : Fin (p.length - 1)))
                (a₂ := (⟨j.1, hj⟩ : Fin (p.length - 1))) hij
              exact Fin.ext (Fin.mk.inj h)
            · exfalso
              have hj_eq : j.1 = p.length - 1 := by omega
              have h1 : p'[j.1]'(by omega) = cur := by rw [hp'_lt j.1 (by omega)]; simpa [hj_eq] using hlast_val
              have h2 : p'[j.1 + 1]'(by omega) = nxt := by
                have heq : j.1 + 1 = p.length := by omega
                simpa [heq] using hp'_last
              rw [hp'_lt i.1 (by omega), hp'_lt (i.1 + 1) (by omega), h1, h2] at hij
              exact he_not_Ep (hij ▸ hmem ⟨i.1, hi⟩)
            · exfalso
              have hi_eq : i.1 = p.length - 1 := by omega
              have h1 : p'[i.1]'(by omega) = cur := by rw [hp'_lt i.1 (by omega)]; simpa [hi_eq] using hlast_val
              have h2 : p'[i.1 + 1]'(by omega) = nxt := by
                have heq : i.1 + 1 = p.length := by omega
                simpa [heq] using hp'_last
              rw [hp'_lt j.1 (by omega), hp'_lt (j.1 + 1) (by omega), h1, h2] at hij
              exact he_not_Ep (hij.symm ▸ hmem ⟨j.1, hj⟩)
            · exact Fin.ext (by omega)
          · rw [Finset.card_insert_of_notMem he_not_Ep, hcard, hp'_len]; omega
    -- Start `hcomplete` with `p = [u, v]`, `E_p = {{u, v}}`:
    have huv_ne : u ≠ v := by
      have h2 := hSimF {u, v} huv; intro h; subst h; simp at h2
    refine hcomplete (F \ {{u, v}}).card [u, v] {{u, v}} le_rfl (Finset.singleton_subset_iff.mpr huv)
      le_rfl rfl ⟨v, rfl, huv_ne.symm, ?_⟩ ?_ ?_ ?_ (by simp)
    · intro w
      have hEq : F \ {{u, v}} = F.erase {u, v} := Finset.sdiff_singleton_eq_erase {u, v} F
      have hdeg_rel : degOf F w = degOf (F \ {{u, v}}) w + if w ∈ ({u, v} : Finset V) then 1 else 0 := by
        unfold degOf; rw [hEq]
        by_cases hw : w ∈ ({u, v} : Finset V)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hw h), Finset.filter_erase,
            Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨huv, hw⟩)]
          have hpos : 1 ≤ (F.filter (w ∈ ·)).card := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨huv, hw⟩⟩
          omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hw), add_zero]; congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun h => hw (h ▸ h2), h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
      obtain ⟨k, hk⟩ := hEvenF w
      by_cases hw : w ∈ ({u, v} : Finset V)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hw h)] at hdeg_rel
        have hnotEv : ¬ Even (degOf (F \ {{u, v}}) w) := by rintro ⟨a, ha⟩; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        exact ⟨fun h => absurd h hnotEv, fun ⟨h1, h2⟩ => hw.elim (fun h => absurd h h1) (fun h => absurd h h2)⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hw), add_zero] at hdeg_rel
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨fun _ => hw, fun _ => ⟨k, by omega⟩⟩
    · intro i; fin_cases i; simp
    · intro i; fin_cases i; simp [huv_ne]
    · rw [List.nodup_ofFn]; intro i j _; fin_cases i; fin_cases j; rfl
  -- Helper 2: Splicing! Given ANY closed trail `L` in `E`, if its edge set `E_L ⊂ E`, find an edge
  -- in `E \ E_L` incident to some vertex `w ∈ L`, find a closed trail `L₂` in `E \ E_L` through `w`,
  -- rotate both to start at `w`, and concatenate `L_rot ++ L₂_rot`! Induct on `(E \ E_L).card`!
  have hrotate : ∀ (L : List V) (w : V), 3 ≤ L.length → w ∈ L →
      (∀ i : Fin L.length, L[i] ≠ L[finNext i]) →
      (List.ofFn (fun i : Fin L.length => ({L[i], L[finNext i]} : Finset V))).Nodup →
      ∃ L' : List V, L'.length = L.length ∧ L'.head? = some w ∧
        (∀ i : Fin L'.length, L'[i] ≠ L'[finNext i]) ∧
        (List.ofFn (fun i : Fin L'.length => ({L'[i], L'[finNext i]} : Finset V))).Nodup ∧
        (Finset.univ.image (fun i : Fin L'.length => ({L'[i], L'[finNext i]} : Finset V))) =
        (Finset.univ.image (fun i : Fin L.length => ({L[i], L[finNext i]} : Finset V))) := by
    intro L w hL3 hw hne_L hnd_L
    obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hw
    let L' := List.ofFn (fun i : Fin L.length => L[(k + i.1) % L.length]'(Nat.mod_lt _ (by omega)))
    have hlen : L'.length = L.length := List.length_ofFn
    let shift : Fin L'.length ≃ Fin L.length :=
      { toFun := fun i => ⟨(k + i.1) % L.length, Nat.mod_lt _ (by omega)⟩
        invFun := fun j => ⟨(j.1 + L.length - k) % L.length, by rw [hlen]; exact Nat.mod_lt _ (by omega)⟩
        left_inv := fun i => by
          apply Fin.ext; dsimp only
          have h1 : (k + i.1) % L.length + L.length - k = ((k + i.1) % L.length) + (L.length - k) := by omega
          rw [h1, Nat.mod_add_mod]
          have h2 : k + i.1 + (L.length - k) = i.1 + L.length := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        right_inv := fun j => by
          apply Fin.ext; dsimp only
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : k + (j.1 + L.length - k) = j.1 + L.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2] }
    have hL'_at : ∀ i : Fin L'.length, L'[i] = L[shift i] := fun i => by
      simp [L', shift]
    have hshift_next : ∀ i : Fin L'.length, shift (finNext i) = finNext (shift i) := fun i => by
      apply Fin.ext; dsimp [shift, finNext]
      set a := i.1
      rw [hlen, Nat.add_mod k, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod _ 1, Nat.mod_mod,
        ← Nat.add_mod, add_assoc]
    have hL'_next : ∀ i : Fin L'.length, L'[finNext i] = L[finNext (shift i)] := fun i =>
      (hL'_at (finNext i)).trans (congrArg (fun x : Fin L.length => L[x]) (hshift_next i))
    refine ⟨L', hlen, ?_, ?_, ?_, ?_⟩
    · have h0 : L'[0]'(by omega) = w := by
        simpa [L', Nat.mod_eq_of_lt hk] using hLk
      cases hLeq : L' with
      | nil => simp [hLeq] at hlen; omega
      | cons a r => simp [hLeq] at h0 ⊢; exact h0
    · intro i
      rw [hL'_at i, hL'_next i]; exact hne_L (shift i)
    · rw [List.nodup_ofFn]; intro i j hij
      dsimp only at hij
      rw [hL'_at i, hL'_next i, hL'_at j, hL'_next j] at hij
      exact shift.injective ((List.nodup_ofFn.mp hnd_L) hij)
    · ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; refine ⟨shift i, ?_⟩
        rw [hL'_at i, hL'_next i]
      · rintro ⟨j, rfl⟩; refine ⟨shift.symm j, ?_⟩
        rw [hL'_at (shift.symm j), hL'_next (shift.symm j),
          congrArg (fun x : Fin L.length => L[x]) (shift.apply_symm_apply j),
          congrArg (fun x : Fin L.length => L[finNext x]) (shift.apply_symm_apply j)]
  have hgrow : ∀ (n : ℕ) (L : List V),
      let E_L := Finset.univ.image (fun i : Fin L.length => ({L[i], L[finNext i]} : Finset V))
      (E \ E_L).card ≤ n →
      3 ≤ L.length →
      (∀ i : Fin L.length, L[i] ≠ L[finNext i]) →
      (List.ofFn (fun i : Fin L.length => ({L[i], L[finNext i]} : Finset V))).Nodup →
      E_L ⊆ E →
      ∃ (M : ℕ) (X : Fin M → V), 3 ≤ M ∧ IsEulerTour E X := by
    intro n; induction n with
    | zero =>
      intro L E_L hrem hL3 hne_L hnd_L hsub
      have h0 : E \ E_L = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
      have hEq : E_L = E := Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp h0)
      exact ⟨L.length, fun i => L[i], hL3, hne_L, List.nodup_ofFn.mp hnd_L, hEq⟩
    | succ n ih =>
      intro L E_L hrem hL3 hne_L hnd_L hsub
      by_cases hfull : E \ E_L = ∅
      · have hEq : E_L = E := Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hfull)
        exact ⟨L.length, fun i => L[i], hL3, hne_L, List.nodup_ofFn.mp hnd_L, hEq⟩
      · -- Since `E` is connected and `E \ E_L` is nonempty, find an edge `{w, z} ∈ E \ E_L` with `w ∈ L`!
        have hEL_even : ∀ v, Even (degOf E_L v) := by
          intro v
          -- Each occurrence of `v` in `L` contributes 2 incident edges (`i` and `finPrev i`), distinct since `E_L` has distinct edges!
          have hbij : ((Finset.univ : Finset (Fin L.length)).filter (fun i => v = L[i] ∨ v = L[finNext i])).card =
              degOf E_L v := by
            unfold degOf E_L
            rw [Finset.filter_image, Finset.card_image_of_injective _ (List.nodup_ofFn.mp hnd_L)]
            congr 1; ext i; simp
          rw [← hbij]
          have hdisj : Disjoint ((Finset.univ : Finset (Fin L.length)).filter (fun i => v = L[i]))
              ((Finset.univ : Finset (Fin L.length)).filter (fun i => v = L[finNext i])) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            exact hne_L i ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hun : (Finset.univ : Finset (Fin L.length)).filter (fun i => v = L[i] ∨ v = L[finNext i]) =
              ((Finset.univ : Finset (Fin L.length)).filter (fun i => v = L[i])) ∪
              ((Finset.univ : Finset (Fin L.length)).filter (fun i => v = L[finNext i])) := by
            ext i; simp [Finset.mem_union, Finset.mem_filter]
          rw [hun, Finset.card_union_of_disjoint hdisj]
          have heq_c : ((Finset.univ : Finset (Fin L.length)).filter (fun i => v = L[finNext i])).card =
              ((Finset.univ : Finset (Fin L.length)).filter (fun i => v = L[i])).card := by
            refine Finset.card_bij (fun i _ => finNext i)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => finNext_inj (by omega) h)
              (fun j hj => ⟨finPrev j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hnp := finNext_finPrev (by omega) j
                have hv := (Finset.mem_filter.mp hj).2
                exact hv.trans (congrArg (fun k : Fin L.length => L[k]) hnp.symm)⟩, finNext_finPrev (by omega) j⟩)
          rw [heq_c]; exact ⟨_, rfl⟩
        have hrem_even : ∀ v, Even (degOf (E \ E_L) v) := by
          intro v
          have hadd : degOf (E \ E_L) v + degOf E_L v = degOf E v := by
            rw [← degOf_union_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
          obtain ⟨a, ha⟩ := hEven v; obtain ⟨b, hb⟩ := hEL_even v
          exact ⟨a - b, by omega⟩
        obtain ⟨e_rem, he_rem⟩ := Finset.ne_empty_iff_nonempty.mp hfull
        obtain ⟨x₀, y₀, _, hxy₀⟩ := edge_eq_pair (hSim e_rem (Finset.mem_sdiff.mp he_rem).1)
        have hx₀V : x₀ ∈ vertsOf E := mem_vertsOf_iff.mpr ⟨e_rem, (Finset.mem_sdiff.mp he_rem).1, hxy₀ ▸ by simp⟩
        have hL0V : L[0]'(by omega) ∈ vertsOf E :=
          mem_vertsOf_iff.mpr ⟨{L[0]'(by omega), L[finNext ⟨0, by omega⟩]},
            hsub (Finset.mem_image_of_mem _ (Finset.mem_univ _)), by simp⟩
        have hL0_in : L[0]'(by omega) ∈ L := List.getElem_mem (by omega)
        -- Walk along `hConn` from `L[0] ∈ L` to `x₀` to find the first edge in `E \ E_L` touching `L`!
        have hex_touch : ∃ w z, w ∈ L ∧ ({w, z} : Finset V) ∈ E \ E_L := by
          by_cases hx0L : x₀ ∈ L
          · exact ⟨x₀, y₀, hx0L, hxy₀ ▸ he_rem⟩
          · have hp := hConn (L[0]'(by omega)) hL0V x₀ hx₀V
            have hwalk : ∀ a b, Relation.ReflTransGen (edgeAdj E) a b → a ∈ L → b ∉ L →
                ∃ w z, w ∈ L ∧ ({w, z} : Finset V) ∈ E \ E_L := by
              intro a b hp'; induction hp' with
              | refl => intro ha hna; exact absurd ha hna
              | @tail p q _ hpq ih =>
                intro ha hnq
                by_cases hpL : p ∈ L
                · refine ⟨p, q, hpL, Finset.mem_sdiff.mpr ⟨hpq, fun hpqEL => hnq ?_⟩⟩
                  rcases Finset.mem_image.mp hpqEL with ⟨i, _, hi⟩
                  have hqm : q ∈ ({L[i], L[finNext i]} : Finset V) := hi ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
                  rcases hqm with rfl | rfl <;> exact List.getElem_mem _
                · exact ih ha hpL
            exact hwalk _ _ hp hL0_in hx0L
        obtain ⟨w, z, hwL, hwz⟩ := hex_touch
        obtain ⟨L₂, hL2_3, hne_L2, hnd_L2, hsub_L2, hwL2⟩ :=
          hex_closed_trail (E \ E_L) (fun e he => hSim e (Finset.mem_sdiff.mp he).1) hrem_even hwz
        obtain ⟨L₁', hL1'_len, hL1'_hd, hne_L1', hnd_L1', hE1'_eq⟩ := hrotate L w hL3 hwL hne_L hnd_L
        obtain ⟨L₂', hL2'_len, hL2'_hd, hne_L2', hnd_L2', hE2'_eq⟩ := hrotate L₂ w hL2_3 hwL2 hne_L2 hnd_L2
        -- Splice `L_new := L₁' ++ L₂'`! Its edge set is `E_L ∪ E_L2` (disjoint!)!
        let L_new := L₁' ++ L₂'
        have hL1'_0 : L₁'[0]'(by omega) = w := by
          have h1 : L₁'[0]? = some w := by rw [← List.head?_eq_getElem?]; exact hL1'_hd
          rw [List.getElem?_eq_getElem (by omega)] at h1; exact Option.some.inj h1
        have hL2'_0 : L₂'[0]'(by omega) = w := by
          have h1 : L₂'[0]? = some w := by rw [← List.head?_eq_getElem?]; exact hL2'_hd
          rw [List.getElem?_eq_getElem (by omega)] at h1; exact Option.some.inj h1
        have hnew_len : L_new.length = L₁'.length + L₂'.length := List.length_append
        -- Every cyclic edge of `L_new` is either a cyclic edge of `L₁'` or a cyclic edge of `L₂'`!
        have hget_new : ∀ (k : Fin L_new.length) (m : ℕ) (hm : m < L_new.length), k.1 = m → L_new[k] = L_new[m]'hm := by
          intro k m hm h; cases k; simp_all
        have hget_1 : ∀ (k : Fin L₁'.length) (m : ℕ) (hm : m < L₁'.length), k.1 = m → L₁'[k] = L₁'[m]'hm := by
          intro k m hm h; cases k; simp_all
        have hget_2 : ∀ (k : Fin L₂'.length) (m : ℕ) (hm : m < L₂'.length), k.1 = m → L₂'[k] = L₂'[m]'hm := by
          intro k m hm h; cases k; simp_all
        have hedge_map : ∀ i : Fin L_new.length,
            if hi : i.1 < L₁'.length then
              ({L_new[i], L_new[finNext i]} : Finset V) =
                {L₁'[(⟨i.1, hi⟩ : Fin L₁'.length)], L₁'[finNext (⟨i.1, hi⟩ : Fin L₁'.length)]}
            else
              ({L_new[i], L_new[finNext i]} : Finset V) =
                {L₂'[(⟨i.1 - L₁'.length, by omega⟩ : Fin L₂'.length)],
                 L₂'[finNext (⟨i.1 - L₁'.length, by omega⟩ : Fin L₂'.length)]} := by
          intro i
          split_ifs with hi
          · have h1 : L_new[i] = L₁'[(⟨i.1, hi⟩ : Fin L₁'.length)] := List.getElem_append_left hi
            by_cases hlast1 : i.1 + 1 < L₁'.length
            · have hni : (finNext i).1 = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have h2 : L_new[finNext i] = L₁'[i.1 + 1]'hlast1 := by
                rw [hget_new (finNext i) (i.1 + 1) (by omega) hni]; exact List.getElem_append_left hlast1
              have h3 : L₁'[finNext (⟨i.1, hi⟩ : Fin L₁'.length)] = L₁'[i.1 + 1]'hlast1 :=
                hget_1 _ (i.1 + 1) hlast1 (Nat.mod_eq_of_lt hlast1)
              rw [h1, h2, h3]
            · have hi_eq : i.1 + 1 = L₁'.length := by omega
              have hni : (finNext i).1 = L₁'.length := by
                dsimp [finNext]; rw [hi_eq, Nat.mod_eq_of_lt (by omega)]
              have h2 : L_new[finNext i] = w := by
                rw [hget_new (finNext i) L₁'.length (by omega) hni]
                dsimp only [L_new]; rw [List.getElem_append_right le_rfl]; simp [hL2'_0]
              have h3 : L₁'[finNext (⟨i.1, hi⟩ : Fin L₁'.length)] = w := by
                rw [hget_1 _ 0 (by omega) (by dsimp [finNext]; rw [hi_eq, Nat.mod_self])]; exact hL1'_0
              rw [h1, h2, h3]
          · have hge : L₁'.length ≤ i.1 := by omega
            have h1 : L_new[i] = L₂'[(⟨i.1 - L₁'.length, by omega⟩ : Fin L₂'.length)] :=
              List.getElem_append_right hge
            by_cases hlast2 : i.1 + 1 < L_new.length
            · have hni : (finNext i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlast2
              have h2 : L_new[finNext i] = L₂'[i.1 - L₁'.length + 1]'(by omega) := by
                rw [hget_new (finNext i) (i.1 + 1) hlast2 hni]
                dsimp only [L_new]; rw [List.getElem_append_right (by omega)]
                congr 1; omega
              have h3 : L₂'[finNext (⟨i.1 - L₁'.length, by omega⟩ : Fin L₂'.length)] =
                  L₂'[i.1 - L₁'.length + 1]'(by omega) :=
                hget_2 _ (i.1 - L₁'.length + 1) (by omega)
                  (by dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega))
              rw [h1, h2, h3]
            · have hi_eq : i.1 + 1 = L_new.length := by omega
              have hni : (finNext i).1 = 0 := by dsimp [finNext]; rw [hi_eq, Nat.mod_self]
              have h2 : L_new[finNext i] = w := by
                rw [hget_new (finNext i) 0 (by omega) hni]
                dsimp only [L_new]; rw [List.getElem_append_left (by omega)]; exact hL1'_0
              have h3 : L₂'[finNext (⟨i.1 - L₁'.length, by omega⟩ : Fin L₂'.length)] = w := by
                rw [hget_2 _ 0 (by omega) (by dsimp [finNext]; rw [show i.1 - L₁'.length + 1 = L₂'.length by omega, Nat.mod_self])]
                exact hL2'_0
              rw [h1, h2, h3]
        let E_L2 := Finset.univ.image (fun i : Fin L₂.length => ({L₂[i], L₂[finNext i]} : Finset V))
        have hE_L2_sub : E_L2 ⊆ E \ E_L := fun e he => by
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hsub_L2 i
        have hE_new_eq : Finset.univ.image (fun i : Fin L_new.length => ({L_new[i], L_new[finNext i]} : Finset V)) =
            E_L ∪ E_L2 := by
          ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨i, rfl⟩
            have hm := hedge_map i
            split_ifs at hm with hi
            · left; rw [hm, show E_L = Finset.univ.image (fun j : Fin L₁'.length => ({L₁'[j], L₁'[finNext j]} : Finset V)) from hE1'_eq.symm]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            · right; rw [hm, show E_L2 = Finset.univ.image (fun j : Fin L₂'.length => ({L₂'[j], L₂'[finNext j]} : Finset V)) from hE2'_eq.symm]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          · rintro (he1 | he2)
            · have he1' : e ∈ Finset.univ.image (fun j : Fin L₁'.length => ({L₁'[j], L₁'[finNext j]} : Finset V)) :=
                hE1'_eq.symm ▸ he1
              rcases Finset.mem_image.mp he1' with ⟨i, _, rfl⟩
              refine ⟨⟨i.1, by omega⟩, ?_⟩
              have hm := hedge_map ⟨i.1, by omega⟩
              simp only [i.2, ↓reduceDIte] at hm
              exact hm
            · have he2' : e ∈ Finset.univ.image (fun j : Fin L₂'.length => ({L₂'[j], L₂'[finNext j]} : Finset V)) :=
                hE2'_eq.symm ▸ he2
              rcases Finset.mem_image.mp he2' with ⟨i, _, rfl⟩
              refine ⟨⟨L₁'.length + i.1, by omega⟩, ?_⟩
              have hm := hedge_map ⟨L₁'.length + i.1, by omega⟩
              have hnot : ¬ (L₁'.length + i.1 < L₁'.length) := by omega
              simp only [hnot, ↓reduceDIte] at hm
              have hsub_eq : (⟨L₁'.length + i.1 - L₁'.length, by omega⟩ : Fin L₂'.length) = i :=
                Fin.ext (by dsimp only; omega)
              exact hm.trans (by
                rw [congrArg (fun k : Fin L₂'.length => L₂'[k]) hsub_eq,
                  congrArg (fun k : Fin L₂'.length => L₂'[finNext k]) hsub_eq])
        have hne_new : ∀ i : Fin L_new.length, L_new[i] ≠ L_new[finNext i] := fun i hEq => by
          have hm := hedge_map i
          split_ifs at hm with hi
          · have hcard2 := Finset.card_pair (hne_L1' ⟨i.1, hi⟩)
            rw [← hm, hEq] at hcard2; simp at hcard2
          · have hcard2 := Finset.card_pair (hne_L2' ⟨i.1 - L₁'.length, by omega⟩)
            rw [← hm, hEq] at hcard2; simp at hcard2
        have hnd_new : (List.ofFn (fun i : Fin L_new.length => ({L_new[i], L_new[finNext i]} : Finset V))).Nodup := by
          rw [List.nodup_ofFn]; intro i j hij
          dsimp only at hij
          have hmi := hedge_map i; have hmj := hedge_map j
          split_ifs at hmi with hi <;> split_ifs at hmj with hj
          · rw [hmi, hmj] at hij
            have h := (List.nodup_ofFn.mp hnd_L1') (a₁ := (⟨i.1, hi⟩ : Fin L₁'.length))
              (a₂ := (⟨j.1, hj⟩ : Fin L₁'.length)) hij
            exact Fin.ext (Fin.mk.inj h)
          · exfalso
            have h1 : ({L_new[i], L_new[finNext i]} : Finset V) ∈ E_L := by
              rw [hmi, show E_L = Finset.univ.image (fun k : Fin L₁'.length => ({L₁'[k], L₁'[finNext k]} : Finset V)) from hE1'_eq.symm]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have h2 : ({L_new[j], L_new[finNext j]} : Finset V) ∈ E \ E_L := hE_L2_sub (by
              rw [hmj, show E_L2 = Finset.univ.image (fun k : Fin L₂'.length => ({L₂'[k], L₂'[finNext k]} : Finset V)) from hE2'_eq.symm]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
            exact (Finset.mem_sdiff.mp h2).2 (hij ▸ h1)
          · exfalso
            have h1 : ({L_new[i], L_new[finNext i]} : Finset V) ∈ E \ E_L := hE_L2_sub (by
              rw [hmi, show E_L2 = Finset.univ.image (fun k : Fin L₂'.length => ({L₂'[k], L₂'[finNext k]} : Finset V)) from hE2'_eq.symm]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have h2 : ({L_new[j], L_new[finNext j]} : Finset V) ∈ E_L := by
              rw [hmj, show E_L = Finset.univ.image (fun k : Fin L₁'.length => ({L₁'[k], L₁'[finNext k]} : Finset V)) from hE1'_eq.symm]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            exact (Finset.mem_sdiff.mp h1).2 (hij ▸ h2)
          · rw [hmi, hmj] at hij
            have h := (List.nodup_ofFn.mp hnd_L2') (a₁ := (⟨i.1 - L₁'.length, by omega⟩ : Fin L₂'.length))
              (a₂ := (⟨j.1 - L₁'.length, by omega⟩ : Fin L₂'.length)) hij
            have hv : i.1 - L₁'.length = j.1 - L₁'.length := congrArg Fin.val h
            exact Fin.ext (by omega)
        have hL2_ne : E_L2.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩
        have hrem_lt : (E \ (E_L ∪ E_L2)).card < (E \ E_L).card := by
          have hsub_sd : E \ (E_L ∪ E_L2) ⊂ E \ E_L := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left, fun hEq => ?_⟩
            obtain ⟨e', he'⟩ := hL2_ne
            have h1 : e' ∈ E \ (E_L ∪ E_L2) := hEq.symm ▸ hE_L2_sub he'
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right _ he')
          exact Finset.card_lt_card hsub_sd
        refine ih L_new ?_ (by omega) hne_new hnd_new ?_
        · rw [hE_new_eq]; omega
        · rw [hE_new_eq]
          exact Finset.union_subset hsub (hE_L2_sub.trans Finset.sdiff_subset)
  -- Start `hgrow` from an initial closed trail `L₀` in `E`:
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨u₀, v₀, _, hEq₀⟩ := edge_eq_pair (hSim e₀ he₀)
  obtain ⟨L₀, hL0_3, hne_L0, hnd_L0, hsub_L0, _⟩ := hex_closed_trail E hSim hEven (hEq₀ ▸ he₀)
  obtain ⟨M, X, hM3, hTour⟩ := hgrow (E \ Finset.univ.image (fun i : Fin L₀.length => ({L₀[i], L₀[finNext i]} : Finset V))).card
    L₀ le_rfl hL0_3 hne_L0 hnd_L0 (fun e he => by rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩; exact hsub_L0 i)
  have hM_eq : M = E.card := by
    rw [← hTour.2.2, Finset.card_image_of_injective _ hTour.2.1, Finset.card_univ, Fintype.card_fin]
  subst hM_eq
  exact ⟨hM3, X, hTour⟩

end EulerAndPaths

/-! ### Part 5: Exact Upper Bound at `ℓ = 3` (via `UpperBoundAllQ`) -/

section UpperQ3

/-- Converting a `K_3`-decomposition (3-vertex cliques) into a `C_3`-decomposition (3-edge cycles). -/
lemma isCycleDecomp_three_of_isKqDecomp {V : Type*} [DecidableEq V]
    {E B : Finset (Finset V)} (hB : IsKqDecomp 3 E B) :
    IsCycleDecomp 3 E (B.image cliqueEdges) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨Q, hQB, rfl⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hB.1 Q hQB)
    let f : Fin 3 ↪ V := ⟨fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c, by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩
    refine ⟨le_rfl, f, ?_⟩
    ext e; simp only [mem_cliqueEdges_iff, cycleEdgesEmb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hsub, hcard⟩
      obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair hcard
      have hx := hsub (by simp : x ∈ ({x, y} : Finset V))
      have hy := hsub (by simp : y ∈ ({x, y} : Finset V))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, Finset.pair_comm _ _⟩
      · exact ⟨⟨0, by decide⟩, Finset.pair_comm _ _⟩
      · exact absurd rfl hxy
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, Finset.pair_comm _ _⟩
      · exact absurd rfl hxy
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp, Finset.card_pair hab⟩
      · exact ⟨fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp, Finset.card_pair hbc⟩
      · exact ⟨fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp, Finset.card_pair hac.symm⟩
  · ext e; simp [← hB.2.1]
  · intro C₁ h1 C₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨Q₁, hQ₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨Q₂, hQ₂, rfl⟩
    exact hB.2.2 Q₁ hQ₁ Q₂ hQ₂ (fun h => hne (h ▸ rfl))

theorem admissibleCycle_three_add_eps {ε : ℝ} (hε : 0 < ε) :
    AdmissibleCycle 3 ((3 : ℝ) / ((3 : ℝ) - 2) + ε) := by
  have h3 := UpperBoundAllQ.admissible_q_add_eps (q := 3) le_rfl hε
  have heq : ((3 : ℝ) / ((3 : ℝ) - 2) + ε) = (3 : ℝ) + ε := by norm_num
  rw [heq]
  refine ⟨h3.1, fun C₁ => ?_⟩
  obtain ⟨C₂, hC₂⟩ := h3.2 C₁
  refine ⟨C₂, fun E_L V_L hVL hDiv => ?_⟩
  obtain ⟨E_A, V_A, B₁, B₂, h1, h2, h3', hAbs, hDens⟩ :=
    hC₂ E_L V_L hVL hDiv.1 hDiv.2.1 (by simpa using hDiv.2.2.1) (by simpa using hDiv.2.2.2)
  exact ⟨E_A, V_A, B₁.image cliqueEdges, B₂.image cliqueEdges, h1, h2, h3',
    ⟨hAbs.1, hAbs.2.1, hAbs.2.2.1, hAbs.2.2.2.1, hAbs.2.2.2.2.1,
     isCycleDecomp_three_of_isKqDecomp hAbs.2.2.2.2.2.1,
     isCycleDecomp_three_of_isKqDecomp hAbs.2.2.2.2.2.2⟩, hDens⟩

end UpperQ3

/-! ### Part 6: Exact Upper Bound for All `ℓ ≥ 4` (Padding `Z`, Bouquet, Transformer Chain & Averaging) -/

section UpperGeFour

/-- Clean injective vertex allocator on `ℕ`, strictly above `base`. -/
def freshVtx (base tag idx : ℕ) : ℕ :=
  base + Nat.pair tag idx

lemma freshVtx_ge (base tag idx : ℕ) : base ≤ freshVtx base tag idx :=
  Nat.le_add_right _ _

lemma freshVtx_inj {base t₁ i₁ t₂ i₂ : ℕ}
    (h : freshVtx base t₁ i₁ = freshVtx base t₂ i₂) : t₁ = t₂ ∧ i₁ = i₂ := by
  unfold freshVtx at h
  exact Nat.pair_eq_pair.mp (Nat.add_left_cancel h)

lemma freshVtx_ne_of_tag {base t₁ i₁ t₂ i₂ : ℕ} (ht : t₁ ≠ t₂) :
    freshVtx base t₁ i₁ ≠ freshVtx base t₂ i₂ :=
  fun h => ht (freshVtx_inj h).1

lemma freshVtx_not_mem_of_gt {V_L : Finset ℕ} {base tag idx : ℕ}
    (hbase : ∀ v ∈ V_L, v < base) : freshVtx base tag idx ∉ V_L :=
  fun h => Nat.not_lt.mpr (freshVtx_ge base tag idx) (hbase _ h)

/-- Vertices along a path of length `j` from `u` to `w` with `j - 1` internal vertices `intV`. -/
def pathVerts {V : Type*} (u w : V) (j : ℕ) (intV : Fin (j - 1) → V) (k : Fin (j + 1)) : V :=
  if _ : k.1 = 0 then u
  else if _ : k.1 = j then w
  else intV ⟨k.1 - 1, by omega⟩

/-- Edge set of a path of length `j` from `u` to `w` with internal vertices `intV`. -/
def pathEdgeSet {V : Type*} [DecidableEq V] (u w : V) (j : ℕ) (intV : Fin (j - 1) → V) :
    Finset (Finset V) :=
  (Finset.univ : Finset (Fin j)).image fun i =>
    ({pathVerts u w j intV ⟨i.1, by omega⟩, pathVerts u w j intV ⟨i.1 + 1, by omega⟩} : Finset V)

lemma pathVerts_injective {V : Type*} {u w : V} {j : ℕ} (_hj : 1 ≤ j) (huw : u ≠ w)
    {intV : Fin (j - 1) → V} (hint_inj : Function.Injective intV)
    (hint_u : ∀ k, intV k ≠ u) (hint_w : ∀ k, intV k ≠ w) :
    Function.Injective (pathVerts u w j intV) := by
  intro a b hab
  unfold pathVerts at hab
  split_ifs at hab with ha0 hb0 hbj ha_j hb_j1 hb_j2
  · exact Fin.ext (by omega)
  · exact absurd hab huw
  · exact absurd hab.symm (hint_u _)
  · exact absurd hab.symm huw
  · exact Fin.ext (by omega)
  · exact absurd hab.symm (hint_w _)
  · exact absurd hab (hint_u _)
  · exact absurd hab (hint_w _)
  · have := Fin.mk.inj (hint_inj hab)
    exact Fin.ext (by omega)

lemma pathEdgeSet_simple {V : Type*} [DecidableEq V] {u w : V} {j : ℕ} (hj : 1 ≤ j) (huw : u ≠ w)
    {intV : Fin (j - 1) → V} (hint_inj : Function.Injective intV)
    (hint_u : ∀ k, intV k ≠ u) (hint_w : ∀ k, intV k ≠ w) :
    IsSimpleEdgeSet (pathEdgeSet u w j intV) := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  have hinj := pathVerts_injective hj huw hint_inj hint_u hint_w
  exact Finset.card_pair fun h => by
    have := Fin.mk.inj (hinj h); omega

lemma pathEdgeSet_verts_subset {V : Type*} [DecidableEq V] {u w : V} {j : ℕ}
    (intV : Fin (j - 1) → V) :
    vertsOf (pathEdgeSet u w j intV) ⊆ {u, w} ∪ Finset.univ.image intV := by
  intro x hx
  rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩
  rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
  have hmem : ∀ k : Fin (j + 1), pathVerts u w j intV k ∈ ({u, w} ∪ Finset.univ.image intV : Finset V) := by
    intro k; unfold pathVerts
    split_ifs
    · simp
    · simp
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
  rcases hxe with rfl | rfl <;> exact hmem _

lemma pathEdgeSet_edge_inj {V : Type*} [DecidableEq V] {u w : V} {j : ℕ} (hj : 1 ≤ j) (huw : u ≠ w)
    {intV : Fin (j - 1) → V} (hint_inj : Function.Injective intV)
    (hint_u : ∀ k, intV k ≠ u) (hint_w : ∀ k, intV k ≠ w) :
    Function.Injective (fun i : Fin j =>
      ({pathVerts u w j intV ⟨i.1, by omega⟩, pathVerts u w j intV ⟨i.1 + 1, by omega⟩} : Finset V)) := by
  have hinj := pathVerts_injective hj huw hint_inj hint_u hint_w
  intro a b hab
  dsimp only at hab
  have h1 : pathVerts u w j intV ⟨a.1, by omega⟩ ∈
      ({pathVerts u w j intV ⟨b.1, by omega⟩, pathVerts u w j intV ⟨b.1 + 1, by omega⟩} : Finset V) := by
    rw [← hab]; simp
  have h2 : pathVerts u w j intV ⟨a.1 + 1, by omega⟩ ∈
      ({pathVerts u w j intV ⟨b.1, by omega⟩, pathVerts u w j intV ⟨b.1 + 1, by omega⟩} : Finset V) := by
    rw [← hab]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1
  · exact Fin.ext (Fin.mk.inj (hinj h1))
  · rcases h2 with h2 | h2
    · have ha1 := Fin.mk.inj (hinj h1)
      have ha2 := Fin.mk.inj (hinj h2)
      omega
    · have ha2 := Fin.mk.inj (hinj h2)
      exact Fin.ext (by omega)

lemma pathEdgeSet_card {V : Type*} [DecidableEq V] {u w : V} {j : ℕ} (hj : 1 ≤ j) (huw : u ≠ w)
    {intV : Fin (j - 1) → V} (hint_inj : Function.Injective intV)
    (hint_u : ∀ k, intV k ≠ u) (hint_w : ∀ k, intV k ≠ w) :
    (pathEdgeSet u w j intV).card = j := by
  unfold pathEdgeSet
  rw [Finset.card_image_of_injective _ (pathEdgeSet_edge_inj hj huw hint_inj hint_u hint_w),
    Finset.card_univ, Fintype.card_fin]

/-- **2× Scaled Path Excess Inequality (`CYCLES.md` §3):**
For any simple path `P` of length `j ≥ 1` between `u ≠ w` with private interior `intV`,
any subgraph `H ⊆ P`, and nonnegative endpoint charges `aU, aW : ℤ` satisfying
`2 * (ℓ - 2 * j) ≤ aU + aW`, we have
`2 * ((ℓ - 2) * |H| - ℓ * |V(H) ∩ intV|) ≤ (if u ∈ V(H) then aU else 0) + (if w ∈ V(H) then aW else 0)`. -/
lemma pathEdgeSet_excess_le {V : Type*} [DecidableEq V] {ℓ j : ℕ} (hℓ : 3 ≤ ℓ) (hj : 1 ≤ j)
    {u w : V} (huw : u ≠ w) {intV : Fin (j - 1) → V}
    (hint_inj : Function.Injective intV)
    (hint_u : ∀ k, intV k ≠ u) (hint_w : ∀ k, intV k ≠ w)
    {H : Finset (Finset V)} (hH : H ⊆ pathEdgeSet u w j intV)
    {aU aW : ℤ} (haU : 0 ≤ aU) (haW : 0 ≤ aW)
    (hsum : 2 * ((ℓ : ℤ) - 2 * (j : ℤ)) ≤ aU + aW) :
    2 * (((ℓ : ℤ) - 2) * (H.card : ℤ) - (ℓ : ℤ) * ((vertsOf H ∩ Finset.univ.image intV).card : ℤ)) ≤
      (if u ∈ vertsOf H then aU else 0) + (if w ∈ vertsOf H then aW else 0) := by
  classical
  let eP : Fin j ↪ Finset V :=
    ⟨fun i => {pathVerts u w j intV ⟨i.1, by omega⟩, pathVerts u w j intV ⟨i.1 + 1, by omega⟩},
      pathEdgeSet_edge_inj hj huw hint_inj hint_u hint_w⟩
  let wP : Fin (j - 1) ↪ V := ⟨intV, hint_inj⟩
  have hincL : ∀ k : Fin (j - 1), wP k ∈ eP ⟨k.1, by omega⟩ := by
    intro k; simp only [eP, wP, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
    right; unfold pathVerts
    have h2 : ¬ (k.1 + 1 = j) := by omega
    simp [h2]
  have hincR : ∀ k : Fin (j - 1), wP k ∈ eP ⟨k.1 + 1, by omega⟩ := by
    intro k; simp only [eP, wP, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
    left; unfold pathVerts
    have h2 : ¬ (k.1 + 1 = j) := by omega
    simp [h2]
  have hH_img : H ⊆ Finset.univ.image eP := hH
  have hpb := path_potential_bound hℓ hj eP wP hincL hincR hH_img
  have hcard_le : H.card ≤ j := by
    have := Finset.card_le_card hH
    rwa [pathEdgeSet_card hj huw hint_inj hint_u hint_w] at this
  have hInt_eq : Finset.univ.image wP = Finset.univ.image intV := rfl
  rcases Nat.lt_or_eq_of_le hcard_le with hlt | heq
  · have hnat := hpb.1 hlt
    rw [hInt_eq] at hnat
    have hZ : (((ℓ - 2) * H.card : ℕ) : ℤ) ≤ ((ℓ * (vertsOf H ∩ Finset.univ.image intV).card : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ ℓ)] at hZ
    have h0 : 2 * (((ℓ : ℤ) - 2) * (H.card : ℤ) - (ℓ : ℤ) * ((vertsOf H ∩ Finset.univ.image intV).card : ℤ)) ≤ 0 := by
      push_cast at hZ ⊢; linarith
    have h1 : (0 : ℤ) ≤ if u ∈ vertsOf H then aU else 0 := by split_ifs <;> linarith
    have h2 : (0 : ℤ) ≤ if w ∈ vertsOf H then aW else 0 := by split_ifs <;> linarith
    linarith
  · have hH_eq : H = pathEdgeSet u w j intV :=
      Finset.eq_of_subset_of_card_le hH (by rw [pathEdgeSet_card hj huw hint_inj hint_u hint_w, heq])
    have hu_mem : u ∈ vertsOf H := by
      rw [hH_eq]; apply mem_vertsOf_iff.mpr
      refine ⟨eP ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      simp [eP, pathVerts]
    have hw_mem : w ∈ vertsOf H := by
      rw [hH_eq]; apply mem_vertsOf_iff.mpr
      refine ⟨eP ⟨j - 1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have hj1 : j - 1 + 1 = j := by omega
      simp [eP, pathVerts, hj1]
    have hnat := hpb.2 heq
    rw [hInt_eq] at hnat
    have hZ : (((ℓ - 2) * H.card + 2 * j : ℕ) : ℤ) ≤
        ((ℓ * (vertsOf H ∩ Finset.univ.image intV).card + ℓ : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hZ
    rw [Nat.cast_sub (by omega : 2 ≤ ℓ)] at hZ
    push_cast at hZ
    rw [ite_eq_left_iff.mpr (fun h => absurd hu_mem h), ite_eq_left_iff.mpr (fun h => absurd hw_mem h)]
    linarith

/-- Two internally disjoint paths between `u ≠ w` of lengths `j₁, j₂ ≥ 1` (`j₁ + j₂ = ℓ ≥ 3`)
form a simple `ℓ`-cycle. -/
lemma isCycle_of_two_paths {V : Type*} [DecidableEq V] {ℓ j₁ j₂ : ℕ}
    (hℓ : 3 ≤ ℓ) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (hsum : j₁ + j₂ = ℓ)
    {u w : V} (huw : u ≠ w)
    {int₁ : Fin (j₁ - 1) → V} {int₂ : Fin (j₂ - 1) → V}
    (h1_inj : Function.Injective int₁) (h2_inj : Function.Injective int₂)
    (h1_u : ∀ k, int₁ k ≠ u) (h1_w : ∀ k, int₁ k ≠ w)
    (h2_u : ∀ k, int₂ k ≠ u) (h2_w : ∀ k, int₂ k ≠ w)
    (hdisj : ∀ a b, int₁ a ≠ int₂ b) :
    IsCycle ℓ (pathEdgeSet u w j₁ int₁ ∪ pathEdgeSet w u j₂ int₂) := by
  let g : Fin ℓ → V := fun i =>
    if h : i.1 < j₁ then pathVerts u w j₁ int₁ ⟨i.1, by omega⟩
    else pathVerts w u j₂ int₂ ⟨i.1 - j₁, by omega⟩
  have hg_inj : Function.Injective g := by
    have hinj1 := pathVerts_injective hj₁ huw h1_inj h1_u h1_w
    have hinj2 := pathVerts_injective hj₂ huw.symm h2_inj h2_w h2_u
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb2
    · have := Fin.mk.inj (hinj1 hab); exact Fin.ext (by omega)
    · exfalso
      unfold pathVerts at hab
      have ha_lt : ¬ (a.1 = j₁) := by omega
      have hb_lt : ¬ (b.1 - j₁ = j₂) := by omega
      split_ifs at hab with ha0 hb0 ha1
      · exact huw hab
      · exact h2_u _ hab.symm
      · exact h1_w _ hab
      · exact hdisj _ _ hab
    · exfalso
      unfold pathVerts at hab
      have ha_lt : ¬ (a.1 - j₁ = j₂) := by omega
      have hb_lt : ¬ (b.1 = j₁) := by omega
      split_ifs at hab with ha0 hb0 ha1
      · exact huw hab.symm
      · exact h1_w _ hab.symm
      · exact h2_u _ hab
      · exact hdisj _ _ hab.symm
    · have := Fin.mk.inj (hinj2 hab); exact Fin.ext (by omega)
  refine ⟨hℓ, ⟨g, hg_inj⟩, ?_⟩
  ext e
  simp only [Finset.mem_union, pathEdgeSet, cycleEdgesEmb, Finset.mem_image, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨⟨i.1, by omega⟩, ?_⟩
      have h1 : g ⟨i.1, by omega⟩ = pathVerts u w j₁ int₁ ⟨i.1, by omega⟩ := by
        dsimp [g]; rw [dite_eq_left i.2]
      have h2 : g (finNext ⟨i.1, by omega⟩) = pathVerts u w j₁ int₁ ⟨i.1 + 1, by omega⟩ := by
        have hlt_ℓ : i.1 + 1 < ℓ := by omega
        have hnv : (finNext ⟨i.1, by omega⟩ : Fin ℓ).1 = i.1 + 1 := by
          dsimp [finNext]; exact Nat.mod_eq_of_lt hlt_ℓ
        by_cases hlt1 : i.1 + 1 < j₁
        · dsimp [g]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext hnv
        · have heq : i.1 + 1 = j₁ := by omega
          dsimp [g]; rw [dite_eq_right (by omega)]
          have hsub0 : (finNext ⟨i.1, by omega⟩ : Fin ℓ).1 - j₁ = 0 := by omega
          simp [pathVerts, hsub0, heq, show ¬ (j₁ = 0) by omega]
      rw [h1, h2]
    · refine ⟨⟨j₁ + i.1, by omega⟩, ?_⟩
      have h1 : g ⟨j₁ + i.1, by omega⟩ = pathVerts w u j₂ int₂ ⟨i.1, by omega⟩ := by
        dsimp [g]; rw [dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      have h2 : g (finNext ⟨j₁ + i.1, by omega⟩) = pathVerts w u j₂ int₂ ⟨i.1 + 1, by omega⟩ := by
        by_cases hlt2 : i.1 + 1 < j₂
        · have hnv : (finNext ⟨j₁ + i.1, by omega⟩ : Fin ℓ).1 = j₁ + i.1 + 1 := by
            dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
          dsimp [g]; rw [dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
        · have heq : i.1 + 1 = j₂ := by omega
          have hnv : (finNext ⟨j₁ + i.1, by omega⟩ : Fin ℓ).1 = 0 := by
            dsimp [finNext]; rw [show j₁ + i.1 + 1 = ℓ by omega, Nat.mod_self]
          dsimp [g]; rw [dite_eq_left (by omega)]
          simp [pathVerts, hnv, heq, show ¬ (j₂ = 0) by omega]
      rw [h1, h2]
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 < j₁
    · left; refine ⟨⟨i.1, hi⟩, ?_⟩
      have h1 : g i = pathVerts u w j₁ int₁ ⟨i.1, by omega⟩ := by dsimp [g]; rw [dite_eq_left hi]
      have h2 : g (finNext i) = pathVerts u w j₁ int₁ ⟨i.1 + 1, by omega⟩ := by
        have hnv : (finNext i).1 = i.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        by_cases hlt1 : i.1 + 1 < j₁
        · dsimp [g]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext hnv
        · have heq : i.1 + 1 = j₁ := by omega
          dsimp [g]; rw [dite_eq_right (by omega)]
          simp [pathVerts, hnv, heq, show ¬ (j₁ = 0) by omega]
      rw [h1, h2]
    · right; refine ⟨⟨i.1 - j₁, by omega⟩, ?_⟩
      have h1 : g i = pathVerts w u j₂ int₂ ⟨i.1 - j₁, by omega⟩ := by dsimp [g]; rw [dite_eq_right hi]
      have h2 : g (finNext i) = pathVerts w u j₂ int₂ ⟨i.1 - j₁ + 1, by omega⟩ := by
        by_cases hlt2 : i.1 + 1 < ℓ
        · have hnv : (finNext i).1 = i.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt hlt2
          dsimp [g]; rw [dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
        · have heq : i.1 - j₁ + 1 = j₂ := by omega
          have hnv : (finNext i).1 = 0 := by
            dsimp [finNext]; rw [show i.1 + 1 = ℓ by omega, Nat.mod_self]
          dsimp [g]; rw [dite_eq_left (by omega)]
          simp [pathVerts, hnv, heq, show ¬ (j₂ = 0) by omega]
      rw [h1, h2]

/-- Three internally disjoint paths `u → v → w → u` of lengths `j₁, j₂, j₃ ≥ 1` (`j₁ + j₂ + j₃ = ℓ`)
form a simple `ℓ`-cycle. -/
lemma isCycle_of_three_paths {V : Type*} [DecidableEq V] {ℓ j₁ j₂ j₃ : ℕ}
    (hℓ : 3 ≤ ℓ) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (hj₃ : 1 ≤ j₃) (hsum : j₁ + j₂ + j₃ = ℓ)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {int₁ : Fin (j₁ - 1) → V} {int₂ : Fin (j₂ - 1) → V} {int₃ : Fin (j₃ - 1) → V}
    (h1_inj : Function.Injective int₁) (h2_inj : Function.Injective int₂) (h3_inj : Function.Injective int₃)
    (h1_c : ∀ k, int₁ k ≠ u ∧ int₁ k ≠ v ∧ int₁ k ≠ w)
    (h2_c : ∀ k, int₂ k ≠ u ∧ int₂ k ≠ v ∧ int₂ k ≠ w)
    (h3_c : ∀ k, int₃ k ≠ u ∧ int₃ k ≠ v ∧ int₃ k ≠ w)
    (h12 : ∀ a b, int₁ a ≠ int₂ b) (h13 : ∀ a b, int₁ a ≠ int₃ b) (h23 : ∀ a b, int₂ a ≠ int₃ b) :
    IsCycle ℓ (pathEdgeSet u v j₁ int₁ ∪ pathEdgeSet v w j₂ int₂ ∪ pathEdgeSet w u j₃ int₃) := by
  let g : Fin ℓ → V := fun i =>
    if h1 : i.1 < j₁ then pathVerts u v j₁ int₁ ⟨i.1, by omega⟩
    else if h2 : i.1 < j₁ + j₂ then pathVerts v w j₂ int₂ ⟨i.1 - j₁, by omega⟩
    else pathVerts w u j₃ int₃ ⟨i.1 - (j₁ + j₂), by omega⟩
  have hg_inj : Function.Injective g := by
    have hinj1 := pathVerts_injective hj₁ huv h1_inj (fun k => (h1_c k).1) (fun k => (h1_c k).2.1)
    have hinj2 := pathVerts_injective hj₂ hvw h2_inj (fun k => (h2_c k).2.1) (fun k => (h2_c k).2.2)
    have hinj3 := pathVerts_injective hj₃ huw.symm h3_inj (fun k => (h3_c k).2.2) (fun k => (h3_c k).1)
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha1 hb1 hb2 ha2 hb3 hb4 ha3 hb5
    · exact Fin.ext (by have := Fin.mk.inj (hinj1 hab); omega)
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huv hab) <;> (try exact (h2_c _).1 hab.symm) <;>
        (try exact (h1_c _).2.1 hab); exact h12 _ _ hab
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huw hab) <;> (try exact (h3_c _).1 hab.symm) <;>
        (try exact (h1_c _).2.2 hab); exact h13 _ _ hab
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huv hab.symm) <;> (try exact (h1_c _).2.1 hab.symm) <;>
        (try exact (h2_c _).1 hab); exact h12 _ _ hab.symm
    · exact Fin.ext (by have := Fin.mk.inj (hinj2 hab); omega)
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact hvw hab) <;> (try exact (h3_c _).2.1 hab.symm) <;>
        (try exact (h2_c _).2.2 hab); exact h23 _ _ hab
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huw hab.symm) <;> (try exact (h1_c _).2.2 hab.symm) <;>
        (try exact (h3_c _).1 hab); exact h13 _ _ hab.symm
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact hvw hab.symm) <;> (try exact (h2_c _).2.2 hab.symm) <;>
        (try exact (h3_c _).2.1 hab); exact h23 _ _ hab.symm
    · exact Fin.ext (by have := Fin.mk.inj (hinj3 hab); omega)
  have hg_at : ∀ (k : Fin ℓ),
      ({g k, g (finNext k)} : Finset V) =
      if h1 : k.1 < j₁ then
        {pathVerts u v j₁ int₁ ⟨k.1, by omega⟩, pathVerts u v j₁ int₁ ⟨k.1 + 1, by omega⟩}
      else if h2 : k.1 < j₁ + j₂ then
        {pathVerts v w j₂ int₂ ⟨k.1 - j₁, by omega⟩, pathVerts v w j₂ int₂ ⟨k.1 - j₁ + 1, by omega⟩}
      else
        {pathVerts w u j₃ int₃ ⟨k.1 - (j₁ + j₂), by omega⟩, pathVerts w u j₃ int₃ ⟨k.1 - (j₁ + j₂) + 1, by omega⟩} := by
    intro k
    by_cases h1 : k.1 < j₁
    · rw [dite_eq_left h1]
      have hg1 : g k = pathVerts u v j₁ int₁ ⟨k.1, by omega⟩ := by dsimp [g]; rw [dite_eq_left h1]
      have hg2 : g (finNext k) = pathVerts u v j₁ int₁ ⟨k.1 + 1, by omega⟩ := by
        have hnv : (finNext k).1 = k.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        by_cases h1' : k.1 + 1 < j₁
        · dsimp [g]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext hnv
        · dsimp [g]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          simp [pathVerts, show (finNext k).1 - j₁ = 0 by omega, show k.1 + 1 = j₁ by omega,
            show ¬ (j₁ = 0) by omega]
      rw [hg1, hg2]
    · rw [dite_eq_right h1]
      by_cases h2 : k.1 < j₁ + j₂
      · rw [dite_eq_left h2]
        have hg1 : g k = pathVerts v w j₂ int₂ ⟨k.1 - j₁, by omega⟩ := by
          dsimp [g]; rw [dite_eq_right h1, dite_eq_left h2]
        have hg2 : g (finNext k) = pathVerts v w j₂ int₂ ⟨k.1 - j₁ + 1, by omega⟩ := by
          have hnv : (finNext k).1 = k.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
          by_cases h2' : k.1 + 1 < j₁ + j₂
          · dsimp [g]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
          · dsimp [g]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            simp [pathVerts, show (finNext k).1 - (j₁ + j₂) = 0 by omega,
              show k.1 - j₁ + 1 = j₂ by omega, show ¬ (j₂ = 0) by omega]
        rw [hg1, hg2]
      · rw [dite_eq_right h2]
        have hg1 : g k = pathVerts w u j₃ int₃ ⟨k.1 - (j₁ + j₂), by omega⟩ := by
          dsimp [g]; rw [dite_eq_right h1, dite_eq_right h2]
        have hg2 : g (finNext k) = pathVerts w u j₃ int₃ ⟨k.1 - (j₁ + j₂) + 1, by omega⟩ := by
          by_cases h3' : k.1 + 1 < ℓ
          · have hnv : (finNext k).1 = k.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt h3'
            dsimp [g]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
          · have hnv : (finNext k).1 = 0 := by
              dsimp [finNext]; rw [show k.1 + 1 = ℓ by omega, Nat.mod_self]
            dsimp [g]; rw [dite_eq_left (by omega)]
            simp [pathVerts, hnv, show k.1 - (j₁ + j₂) + 1 = j₃ by omega, show ¬ (j₃ = 0) by omega]
        rw [hg1, hg2]
  refine ⟨hℓ, ⟨g, hg_inj⟩, ?_⟩
  ext e
  simp only [Finset.mem_union, pathEdgeSet, cycleEdgesEmb, Finset.mem_image, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨⟨i.1, by omega⟩, ?_⟩; rw [hg_at, dite_eq_left i.2]
    · refine ⟨⟨j₁ + i.1, by omega⟩, ?_⟩
      rw [hg_at, dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]; simp
    · refine ⟨⟨j₁ + j₂ + i.1, by omega⟩, ?_⟩
      rw [hg_at, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]; simp
  · rintro ⟨k, rfl⟩
    rw [hg_at]
    split_ifs with h1 h2
    · left; left; exact ⟨⟨k.1, h1⟩, rfl⟩
    · left; right; exact ⟨⟨k.1 - j₁, by omega⟩, rfl⟩
    · right; exact ⟨⟨k.1 - (j₁ + j₂), by omega⟩, rfl⟩

/-- Three internally disjoint paths `u → v → w → z` of lengths `j₁, j₂, j₃ ≥ 1` plus the direct
closing edge `{z, u}` (`j₁ + j₂ + j₃ + 1 = ℓ`) form a simple `ℓ`-cycle. -/
lemma isCycle_of_three_paths_plus_edge {V : Type*} [DecidableEq V] {ℓ j₁ j₂ j₃ : ℕ}
    (hℓ : 4 ≤ ℓ) (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (hj₃ : 1 ≤ j₃) (hsum : j₁ + j₂ + j₃ + 1 = ℓ)
    {u v w z : V} (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    {int₁ : Fin (j₁ - 1) → V} {int₂ : Fin (j₂ - 1) → V} {int₃ : Fin (j₃ - 1) → V}
    (h1_inj : Function.Injective int₁) (h2_inj : Function.Injective int₂) (h3_inj : Function.Injective int₃)
    (h1_c : ∀ k, int₁ k ≠ u ∧ int₁ k ≠ v ∧ int₁ k ≠ w ∧ int₁ k ≠ z)
    (h2_c : ∀ k, int₂ k ≠ u ∧ int₂ k ≠ v ∧ int₂ k ≠ w ∧ int₂ k ≠ z)
    (h3_c : ∀ k, int₃ k ≠ u ∧ int₃ k ≠ v ∧ int₃ k ≠ w ∧ int₃ k ≠ z)
    (h12 : ∀ a b, int₁ a ≠ int₂ b) (h13 : ∀ a b, int₁ a ≠ int₃ b) (h23 : ∀ a b, int₂ a ≠ int₃ b) :
    IsCycle ℓ (pathEdgeSet u v j₁ int₁ ∪ pathEdgeSet v w j₂ int₂ ∪ pathEdgeSet w z j₃ int₃ ∪ {{z, u}}) := by
  let g : Fin ℓ → V := fun i =>
    if h1 : i.1 < j₁ then pathVerts u v j₁ int₁ ⟨i.1, by omega⟩
    else if h2 : i.1 < j₁ + j₂ then pathVerts v w j₂ int₂ ⟨i.1 - j₁, by omega⟩
    else if h3 : i.1 < j₁ + j₂ + j₃ then pathVerts w z j₃ int₃ ⟨i.1 - (j₁ + j₂), by omega⟩
    else z
  have hg_inj : Function.Injective g := by
    have hinj1 := pathVerts_injective hj₁ huv h1_inj (fun k => (h1_c k).1) (fun k => (h1_c k).2.1)
    have hinj2 := pathVerts_injective hj₂ hvw h2_inj (fun k => (h2_c k).2.1) (fun k => (h2_c k).2.2.1)
    have hinj3 := pathVerts_injective hj₃ hwz h3_inj (fun k => (h3_c k).2.2.1) (fun k => (h3_c k).2.2.2)
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab
    · exact Fin.ext (by have := Fin.mk.inj (hinj1 hab); omega)
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huv hab) <;> (try exact (h2_c _).1 hab.symm) <;>
        (try exact (h1_c _).2.1 hab); exact h12 _ _ hab
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huw hab) <;> (try exact (h3_c _).1 hab.symm) <;>
        (try exact (h1_c _).2.2.1 hab); exact h13 _ _ hab
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huz hab); exact (h1_c _).2.2.2 hab
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huv hab.symm) <;> (try exact (h1_c _).2.1 hab.symm) <;>
        (try exact (h2_c _).1 hab); exact h12 _ _ hab.symm
    · exact Fin.ext (by have := Fin.mk.inj (hinj2 hab); omega)
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact hvw hab) <;> (try exact (h3_c _).2.1 hab.symm) <;>
        (try exact (h2_c _).2.2.1 hab); exact h23 _ _ hab
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact hvz hab); exact (h2_c _).2.2.2 hab
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huw hab.symm) <;> (try exact (h1_c _).2.2.1 hab.symm) <;>
        (try exact (h3_c _).1 hab); exact h13 _ _ hab.symm
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact hvw hab.symm) <;> (try exact (h2_c _).2.2.1 hab.symm) <;>
        (try exact (h3_c _).2.1 hab); exact h23 _ _ hab.symm
    · exact Fin.ext (by have := Fin.mk.inj (hinj3 hab); omega)
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact hwz hab); exact (h3_c _).2.2.2 hab
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact huz hab.symm); exact (h1_c _).2.2.2 hab.symm
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact hvz hab.symm); exact (h2_c _).2.2.2 hab.symm
    · exfalso; unfold pathVerts at hab
      split_ifs at hab <;> dsimp only at * <;> (try omega) <;> (try exact hwz hab.symm); exact (h3_c _).2.2.2 hab.symm
    · exact Fin.ext (by omega)
  have hg_at : ∀ (k : Fin ℓ),
      ({g k, g (finNext k)} : Finset V) =
      if h1 : k.1 < j₁ then
        {pathVerts u v j₁ int₁ ⟨k.1, by omega⟩, pathVerts u v j₁ int₁ ⟨k.1 + 1, by omega⟩}
      else if h2 : k.1 < j₁ + j₂ then
        {pathVerts v w j₂ int₂ ⟨k.1 - j₁, by omega⟩, pathVerts v w j₂ int₂ ⟨k.1 - j₁ + 1, by omega⟩}
      else if h3 : k.1 < j₁ + j₂ + j₃ then
        {pathVerts w z j₃ int₃ ⟨k.1 - (j₁ + j₂), by omega⟩, pathVerts w z j₃ int₃ ⟨k.1 - (j₁ + j₂) + 1, by omega⟩}
      else {z, u} := by
    intro k
    by_cases h1 : k.1 < j₁
    · rw [dite_eq_left h1]
      have hg1 : g k = pathVerts u v j₁ int₁ ⟨k.1, by omega⟩ := by dsimp [g]; rw [dite_eq_left h1]
      have hg2 : g (finNext k) = pathVerts u v j₁ int₁ ⟨k.1 + 1, by omega⟩ := by
        have hnv : (finNext k).1 = k.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        by_cases h1' : k.1 + 1 < j₁
        · dsimp [g]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext hnv
        · dsimp [g]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          simp [pathVerts, show (finNext k).1 - j₁ = 0 by omega, show k.1 + 1 = j₁ by omega,
            show ¬ (j₁ = 0) by omega]
      rw [hg1, hg2]
    · rw [dite_eq_right h1]
      by_cases h2 : k.1 < j₁ + j₂
      · rw [dite_eq_left h2]
        have hg1 : g k = pathVerts v w j₂ int₂ ⟨k.1 - j₁, by omega⟩ := by
          dsimp [g]; rw [dite_eq_right h1, dite_eq_left h2]
        have hg2 : g (finNext k) = pathVerts v w j₂ int₂ ⟨k.1 - j₁ + 1, by omega⟩ := by
          have hnv : (finNext k).1 = k.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
          by_cases h2' : k.1 + 1 < j₁ + j₂
          · dsimp [g]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
          · dsimp [g]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
            simp [pathVerts, show (finNext k).1 - (j₁ + j₂) = 0 by omega,
              show k.1 - j₁ + 1 = j₂ by omega, show ¬ (j₂ = 0) by omega]
        rw [hg1, hg2]
      · rw [dite_eq_right h2]
        by_cases h3 : k.1 < j₁ + j₂ + j₃
        · rw [dite_eq_left h3]
          have hg1 : g k = pathVerts w z j₃ int₃ ⟨k.1 - (j₁ + j₂), by omega⟩ := by
            dsimp [g]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
          have hg2 : g (finNext k) = pathVerts w z j₃ int₃ ⟨k.1 - (j₁ + j₂) + 1, by omega⟩ := by
            have hnv : (finNext k).1 = k.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
            by_cases h3' : k.1 + 1 < j₁ + j₂ + j₃
            · dsimp [g]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
              congr 1; exact Fin.ext (by dsimp; omega)
            · dsimp [g]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
              simp [pathVerts, show k.1 - (j₁ + j₂) + 1 = j₃ by omega, show ¬ (j₃ = 0) by omega]
          rw [hg1, hg2]
        · rw [dite_eq_right h3]
          have hg1 : g k = z := by dsimp [g]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
          have hg2 : g (finNext k) = u := by
            have hnv : (finNext k).1 = 0 := by
              dsimp [finNext]; rw [show k.1 + 1 = ℓ by omega, Nat.mod_self]
            dsimp [g]; rw [dite_eq_left (by omega)]; simp [pathVerts, hnv]
          rw [hg1, hg2]
  refine ⟨by omega, ⟨g, hg_inj⟩, ?_⟩
  ext e
  simp only [Finset.mem_union, Finset.mem_singleton, pathEdgeSet, cycleEdgesEmb, Finset.mem_image,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | rfl)
    · refine ⟨⟨i.1, by omega⟩, ?_⟩; rw [hg_at, dite_eq_left i.2]
    · refine ⟨⟨j₁ + i.1, by omega⟩, ?_⟩
      rw [hg_at, dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]; simp
    · refine ⟨⟨j₁ + j₂ + i.1, by omega⟩, ?_⟩
      rw [hg_at, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; omega)]
      simp
    · refine ⟨⟨j₁ + j₂ + j₃, by omega⟩, ?_⟩
      rw [hg_at, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
  · rintro ⟨k, rfl⟩
    rw [hg_at]
    split_ifs with h1 h2 h3
    · left; left; left; exact ⟨⟨k.1, h1⟩, rfl⟩
    · left; left; right; exact ⟨⟨k.1 - j₁, by omega⟩, rfl⟩
    · left; right; exact ⟨⟨k.1 - (j₁ + j₂), by omega⟩, rfl⟩
    · right; rfl

/-- Helper: disjointness of two `pathEdgeSet`s when at least one path's internal vertices are
disjoint from the other path's vertex set, or they share at most 1 vertex. -/
lemma disjoint_edgeSet_of_verts_inter_card_le_one {V : Type*} [DecidableEq V]
    {E₁ E₂ : Finset (Finset V)} (h1 : IsSimpleEdgeSet E₁)
    (hinter : (vertsOf E₁ ∩ vertsOf E₂).card ≤ 1) : Disjoint E₁ E₂ := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have hsub : e ⊆ vertsOf E₁ ∩ vertsOf E₂ := fun x hx =>
    Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨e, he1, hx⟩, mem_vertsOf_iff.mpr ⟨e, he2, hx⟩⟩
  have := Finset.card_le_card hsub
  rw [h1 e he1] at this; omega

/-- Helper: additive union of two edge-disjoint `IsCycleDecomp`s. -/
lemma isCycleDecomp_union {V : Type*} [DecidableEq V] {ℓ : ℕ}
    {E₁ E₂ : Finset (Finset V)} {B₁ B₂ : Finset (Finset (Finset V))}
    (h1 : IsCycleDecomp ℓ E₁ B₁) (h2 : IsCycleDecomp ℓ E₂ B₂) (hdisj : Disjoint E₁ E₂) :
    IsCycleDecomp ℓ (E₁ ∪ E₂) (B₁ ∪ B₂) := by
  refine ⟨fun C hC => (Finset.mem_union.mp hC).elim (h1.1 C) (h2.1 C), ?_, ?_⟩
  · ext e; simp [← h1.2.1, ← h2.2.1, or_and_right, exists_or]
  · intro C₁ hC₁ C₂ hC₂ hne
    have hsub1 : ∀ C ∈ B₁, C ⊆ E₁ := fun C hC e he => by
      rw [← h1.2.1]; exact Finset.mem_biUnion.mpr ⟨C, hC, he⟩
    have hsub2 : ∀ C ∈ B₂, C ⊆ E₂ := fun C hC e he => by
      rw [← h2.2.1]; exact Finset.mem_biUnion.mpr ⟨C, hC, he⟩
    rcases Finset.mem_union.mp hC₁ with h1a | h2a <;>
    rcases Finset.mem_union.mp hC₂ with h1b | h2b
    · exact h1.2.2 C₁ h1a C₂ h1b hne
    · exact hdisj.mono (hsub1 C₁ h1a) (hsub2 C₂ h2b)
    · exact (hdisj.mono (hsub1 C₂ h1b) (hsub2 C₁ h2a)).symm
    · exact h2.2.2 C₁ h2a C₂ h2b hne

/-- Helper: sum of even naturals over a finset is even. -/
private lemma finset_even_sum {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, Even (f a)) : Even (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma degOf_cycleDecomp_even {V : Type*} [DecidableEq V] {ℓ : ℕ}
    {E : Finset (Finset V)} {B : Finset (Finset (Finset V))}
    (hB : IsCycleDecomp ℓ E B) (x : V) : Even (degOf E x) := by
  classical
  have hsum : degOf E x = ∑ C ∈ B, degOf C x := by
    unfold degOf
    have hEq : E.filter (x ∈ ·) = B.biUnion (fun C => C.filter (x ∈ ·)) := by
      ext e; rw [← hB.2.1]; simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨C, hCB, heC⟩, hxe⟩ => ⟨C, hCB, heC, hxe⟩, fun ⟨C, hCB, heC, hxe⟩ => ⟨⟨C, hCB, heC⟩, hxe⟩⟩
    rw [hEq, Finset.card_biUnion]
    intro C₁ h1 C₂ h2 hne
    exact (hB.2.2 C₁ h1 C₂ h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hsum]
  exact finset_even_sum B (fun C => degOf C x) fun C hC => isCycle_degOf_even (hB.1 C hC) x

/-- Any nonempty proper edge subset `H` of a simple `m`-cycle `C = cycleEdgesEmb f` (`m ≥ 3`)
satisfies `H.card + 1 ≤ (vertsOf H).card` (deleting a missing edge leaves a forest/path). -/
lemma isCycle_proper_card_le {V : Type*} [DecidableEq V] {m : ℕ} (hm : 3 ≤ m)
    {f : Fin m ↪ V} {H : Finset (Finset V)} (hH : H ⊆ cycleEdgesEmb f)
    (hne : H.Nonempty) (hlt : H.card < m) :
    H.card + 1 ≤ (vertsOf H).card := by
  classical
  have hcardC : (cycleEdgesEmb f).card = m := isCycle_card ⟨hm, f, rfl⟩
  have hex_miss : ∃ r : Fin m, ({f r, f (finNext r)} : Finset V) ∉ H := by
    by_contra hall; push Not at hall
    have hsub : cycleEdgesEmb f ⊆ H := fun e he => by
      rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩; exact hall r
    have := Finset.card_le_card hsub; rw [hcardC] at this; omega
  obtain ⟨r, hr_miss⟩ := hex_miss
  let rot (k : Fin m) : Fin m := ⟨(r.1 + 1 + k.1) % m, Nat.mod_lt _ (by omega)⟩
  have hrot_inj : Function.Injective rot := by
    intro a b hab
    have hv := Fin.mk.inj hab
    have h1 : (r.1 + 1 + a.1) % m = (r.1 + 1 + b.1) % m := hv
    have ha := a.2; have hb := b.2
    -- Split whether `r.1 + 1 + a.1 < m` or `< 2 * m`:
    have hmod : ∀ x : ℕ, x < m → (r.1 + 1 + x) % m =
        if r.1 + 1 + x < m then r.1 + 1 + x else r.1 + 1 + x - m := by
      intro x hx; split_ifs with hlt_m
      · exact Nat.mod_eq_of_lt hlt_m
      · have hEq : r.1 + 1 + x = (r.1 + 1 + x - m) + m := by have := r.2; omega
        conv_lhs => rw [hEq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := r.2; omega)]
    rw [hmod a.1 ha, hmod b.1 hb] at h1
    split_ifs at h1 <;> exact Fin.ext (by omega)
  have hrot_next : ∀ k : Fin (m - 1), finNext (rot ⟨k.1, by omega⟩) = rot ⟨k.1 + 1, by omega⟩ := by
    intro k; apply Fin.ext; dsimp only [finNext, rot]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  let idxH : Finset (Fin (m - 1)) :=
    Finset.univ.filter fun k => ({f (rot ⟨k.1, by omega⟩), f (rot ⟨k.1 + 1, by omega⟩)} : Finset V) ∈ H
  have hidx_card : idxH.card = H.card := by
    let eF (k : Fin (m - 1)) : Finset V := {f (rot ⟨k.1, by omega⟩), f (rot ⟨k.1 + 1, by omega⟩)}
    have heF_inj : Function.Injective eF := by
      intro a b hab
      have h1 : ({f (rot ⟨a.1, by omega⟩), f (finNext (rot ⟨a.1, by omega⟩))} : Finset V) =
          {f (rot ⟨b.1, by omega⟩), f (finNext (rot ⟨b.1, by omega⟩))} := by
        simpa only [eF, hrot_next] using hab
      exact Fin.ext (Fin.mk.inj (hrot_inj (finNext_edge_inj hm f h1)))
    have himg : idxH.image eF = H := by
      ext e; simp only [idxH, eF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro heH
        rcases Finset.mem_image.mp (hH heH) with ⟨j, _, rfl⟩
        have hjr : j ≠ r := fun h => hr_miss (h ▸ heH)
        -- Find `k : Fin (m - 1)` with `rot ⟨k.1, _⟩ = j`!
        let kv : ℕ := (j.1 + m - (r.1 + 1)) % m
        have hkv_lt : kv < m - 1 := by
          have hne_val : j.1 ≠ r.1 := fun h => hjr (Fin.ext h)
          by_cases hgt : r.1 < j.1
          · have : kv = j.1 - (r.1 + 1) := by
              dsimp only [kv]; rw [show j.1 + m - (r.1 + 1) = (j.1 - (r.1 + 1)) + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have : kv = j.1 + m - (r.1 + 1) := by
              dsimp only [kv]; exact Nat.mod_eq_of_lt (by omega)
            omega
        have hrot_k : rot ⟨kv, by omega⟩ = j := by
          apply Fin.ext; dsimp only [rot, kv]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsum : r.1 + 1 + (j.1 + m - (r.1 + 1)) = j.1 + m := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        refine ⟨⟨kv, hkv_lt⟩, ?_, ?_⟩
        · rw [← hrot_next ⟨kv, hkv_lt⟩, hrot_k]; exact heH
        · rw [← hrot_next ⟨kv, hkv_lt⟩, hrot_k]
    rw [← himg, Finset.card_image_of_injective _ heF_inj]
  have hidx_ne : idxH.Nonempty := Finset.card_pos.mp (hidx_card ▸ hne.card_pos)
  let i₀ : Fin (m - 1) := idxH.min' hidx_ne
  have hi0_mem : i₀ ∈ idxH := Finset.min'_mem idxH hidx_ne
  have hi0_le : ∀ k ∈ idxH, i₀ ≤ k := fun k hk => Finset.min'_le idxH k hk
  let vMap (k : Fin (m - 1)) : V := f (rot ⟨k.1 + 1, by omega⟩)
  have hvMap_inj : Function.Injective vMap := fun a b h =>
    Fin.ext (by have := Fin.mk.inj (hrot_inj (f.injective h)); omega)
  have hnot_in : f (rot ⟨i₀.1, by omega⟩) ∉ idxH.image vMap := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hEq⟩
    have hval := Fin.mk.inj (hrot_inj (f.injective hEq))
    have hle := hi0_le k hk
    change i₀.1 ≤ k.1 at hle
    omega
  have hsub_V : insert (f (rot ⟨i₀.1, by omega⟩)) (idxH.image vMap) ⊆ vertsOf H := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_vertsOf_iff.mpr ⟨_, (Finset.mem_filter.mp hi0_mem).2, by simp⟩
    · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact mem_vertsOf_iff.mpr ⟨_, (Finset.mem_filter.mp hk).2, by simp [vMap]⟩
  calc H.card + 1 = (idxH.image vMap).card + 1 := by
        rw [Finset.card_image_of_injective _ hvMap_inj, hidx_card]
    _ = (insert (f (rot ⟨i₀.1, by omega⟩)) (idxH.image vMap)).card :=
        (Finset.card_insert_of_notMem hnot_in).symm
    _ ≤ (vertsOf H).card := Finset.card_le_card hsub_V

/-- **Ordinary 2-Density Potential on Any Simple Cycle of Length `m ≥ ℓ ≥ 3`:**
Every nonempty subgraph `H` of a simple `m`-cycle `C` (`3 ≤ ℓ ≤ m`) satisfies
`(ℓ - 2) * |H| + (ℓ + 2) ≤ ℓ * |V(H)|`. -/
lemma isCycle_ordinary_potential {V : Type*} [DecidableEq V] {ℓ m : ℕ}
    (hℓ : 3 ≤ ℓ) (hℓm : ℓ ≤ m) {C : Finset (Finset V)} (hC : IsCycle m C)
    {H : Finset (Finset V)} (hH : H ⊆ C) (hne : H.Nonempty) :
    (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card := by
  rcases hC with ⟨hm, f, rfl⟩
  have hcardC : (cycleEdgesEmb f).card = m := isCycle_card ⟨hm, f, rfl⟩
  have hle : H.card ≤ m := hcardC ▸ Finset.card_le_card hH
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hv := isCycle_proper_card_le hm hH hne hlt
    have hH1 : 1 ≤ H.card := hne.card_pos
    have h1 : (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (H.card + 1) := by
      have : (ℓ - 2) * H.card + 2 * H.card = ℓ * H.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left ℓ hv)
  · have hH_eq : H = cycleEdgesEmb f :=
      Finset.eq_of_subset_of_card_le hH (by rw [hcardC, heq])
    rw [hH_eq, hcardC, isCycle_vertsOf_card ⟨hm, f, rfl⟩]
    have : (ℓ - 2) * m + 2 * m = ℓ * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega

/-- **Single-Root Potential on Any Simple `ℓ`-Cycle (`ℓ ≥ 3`):**
For any single vertex `w` and any subgraph `H` of an `ℓ`-cycle `C`,
`(ℓ - 2) * |H| ≤ ℓ * |V(H) \ {w}|`. -/
lemma isCycle_rooted_one_vertex {V : Type*} [DecidableEq V] {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) {C : Finset (Finset V)} (hC : IsCycle ℓ C) (w : V)
    {H : Finset (Finset V)} (hH : H ⊆ C) :
    (ℓ - 2) * H.card ≤ ℓ * (vertsOf H \ {w}).card := by
  by_cases hne : H.Nonempty
  · have hord := isCycle_ordinary_potential hℓ le_rfl hC hH hne
    have hdiff : (vertsOf H).card ≤ (vertsOf H \ {w}).card + 1 := by
      have := Finset.card_sdiff_add_card_inter (vertsOf H) {w}
      have hle1 : (vertsOf H ∩ {w}).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      omega
    have hmul : ℓ * (vertsOf H).card ≤ ℓ * (vertsOf H \ {w}).card + ℓ := by
      have := Nat.mul_le_mul_left ℓ hdiff; rwa [Nat.mul_add, mul_one] at this
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

set_option maxHeartbeats 800000 in
/-- **Two-Cycle Padding `Z` (`CYCLES.md` §2–3):**
For any nonempty simple `C_ℓ`-divisible leave `(E_L, V_L)` (`ℓ ≥ 4`), there is an edge-disjoint
`C_ℓ`-decomposable simple padding `(E_Z, B_Z)` using fresh vertices `V_Z` (disjoint from `V_L`)
such that:
- `E_Z` has no edges inside `V_L`, and `Disjoint E_L E_Z`,
- `E_L ∪ E_Z` is connected on `vertsOf (E_L ∪ E_Z)`, even-degree everywhere, `ℓ ∣ |E_L ∪ E_Z|`,
  and `2 * ℓ ≤ |E_L ∪ E_Z|`,
- `V_Z.card ≤ 2 * ℓ * V_L.card + 1`,
- For every `H ⊆ E_Z`, `(ℓ - 2) * |H| ≤ ℓ * |vertsOf H ∩ V_Z|`. -/
lemma exists_cycle_padding_Z {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ}
    (hDiv : IsCycleDivisible ℓ E_L V_L) (hne : E_L.Nonempty) (base : ℕ)
    (hbase : ∀ v ∈ V_L, v < base) :
    ∃ (E_Z : Finset (Finset ℕ)) (B_Z : Finset (Finset (Finset ℕ))) (V_Z : Finset ℕ),
      IsSimpleEdgeSet E_Z ∧
      vertsOf E_Z ⊆ V_L ∪ V_Z ∧
      Disjoint V_Z V_L ∧
      (∀ v ∈ V_Z, base ≤ v) ∧
      (∀ e ∈ E_Z, ¬ (e ⊆ V_L)) ∧
      Disjoint E_L E_Z ∧
      IsCycleDecomp ℓ E_Z B_Z ∧
      V_Z.card ≤ 2 * ℓ * V_L.card + 1 ∧
      2 * ℓ ≤ (E_L ∪ E_Z).card ∧
      ℓ ∣ (E_L ∪ E_Z).card ∧
      (∀ v, Even (degOf (E_L ∪ E_Z) v)) ∧
      (∀ u ∈ vertsOf (E_L ∪ E_Z), ∀ w ∈ vertsOf (E_L ∪ E_Z),
        Relation.ReflTransGen (fun x y => ({x, y} : Finset ℕ) ∈ E_L ∪ E_Z) u w) ∧
      (∀ H ⊆ E_Z, (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ V_Z).card) ∧
      (∀ H ⊆ E_Z, H.Nonempty → (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card) := by
  classical
  let d₁ : ℕ := ℓ / 2
  let d₂ : ℕ := ℓ - d₁
  have hd₁ : 1 ≤ d₁ := by omega
  have hd₂ : 1 ≤ d₂ := by omega
  have hdsum : d₁ + d₂ = ℓ := by omega
  let S_L : Finset ℕ := vertsOf E_L
  have hSL_sub : S_L ⊆ V_L := hDiv.2.1
  have hSL_card_ge : 2 ≤ S_L.card := by
    obtain ⟨e, he⟩ := hne
    have he_sub : e ⊆ S_L := fun x hx => mem_vertsOf_iff.mpr ⟨e, he, hx⟩
    have := Finset.card_le_card he_sub
    rw [hDiv.1 e he] at this; exact this
  -- Allocate `c₀`, junctions `j_v`, and 4 private path interiors per `v ∈ S_L` using distinct tags!
  let c₀ : ℕ := freshVtx base 0 0
  let jv (v : ℕ) : ℕ := freshVtx base 1 v
  let int1a (v : ℕ) (k : Fin (d₁ - 1)) : ℕ := freshVtx base 2 (Nat.pair v k.1)
  let int1b (v : ℕ) (k : Fin (d₂ - 1)) : ℕ := freshVtx base 3 (Nat.pair v k.1)
  let int2a (v : ℕ) (k : Fin (d₁ - 1)) : ℕ := freshVtx base 4 (Nat.pair v k.1)
  let int2b (v : ℕ) (k : Fin (d₂ - 1)) : ℕ := freshVtx base 5 (Nat.pair v k.1)
  let P1a (v : ℕ) := pathEdgeSet v (jv v) d₁ (int1a v)
  let P1b (v : ℕ) := pathEdgeSet (jv v) v d₂ (int1b v)
  let P2a (v : ℕ) := pathEdgeSet (jv v) c₀ d₁ (int2a v)
  let P2b (v : ℕ) := pathEdgeSet c₀ (jv v) d₂ (int2b v)
  let C1 (v : ℕ) := P1a v ∪ P1b v
  let C2 (v : ℕ) := P2a v ∪ P2b v
  let B_Z : Finset (Finset (Finset ℕ)) := S_L.image C1 ∪ S_L.image C2
  let E_Z : Finset (Finset ℕ) := B_Z.biUnion id
  let V_v (v : ℕ) : Finset ℕ :=
    {jv v} ∪ Finset.univ.image (int1a v) ∪ Finset.univ.image (int1b v) ∪
      Finset.univ.image (int2a v) ∪ Finset.univ.image (int2b v)
  let V_Z : Finset ℕ := insert c₀ (S_L.biUnion V_v)
  have hv_lt : ∀ v ∈ S_L, v < base := fun v hv => hbase v (hSL_sub hv)
  have hne_SL : ∀ v ∈ S_L, ∀ tag idx, freshVtx base tag idx ≠ v := fun v hv t i h =>
    Nat.not_lt.mpr (freshVtx_ge base t i) (h ▸ hv_lt v hv)
  -- Each `C1 v` and `C2 v` is an `ℓ`-cycle:
  have hC1_cyc : ∀ v ∈ S_L, IsCycle ℓ (C1 v) := fun v hv =>
    isCycle_of_two_paths (by omega) hd₁ hd₂ hdsum (hne_SL v hv 1 v).symm
      (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
      (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
      (fun k => hne_SL v hv 2 _) (fun k => freshVtx_ne_of_tag (by decide))
      (fun k => hne_SL v hv 3 _) (fun k => freshVtx_ne_of_tag (by decide))
      (fun a b => freshVtx_ne_of_tag (by decide))
  have hC2_cyc : ∀ v ∈ S_L, IsCycle ℓ (C2 v) := fun v hv =>
    isCycle_of_two_paths (by omega) hd₁ hd₂ hdsum (freshVtx_ne_of_tag (by decide))
      (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
      (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
      (fun k => freshVtx_ne_of_tag (by decide)) (fun k => freshVtx_ne_of_tag (by decide))
      (fun k => freshVtx_ne_of_tag (by decide)) (fun k => freshVtx_ne_of_tag (by decide))
      (fun a b => freshVtx_ne_of_tag (by decide))
  -- Vertex set bounds of each `P1a, P1b, P2a, P2b`:
  have hP1a_s : ∀ v ∈ S_L, IsSimpleEdgeSet (P1a v) := fun v hv =>
    pathEdgeSet_simple hd₁ (hne_SL v hv 1 v).symm
      (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
      (fun k => hne_SL v hv 2 _) (fun k => freshVtx_ne_of_tag (by decide))
  have hP1b_s : ∀ v ∈ S_L, IsSimpleEdgeSet (P1b v) := fun v hv =>
    pathEdgeSet_simple hd₂ (hne_SL v hv 1 v)
      (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
      (fun k => freshVtx_ne_of_tag (by decide)) (fun k => hne_SL v hv 3 _)
  have hP2a_s : ∀ v ∈ S_L, IsSimpleEdgeSet (P2a v) := fun v hv =>
    pathEdgeSet_simple hd₁ (freshVtx_ne_of_tag (by decide))
      (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
      (fun k => freshVtx_ne_of_tag (by decide)) (fun k => freshVtx_ne_of_tag (by decide))
  have hP2b_s : ∀ v ∈ S_L, IsSimpleEdgeSet (P2b v) := fun v hv =>
    pathEdgeSet_simple hd₂ (freshVtx_ne_of_tag (by decide))
      (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
      (fun k => freshVtx_ne_of_tag (by decide)) (fun k => freshVtx_ne_of_tag (by decide))
  -- Every edge of `C1 v` contains a vertex of tag `1, 2, 3` (all `≥ base`), hence `∉ V_L`:
  have hP_verts_ge : ∀ (v : ℕ) (hv : v ∈ S_L),
      (∀ e ∈ P1a v, ∃ x ∈ e, x = jv v ∨ ∃ k, x = int1a v k) ∧
      (∀ e ∈ P1b v, ∃ x ∈ e, x = jv v ∨ ∃ k, x = int1b v k) ∧
      (∀ e ∈ P2a v, ∃ x ∈ e, x = jv v ∨ ∃ k, x = int2a v k) ∧
      (∀ e ∈ P2b v, ∃ x ∈ e, x = jv v ∨ ∃ k, x = int2b v k) := by
    intro v hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      refine ⟨pathVerts v (jv v) d₁ (int1a v) ⟨i.1 + 1, by omega⟩, by simp, ?_⟩
      unfold pathVerts; dsimp only
      rw [dite_eq_right (by omega)]
      by_cases h1 : i.1 + 1 = d₁
      · left; rw [dite_eq_left h1]
      · right; rw [dite_eq_right h1]; exact ⟨_, rfl⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      refine ⟨pathVerts (jv v) v d₂ (int1b v) ⟨i.1, by omega⟩, by simp, ?_⟩
      unfold pathVerts; dsimp only
      by_cases h0 : i.1 = 0
      · left; rw [dite_eq_left h0]
      · right; rw [dite_eq_right h0, dite_eq_right (by omega)]; exact ⟨_, rfl⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      refine ⟨pathVerts (jv v) c₀ d₁ (int2a v) ⟨i.1, by omega⟩, by simp, ?_⟩
      unfold pathVerts; dsimp only
      by_cases h0 : i.1 = 0
      · left; rw [dite_eq_left h0]
      · right; rw [dite_eq_right h0, dite_eq_right (by omega)]; exact ⟨_, rfl⟩
    · intro e he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      refine ⟨pathVerts c₀ (jv v) d₂ (int2b v) ⟨i.1 + 1, by omega⟩, by simp, ?_⟩
      unfold pathVerts; dsimp only
      rw [dite_eq_right (by omega)]
      by_cases h1 : i.1 + 1 = d₂
      · left; rw [dite_eq_left h1]
      · right; rw [dite_eq_right h1]; exact ⟨_, rfl⟩
  have hC1_verts : ∀ v, vertsOf (C1 v) ⊆ {v, jv v} ∪ Finset.univ.image (int1a v) ∪ Finset.univ.image (int1b v) := by
    intro v x hx
    rw [show vertsOf (C1 v) = vertsOf (P1a v) ∪ vertsOf (P1b v) from vertsOf_union _ _] at hx
    rcases Finset.mem_union.mp hx with h | h
    · have h1 := pathEdgeSet_verts_subset (int1a v) h
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      tauto
    · have h2 := pathEdgeSet_verts_subset (int1b v) h
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
      tauto
  have hC2_verts : ∀ v, vertsOf (C2 v) ⊆ {jv v, c₀} ∪ Finset.univ.image (int2a v) ∪ Finset.univ.image (int2b v) := by
    intro v x hx
    rw [show vertsOf (C2 v) = vertsOf (P2a v) ∪ vertsOf (P2b v) from vertsOf_union _ _] at hx
    rcases Finset.mem_union.mp hx with h | h
    · have h1 := pathEdgeSet_verts_subset (int2a v) h
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      tauto
    · have h2 := pathEdgeSet_verts_subset (int2b v) h
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
      tauto
  have hC1_simple : ∀ v ∈ S_L, IsSimpleEdgeSet (C1 v) := fun v hv e he =>
    (Finset.mem_union.mp he).elim (hP1a_s v hv e) (hP1b_s v hv e)
  have hC2_simple : ∀ v ∈ S_L, IsSimpleEdgeSet (C2 v) := fun v hv e he =>
    (Finset.mem_union.mp he).elim (hP2a_s v hv e) (hP2b_s v hv e)
  have hdisj_C1_C1 : ∀ v ∈ S_L, ∀ w ∈ S_L, v ≠ w → Disjoint (C1 v) (C1 w) := by
    intro v hv w hw hvw
    apply disjoint_edgeSet_of_verts_inter_card_le_one (hC1_simple v hv)
    have h0 : vertsOf (C1 v) ∩ vertsOf (C1 w) = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2
      have hv1 := hC1_verts v h1; have hw2 := hC1_verts w h2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hv1 hw2
      rcases hv1 with ((hx1 | hx1) | ⟨k, hx1⟩) | ⟨k, hx1⟩ <;>
      rcases hw2 with ((hx2 | hx2) | ⟨k', hx2⟩) | ⟨k', hx2⟩ <;>
      subst x
      · exact hvw hx2
      · exact hne_SL v hv 1 w hx2.symm
      · exact hne_SL v hv 2 (Nat.pair w k'.1) hx2
      · exact hne_SL v hv 3 (Nat.pair w k'.1) hx2
      · exact hne_SL w hw 1 v hx2
      · exact hvw (freshVtx_inj hx2).2
      · exact freshVtx_ne_of_tag (by decide) hx2
      · exact freshVtx_ne_of_tag (by decide) hx2
      · exact hne_SL w hw 2 (Nat.pair v k.1) hx2
      · exact freshVtx_ne_of_tag (by decide) hx2
      · exact hvw (Nat.pair_eq_pair.mp (freshVtx_inj hx2).2).1.symm
      · exact freshVtx_ne_of_tag (by decide) hx2
      · exact hne_SL w hw 3 (Nat.pair v k.1) hx2
      · exact freshVtx_ne_of_tag (by decide) hx2
      · exact freshVtx_ne_of_tag (by decide) hx2
      · exact hvw (Nat.pair_eq_pair.mp (freshVtx_inj hx2).2).1.symm
    rw [h0]; simp
  have hdisj_C2_C2 : ∀ v ∈ S_L, ∀ w ∈ S_L, v ≠ w → Disjoint (C2 v) (C2 w) := by
    intro v hv w hw hvw
    apply disjoint_edgeSet_of_verts_inter_card_le_one (hC2_simple v hv)
    have hsub : vertsOf (C2 v) ∩ vertsOf (C2 w) ⊆ {c₀} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      have hv1 := hC2_verts v h1; have hw2 := hC2_verts w h2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hv1 hw2 ⊢
      rcases hv1 with ((hx1 | hx1) | ⟨k, hx1⟩) | ⟨k, hx1⟩ <;>
      rcases hw2 with ((hx2 | hx2) | ⟨k', hx2⟩) | ⟨k', hx2⟩ <;>
      subst x
      · exact absurd (freshVtx_inj hx2).2 hvw
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · rfl
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd (Nat.pair_eq_pair.mp (freshVtx_inj hx2).2).1.symm hvw
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd (Nat.pair_eq_pair.mp (freshVtx_inj hx2).2).1.symm hvw
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdisj_C1_C2 : ∀ v ∈ S_L, ∀ w ∈ S_L, Disjoint (C1 v) (C2 w) := by
    intro v hv w hw
    apply disjoint_edgeSet_of_verts_inter_card_le_one (hC1_simple v hv)
    have hsub : vertsOf (C1 v) ∩ vertsOf (C2 w) ⊆ {jv w} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      have hv1 := hC1_verts v h1; have hw2 := hC2_verts w h2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hv1 hw2 ⊢
      rcases hv1 with ((hx1 | hx1) | ⟨k, hx1⟩) | ⟨k, hx1⟩ <;>
      rcases hw2 with ((hx2 | hx2) | ⟨k', hx2⟩) | ⟨k', hx2⟩ <;>
      subst x
      · exact absurd hx2.symm (hne_SL v hv 1 w)
      · exact absurd hx2.symm (hne_SL v hv 0 0)
      · exact absurd hx2 (hne_SL v hv 4 (Nat.pair w k'.1))
      · exact absurd hx2 (hne_SL v hv 5 (Nat.pair w k'.1))
      · exact hx2
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
      · exact absurd hx2 (freshVtx_ne_of_tag (by decide))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hBZ_decomp : IsCycleDecomp ℓ E_Z B_Z := by
    refine ⟨?_, rfl, ?_⟩
    · intro C hC
      rcases Finset.mem_union.mp hC with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩; exact hC1_cyc v hv
      · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩; exact hC2_cyc v hv
    · intro C₁ h1 C₂ h2 hne_C
      rcases Finset.mem_union.mp h1 with h1a | h1b <;>
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · rcases Finset.mem_image.mp h1a with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp h2a with ⟨w, hw, rfl⟩
        exact hdisj_C1_C1 v hv w hw (fun h => hne_C (h ▸ rfl))
      · rcases Finset.mem_image.mp h1a with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp h2b with ⟨w, hw, rfl⟩
        exact hdisj_C1_C2 v hv w hw
      · rcases Finset.mem_image.mp h1b with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp h2a with ⟨w, hw, rfl⟩
        exact (hdisj_C1_C2 w hw v hv).symm
      · rcases Finset.mem_image.mp h1b with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp h2b with ⟨w, hw, rfl⟩
        exact hdisj_C2_C2 v hv w hw (fun h => hne_C (h ▸ rfl))
  have hEZ_simple : IsSimpleEdgeSet E_Z := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨C, hCB, heC⟩
    rcases Finset.mem_union.mp hCB with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩; exact hC1_simple v hv e heC
    · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩; exact hC2_simple v hv e heC
  have hVZ_ge : ∀ x ∈ V_Z, base ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx0 | hx
    · rw [hx0]; exact freshVtx_ge base 0 0
    · rcases Finset.mem_biUnion.mp hx with ⟨v, _, hxv⟩
      simp only [V_v, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and] at hxv
      rcases hxv with (((hx1 | ⟨k, hx1⟩) | ⟨k, hx1⟩) | ⟨k, hx1⟩) | ⟨k, hx1⟩
      · rw [hx1]; exact freshVtx_ge base 1 v
      · rw [← hx1]; exact freshVtx_ge base 2 (Nat.pair v k.1)
      · rw [← hx1]; exact freshVtx_ge base 3 (Nat.pair v k.1)
      · rw [← hx1]; exact freshVtx_ge base 4 (Nat.pair v k.1)
      · rw [← hx1]; exact freshVtx_ge base 5 (Nat.pair v k.1)
  have hVZ_disj : Disjoint V_Z V_L := by
    rw [Finset.disjoint_left]
    intro x hxZ hxL
    exact Nat.not_lt.mpr (hVZ_ge x hxZ) (hbase x hxL)
  have hEZ_verts : vertsOf E_Z ⊆ V_L ∪ V_Z := by
    intro x hx
    rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩
    rcases Finset.mem_biUnion.mp he with ⟨C, hCB, heC⟩
    have hxC : x ∈ vertsOf C := mem_vertsOf_iff.mpr ⟨e, heC, hxe⟩
    rcases Finset.mem_union.mp hCB with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
      have hxv := hC1_verts v hxC
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxv
      rcases hxv with ((rfl | rfl) | h) | h
      · exact Finset.mem_union_left _ (hSL_sub hv)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨v, hv, by simp [V_v]⟩))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨v, hv, by simp [V_v, h]⟩))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨v, hv, by simp [V_v, h]⟩))
    · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
      have hxv := hC2_verts v hxC
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxv
      rcases hxv with ((rfl | rfl) | h) | h
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨v, hv, by simp [V_v]⟩))
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨v, hv, by simp [V_v, h]⟩))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨v, hv, by simp [V_v, h]⟩))
  have hEZ_no_VL : ∀ e ∈ E_Z, ¬ (e ⊆ V_L) := by
    intro e he hsub
    rcases Finset.mem_biUnion.mp he with ⟨C, hCB, heC⟩
    rcases Finset.mem_union.mp hCB with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
      rcases Finset.mem_union.mp heC with he1 | he2
      · obtain ⟨x, hxe, rfl | ⟨k, rfl⟩⟩ := (hP_verts_ge v hv).1 e he1
        · exact freshVtx_not_mem_of_gt hbase (hsub hxe)
        · exact freshVtx_not_mem_of_gt hbase (hsub hxe)
      · obtain ⟨x, hxe, rfl | ⟨k, rfl⟩⟩ := (hP_verts_ge v hv).2.1 e he2
        · exact freshVtx_not_mem_of_gt hbase (hsub hxe)
        · exact freshVtx_not_mem_of_gt hbase (hsub hxe)
    · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
      rcases Finset.mem_union.mp heC with he1 | he2
      · obtain ⟨x, hxe, rfl | ⟨k, rfl⟩⟩ := (hP_verts_ge v hv).2.2.1 e he1
        · exact freshVtx_not_mem_of_gt hbase (hsub hxe)
        · exact freshVtx_not_mem_of_gt hbase (hsub hxe)
      · obtain ⟨x, hxe, rfl | ⟨k, rfl⟩⟩ := (hP_verts_ge v hv).2.2.2 e he2
        · exact freshVtx_not_mem_of_gt hbase (hsub hxe)
        · exact freshVtx_not_mem_of_gt hbase (hsub hxe)
  have hEL_EZ_disj : Disjoint E_L E_Z := by
    rw [Finset.disjoint_left]
    intro e heL heZ
    exact hEZ_no_VL e heZ fun x hx => hDiv.2.1 (mem_vertsOf_iff.mpr ⟨e, heL, hx⟩)
  -- Cardinality of `V_Z`:
  have hVZ_card : V_Z.card ≤ 2 * ℓ * V_L.card + 1 := by
    have hVv_le : ∀ v ∈ S_L, (V_v v).card ≤ 2 * ℓ := by
      intro v _
      calc (V_v v).card
          ≤ ({jv v} : Finset ℕ).card + (Finset.univ.image (int1a v)).card +
            (Finset.univ.image (int1b v)).card + (Finset.univ.image (int2a v)).card +
            (Finset.univ.image (int2b v)).card := by
            have h1 := Finset.card_union_le ({jv v} ∪ Finset.univ.image (int1a v) ∪
              Finset.univ.image (int1b v) ∪ Finset.univ.image (int2a v)) (Finset.univ.image (int2b v))
            have h2 := Finset.card_union_le ({jv v} ∪ Finset.univ.image (int1a v) ∪
              Finset.univ.image (int1b v)) (Finset.univ.image (int2a v))
            have h3 := Finset.card_union_le ({jv v} ∪ Finset.univ.image (int1a v)) (Finset.univ.image (int1b v))
            have h4 := Finset.card_union_le ({jv v} : Finset ℕ) (Finset.univ.image (int1a v))
            dsimp only [V_v]
            omega
        _ ≤ 1 + (d₁ - 1) + (d₂ - 1) + (d₁ - 1) + (d₂ - 1) := by
            have h1 := Finset.card_image_le (f := int1a v) (s := Finset.univ)
            have h2 := Finset.card_image_le (f := int1b v) (s := Finset.univ)
            have h3 := Finset.card_image_le (f := int2a v) (s := Finset.univ)
            have h4 := Finset.card_image_le (f := int2b v) (s := Finset.univ)
            simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1 h2 h3 h4 ⊢
            omega
        _ ≤ 2 * ℓ := by omega
    calc V_Z.card ≤ (S_L.biUnion V_v).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ v ∈ S_L, (V_v v).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _v ∈ S_L, 2 * ℓ) + 1 := Nat.add_le_add_right (Finset.sum_le_sum hVv_le) 1
      _ = 2 * ℓ * S_L.card + 1 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * ℓ * V_L.card + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.card_le_card hSL_sub)) 1
  -- Edge count of `E_Z` and `E_L ∪ E_Z`:
  have hEZ_card : E_Z.card = ℓ * B_Z.card := by
    rw [mul_comm]; exact card_edges_of_cycleDecomp hBZ_decomp
  have hBZ_ge : 2 ≤ B_Z.card := by
    have h1 : (S_L.image C1).card = S_L.card := by
      rw [Finset.card_image_of_injOn]
      intro v hv w hw hEq
      by_contra hne_vw
      have hd := hdisj_C1_C1 v hv w hw hne_vw
      rw [hEq, disjoint_self] at hd
      have hneC : (C1 w).Nonempty := by
        have := isCycle_card (hC1_cyc w hw); exact Finset.card_pos.mp (by omega)
      exact hneC.ne_empty hd
    calc 2 ≤ S_L.card := hSL_card_ge
      _ = (S_L.image C1).card := h1.symm
      _ ≤ B_Z.card := Finset.card_le_card Finset.subset_union_left
  have hUnion_card : (E_L ∪ E_Z).card = E_L.card + E_Z.card := Finset.card_union_of_disjoint hEL_EZ_disj
  have hUnion_ge : 2 * ℓ ≤ (E_L ∪ E_Z).card := by
    rw [hUnion_card, hEZ_card]
    have : 2 * ℓ ≤ ℓ * B_Z.card := by nlinarith
    omega
  have hUnion_dvd : ℓ ∣ (E_L ∪ E_Z).card := by
    rw [hUnion_card, hEZ_card]
    exact dvd_add hDiv.2.2.1 ⟨B_Z.card, rfl⟩
  -- Every vertex has even degree in `E_L ∪ E_Z`:
  have hUnion_even : ∀ x, Even (degOf (E_L ∪ E_Z) x) := by
    intro x
    have hdeg_sum : degOf (E_L ∪ E_Z) x = degOf E_L x + degOf E_Z x := by
      unfold degOf; rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact hEL_EZ_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hdeg_sum]
    have hEL_ev : Even (degOf E_L x) := by
      by_cases hxL : x ∈ V_L
      · obtain ⟨k, hk⟩ := hDiv.2.2.2 x hxL; exact ⟨k, by omega⟩
      · have h0 : degOf E_L x = 0 := by
          unfold degOf; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hxe; exact hxL (hDiv.2.1 (mem_vertsOf_iff.mpr ⟨e, he, hxe⟩))
        rw [h0]; exact Even.zero
    exact hEL_ev.add (degOf_cycleDecomp_even hBZ_decomp x)
  -- Connectedness of `E_L ∪ E_Z`: every vertex in `vertsOf (E_L ∪ E_Z)` reaches `c₀`!
  have hpath_reach' : ∀ {u w : ℕ} {j : ℕ} (hj : 1 ≤ j) (intV : Fin (j - 1) → ℕ),
      pathEdgeSet u w j intV ⊆ E_L ∪ E_Z →
      ∀ k : Fin (j + 1),
        Relation.ReflTransGen (fun x y => ({x, y} : Finset ℕ) ∈ E_L ∪ E_Z)
          (pathVerts u w j intV k) w := by
    intro u w j hj intV hsub k
    have hstep : ∀ n (hn : n ≤ j),
        Relation.ReflTransGen (fun x y => ({x, y} : Finset ℕ) ∈ E_L ∪ E_Z)
          (pathVerts u w j intV ⟨j - n, by omega⟩) w := by
      intro n
      induction n with
      | zero =>
        intro _
        have : pathVerts u w j intV ⟨j - 0, by omega⟩ = w := by
          unfold pathVerts; simp [show ¬ (j = 0) by omega]
        rw [this]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hedge : ({pathVerts u w j intV ⟨j - (m + 1), by omega⟩,
            pathVerts u w j intV ⟨j - m, by omega⟩} : Finset ℕ) ∈ E_L ∪ E_Z := by
          apply hsub
          refine Finset.mem_image.mpr ⟨⟨j - (m + 1), by omega⟩, Finset.mem_univ _, ?_⟩
          have : j - (m + 1) + 1 = j - m := by omega
          simp [this]
        exact Relation.ReflTransGen.head hedge hprev
    have hk_eq : k = ⟨j - (j - k.1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk_eq]
    exact hstep (j - k.1) (by omega)
  have hreach_c0 : ∀ x ∈ vertsOf (E_L ∪ E_Z),
      Relation.ReflTransGen (fun a b => ({a, b} : Finset ℕ) ∈ E_L ∪ E_Z) x c₀ := by
    have hP1a_sub : ∀ v ∈ S_L, P1a v ⊆ E_L ∪ E_Z := fun v hv e he =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C1 v,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv), Finset.mem_union_left _ he⟩)
    have hP1b_sub : ∀ v ∈ S_L, P1b v ⊆ E_L ∪ E_Z := fun v hv e he =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C1 v,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv), Finset.mem_union_right _ he⟩)
    have hP2a_sub : ∀ v ∈ S_L, P2a v ⊆ E_L ∪ E_Z := fun v hv e he =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C2 v,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv), Finset.mem_union_left _ he⟩)
    have hP2b_sub : ∀ v ∈ S_L, P2b v ⊆ E_L ∪ E_Z := fun v hv e he =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C2 v,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv), Finset.mem_union_right _ he⟩)
    have hjv_to_c0 : ∀ v ∈ S_L,
        Relation.ReflTransGen (fun a b => ({a, b} : Finset ℕ) ∈ E_L ∪ E_Z) (jv v) c₀ := fun v hv => by
      have := hpath_reach' hd₁ (int2a v) (hP2a_sub v hv) ⟨0, by omega⟩
      simpa [pathVerts] using this
    have hv_to_c0 : ∀ v ∈ S_L,
        Relation.ReflTransGen (fun a b => ({a, b} : Finset ℕ) ∈ E_L ∪ E_Z) v c₀ := fun v hv => by
      have h1 := hpath_reach' hd₁ (int1a v) (hP1a_sub v hv) ⟨0, by omega⟩
      simp only [pathVerts, ↓reduceDIte] at h1
      exact h1.trans (hjv_to_c0 v hv)
    intro x hx
    rw [vertsOf_union] at hx
    rcases Finset.mem_union.mp hx with hxL | hxZ
    · exact hv_to_c0 x hxL
    · rcases mem_vertsOf_iff.mp hxZ with ⟨e, he, hxe⟩
      rcases Finset.mem_biUnion.mp he with ⟨C, hCB, heC⟩
      have hxC : x ∈ vertsOf C := mem_vertsOf_iff.mpr ⟨e, heC, hxe⟩
      rcases Finset.mem_union.mp hCB with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
        have hxv := hC1_verts v hxC
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and] at hxv
        rcases hxv with ((hx1 | hx1) | ⟨k, hx1⟩) | ⟨k, hx1⟩ <;> subst x
        · exact hv_to_c0 v hv
        · exact hjv_to_c0 v hv
        · have h1 := hpath_reach' hd₁ (int1a v) (hP1a_sub v hv) ⟨k.1 + 1, by omega⟩
          have heq : pathVerts v (jv v) d₁ (int1a v) ⟨k.1 + 1, by omega⟩ = int1a v k := by
            unfold pathVerts; simp [show ¬ (k.1 + 1 = d₁) by omega]
          rw [heq] at h1; exact h1.trans (hjv_to_c0 v hv)
        · have h1 := hpath_reach' hd₂ (int1b v) (hP1b_sub v hv) ⟨k.1 + 1, by omega⟩
          have heq : pathVerts (jv v) v d₂ (int1b v) ⟨k.1 + 1, by omega⟩ = int1b v k := by
            unfold pathVerts; simp [show ¬ (k.1 + 1 = d₂) by omega]
          rw [heq] at h1; exact h1.trans (hv_to_c0 v hv)
      · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
        have hxv := hC2_verts v hxC
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and] at hxv
        rcases hxv with ((hx1 | hx1) | ⟨k, hx1⟩) | ⟨k, hx1⟩ <;> subst x
        · exact hjv_to_c0 v hv
        · exact Relation.ReflTransGen.refl
        · have h1 := hpath_reach' hd₁ (int2a v) (hP2a_sub v hv) ⟨k.1 + 1, by omega⟩
          have heq : pathVerts (jv v) c₀ d₁ (int2a v) ⟨k.1 + 1, by omega⟩ = int2a v k := by
            unfold pathVerts; simp [show ¬ (k.1 + 1 = d₁) by omega]
          rw [heq] at h1; exact h1
        · have h1 := hpath_reach' hd₂ (int2b v) (hP2b_sub v hv) ⟨k.1 + 1, by omega⟩
          have heq : pathVerts c₀ (jv v) d₂ (int2b v) ⟨k.1 + 1, by omega⟩ = int2b v k := by
            unfold pathVerts; simp [show ¬ (k.1 + 1 = d₂) by omega]
          rw [heq] at h1; exact h1.trans (hjv_to_c0 v hv)
  have hUnion_conn : ∀ u ∈ vertsOf (E_L ∪ E_Z), ∀ w ∈ vertsOf (E_L ∪ E_Z),
      Relation.ReflTransGen (fun x y => ({x, y} : Finset ℕ) ∈ E_L ∪ E_Z) u w := by
    intro u hu w hw
    have hsym : ∀ a b, Relation.ReflTransGen (fun x y => ({x, y} : Finset ℕ) ∈ E_L ∪ E_Z) a b →
        Relation.ReflTransGen (fun x y => ({x, y} : Finset ℕ) ∈ E_L ∪ E_Z) b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head (by rwa [Finset.pair_comm]) ih
    exact (hreach_c0 u hu).trans (hsym _ _ (hreach_c0 w hw))
  -- Rooted potential bound for EVERY `H ⊆ E_Z` (using ONLY `S_L.biUnion V_v`, not even `c₀`!):
  have hEZ_pot_no_c0 : ∀ H ⊆ E_Z, (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ S_L.biUnion V_v).card := by
    intro H hH
    -- Partition `H` across `v ∈ S_L` into `H ∩ (C1 v ∪ C2 v)`, and each into `P1a, P1b, P2a, P2b`:
    have hdisj_P1a_P1b : ∀ v ∈ S_L, Disjoint (P1a v) (P1b v) := by
      intro v hv
      have hC := hC1_cyc v hv
      have hcard_tot : (C1 v).card = ℓ := isCycle_card hC
      have h1 := pathEdgeSet_card hd₁ (hne_SL v hv 1 v).symm
        (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
        (fun k => hne_SL v hv 2 (Nat.pair v k.1)) (fun k => freshVtx_ne_of_tag (by decide))
      have h2 := pathEdgeSet_card hd₂ (hne_SL v hv 1 v)
        (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
        (fun k => freshVtx_ne_of_tag (by decide)) (fun k => hne_SL v hv 3 (Nat.pair v k.1))
      have hinter := Finset.card_union_add_card_inter (P1a v) (P1b v)
      rw [show P1a v ∪ P1b v = C1 v from rfl, hcard_tot, h1, h2] at hinter
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hdisj_P2a_P2b : ∀ v ∈ S_L, Disjoint (P2a v) (P2b v) := by
      intro v hv
      have hcard_tot : (C2 v).card = ℓ := isCycle_card (hC2_cyc v hv)
      have h1 := pathEdgeSet_card (u := jv v) (w := c₀) (intV := int2a v) hd₁
        (freshVtx_ne_of_tag (by decide))
        (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
        (fun k => freshVtx_ne_of_tag (by decide)) (fun k => freshVtx_ne_of_tag (by decide))
      have h2 := pathEdgeSet_card (u := c₀) (w := jv v) (intV := int2b v) hd₂
        (freshVtx_ne_of_tag (by decide))
        (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
        (fun k => freshVtx_ne_of_tag (by decide)) (fun k => freshVtx_ne_of_tag (by decide))
      have hinter := Finset.card_union_add_card_inter (P2a v) (P2b v)
      rw [show P2a v ∪ P2b v = C2 v from rfl, hcard_tot, h1, h2] at hinter
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    -- For each `v ∈ S_L`, bound `2 * ((ℓ - 2) * |H ∩ (C1 v ∪ C2 v)| - ℓ * |vertsOf H ∩ V_v v|) ≤ 0`:
    have hv_bound : ∀ v ∈ S_L,
        ((ℓ : ℤ) - 2) * ((H ∩ (C1 v ∪ C2 v)).card : ℤ) ≤
          (ℓ : ℤ) * ((vertsOf H ∩ V_v v).card : ℤ) := by
      intro v hv
      have hH_card : (H ∩ (C1 v ∪ C2 v)).card =
          (H ∩ P1a v).card + (H ∩ P1b v).card + (H ∩ P2a v).card + (H ∩ P2b v).card := by
        have h1 : H ∩ (C1 v ∪ C2 v) = (H ∩ C1 v) ∪ (H ∩ C2 v) := Finset.inter_union_distrib_left _ _ _
        have h2 : H ∩ C1 v = (H ∩ P1a v) ∪ (H ∩ P1b v) := Finset.inter_union_distrib_left _ _ _
        have h3 : H ∩ C2 v = (H ∩ P2a v) ∪ (H ∩ P2b v) := Finset.inter_union_distrib_left _ _ _
        rw [h1, Finset.card_union_of_disjoint ((hdisj_C1_C2 v hv v hv).mono
              Finset.inter_subset_right Finset.inter_subset_right),
            h2, Finset.card_union_of_disjoint ((hdisj_P1a_P1b v hv).mono
              Finset.inter_subset_right Finset.inter_subset_right),
            h3, Finset.card_union_of_disjoint ((hdisj_P2a_P2b v hv).mono
              Finset.inter_subset_right Finset.inter_subset_right)]
        omega
      -- Disjointness of the 5 pieces of `V_v v`:
      have hVv_card : (vertsOf H ∩ V_v v).card =
          (if jv v ∈ vertsOf H then 1 else 0) +
          (vertsOf H ∩ Finset.univ.image (int1a v)).card +
          (vertsOf H ∩ Finset.univ.image (int1b v)).card +
          (vertsOf H ∩ Finset.univ.image (int2a v)).card +
          (vertsOf H ∩ Finset.univ.image (int2b v)).card := by
        have hdisj_tag : ∀ (s₁ s₂ : Finset ℕ) (t₁ t₂ : ℕ), t₁ ≠ t₂ →
            (∀ x ∈ s₁, ∃ i, x = freshVtx base t₁ i) →
            (∀ x ∈ s₂, ∃ i, x = freshVtx base t₂ i) → Disjoint s₁ s₂ := by
          intro s₁ s₂ t₁ t₂ hne hs1 hs2
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨i1, hx1'⟩ := hs1 x hx1; obtain ⟨i2, hx2'⟩ := hs2 x hx2
          exact freshVtx_ne_of_tag hne (hx1'.symm.trans hx2')
        have hd_a : Disjoint ({jv v} : Finset ℕ) (Finset.univ.image (int1a v)) :=
          hdisj_tag _ _ 1 2 (by decide) (fun x hx => ⟨v, by simpa using hx⟩)
            (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)
        have hd_b : Disjoint ({jv v} ∪ Finset.univ.image (int1a v)) (Finset.univ.image (int1b v)) :=
          Finset.disjoint_union_left.mpr
            ⟨hdisj_tag _ _ 1 3 (by decide) (fun x hx => ⟨v, by simpa using hx⟩)
              (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩),
             hdisj_tag _ _ 2 3 (by decide)
              (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)
              (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)⟩
        have hd_c : Disjoint ({jv v} ∪ Finset.univ.image (int1a v) ∪ Finset.univ.image (int1b v))
            (Finset.univ.image (int2a v)) :=
          Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr
              ⟨hdisj_tag _ _ 1 4 (by decide) (fun x hx => ⟨v, by simpa using hx⟩)
                (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩),
               hdisj_tag _ _ 2 4 (by decide)
                (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)
                (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)⟩,
             hdisj_tag _ _ 3 4 (by decide)
              (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)
              (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)⟩
        have hd_d : Disjoint ({jv v} ∪ Finset.univ.image (int1a v) ∪ Finset.univ.image (int1b v) ∪
            Finset.univ.image (int2a v)) (Finset.univ.image (int2b v)) :=
          Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr
                ⟨hdisj_tag _ _ 1 5 (by decide) (fun x hx => ⟨v, by simpa using hx⟩)
                  (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩),
                 hdisj_tag _ _ 2 5 (by decide)
                  (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)
                  (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)⟩,
               hdisj_tag _ _ 3 5 (by decide)
                (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)
                (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)⟩,
             hdisj_tag _ _ 4 5 (by decide)
              (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)
              (fun x hx => by rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨_, rfl⟩)⟩
        have hsing : (vertsOf H ∩ {jv v}).card = if jv v ∈ vertsOf H then 1 else 0 := by
          split_ifs with h
          · rw [show vertsOf H ∩ {jv v} = {jv v} by ext x; simp [h]]; simp
          · rw [show vertsOf H ∩ {jv v} = ∅ by ext x; simp; rintro hx rfl; exact h hx]; simp
        simp only [V_v, Finset.inter_union_distrib_left]
        rw [Finset.card_union_of_disjoint (hd_d.mono
              (by intro x hx; simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢; tauto)
              Finset.inter_subset_right),
            Finset.card_union_of_disjoint (hd_c.mono
              (by intro x hx; simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢; tauto)
              Finset.inter_subset_right),
            Finset.card_union_of_disjoint (hd_b.mono
              (by intro x hx; simp only [Finset.mem_union, Finset.mem_inter] at hx ⊢; tauto)
              Finset.inter_subset_right),
            Finset.card_union_of_disjoint (hd_a.mono
              Finset.inter_subset_right Finset.inter_subset_right), hsing]
      -- Apply `pathEdgeSet_excess_le` to all 4 paths!
      have he1a := pathEdgeSet_excess_le (ℓ := ℓ) (by omega) hd₁ (hne_SL v hv 1 v).symm
        (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
        (fun k => hne_SL v hv 2 _) (fun k => freshVtx_ne_of_tag (by decide))
        (Finset.inter_subset_right (s₁ := H) (s₂ := P1a v))
        (aU := 0) (aW := 2) le_rfl (by norm_num) (by omega)
      have he1b := pathEdgeSet_excess_le (ℓ := ℓ) (by omega) hd₂ (hne_SL v hv 1 v)
        (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
        (fun k => freshVtx_ne_of_tag (by decide)) (fun k => hne_SL v hv 3 _)
        (Finset.inter_subset_right (s₁ := H) (s₂ := P1b v))
        (aU := 0) (aW := 0) le_rfl le_rfl (by omega)
      have he2a := pathEdgeSet_excess_le (ℓ := ℓ) (by omega) hd₁ (freshVtx_ne_of_tag (by decide))
        (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
        (fun k => freshVtx_ne_of_tag (by decide)) (fun k => freshVtx_ne_of_tag (by decide))
        (Finset.inter_subset_right (s₁ := H) (s₂ := P2a v))
        (aU := 2) (aW := 0) (by norm_num) le_rfl (by omega)
      have he2b := pathEdgeSet_excess_le (ℓ := ℓ) (by omega) hd₂ (freshVtx_ne_of_tag (by decide))
        (fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2)
        (fun k => freshVtx_ne_of_tag (by decide)) (fun k => freshVtx_ne_of_tag (by decide))
        (Finset.inter_subset_right (s₁ := H) (s₂ := P2b v))
        (aU := 0) (aW := 0) le_rfl le_rfl (by omega)
      -- Monotonicity of `vertsOf (H ∩ P) ⊆ vertsOf H`:
      have hsub_v : ∀ P : Finset (Finset ℕ), vertsOf (H ∩ P) ⊆ vertsOf H := fun P =>
        vertsOf_subset_of_subset Finset.inter_subset_left
      have hm1a : ((vertsOf (H ∩ P1a v) ∩ Finset.univ.image (int1a v)).card : ℤ) ≤
          ((vertsOf H ∩ Finset.univ.image (int1a v)).card : ℤ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right (hsub_v _))
      have hm1b : ((vertsOf (H ∩ P1b v) ∩ Finset.univ.image (int1b v)).card : ℤ) ≤
          ((vertsOf H ∩ Finset.univ.image (int1b v)).card : ℤ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right (hsub_v _))
      have hm2a : ((vertsOf (H ∩ P2a v) ∩ Finset.univ.image (int2a v)).card : ℤ) ≤
          ((vertsOf H ∩ Finset.univ.image (int2a v)).card : ℤ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right (hsub_v _))
      have hm2b : ((vertsOf (H ∩ P2b v) ∩ Finset.univ.image (int2b v)).card : ℤ) ≤
          ((vertsOf H ∩ Finset.univ.image (int2b v)).card : ℤ) := by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right (hsub_v _))
      have hj1 : (if jv v ∈ vertsOf (H ∩ P1a v) then (2 : ℤ) else 0) ≤
          if jv v ∈ vertsOf H then 2 else 0 := by
        split_ifs with h1 h2 <;> first | linarith | exact absurd (hsub_v _ h1) h2
      have hj2 : (if jv v ∈ vertsOf (H ∩ P2a v) then (2 : ℤ) else 0) ≤
          if jv v ∈ vertsOf H then 2 else 0 := by
        split_ifs with h1 h2 <;> first | linarith | exact absurd (hsub_v _ h1) h2
      have hℓ_ge4 : (4 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
      have h_if : (if jv v ∈ vertsOf H then (2 : ℤ) else 0) + (if jv v ∈ vertsOf H then (2 : ℤ) else 0) ≤
          2 * (ℓ : ℤ) * (if jv v ∈ vertsOf H then (1 : ℤ) else 0) := by
        split_ifs <;> linarith
      have h2ℓ_nn : (0 : ℤ) ≤ 2 * (ℓ : ℤ) := by linarith
      have hm1a' := mul_le_mul_of_nonneg_left hm1a h2ℓ_nn
      have hm1b' := mul_le_mul_of_nonneg_left hm1b h2ℓ_nn
      have hm2a' := mul_le_mul_of_nonneg_left hm2a h2ℓ_nn
      have hm2b' := mul_le_mul_of_nonneg_left hm2b h2ℓ_nn
      have he1a' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ P1a v).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ P1a v) ∩ Finset.univ.image (int1a v)).card : ℤ)) ≤
          if jv v ∈ vertsOf (H ∩ P1a v) then 2 else 0 := by
        simpa only [ite_self, zero_add] using he1a
      have he1b' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ P1b v).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ P1b v) ∩ Finset.univ.image (int1b v)).card : ℤ)) ≤ 0 := by
        simpa only [ite_self, add_zero] using he1b
      have he2a' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ P2a v).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ P2a v) ∩ Finset.univ.image (int2a v)).card : ℤ)) ≤
          if jv v ∈ vertsOf (H ∩ P2a v) then 2 else 0 := by
        simpa only [ite_self, add_zero] using he2a
      have he2b' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ P2b v).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ P2b v) ∩ Finset.univ.image (int2b v)).card : ℤ)) ≤ 0 := by
        simpa only [ite_self, add_zero] using he2b
      rw [hH_card, hVv_card]
      push_cast
      linarith [he1a', he1b', he2a', he2b', hm1a', hm1b', hm2a', hm2b', hj1, hj2, h_if]
    -- Sum `hv_bound` over `v ∈ S_L`!
    have hH_sum : H.card = ∑ v ∈ S_L, (H ∩ (C1 v ∪ C2 v)).card := by
      have hEq : H = S_L.biUnion (fun v => H ∩ (C1 v ∪ C2 v)) := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_union]
        constructor
        · intro heH
          rcases Finset.mem_biUnion.mp (hH heH) with ⟨C, hCB, heC⟩
          rcases Finset.mem_union.mp hCB with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩; exact ⟨v, hv, heH, Or.inl heC⟩
          · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩; exact ⟨v, hv, heH, Or.inr heC⟩
        · rintro ⟨_, _, heH, _⟩; exact heH
      conv_lhs => rw [hEq]
      rw [Finset.card_biUnion]
      intro v hv w hw hvw
      refine (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hdisj_C1_C1 v hv w hw hvw, hdisj_C1_C2 v hv w hw⟩,
         Finset.disjoint_union_right.mpr ⟨(hdisj_C1_C2 w hw v hv).symm, hdisj_C2_C2 v hv w hw hvw⟩⟩).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hVZ_sum : ∑ v ∈ S_L, (vertsOf H ∩ V_v v).card ≤ (vertsOf H ∩ S_L.biUnion V_v).card := by
      have hsub : S_L.biUnion (fun v => vertsOf H ∩ V_v v) ⊆ vertsOf H ∩ S_L.biUnion V_v := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨v, hv, hxH⟩
        rcases Finset.mem_inter.mp hxH with ⟨h1, h2⟩
        exact Finset.mem_inter.mpr ⟨h1, Finset.mem_biUnion.mpr ⟨v, hv, h2⟩⟩
      have hcard_eq : (S_L.biUnion (fun v => vertsOf H ∩ V_v v)).card =
          ∑ v ∈ S_L, (vertsOf H ∩ V_v v).card := by
        rw [Finset.card_biUnion]
        intro v _ w _ hvw
        refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [V_v, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and] at hx1 hx2
        rcases hx1 with (((rfl | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩ <;>
        rcases hx2 with (((h | ⟨k', h⟩) | ⟨k', h⟩) | ⟨k', h⟩) | ⟨k', h⟩ <;>
        (first
          | exact freshVtx_ne_of_tag (by decide) h
          | exact hvw (freshVtx_inj h).2
          | exact hvw (Nat.pair_eq_pair.mp (freshVtx_inj h).2).1.symm)
      rw [← hcard_eq]; exact Finset.card_le_card hsub
    have hZ : (((ℓ - 2) * H.card : ℕ) : ℤ) ≤ ((ℓ * (vertsOf H ∩ S_L.biUnion V_v).card : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ ℓ), hH_sum]
      push_cast
      rw [Finset.mul_sum]
      calc ∑ v ∈ S_L, ((ℓ : ℤ) - 2) * ((H ∩ (C1 v ∪ C2 v)).card : ℤ)
          ≤ ∑ v ∈ S_L, (ℓ : ℤ) * ((vertsOf H ∩ V_v v).card : ℤ) :=
            Finset.sum_le_sum fun v hv => hv_bound v hv
        _ = (ℓ : ℤ) * ∑ v ∈ S_L, ((vertsOf H ∩ V_v v).card : ℤ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (ℓ : ℤ) * ((vertsOf H ∩ S_L.biUnion V_v).card : ℤ) := by
            have hle : (∑ v ∈ S_L, ((vertsOf H ∩ V_v v).card : ℤ)) ≤ ((vertsOf H ∩ S_L.biUnion V_v).card : ℤ) := by
              exact_mod_cast hVZ_sum
            exact mul_le_mul_of_nonneg_left hle (by exact_mod_cast Nat.zero_le ℓ)
    exact_mod_cast hZ
  have hEZ_pot : ∀ H ⊆ E_Z, (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ V_Z).card := fun H hH =>
    (hEZ_pot_no_c0 H hH).trans (Nat.mul_le_mul_left ℓ (Finset.card_le_card
      (Finset.inter_subset_inter_left (Finset.subset_insert c₀ _))))
  -- Ordinary 2-density bound for every nonempty `H ⊆ E_Z`:
  have hEZ_ord : ∀ H ⊆ E_Z, H.Nonempty → (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card := by
    intro H hH hneH
    obtain ⟨e₀, he0H⟩ := hneH
    rcases Finset.mem_biUnion.mp (hH he0H) with ⟨C₀, hC0B, he0C⟩
    have hex_v0 : ∃ v₀ ∈ S_L, e₀ ∈ C1 v₀ ∪ C2 v₀ := by
      rcases Finset.mem_union.mp hC0B with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v₀, hv₀, rfl⟩; exact ⟨v₀, hv₀, Finset.mem_union_left _ he0C⟩
      · rcases Finset.mem_image.mp h2 with ⟨v₀, hv₀, rfl⟩; exact ⟨v₀, hv₀, Finset.mem_union_right _ he0C⟩
    obtain ⟨v₀, hv0, he0v0⟩ := hex_v0
    -- Ordinary bound on `H₀ = H ∩ (C1 v₀ ∪ C2 v₀)`:
    have h0_ord : (ℓ - 2) * (H ∩ (C1 v₀ ∪ C2 v₀)).card + (ℓ + 2) ≤
        ℓ * (vertsOf (H ∩ (C1 v₀ ∪ C2 v₀))).card := by
      let H1 := H ∩ C1 v₀; let H2 := H ∩ C2 v₀
      have hH0_card : (H ∩ (C1 v₀ ∪ C2 v₀)).card = H1.card + H2.card := by
        rw [Finset.inter_union_distrib_left]
        exact Finset.card_union_of_disjoint
          ((hdisj_C1_C2 v₀ hv0 v₀ hv0).mono Finset.inter_subset_right Finset.inter_subset_right)
      by_cases hH1_ne : H1.Nonempty
      · have h1 := isCycle_ordinary_potential (by omega) le_rfl (hC1_cyc v₀ hv0) Finset.inter_subset_right hH1_ne
        have h2 := isCycle_rooted_one_vertex (by omega) (hC2_cyc v₀ hv0) (jv v₀) (H := H2) Finset.inter_subset_right
        have hdisjV : Disjoint (vertsOf H1) (vertsOf H2 \ {jv v₀}) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have hx1' := hC1_verts v₀ (vertsOf_subset_of_subset Finset.inter_subset_right hx1)
          have hx2' := hC2_verts v₀ (vertsOf_subset_of_subset Finset.inter_subset_right (Finset.mem_sdiff.mp hx2).1)
          have hne_jv : x ≠ jv v₀ := fun h => (Finset.mem_sdiff.mp hx2).2 (by simp [h])
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and] at hx1' hx2'
          rcases hx1' with ((hx1a | hx1a) | ⟨k, hx1a⟩) | ⟨k, hx1a⟩ <;>
          rcases hx2' with ((hx2a | hx2a) | ⟨k', hx2a⟩) | ⟨k', hx2a⟩ <;>
          subst x
          · exact hne_SL v₀ hv0 1 v₀ hx2a.symm
          · exact hne_SL v₀ hv0 0 0 hx2a.symm
          · exact hne_SL v₀ hv0 4 (Nat.pair v₀ k'.1) hx2a
          · exact hne_SL v₀ hv0 5 (Nat.pair v₀ k'.1) hx2a
          · exact hne_jv rfl
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
          · exact freshVtx_ne_of_tag (by decide) hx2a
        have hsubV : vertsOf H1 ∪ (vertsOf H2 \ {jv v₀}) ⊆ vertsOf (H ∩ (C1 v₀ ∪ C2 v₀)) := by
          intro x hx; rcases Finset.mem_union.mp hx with h | h
          · exact vertsOf_subset_of_subset (Finset.inter_subset_inter_left Finset.subset_union_left) h
          · exact vertsOf_subset_of_subset (Finset.inter_subset_inter_left Finset.subset_union_right)
              (Finset.mem_sdiff.mp h).1
        have hVcard : (vertsOf H1).card + (vertsOf H2 \ {jv v₀}).card ≤ (vertsOf (H ∩ (C1 v₀ ∪ C2 v₀))).card := by
          rw [← Finset.card_union_of_disjoint hdisjV]; exact Finset.card_le_card hsubV
        have hmul := Nat.mul_le_mul_left ℓ hVcard
        rw [Nat.mul_add] at hmul
        rw [hH0_card, Nat.mul_add]
        linarith [h1, h2, hmul]
      · have hH1_emp : H1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH1_ne
        have hH2_ne : H2.Nonempty := ⟨e₀, Finset.mem_inter.mpr ⟨he0H, by
          rcases Finset.mem_union.mp he0v0 with h1 | h2
          · have hmem : e₀ ∈ H1 := Finset.mem_inter.mpr ⟨he0H, h1⟩
            rw [hH1_emp] at hmem; exact absurd hmem (by simp)
          · exact h2⟩⟩
        have h2 := isCycle_ordinary_potential (by omega) le_rfl (hC2_cyc v₀ hv0) Finset.inter_subset_right hH2_ne
        have hsubV : vertsOf H2 ⊆ vertsOf (H ∩ (C1 v₀ ∪ C2 v₀)) :=
          vertsOf_subset_of_subset (Finset.inter_subset_inter_left Finset.subset_union_right)
        rw [hH0_card, hH1_emp, Finset.card_empty, zero_add]
        exact h2.trans (Nat.mul_le_mul_left ℓ (Finset.card_le_card hsubV))
    -- Apply `hEZ_pot_no_c0` to `Hr = H \ (C1 v₀ ∪ C2 v₀)`: its vertices in `S_L.biUnion V_v` are disjoint from `vertsOf (H ∩ (C1 v₀ ∪ C2 v₀))`!
    let H0 := H ∩ (C1 v₀ ∪ C2 v₀)
    let Hr := H \ (C1 v₀ ∪ C2 v₀)
    have hHr_pot := hEZ_pot_no_c0 Hr (Finset.sdiff_subset.trans hH)
    have hH_split : H.card = H0.card + Hr.card := by
      rw [add_comm]; exact (Finset.card_sdiff_add_card_inter H (C1 v₀ ∪ C2 v₀)).symm
    have hdisj_V : Disjoint (vertsOf H0) (vertsOf Hr ∩ S_L.biUnion V_v) := by
      rw [Finset.disjoint_left]; intro x hx0 hxr
      rcases Finset.mem_inter.mp hxr with ⟨hxHr, hxVv⟩
      rcases Finset.mem_biUnion.mp hxVv with ⟨v, hv, hxv⟩
      have hv_ne : v ≠ v₀ := by
        intro hEq; subst hEq
        rcases mem_vertsOf_iff.mp hxHr with ⟨e, heHr, hxe⟩
        rcases Finset.mem_sdiff.mp heHr with ⟨heH, heNot0⟩
        rcases Finset.mem_biUnion.mp (hH heH) with ⟨C, hCB, heC⟩
        have hbad : ∀ w ∈ S_L, w ≠ v → x ∉ vertsOf (C1 w) ∧ x ∉ vertsOf (C2 w) := by
          intro w hw hne
          simp only [V_v, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
            true_and] at hxv
          constructor
          · intro h1; have h1' := hC1_verts w h1
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_univ, true_and] at h1'
            rcases hxv with (((hxv | ⟨k, hxv⟩) | ⟨k, hxv⟩) | ⟨k, hxv⟩) | ⟨k, hxv⟩ <;>
            rcases h1' with ((h1' | h1') | ⟨k', h1'⟩) | ⟨k', h1'⟩ <;>
            subst x <;> first | exact hne_SL w hw _ _ h1' |
              exact hne (freshVtx_inj h1').2.symm | exact freshVtx_ne_of_tag (by decide) h1' |
              exact hne (Nat.pair_eq_pair.mp (freshVtx_inj h1').2).1
          · intro h2; have h2' := hC2_verts w h2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_univ, true_and] at h2'
            rcases hxv with (((hxv | ⟨k, hxv⟩) | ⟨k, hxv⟩) | ⟨k, hxv⟩) | ⟨k, hxv⟩ <;>
            rcases h2' with ((h2' | h2') | ⟨k', h2'⟩) | ⟨k', h2'⟩ <;>
            subst x <;> first | exact hne (freshVtx_inj h2').2.symm | exact freshVtx_ne_of_tag (by decide) h2' |
              exact hne (Nat.pair_eq_pair.mp (freshVtx_inj h2').2).1
        rcases Finset.mem_union.mp hCB with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨w, hw, rfl⟩
          exact (hbad w hw (fun h => heNot0 (Finset.mem_union_left _ (h ▸ heC)))).1 (mem_vertsOf_iff.mpr ⟨e, heC, hxe⟩)
        · rcases Finset.mem_image.mp h2 with ⟨w, hw, rfl⟩
          exact (hbad w hw (fun h => heNot0 (Finset.mem_union_right _ (h ▸ heC)))).2 (mem_vertsOf_iff.mpr ⟨e, heC, hxe⟩)
      -- Now `x ∈ vertsOf H0 ⊆ vertsOf (C1 v₀) ∪ vertsOf (C2 v₀)` AND `x ∈ V_v v` with `v ≠ v₀`: impossible!
      have hx0' : x ∈ vertsOf (C1 v₀) ∪ vertsOf (C2 v₀) := by
        rw [← vertsOf_union]; exact vertsOf_subset_of_subset Finset.inter_subset_right hx0
      simp only [V_v, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hxv
      rcases Finset.mem_union.mp hx0' with h1 | h2
      · have h1' := hC1_verts v₀ h1
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and] at h1'
        rcases hxv with (((hxv | ⟨k, hxv⟩) | ⟨k, hxv⟩) | ⟨k, hxv⟩) | ⟨k, hxv⟩ <;>
        rcases h1' with ((h1' | h1') | ⟨k', h1'⟩) | ⟨k', h1'⟩ <;>
        subst x <;> first | exact hne_SL v₀ hv0 _ _ h1' |
          exact hv_ne (freshVtx_inj h1').2 | exact freshVtx_ne_of_tag (by decide) h1' |
          exact hv_ne (Nat.pair_eq_pair.mp (freshVtx_inj h1').2).1.symm
      · have h2' := hC2_verts v₀ h2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and] at h2'
        rcases hxv with (((hxv | ⟨k, hxv⟩) | ⟨k, hxv⟩) | ⟨k, hxv⟩) | ⟨k, hxv⟩ <;>
        rcases h2' with ((h2' | h2') | ⟨k', h2'⟩) | ⟨k', h2'⟩ <;>
        subst x <;> first | exact hv_ne (freshVtx_inj h2').2 | exact freshVtx_ne_of_tag (by decide) h2' |
          exact hv_ne (Nat.pair_eq_pair.mp (freshVtx_inj h2').2).1.symm
    have hV_sub : vertsOf H0 ∪ (vertsOf Hr ∩ S_L.biUnion V_v) ⊆ vertsOf H := by
      intro x hx; rcases Finset.mem_union.mp hx with h | h
      · exact vertsOf_subset_of_subset Finset.inter_subset_left h
      · exact vertsOf_subset_of_subset Finset.sdiff_subset (Finset.mem_inter.mp h).1
    have hV_card : (vertsOf H0).card + (vertsOf Hr ∩ S_L.biUnion V_v).card ≤ (vertsOf H).card := by
      rw [← Finset.card_union_of_disjoint hdisj_V]; exact Finset.card_le_card hV_sub
    have hmul := Nat.mul_le_mul_left ℓ hV_card
    rw [Nat.mul_add] at hmul
    rw [hH_split, Nat.mul_add]
    linarith [h0_ord, hHr_pot, hmul]
  exact ⟨E_Z, B_Z, V_Z, hEZ_simple, hEZ_verts, hVZ_disj, hVZ_ge, hEZ_no_VL, hEL_EZ_disj,
    hBZ_decomp, hVZ_card, hUnion_ge, hUnion_dvd, hUnion_even, hUnion_conn, hEZ_pot, hEZ_ord⟩

/-- **Fresh Bouquet of `K = M / ℓ` `ℓ`-Cycles Sharing One Hub (`CYCLES.md` §2–3):**
For `ℓ ≥ 4`, `K ≥ 2`, `M = K * ℓ`, builds an edge-disjoint bouquet `(E_B, B_B)` with fresh vertices
`V_B` (all `≥ base`, `|V_B| ≤ M`), an Euler tour `Y : Fin M → ℕ` of `E_B`, and zero rooted excess
`(ℓ - 2) * |H| ≤ ℓ * |vertsOf H ∩ V_B|` for every `H ⊆ E_B`! -/
lemma exists_cycle_bouquet {ℓ K : ℕ} (hℓ : 4 ≤ ℓ) (hK : 2 ≤ K) (base : ℕ) :
    ∃ (E_B : Finset (Finset ℕ)) (B_B : Finset (Finset (Finset ℕ))) (V_B : Finset ℕ)
      (Y : Fin (K * ℓ) → ℕ),
      IsSimpleEdgeSet E_B ∧
      vertsOf E_B ⊆ V_B ∧
      (∀ v ∈ V_B, base ≤ v) ∧
      V_B.card ≤ K * ℓ ∧
      IsCycleDecomp ℓ E_B B_B ∧
      IsEulerTour E_B Y ∧
      (∀ H ⊆ E_B, (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ V_B).card) ∧
      (∀ H ⊆ E_B, H.Nonempty → (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card) := by
  classical
  let M := K * ℓ
  let h₀ : ℕ := freshVtx base 0 0
  let priv (c : Fin K) (r : Fin (ℓ - 1)) : ℕ := freshVtx base 1 (Nat.pair c.1 r.1)
  let cycVert (c : Fin K) (i : Fin ℓ) : ℕ :=
    if h0 : i.1 = 0 then h₀ else priv c ⟨i.1 - 1, by omega⟩
  have hcv_inj : ∀ c : Fin K, Function.Injective (cycVert c) := by
    intro c a b hab
    dsimp only [cycVert] at hab
    split_ifs at hab with ha hb
    · exact Fin.ext (by omega)
    · exact absurd hab (freshVtx_ne_of_tag (by decide))
    · exact absurd hab (freshVtx_ne_of_tag (by decide))
    · have hEq := (Nat.pair_eq_pair.mp (freshVtx_inj hab).2).2
      dsimp only at hEq
      exact Fin.ext (by omega)
  let C_emb (c : Fin K) : Fin ℓ ↪ ℕ := ⟨cycVert c, hcv_inj c⟩
  let C_set (c : Fin K) : Finset (Finset ℕ) := cycleEdgesEmb (C_emb c)
  let B_B : Finset (Finset (Finset ℕ)) := Finset.univ.image C_set
  let E_B : Finset (Finset ℕ) := B_B.biUnion id
  let V_c (c : Fin K) : Finset ℕ := Finset.univ.image (priv c)
  let V_B : Finset ℕ := insert h₀ (Finset.univ.biUnion V_c)
  -- Explicit Euler tour `Y`: visit cycle `i / ℓ` at offset `i % ℓ`!
  let Y : Fin M → ℕ := fun i =>
    cycVert ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)⟩ ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩
  have hC_disj : ∀ c₁ c₂ : Fin K, c₁ ≠ c₂ → Disjoint (C_set c₁) (C_set c₂) := by
    intro c₁ c₂ hne
    apply disjoint_edgeSet_of_verts_inter_card_le_one (isCycle_simple ⟨by omega, C_emb c₁, rfl⟩)
    have hsub : vertsOf (C_set c₁) ∩ vertsOf (C_set c₂) ⊆ {h₀} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      have h1' : x ∈ Finset.univ.image (C_emb c₁) := by
        rcases mem_vertsOf_iff.mp h1 with ⟨e, he, hxe⟩
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2' : x ∈ Finset.univ.image (C_emb c₂) := by
        rcases mem_vertsOf_iff.mp h2 with ⟨e, he, hxe⟩
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases Finset.mem_image.mp h1' with ⟨i, _, hx1⟩
      rcases Finset.mem_image.mp h2' with ⟨j, _, hx2⟩
      have hEq : cycVert c₁ i = cycVert c₂ j := hx1.trans hx2.symm
      rw [← hx1]; simp only [Finset.mem_singleton, C_emb, Function.Embedding.coeFn_mk]
      dsimp only [cycVert] at hEq ⊢
      split_ifs at hEq with hi hj
      · rw [dite_eq_left hi]
      · exact absurd hEq.symm (freshVtx_ne_of_tag (by decide))
      · exact absurd hEq (freshVtx_ne_of_tag (by decide))
      · exact absurd (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj hEq).2).1) hne
    exact (Finset.card_le_card hsub).trans (by simp)
  have hBB_decomp : IsCycleDecomp ℓ E_B B_B := by
    refine ⟨?_, rfl, ?_⟩
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨c, _, rfl⟩
      exact ⟨by omega, C_emb c, rfl⟩
    · intro C₁ h1 C₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨c₂, _, rfl⟩
      exact hC_disj c₁ c₂ (fun h => hne (h ▸ rfl))
  have hEB_simple : IsSimpleEdgeSet E_B := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨C, hCB, heC⟩
    exact isCycle_simple (hBB_decomp.1 C hCB) e heC
  have hVB_ge : ∀ v ∈ V_B, base ≤ v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with hv0 | hv
    · rw [hv0]; exact freshVtx_ge base 0 0
    · rcases Finset.mem_biUnion.mp hv with ⟨c, _, hvc⟩
      rcases Finset.mem_image.mp hvc with ⟨r, _, hvr⟩
      rw [← hvr]; exact freshVtx_ge base 1 (Nat.pair c.1 r.1)
  have hEB_verts : vertsOf E_B ⊆ V_B := by
    intro x hx
    rcases mem_vertsOf_iff.mp hx with ⟨e, he, hxe⟩
    rcases Finset.mem_biUnion.mp he with ⟨C, hCB, heC⟩
    rcases Finset.mem_image.mp hCB with ⟨c, _, rfl⟩
    rcases Finset.mem_image.mp heC with ⟨i, _, rfl⟩
    have hcv_mem : ∀ j : Fin ℓ, cycVert c j ∈ V_B := fun j => by
      unfold cycVert; split_ifs
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    simp only [C_emb, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl <;> exact hcv_mem _
  have hVB_card : V_B.card ≤ M := by
    calc V_B.card ≤ (Finset.univ.biUnion V_c).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ c : Fin K, (V_c c).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _c : Fin K, (ℓ - 1)) + 1 := Nat.add_le_add_right
            (Finset.sum_le_sum fun c _ => (Finset.card_image_le).trans (by simp)) 1
      _ = K * (ℓ - 1) + 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ K * ℓ := by
            have hmul : K * (ℓ - 1) + K = K * ℓ := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
            omega
  -- Verify `IsEulerTour E_B Y`:
  have hY_edge : ∀ i : Fin M,
      ({Y i, Y (finNext i)} : Finset ℕ) =
      {C_emb ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)⟩ ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩,
       C_emb ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)⟩
         (finNext ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩)} := by
    intro i
    have h1 : Y i = C_emb ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)⟩
        ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩ := rfl
    rw [h1]; congr 1
    by_cases hmod : i.1 % ℓ + 1 < ℓ
    · have hltM : i.1 + 1 < M := by
        have hdiv := Nat.div_add_mod i.1 ℓ
        have hq : i.1 / ℓ < K := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)
        have hMdef : M = K * ℓ := rfl
        nlinarith
      have hnv : (finNext i).1 = i.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt hltM
      have hdiv_eq : (i.1 + 1) / ℓ = i.1 / ℓ := by
        have hdiv := Nat.div_add_mod i.1 ℓ
        have : i.1 + 1 = ℓ * (i.1 / ℓ) + (i.1 % ℓ + 1) := by omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod, add_zero]
      have hmod_eq : (i.1 + 1) % ℓ = i.1 % ℓ + 1 := by
        have hdiv := Nat.div_add_mod i.1 ℓ
        have : i.1 + 1 = ℓ * (i.1 / ℓ) + (i.1 % ℓ + 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
      dsimp only [Y, C_emb, Function.Embedding.coeFn_mk]
      have hnext_m : (finNext ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ).1 = i.1 % ℓ + 1 := by
        dsimp [finNext]; exact Nat.mod_eq_of_lt hmod
      have hfin1 : (⟨(finNext i).1 / ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact (finNext i).2)⟩ : Fin K) =
          ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)⟩ :=
        Fin.ext (by dsimp; rw [hnv, hdiv_eq])
      have hfin2 : (⟨(finNext i).1 % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) =
          finNext ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp; rw [hnv, hmod_eq, hnext_m])
      rw [hfin1, hfin2]
    · have hmod_last : i.1 % ℓ + 1 = ℓ := by have := Nat.mod_lt i.1 (by omega : 0 < ℓ); omega
      have hnext_0 : (finNext ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ).1 = 0 := by
        dsimp [finNext]; rw [hmod_last, Nat.mod_self]
      have hmod_nxt0 : (finNext i).1 % ℓ = 0 := by
        by_cases hltM : i.1 + 1 < M
        · have hnv : (finNext i).1 = i.1 + 1 := by dsimp [finNext]; exact Nat.mod_eq_of_lt hltM
          rw [hnv]
          have hdiv := Nat.div_add_mod i.1 ℓ
          have hmul : i.1 + 1 = ℓ * (i.1 / ℓ + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [hmul, Nat.mul_mod_right]
        · have hnv : (finNext i).1 = 0 := by
            dsimp [finNext]; rw [show i.1 + 1 = M by omega, Nat.mod_self]
          rw [hnv, Nat.zero_mod]
      dsimp only [Y, C_emb, Function.Embedding.coeFn_mk, cycVert]
      rw [dite_eq_left hmod_nxt0, dite_eq_left hnext_0]
  have hTour : IsEulerTour E_B Y := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have he := hY_edge i
      have hcard : ({Y i, Y (finNext i)} : Finset ℕ).card = 2 := by
        rw [he]
        exact Finset.card_pair (fun h => finNext_ne_self (by omega) _ ((C_emb _).injective h).symm)
      intro hEq; rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton] at hcard; omega
    · intro i j hij
      dsimp only at hij
      rw [hY_edge i, hY_edge j] at hij
      let ci : Fin K := ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)⟩
      let cj : Fin K := ⟨j.1 / ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact j.2)⟩
      have hci : ci = cj := by
        by_contra hne
        have h1 : ({C_emb ci ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩,
            C_emb ci (finNext ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩)} : Finset ℕ) ∈ C_set ci :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : ({C_emb cj ⟨j.1 % ℓ, Nat.mod_lt _ (by omega)⟩,
            C_emb cj (finNext ⟨j.1 % ℓ, Nat.mod_lt _ (by omega)⟩)} : Finset ℕ) ∈ C_set cj :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp (hC_disj ci cj hne) h1 (hij ▸ h2)
      have hdiv_eq : i.1 / ℓ = j.1 / ℓ := congrArg Fin.val hci
      have hmod_eq : i.1 % ℓ = j.1 % ℓ := by
        have hij' : ({C_emb ci ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩,
            C_emb ci (finNext ⟨i.1 % ℓ, Nat.mod_lt _ (by omega)⟩)} : Finset ℕ) =
            {C_emb ci ⟨j.1 % ℓ, Nat.mod_lt _ (by omega)⟩,
            C_emb ci (finNext ⟨j.1 % ℓ, Nat.mod_lt _ (by omega)⟩)} := by
          simpa [ci, cj, hci] using hij
        have := finNext_edge_inj (by omega) (C_emb ci) hij'
        exact congrArg Fin.val this
      have hdiv_i := Nat.div_add_mod i.1 ℓ
      have hdiv_j := Nat.div_add_mod j.1 ℓ
      rw [hdiv_eq, hmod_eq] at hdiv_i
      exact Fin.ext (by omega)
    · ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, E_B, B_B, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨C_set ⟨i.1 / ℓ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)⟩,
          ⟨_, rfl⟩, ?_⟩
        rw [hY_edge i]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rintro ⟨_, ⟨c, rfl⟩, heC⟩
        rcases Finset.mem_image.mp heC with ⟨r, _, rfl⟩
        have hltM : c.1 * ℓ + r.1 < M := by
          have hMdef : M = K * ℓ := rfl
          have : (c.1 + 1) * ℓ ≤ K * ℓ := Nat.mul_le_mul_right ℓ c.2
          linarith [r.2]
        refine ⟨⟨c.1 * ℓ + r.1, hltM⟩, ?_⟩
        rw [hY_edge]
        have hdiv : (c.1 * ℓ + r.1) / ℓ = c.1 := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.2, add_zero]
        have hmod : (c.1 * ℓ + r.1) % ℓ = r.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        have hltM' : c.1 * ℓ + r.1 < ℓ * K := by rw [mul_comm ℓ K]; exact hltM
        have h1 : (⟨(c.1 * ℓ + r.1) / ℓ, Nat.div_lt_of_lt_mul hltM'⟩ : Fin K) = c :=
          Fin.ext hdiv
        have h2 : (⟨(c.1 * ℓ + r.1) % ℓ, Nat.mod_lt _ (by omega)⟩ : Fin ℓ) = r :=
          Fin.ext hmod
        rw [h1, h2]
  -- Rooted potential bound for EVERY `H ⊆ E_B`: each cycle `C_set c` satisfies `(ℓ - 2) * |H ∩ C_set c| ≤ ℓ * |vertsOf H ∩ V_c c|`!
  have hEB_pot : ∀ H ⊆ E_B, (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ V_B).card := by
    intro H hH
    have hc_bound : ∀ c : Fin K, (ℓ - 2) * (H ∩ C_set c).card ≤ ℓ * (vertsOf H ∩ V_c c).card := by
      intro c
      let eP : Fin ℓ ↪ Finset ℕ :=
        ⟨fun i => {C_emb c i, C_emb c (finNext i)}, finNext_edge_inj (by omega) (C_emb c)⟩
      let wP : Fin (ℓ - 1) ↪ ℕ :=
        ⟨priv c, fun a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2⟩
      have hincL : ∀ k : Fin (ℓ - 1), wP k ∈ eP ⟨k.1, by omega⟩ := by
        intro k
        simp only [eP, wP, C_emb, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
        right
        have hnv : (finNext ⟨k.1, by omega⟩ : Fin ℓ).1 = k.1 + 1 := by
          dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        dsimp only [cycVert]
        rw [dite_eq_right (show ¬ ((finNext ⟨k.1, by omega⟩ : Fin ℓ).1 = 0) by omega)]
        exact congrArg (priv c) (Fin.ext (by dsimp; rw [hnv]; omega))
      have hincR : ∀ k : Fin (ℓ - 1), wP k ∈ eP ⟨k.1 + 1, by omega⟩ := by
        intro k
        simp only [eP, wP, C_emb, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
        left
        dsimp only [cycVert]
        rw [dite_eq_right (show ¬ (k.1 + 1 = 0) by omega)]
        exact congrArg (priv c) (Fin.ext (by simp))
      have hpb := path_potential_bound (ℓ := ℓ) (j := ℓ) (by omega) (by omega) eP wP hincL hincR
        (Finset.inter_subset_right (s₁ := H) (s₂ := C_set c))
      have hcard_le : (H ∩ C_set c).card ≤ ℓ := by
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := H) (s₂ := C_set c))
        rwa [isCycle_card ⟨by omega, C_emb c, rfl⟩] at this
      have hmono : (vertsOf (H ∩ C_set c) ∩ Finset.univ.image wP).card ≤ (vertsOf H ∩ V_c c).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))
      rcases Nat.lt_or_eq_of_le hcard_le with hlt | heq
      · exact (hpb.1 hlt).trans (Nat.mul_le_mul_left _ hmono)
      · have h2 := hpb.2 heq
        have : (ℓ - 2) * (H ∩ C_set c).card ≤ ℓ * (vertsOf (H ∩ C_set c) ∩ Finset.univ.image wP).card := by
          omega
        exact this.trans (Nat.mul_le_mul_left _ hmono)
    have hH_sum : H.card = ∑ c : Fin K, (H ∩ C_set c).card := by
      have hEq : H = Finset.univ.biUnion (fun c : Fin K => H ∩ C_set c) := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro heH
          rcases Finset.mem_biUnion.mp (hH heH) with ⟨C, hCB, heC⟩
          rcases Finset.mem_image.mp hCB with ⟨c, _, rfl⟩
          exact ⟨c, heH, heC⟩
        · rintro ⟨_, heH, _⟩; exact heH
      conv_lhs => rw [hEq]
      rw [Finset.card_biUnion]
      intro c₁ _ c₂ _ hne
      exact (hC_disj c₁ c₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hVB_sum : ∑ c : Fin K, (vertsOf H ∩ V_c c).card ≤ (vertsOf H ∩ V_B).card := by
      have hsub : Finset.univ.biUnion (fun c : Fin K => vertsOf H ∩ V_c c) ⊆ vertsOf H ∩ V_B := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨c, _, hxH⟩
        rcases Finset.mem_inter.mp hxH with ⟨h1, h2⟩
        exact Finset.mem_inter.mpr ⟨h1, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, h2⟩)⟩
      have hcard_eq : (Finset.univ.biUnion (fun c : Fin K => vertsOf H ∩ V_c c)).card =
          ∑ c : Fin K, (vertsOf H ∩ V_c c).card := by
        rw [Finset.card_biUnion]
        intro c₁ _ c₂ _ hne
        refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨r₂, _, hEq⟩
        exact hne (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj hEq).2).1).symm
      rw [← hcard_eq]
      exact Finset.card_le_card hsub
    calc (ℓ - 2) * H.card
        = ∑ c : Fin K, (ℓ - 2) * (H ∩ C_set c).card := by rw [hH_sum, Finset.mul_sum]
      _ ≤ ∑ c : Fin K, ℓ * (vertsOf H ∩ V_c c).card := Finset.sum_le_sum fun c _ => hc_bound c
      _ = ℓ * ∑ c : Fin K, (vertsOf H ∩ V_c c).card := (Finset.mul_sum _ _ _).symm
      _ ≤ ℓ * (vertsOf H ∩ V_B).card := Nat.mul_le_mul_left _ hVB_sum
  -- Ordinary 2-density bound for every nonempty `H ⊆ E_B`:
  have hEB_ord : ∀ H ⊆ E_B, H.Nonempty → (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card := by
    intro H hH hneH
    obtain ⟨e₀, he0H⟩ := hneH
    rcases Finset.mem_biUnion.mp (hH he0H) with ⟨C₀, hC0B, he0C⟩
    rcases Finset.mem_image.mp hC0B with ⟨c₀, _, rfl⟩
    let H0 := H ∩ C_set c₀
    have hH0_ne : H0.Nonempty := ⟨e₀, Finset.mem_inter.mpr ⟨he0H, he0C⟩⟩
    have h0 := isCycle_ordinary_potential (by omega) le_rfl ⟨by omega, C_emb c₀, rfl⟩
      Finset.inter_subset_right hH0_ne
    have hRest_le : (ℓ - 2) * (H \ C_set c₀).card ≤
        ℓ * ((Finset.univ.erase c₀).biUnion (fun c => vertsOf H ∩ V_c c)).card := by
      -- Sum `isCycle_rooted_one_vertex` over `c ≠ c₀`!
      have hH_rest : (H \ C_set c₀).card = ∑ c ∈ Finset.univ.erase c₀, (H ∩ C_set c).card := by
        have hEq : H \ C_set c₀ = (Finset.univ.erase c₀).biUnion (fun c => H ∩ C_set c) := by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ,
            and_true, Finset.mem_inter]
          constructor
          · rintro ⟨heH, heNot0⟩
            rcases Finset.mem_biUnion.mp (hH heH) with ⟨C, hCB, heC⟩
            rcases Finset.mem_image.mp hCB with ⟨c, _, rfl⟩
            exact ⟨c, fun h => heNot0 (h ▸ heC), heH, heC⟩
          · rintro ⟨c, hne, heH, heC⟩
            exact ⟨heH, fun he0 => Finset.disjoint_left.mp (hC_disj c c₀ hne) heC he0⟩
        rw [hEq, Finset.card_biUnion]
        intro c₁ _ c₂ _ hne
        exact (hC_disj c₁ c₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      have hV_rest : ((Finset.univ.erase c₀).biUnion (fun c => vertsOf H ∩ V_c c)).card =
          ∑ c ∈ Finset.univ.erase c₀, (vertsOf H ∩ V_c c).card := by
        rw [Finset.card_biUnion]
        intro c₁ _ c₂ _ hne
        refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨r₂, _, hEq⟩
        exact hne (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj hEq).2).1).symm
      rw [hH_rest, hV_rest, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 := isCycle_rooted_one_vertex (by omega) ⟨by omega, C_emb c, rfl⟩ h₀
        (H := H ∩ C_set c) Finset.inter_subset_right
      refine h1.trans (Nat.mul_le_mul_left ℓ (Finset.card_le_card ?_))
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxV, hxNot0⟩
      refine Finset.mem_inter.mpr ⟨vertsOf_subset_of_subset Finset.inter_subset_left hxV, ?_⟩
      rcases mem_vertsOf_iff.mp (vertsOf_subset_of_subset Finset.inter_subset_right hxV) with ⟨e, heC, hxe⟩
      rcases Finset.mem_image.mp heC with ⟨i, _, rfl⟩
      have hmem : ∀ j : Fin ℓ, cycVert c j ≠ h₀ → cycVert c j ∈ V_c c := fun j hj => by
        unfold cycVert at hj ⊢
        split_ifs at hj ⊢ with h0
        · exact absurd rfl hj
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      simp only [C_emb, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton] at hxe
      have hne0 : x ≠ h₀ := fun h => hxNot0 (by simp [h])
      rcases hxe with rfl | rfl <;> exact hmem _ hne0
    have hdisj_V : Disjoint (vertsOf H0) ((Finset.univ.erase c₀).biUnion (fun c => vertsOf H ∩ V_c c)) := by
      rw [Finset.disjoint_left]; intro x hx0 hxR
      rcases Finset.mem_biUnion.mp hxR with ⟨c, hc, hxc⟩
      have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hxc).2 with ⟨r, _, rfl⟩
      rcases mem_vertsOf_iff.mp (vertsOf_subset_of_subset Finset.inter_subset_right hx0) with ⟨e, heC, hxe⟩
      rcases Finset.mem_image.mp heC with ⟨i, _, rfl⟩
      simp only [C_emb, Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton] at hxe
      have hchk : ∀ j : Fin ℓ, priv c r = cycVert c₀ j → False := fun j hEq => by
        unfold cycVert at hEq; split_ifs at hEq
        · exact freshVtx_ne_of_tag (by decide) hEq
        · exact hne (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj hEq).2).1)
      rcases hxe with h | h <;> exact hchk _ h
    have hV_sub : vertsOf H0 ∪ (Finset.univ.erase c₀).biUnion (fun c => vertsOf H ∩ V_c c) ⊆ vertsOf H := by
      intro x hx; rcases Finset.mem_union.mp hx with h | h
      · exact vertsOf_subset_of_subset Finset.inter_subset_left h
      · rcases Finset.mem_biUnion.mp h with ⟨_, _, hxc⟩; exact (Finset.mem_inter.mp hxc).1
    have hV_card : (vertsOf H0).card + ((Finset.univ.erase c₀).biUnion (fun c => vertsOf H ∩ V_c c)).card ≤
        (vertsOf H).card := by
      rw [← Finset.card_union_of_disjoint hdisj_V]; exact Finset.card_le_card hV_sub
    have hH_split : H.card = H0.card + (H \ C_set c₀).card := by
      rw [add_comm]; exact (Finset.card_sdiff_add_card_inter H (C_set c₀)).symm
    have hmul := Nat.mul_le_mul_left ℓ hV_card
    rw [Nat.mul_add] at hmul
    rw [hH_split, Nat.mul_add]
    linarith [h0, hRest_le, hmul]
  exact ⟨E_B, B_B, V_B, Y, hEB_simple, hEB_verts, hVB_ge, hVB_card, hBB_decomp, hTour, hEB_pot, hEB_ord⟩

/-- Simple `M`-cycle edge charge: for any injective tour `Y : Fin M → ℕ` (`M ≥ 3`) with edge set `E_Y`
and any `H ⊆ E_Y`, `2 * |H| ≤ ∑ i : Fin M, (if Y i ∈ vertsOf H then 2 else 0)`. -/
private lemma simple_tour_edge_charge {M : ℕ} (hM : 3 ≤ M)
    {E_Y : Finset (Finset ℕ)} {Y : Fin M → ℕ}
    (hTour : IsEulerTour E_Y Y) (hY_inj : Function.Injective Y)
    {H : Finset (Finset ℕ)} (hH : H ⊆ E_Y) :
    2 * (H.card : ℤ) ≤ ∑ i : Fin M, (if Y i ∈ vertsOf H then (2 : ℤ) else 0) := by
  classical
  let eY (i : Fin M) : Finset ℕ := {Y i, Y (finNext i)}
  have heY_inj : Function.Injective eY := hTour.2.1
  let idx : Finset (Fin M) := Finset.univ.filter (fun i => eY i ∈ H)
  have hidx_card : idx.card = H.card := by
    have himg : idx.image eY = H := by
      ext e; simp only [idx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro heH
        have heE : e ∈ Finset.univ.image eY := by rw [hTour.2.2]; exact hH heH
        rcases Finset.mem_image.mp heE with ⟨i, _, rfl⟩
        exact ⟨i, heH, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ heY_inj]
  have h1 : (H.card : ℤ) ≤ ∑ i : Fin M, (if Y i ∈ vertsOf H then (1 : ℤ) else 0) := by
    rw [← hidx_card]
    have hsub : idx ⊆ Finset.univ.filter (fun i : Fin M => Y i ∈ vertsOf H) := by
      intro i hi
      have heH : eY i ∈ H := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_vertsOf_iff.mpr ⟨eY i, heH, by simp [eY]⟩⟩
    have hcard : idx.card ≤ (Finset.univ.filter (fun i : Fin M => Y i ∈ vertsOf H)).card :=
      Finset.card_le_card hsub
    have hsum : ∑ i : Fin M, (if Y i ∈ vertsOf H then (1 : ℤ) else 0) =
        ((Finset.univ.filter (fun i : Fin M => Y i ∈ vertsOf H)).card : ℤ) := by
      simp [Finset.sum_boole]
    rw [hsum]; exact_mod_cast hcard
  have h2 : ∑ i : Fin M, (if Y i ∈ vertsOf H then (2 : ℤ) else 0) =
      2 * ∑ i : Fin M, (if Y i ∈ vertsOf H then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
  have _ := hM; have _ := hY_inj
  linarith

/-- **Leaf-Deletion Reduction (`CYCLES.md` §3 + Referee #1 §3 Fix #2):**
If a downward-closed property `P` on subgraphs of a simple graph `E_all` guarantees the ordinary
potential bound `(ℓ - 2) * |H| + (ℓ + 2) ≤ ℓ * |V(H)|` for all nonempty `H` with minimum degree
`≥ 2`, then it holds for ALL nonempty `H ⊆ E_all` satisfying `P`. -/
private lemma min_deg_two_reduction {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {E_all : Finset (Finset ℕ)}
    (hSim : IsSimpleEdgeSet E_all) (P : Finset (Finset ℕ) → Prop)
    (hP_down : ∀ H e, P H → P (H.erase e))
    (hbase : ∀ H ⊆ E_all, H.Nonempty → P H → (∀ v ∈ vertsOf H, 2 ≤ degOf H v) →
      (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card) :
    ∀ H ⊆ E_all, H.Nonempty → P H → (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card := by
  classical
  intro H
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    intro hH hne hPH
    rw [← hn]
    by_cases h1 : H.card = 1
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair (hSim e (hH (Finset.mem_singleton_self e)))
      have hV : vertsOf ({({u, v} : Finset ℕ)} : Finset (Finset ℕ)) = {u, v} := by
        ext x; simp [vertsOf]
      rw [hV, Finset.card_singleton, Finset.card_pair huv]
      omega
    · by_cases hmd : ∀ v ∈ vertsOf H, 2 ≤ degOf H v
      · exact hbase H hH hne hPH hmd
      · push Not at hmd
        obtain ⟨v, hvV, hdeg_lt⟩ := hmd
        rcases mem_vertsOf_iff.mp hvV with ⟨e₀, he0H, hve0⟩
        let H' := H.erase e₀
        have hH'_sub : H' ⊆ E_all := (Finset.erase_subset e₀ H).trans hH
        have hH'_card : H'.card + 1 = H.card := by
          have := Finset.card_erase_add_one he0H; exact this
        have hH'_ne : H'.Nonempty := Finset.card_pos.mp (by have := hne.card_pos; omega)
        have hv_not_H' : v ∉ vertsOf H' := by
          intro hv'
          rcases mem_vertsOf_iff.mp hv' with ⟨e₁, he1H', hve1⟩
          rcases Finset.mem_erase.mp he1H' with ⟨hne01, he1H⟩
          have hsub2 : ({e₀, e₁} : Finset (Finset ℕ)) ⊆ H.filter (v ∈ ·) := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨he0H, hve0⟩
            · exact Finset.mem_filter.mpr ⟨he1H, hve1⟩
          have hle2 := Finset.card_le_card hsub2
          rw [Finset.card_pair hne01.symm] at hle2
          change (H.filter (v ∈ ·)).card < 2 at hdeg_lt
          omega
        have hV_sub : vertsOf H' ⊆ (vertsOf H).erase v := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun h => hv_not_H' (h ▸ hx),
            vertsOf_subset_of_subset (Finset.erase_subset e₀ H) hx⟩
        have hV_le : (vertsOf H').card + 1 ≤ (vertsOf H).card := by
          have h1 := Finset.card_le_card hV_sub
          have h2 := Finset.card_erase_add_one hvV
          omega
        have hIH := ih H'.card (by omega) H' rfl hH'_sub hH'_ne (hP_down H e₀ hPH)
        have hmul := Nat.mul_le_mul_left ℓ hV_le
        rw [Nat.mul_add, mul_one] at hmul
        rw [← hH'_card, Nat.mul_add, mul_one]
        omega

/-- **Empty-or-Full Path Lemma:**
In a simple graph `H` of minimum degree `≥ 2`, if a path `P = pathEdgeSet u w j intV` has private
interiors (every edge of `H` containing `intV k` lies in `P`), then `H ∩ P = ∅ ∨ H ∩ P = P`. -/
private lemma path_empty_or_full_of_min_deg_two {u w : ℕ} {j : ℕ} (hj : 1 ≤ j) (huw : u ≠ w)
    {intV : Fin (j - 1) → ℕ} (hint_inj : Function.Injective intV)
    (hint_u : ∀ k, intV k ≠ u) (hint_w : ∀ k, intV k ≠ w)
    {H : Finset (Finset ℕ)} (hmd : ∀ v ∈ vertsOf H, 2 ≤ degOf H v)
    (hpriv : ∀ k : Fin (j - 1), ∀ e ∈ H, intV k ∈ e → e ∈ pathEdgeSet u w j intV) :
    H ∩ pathEdgeSet u w j intV = ∅ ∨ H ∩ pathEdgeSet u w j intV = pathEdgeSet u w j intV := by
  classical
  let P := pathEdgeSet u w j intV
  let eP (i : Fin j) : Finset ℕ :=
    {pathVerts u w j intV ⟨i.1, by omega⟩, pathVerts u w j intV ⟨i.1 + 1, by omega⟩}
  have hinjV := pathVerts_injective hj huw hint_inj hint_u hint_w
  have heP_inj := pathEdgeSet_edge_inj hj huw hint_inj hint_u hint_w
  by_cases hemp : H ∩ P = ∅
  · exact Or.inl hemp
  right
  -- Show `∀ i : Fin j, eP i ∈ H`, by showing `eP i ∈ H ↔ eP (i+1) ∈ H` via degree `≥ 2` at `intV i`!
  have hstep : ∀ k : Fin (j - 1), (eP ⟨k.1, by omega⟩ ∈ H ↔ eP ⟨k.1 + 1, by omega⟩ ∈ H) := by
    intro k
    have hk_in_L : intV k ∈ eP ⟨k.1, by omega⟩ := by
      simp only [eP, Finset.mem_insert, Finset.mem_singleton]; right
      unfold pathVerts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg intV (Fin.ext (by simp))
    have hk_in_R : intV k ∈ eP ⟨k.1 + 1, by omega⟩ := by
      simp only [eP, Finset.mem_insert, Finset.mem_singleton]; left
      unfold pathVerts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg intV (Fin.ext (by simp))
    have hk_only : ∀ e ∈ H, intV k ∈ e → e = eP ⟨k.1, by omega⟩ ∨ e = eP ⟨k.1 + 1, by omega⟩ := by
      intro e heH hke
      rcases Finset.mem_image.mp (hpriv k e heH hke) with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hke
      have hk_pv : intV k = pathVerts u w j intV ⟨k.1 + 1, by omega⟩ := by
        unfold pathVerts; dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg intV (Fin.ext (by simp))
      rw [hk_pv] at hke
      rcases hke with h1 | h1
      · right; have := Fin.mk.inj (hinjV h1)
        exact congrArg eP (Fin.ext (by dsimp at this ⊢; omega))
      · left; have := Fin.mk.inj (hinjV h1)
        exact congrArg eP (Fin.ext (by dsimp at this ⊢; omega))
    constructor
    · intro hL
      by_contra hnotR
      have hdeg1 : degOf H (intV k) ≤ 1 := by
        unfold degOf
        have hsub : H.filter (intV k ∈ ·) ⊆ {eP ⟨k.1, by omega⟩} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heH, hke⟩
          rcases hk_only e heH hke with rfl | rfl
          · exact Finset.mem_singleton_self _
          · exact absurd heH hnotR
        exact (Finset.card_le_card hsub).trans (by simp)
      have hvH : intV k ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨_, hL, hk_in_L⟩
      have := hmd (intV k) hvH; omega
    · intro hR
      by_contra hnotL
      have hdeg1 : degOf H (intV k) ≤ 1 := by
        unfold degOf
        have hsub : H.filter (intV k ∈ ·) ⊆ {eP ⟨k.1 + 1, by omega⟩} := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heH, hke⟩
          rcases hk_only e heH hke with rfl | rfl
          · exact absurd heH hnotL
          · exact Finset.mem_singleton_self _
        exact (Finset.card_le_card hsub).trans (by simp)
      have hvH : intV k ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨_, hR, hk_in_R⟩
      have := hmd (intV k) hvH; omega
  have h0_eq : ∀ i : Fin j, (eP ⟨0, by omega⟩ ∈ H ↔ eP i ∈ H) := by
    intro i
    have hind : ∀ n (hn : n < j), eP ⟨0, by omega⟩ ∈ H ↔ eP ⟨n, hn⟩ ∈ H := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans (hstep ⟨m, by omega⟩)
    exact hind i.1 i.2
  obtain ⟨e₀, he0⟩ := Finset.ne_empty_iff_nonempty.mp hemp
  rcases Finset.mem_inter.mp he0 with ⟨he0H, he0P⟩
  rcases Finset.mem_image.mp he0P with ⟨i₀, _, rfl⟩
  have h0_mem : eP ⟨0, by omega⟩ ∈ H := (h0_eq i₀).mpr he0H
  ext e; simp only [Finset.mem_inter, and_iff_right_iff_imp]
  intro heP
  rcases Finset.mem_image.mp heP with ⟨i, _, rfl⟩
  exact (h0_eq i).mp h0_mem

/-- **Standalone Ordinary 2-Density Proof for One Directional Transformer Layer (`CYCLES.md` §3):**
Given `ℓ ≥ 4`, `M ≥ 2 * ℓ`, a simple transformer `E_T` between an old tour `X` (`∀ i, X i ≠ X (finNext i)`)
and a fresh simple `M`-cycle `Y` (`E_Y`, `Y` injective), with disjoint vertex blocks
`image X`, `image Y`, `V_T` (containing hubs `I_v, O_v`), the 6 path families `pXI, pXO, pYI, pYO, pB, pC`,
and the rooted + slack master inequalities, EVERY nonempty subgraph `H ⊆ E_T ∪ E_Y` satisfies
`(ℓ - 2) * |H| + (ℓ + 2) ≤ ℓ * |V(H)|`! -/
private lemma cycle_transformer_layer_ordinary {ℓ M : ℕ} (hℓ : 4 ≤ ℓ) (hM : 2 * ℓ ≤ M)
    {E_T E_Y : Finset (Finset ℕ)} {V_T : Finset ℕ}
    {X Y I_v O_v : Fin M → ℕ}
    {pXI pXO pYI pYO pB pC : Fin M → Finset (Finset ℕ)}
    (hSimT : IsSimpleEdgeSet E_T) (hSimY : IsSimpleEdgeSet E_Y)
    (hDisjTY : Disjoint E_T E_Y)
    (hTourY : IsEulerTour E_Y Y) (hY_inj : Function.Injective Y)
    (hX_step : ∀ i : Fin M, X i ≠ X (finNext i))
    (_hI_inj : Function.Injective I_v) (_hO_inj : Function.Injective O_v)
    (_hIO_ne : ∀ i j : Fin M, I_v i ≠ O_v j)
    (hXY_disj : Disjoint (Finset.univ.image X) (Finset.univ.image Y))
    (hXVT_disj : Disjoint (Finset.univ.image X) V_T)
    (hYVT_disj : Disjoint (Finset.univ.image Y) V_T)
    (hET_verts : vertsOf E_T ⊆ Finset.univ.image X ∪ Finset.univ.image Y ∪ V_T)
    (_hI_in_VT : ∀ i, I_v i ∈ V_T) (_hO_in_VT : ∀ i, O_v i ∈ V_T)
    (hpot_fwd : ∀ H ⊆ E_T ∪ E_Y, (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ (V_T ∪ Finset.univ.image Y)).card)
    -- Structural properties of the 6 path families on min-deg ≥ 2 subgraphs `H ⊆ E_T ∪ E_Y`:
    (hbc_cycle : IsCycle (M * ((ℓ - (ℓ + 2) / 4 - (ℓ + 3) / 4) + ((ℓ - (ℓ + 2) / 4 - (ℓ + 3) / 4) - 1)))
      (Finset.univ.biUnion fun i : Fin M => pB i ∪ pC i))
    (hET_union : E_T = Finset.univ.biUnion (fun i : Fin M => pXI i ∪ pXO i ∪ pYI i ∪ pYO i ∪ pB i ∪ pC i))
    (hpath_full : ∀ H ⊆ E_T ∪ E_Y, (∀ v ∈ vertsOf H, 2 ≤ degOf H v) → ∀ i : Fin M,
      (H ∩ pXI i ≠ ∅ → X i ∈ vertsOf H ∧ I_v i ∈ vertsOf H) ∧
      (H ∩ pXO i ≠ ∅ → X i ∈ vertsOf H ∧ O_v i ∈ vertsOf H) ∧
      (H ∩ pYI i ≠ ∅ → Y i ∈ vertsOf H ∧ I_v i ∈ vertsOf H) ∧
      (H ∩ pYO i ≠ ∅ → Y i ∈ vertsOf H ∧ O_v i ∈ vertsOf H) ∧
      (H ∩ pC i ≠ ∅ → O_v i ∈ vertsOf H ∧ I_v (finNext i) ∈ vertsOf H))
    (hX_deg_hubs : ∀ H ⊆ E_T ∪ E_Y, (∀ v ∈ vertsOf H, 2 ≤ degOf H v) →
      ∀ x ∈ vertsOf H ∩ Finset.univ.image X,
        2 ≤ (Finset.univ.filter (fun i : Fin M => I_v i ∈ vertsOf H)).card +
            (Finset.univ.filter (fun i : Fin M => O_v i ∈ vertsOf H)).card)
    (hY_deg_arms : ∀ H ⊆ E_T ∪ E_Y, (∀ v ∈ vertsOf H, 2 ≤ degOf H v) →
      H ∩ E_Y = ∅ → ∀ i : Fin M, Y i ∈ vertsOf H →
        H ∩ pYI i ≠ ∅ ∧ H ∩ pYO i ≠ ∅)
    -- Slack-aware master inequality on `H ∩ E_T` (`tX = 0, tY = 2`):
    (hmaster_slack : ∀ H ⊆ E_T ∪ E_Y,
      let a := (ℓ + 2) / 4; let f := (ℓ + 3) / 4; let b := ℓ - a - f; let c := b - 1
      let A : ℤ := (ℓ : ℤ) - 2 * a; let F : ℤ := (ℓ : ℤ) - 2 * f
      let C : ℤ := (ℓ : ℤ) - 2 * c
      let cI : ℤ := if ℓ % 4 = 1 then 0 else C
      let cO : ℤ := if ℓ % 4 = 1 then 2 * C else C
      2 * (((ℓ : ℤ) - 2) * ((H ∩ E_T).card : ℤ) - (ℓ : ℤ) * ((vertsOf H ∩ V_T).card : ℤ)) +
        ∑ i : Fin M,
          ((if I_v i ∈ vertsOf H ∧ H ∩ pXI i = ∅ then 2 * A else 0) +
           (if O_v i ∈ vertsOf H ∧ H ∩ pXO i = ∅ then 2 * F else 0) +
           (if I_v i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 * A - 2 else 0) +
           (if O_v i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 * F - 2 else 0) +
           (if Y i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 else 0) +
           (if Y i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 else 0) +
           (if O_v i ∈ vertsOf H ∧ H ∩ pC i = ∅ then cO else 0) +
           (if I_v (finNext i) ∈ vertsOf H ∧ H ∩ pC i = ∅ then cI else 0)) ≤
        4 * ((vertsOf H ∩ Finset.univ.image Y).card : ℤ)) :
    ∀ H ⊆ E_T ∪ E_Y, H.Nonempty → (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card := by
  classical
  have hSimAll : IsSimpleEdgeSet (E_T ∪ E_Y) := fun e he => (Finset.mem_union.mp he).elim (hSimT e) (hSimY e)
  have hEY_verts : vertsOf E_Y ⊆ Finset.univ.image Y := by
    intro v hv; rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩
    rw [← hTourY.2.2] at he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hV_split : ∀ H ⊆ E_T ∪ E_Y,
      (vertsOf H).card = (vertsOf H ∩ Finset.univ.image X).card +
        (vertsOf H ∩ (V_T ∪ Finset.univ.image Y)).card := by
    intro H hH
    have hV_sub : vertsOf H ⊆ Finset.univ.image X ∪ (V_T ∪ Finset.univ.image Y) := by
      intro v hv
      have hvAll := vertsOf_subset_of_subset hH hv
      rw [vertsOf_union] at hvAll
      rcases Finset.mem_union.mp hvAll with hT | hY
      · have := hET_verts hT; simp only [Finset.mem_union] at this ⊢; tauto
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hEY_verts hY))
    have hEq : vertsOf H = (vertsOf H ∩ Finset.univ.image X) ∪ (vertsOf H ∩ (V_T ∪ Finset.univ.image Y)) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hv => by
        rcases Finset.mem_union.mp (hV_sub hv) with h1 | h2
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, Finset.mem_union.mp h2⟩,
        fun h => h.elim And.left And.left⟩
    conv_lhs => rw [hEq]
    exact Finset.card_union_of_disjoint
      ((Finset.disjoint_union_right.mpr ⟨hXVT_disj, hXY_disj⟩).mono
        Finset.inter_subset_right Finset.inter_subset_right)
  -- Split on `r = (vertsOf H ∩ image X).card ≥ 2` vs `r ≤ 1`!
  intro H hH hneH
  by_cases hr2 : 2 ≤ (vertsOf H ∩ Finset.univ.image X).card
  · have hfwd := hpot_fwd H hH
    have hvs := hV_split H hH
    have : ℓ * 2 ≤ ℓ * (vertsOf H ∩ Finset.univ.image X).card := Nat.mul_le_mul_left ℓ hr2
    rw [hvs, Nat.mul_add]; omega
  -- Otherwise `r ≤ 1`! Apply `min_deg_two_reduction` with `P H := (vertsOf H ∩ image X).card ≤ 1`!
  refine min_deg_two_reduction hℓ hSimAll (fun H => (vertsOf H ∩ Finset.univ.image X).card ≤ 1)
    (fun H e hP => (Finset.card_le_card (Finset.inter_subset_inter_right
      (vertsOf_subset_of_subset (Finset.erase_subset e H)))).trans hP)
    ?_ H hH hneH (by omega)
  intro H hH hneH hr1 hmd
  -- Setup 4-residue constants:
  let a := (ℓ + 2) / 4; let f := (ℓ + 3) / 4; let b := ℓ - a - f; let c := b - 1
  let A : ℤ := (ℓ : ℤ) - 2 * a; let F : ℤ := (ℓ : ℤ) - 2 * f
  let C : ℤ := (ℓ : ℤ) - 2 * c
  let cI : ℤ := if ℓ % 4 = 1 then 0 else C
  let cO : ℤ := if ℓ % 4 = 1 then 2 * C else C
  have hA_ge : 2 ≤ A := by dsimp [A, a]; omega
  have hF_ge : 1 ≤ F := by dsimp [F, f]; omega
  have hAF_ge : 4 ≤ A + F := by dsimp [A, F, a, f]; omega
  have hcI_nn : 0 ≤ cI := by dsimp [cI, C, a, f, b, c]; split_ifs <;> omega
  have hcO_nn : 0 ≤ cO := by dsimp [cO, C, a, f, b, c]; split_ifs <;> omega
  have hI_s : 2 ≤ 2 * A - 2 + cI := by dsimp [A, cI, C, a, f, b, c]; split_ifs <;> omega
  have hO_s : 2 ≤ 2 * F - 2 + cO := by dsimp [F, cO, C, a, f, b, c]; split_ifs <;> omega
  -- Define `r`, `s`, and the nonnegative per-position slack term `sl i`:
  let r : ℕ := (vertsOf H ∩ Finset.univ.image X).card
  let s : ℕ := (vertsOf H ∩ Finset.univ.image Y).card
  let sl (i : Fin M) : ℤ :=
    (if I_v i ∈ vertsOf H ∧ H ∩ pXI i = ∅ then 2 * A else 0) +
    (if O_v i ∈ vertsOf H ∧ H ∩ pXO i = ∅ then 2 * F else 0) +
    (if I_v i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 * A - 2 else 0) +
    (if O_v i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 * F - 2 else 0) +
    (if Y i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 else 0) +
    (if Y i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 else 0) +
    (if O_v i ∈ vertsOf H ∧ H ∩ pC i = ∅ then cO else 0) +
    (if I_v (finNext i) ∈ vertsOf H ∧ H ∩ pC i = ∅ then cI else 0)
  have hsl_nn : ∀ i : Fin M, 0 ≤ sl i := fun i => by
    dsimp only [sl]; repeat' first | apply add_nonneg | split_ifs <;> omega
  have hms : 2 * (((ℓ : ℤ) - 2) * ((H ∩ E_T).card : ℤ) - (ℓ : ℤ) * ((vertsOf H ∩ V_T).card : ℤ)) +
      ∑ i : Fin M, sl i ≤ 4 * (s : ℤ) := hmaster_slack H hH
  have hH_card : H.card = (H ∩ E_T).card + (H ∩ E_Y).card := by
    have hEq : H = (H ∩ E_T) ∪ (H ∩ E_Y) := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun he => (Finset.mem_union.mp (hH he)).elim (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩),
        fun h => h.elim And.left And.left⟩
    conv_lhs => rw [hEq]
    exact Finset.card_union_of_disjoint (hDisjTY.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hV_card : (vertsOf H).card = r + (vertsOf H ∩ V_T).card + s := by
    rw [hV_split H hH, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (hYVT_disj.symm.mono Finset.inter_subset_right Finset.inter_subset_right)]
    omega
  -- Helper: reducing the goal to `2 * ℓ + 4 ≤ 2 * ℓ * r + 2 * (ℓ - 2) * (s - |H ∩ E_Y|) + ∑ sl i`!
  have hreduce : 2 * (ℓ : ℤ) + 4 ≤ 2 * (ℓ : ℤ) * (r : ℤ) +
      2 * ((ℓ : ℤ) - 2) * ((s : ℤ) - ((H ∩ E_Y).card : ℤ)) + ∑ i : Fin M, sl i →
      (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card := by
    intro hkey
    have hZ : (((ℓ - 2) * H.card + (ℓ + 2) : ℕ) : ℤ) ≤ ((ℓ * (vertsOf H).card : ℕ) : ℤ) := by
      rw [hH_card, hV_card]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ ℓ)]; push_cast
      linarith [hms, hkey]
    exact_mod_cast hZ
  -- Helper: for any `H ∩ E_Y`, `|H ∩ E_Y| ≤ s`, and if `0 < s < M`, then `|H ∩ E_Y| + 1 ≤ s`!
  have hEY_le_s : (H ∩ E_Y).card ≤ s := by
    have h1 := simple_tour_edge_charge (by omega) hTourY hY_inj
      (Finset.inter_subset_right (s₁ := H) (s₂ := E_Y))
    have h2 : ∑ i : Fin M, (if Y i ∈ vertsOf (H ∩ E_Y) then (2 : ℤ) else 0) ≤
        ∑ i : Fin M, (if Y i ∈ vertsOf H then (2 : ℤ) else 0) :=
      Finset.sum_le_sum fun i _ => by
        split_ifs with h1' h2' <;> first | linarith | exact absurd (vertsOf_subset_of_subset Finset.inter_subset_left h1') h2'
    have h3 : ∑ i : Fin M, (if Y i ∈ vertsOf H then (2 : ℤ) else 0) = 2 * (s : ℤ) := by
      have hEq : vertsOf H ∩ Finset.univ.image Y =
          (Finset.univ.filter (fun i : Fin M => Y i ∈ vertsOf H)).image Y := by
        ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hxH, i, hi⟩ => ⟨i, hi.symm ▸ hxH, hi⟩, fun ⟨i, hi, hEq⟩ => ⟨hEq ▸ hi, i, hEq⟩⟩
      have hs_eq : (s : ℤ) = ∑ i : Fin M, (if Y i ∈ vertsOf H then (1 : ℤ) else 0) := by
        dsimp only [s]; rw [hEq, Finset.card_image_of_injective _ hY_inj]; simp [Finset.sum_boole]
      rw [hs_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
    have : 2 * ((H ∩ E_Y).card : ℤ) ≤ 2 * (s : ℤ) := by linarith
    exact_mod_cast (by linarith : ((H ∩ E_Y).card : ℤ) ≤ (s : ℤ))
  have hEY_proper : 0 < s → s < M → (H ∩ E_Y).card + 1 ≤ s := by
    intro hs_pos hs_lt
    by_cases hEY_ne : (H ∩ E_Y).Nonempty
    · have hltM : (H ∩ E_Y).card < M := Nat.lt_of_le_of_lt hEY_le_s hs_lt
      have h1 := isCycle_proper_card_le (by omega) (f := ⟨Y, hY_inj⟩)
        (show H ∩ E_Y ⊆ cycleEdgesEmb ⟨Y, hY_inj⟩ by
          simpa only [cycleEdgesEmb, Function.Embedding.coeFn_mk, hTourY.2.2] using
            Finset.inter_subset_right (s₁ := H) (s₂ := E_Y)) hEY_ne hltM
      have h2 : (vertsOf (H ∩ E_Y)).card ≤ s := by
        refine Finset.card_le_card fun v hv => Finset.mem_inter.mpr
          ⟨vertsOf_subset_of_subset Finset.inter_subset_left hv,
           hEY_verts (vertsOf_subset_of_subset Finset.inter_subset_right hv)⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEY_ne, Finset.card_empty]; omega
  -- Helper: at any position `i` where `X i ∉ vertsOf H` and `Y i ∈ vertsOf H`, `sl i ≥ 4`!
  have hsl_ge4 : ∀ i : Fin M, X i ∉ vertsOf H → Y i ∈ vertsOf H → 4 ≤ sl i := by
    intro i hXn hYn
    have hpXI0 : H ∩ pXI i = ∅ := by
      by_contra hne; exact hXn ((hpath_full H hH hmd i).1 hne).1
    have hpXO0 : H ∩ pXO i = ∅ := by
      by_contra hne; exact hXn ((hpath_full H hH hmd i).2.1 hne).1
    have hI_part : 2 ≤ (if I_v i ∈ vertsOf H ∧ H ∩ pXI i = ∅ then 2 * A else 0) +
        (if Y i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 else 0) := by
      by_cases hI : I_v i ∈ vertsOf H
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hI, hpXI0⟩ h)]
        split_ifs <;> omega
      · have hpYI0 : H ∩ pYI i = ∅ := by
          by_contra hne; exact hI ((hpath_full H hH hmd i).2.2.1 hne).2
        have h1 : (if I_v i ∈ vertsOf H ∧ H ∩ pXI i = ∅ then 2 * A else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h.1 hI)
        have h2 : (if Y i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then (2 : ℤ) else 0) = 2 :=
          ite_eq_left_iff.mpr (fun h => absurd ⟨hYn, hpYI0⟩ h)
        rw [h1, h2]
        omega
    have hO_part : 2 ≤ (if O_v i ∈ vertsOf H ∧ H ∩ pXO i = ∅ then 2 * F else 0) +
        (if Y i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 else 0) := by
      by_cases hO : O_v i ∈ vertsOf H
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hO, hpXO0⟩ h)]
        split_ifs <;> omega
      · have hpYO0 : H ∩ pYO i = ∅ := by
          by_contra hne; exact hO ((hpath_full H hH hmd i).2.2.2.1 hne).2
        have h1 : (if O_v i ∈ vertsOf H ∧ H ∩ pXO i = ∅ then 2 * F else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h.1 hO)
        have h2 : (if Y i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then (2 : ℤ) else 0) = 2 :=
          ite_eq_left_iff.mpr (fun h => absurd ⟨hYn, hpYO0⟩ h)
        rw [h1, h2]
        omega
    have hrem_nn : 0 ≤ (if I_v i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 * A - 2 else 0) +
        (if O_v i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 * F - 2 else 0) +
        (if O_v i ∈ vertsOf H ∧ H ∩ pC i = ∅ then cO else 0) +
        (if I_v (finNext i) ∈ vertsOf H ∧ H ∩ pC i = ∅ then cI else 0) := by
      repeat' first | apply add_nonneg | split_ifs <;> omega
    dsimp only [sl]; linarith
  have hs_le_M : s ≤ M := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := vertsOf H) (s₂ := Finset.univ.image Y))
    have h2 : (Finset.univ.image Y).card = M := by
      rw [Finset.card_image_of_injective _ hY_inj, Finset.card_univ, Fintype.card_fin]
    omega
  -- Now dispatch the 4 cases of `(r, s)` (`r ∈ {0, 1}`)!
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with hr0 | hr_eq1
  · -- **Case `r = 0`:** every `X i ∉ vertsOf H`!
    have hX_all_out : ∀ i : Fin M, X i ∉ vertsOf H := fun i hi => by
      have : 1 ≤ r := Finset.card_pos.mpr ⟨X i, Finset.mem_inter.mpr ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
      omega
    by_cases hs0 : s = 0
    · -- Subcase `r = 0, s = 0`: `H` is a nonempty subgraph of the `(b+c)`-ring cycle!
      have hY_all_out : ∀ i : Fin M, Y i ∉ vertsOf H := fun i hi => by
        have : 1 ≤ s := Finset.card_pos.mpr ⟨Y i, Finset.mem_inter.mpr ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
        omega
      have hH_sub_bc : H ⊆ Finset.univ.biUnion (fun i : Fin M => pB i ∪ pC i) := by
        intro e heH
        rcases Finset.mem_union.mp (hH heH) with heT | heY
        · rw [hET_union] at heT
          rcases Finset.mem_biUnion.mp heT with ⟨i, _, hei⟩
          simp only [Finset.mem_union] at hei
          rcases hei with (((((h | h) | h) | h) | h) | h)
          · exact absurd ((hpath_full H hH hmd i).1 (Finset.ne_empty_iff_nonempty.mpr ⟨e, Finset.mem_inter.mpr ⟨heH, h⟩⟩)).1 (hX_all_out i)
          · exact absurd ((hpath_full H hH hmd i).2.1 (Finset.ne_empty_iff_nonempty.mpr ⟨e, Finset.mem_inter.mpr ⟨heH, h⟩⟩)).1 (hX_all_out i)
          · exact absurd ((hpath_full H hH hmd i).2.2.1 (Finset.ne_empty_iff_nonempty.mpr ⟨e, Finset.mem_inter.mpr ⟨heH, h⟩⟩)).1 (hY_all_out i)
          · exact absurd ((hpath_full H hH hmd i).2.2.2.1 (Finset.ne_empty_iff_nonempty.mpr ⟨e, Finset.mem_inter.mpr ⟨heH, h⟩⟩)).1 (hY_all_out i)
          · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ h⟩
          · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ h⟩
        · exfalso
          rw [← hTourY.2.2] at heY
          rcases Finset.mem_image.mp heY with ⟨i, _, rfl⟩
          exact hY_all_out i (mem_vertsOf_iff.mpr ⟨_, heH, by simp⟩)
      have hlen_ge : ℓ ≤ M * (b + c) := by
        have hb2 : 2 ≤ b := by dsimp [b, a, f]; omega
        have hc1 : 1 ≤ c := by dsimp [c, b, a, f]; omega
        nlinarith
      exact isCycle_ordinary_potential (by omega) hlen_ge hbc_cycle hH_sub_bc hneH
    · by_cases hs1 : s = 1
      · -- Subcase `r = 0, s = 1`: `H ∩ E_Y = ∅`, and the unique `Y i₀` has both arms full → `2*(ℓ-2) + 2A + 2F ≥ 2ℓ+4`!
        have hEY0 : H ∩ E_Y = ∅ := by
          by_contra hne
          obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne
          rcases Finset.mem_inter.mp he with ⟨heH, heY⟩
          rw [← hTourY.2.2] at heY
          rcases Finset.mem_image.mp heY with ⟨i, _, rfl⟩
          have hsub : ({Y i, Y (finNext i)} : Finset ℕ) ⊆ vertsOf H ∩ Finset.univ.image Y := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨_, heH, by simp⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
            · exact Finset.mem_inter.mpr ⟨mem_vertsOf_iff.mpr ⟨_, heH, by simp⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair (hTourY.1 i)] at h2; omega
        obtain ⟨y₀, hy0⟩ := Finset.card_pos.mp (show 0 < s by omega)
        rcases Finset.mem_inter.mp hy0 with ⟨hy0H, hy0Y⟩
        rcases Finset.mem_image.mp hy0Y with ⟨i₀, _, rfl⟩
        obtain ⟨hpYI_ne, hpYO_ne⟩ := hY_deg_arms H hH hmd hEY0 i₀ hy0H
        have hI0 : I_v i₀ ∈ vertsOf H := ((hpath_full H hH hmd i₀).2.2.1 hpYI_ne).2
        have hO0 : O_v i₀ ∈ vertsOf H := ((hpath_full H hH hmd i₀).2.2.2.1 hpYO_ne).2
        have hpXI0 : H ∩ pXI i₀ = ∅ := by
          by_contra hne; exact hX_all_out i₀ ((hpath_full H hH hmd i₀).1 hne).1
        have hpXO0 : H ∩ pXO i₀ = ∅ := by
          by_contra hne; exact hX_all_out i₀ ((hpath_full H hH hmd i₀).2.1 hne).1
        have hsl_i0 : 2 * A + 2 * F ≤ sl i₀ := by
          have hrem : 0 ≤ (if I_v i₀ ∈ vertsOf H ∧ H ∩ pYI i₀ = ∅ then 2 * A - 2 else 0) +
              (if O_v i₀ ∈ vertsOf H ∧ H ∩ pYO i₀ = ∅ then 2 * F - 2 else 0) +
              (if Y i₀ ∈ vertsOf H ∧ H ∩ pYI i₀ = ∅ then 2 else 0) +
              (if Y i₀ ∈ vertsOf H ∧ H ∩ pYO i₀ = ∅ then 2 else 0) +
              (if O_v i₀ ∈ vertsOf H ∧ H ∩ pC i₀ = ∅ then cO else 0) +
              (if I_v (finNext i₀) ∈ vertsOf H ∧ H ∩ pC i₀ = ∅ then cI else 0) := by
            repeat' first | apply add_nonneg | split_ifs <;> omega
          dsimp only [sl]
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hI0, hpXI0⟩ h),
              ite_eq_left_iff.mpr (fun h => absurd ⟨hO0, hpXO0⟩ h)]
          linarith
        have hsum_ge : 2 * A + 2 * F ≤ ∑ i : Fin M, sl i :=
          hsl_i0.trans (Finset.single_le_sum (fun i _ => hsl_nn i) (Finset.mem_univ i₀))
        apply hreduce
        have hr0Z : (r : ℤ) = 0 := by exact_mod_cast hr0
        rw [hr0Z, hEY0, Finset.card_empty, hs1]
        push_cast; linarith
      · -- Subcase `r = 0, s ≥ 2`: EVERY selected `Y`-position gives `sl i ≥ 4`!
        let Ysel : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => Y i ∈ vertsOf H)
        have hYsel_card : Ysel.card = s := by
          have hEq : Ysel.image Y = vertsOf H ∩ Finset.univ.image Y := by
            ext x; simp only [Ysel, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
            exact ⟨fun ⟨i, hi, hEq⟩ => ⟨hEq ▸ hi, i, hEq⟩, fun ⟨hxH, i, hEq⟩ => ⟨i, hEq.symm ▸ hxH, hEq⟩⟩
          rw [← Finset.card_image_of_injective Ysel hY_inj, hEq]
        have hsum_ge : 4 * (s : ℤ) ≤ ∑ i : Fin M, sl i := by
          calc 4 * (s : ℤ) = ∑ _i ∈ Ysel, (4 : ℤ) := by
                rw [Finset.sum_const, hYsel_card, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ i ∈ Ysel, sl i :=
                Finset.sum_le_sum fun i hi => hsl_ge4 i (hX_all_out i) (Finset.mem_filter.mp hi).2
            _ ≤ ∑ i : Fin M, sl i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ysel) (fun i _ _ => hsl_nn i)
        apply hreduce
        have hr0Z : (r : ℤ) = 0 := by exact_mod_cast hr0
        rw [hr0Z]
        by_cases hsM : s = M
        · have h1 : ((H ∩ E_Y).card : ℤ) ≤ (s : ℤ) := by exact_mod_cast hEY_le_s
          have h2 : (2 * ℓ : ℤ) ≤ (s : ℤ) := by rw [hsM]; exact_mod_cast hM
          have h3 : (0 : ℤ) ≤ 2 * ((ℓ : ℤ) - 2) * ((s : ℤ) - ((H ∩ E_Y).card : ℤ)) :=
            mul_nonneg (by omega) (by linarith)
          linarith
        · have hprop := hEY_proper (by omega) (by omega)
          have h1 : (1 : ℤ) ≤ (s : ℤ) - ((H ∩ E_Y).card : ℤ) := by omega
          have h2 : 2 * ((ℓ : ℤ) - 2) ≤ 2 * ((ℓ : ℤ) - 2) * ((s : ℤ) - ((H ∩ E_Y).card : ℤ)) := by nlinarith
          have hs2 : (2 : ℤ) ≤ (s : ℤ) := by omega
          linarith
  · -- **Case `r = 1`:** we already have `2 * ℓ` from `r = 1`, need `2 * (ℓ - 2) * (s - |H ∩ E_Y|) + ∑ sl i ≥ 4`!
    apply hreduce
    have hr1Z : (r : ℤ) = 1 := by exact_mod_cast hr_eq1
    by_cases hs0 : s = 0
    · -- Subcase `r = 1, s = 0`: `H ∩ E_Y = ∅`, all `Y`-arms empty!
      have hY_all_out : ∀ i : Fin M, Y i ∉ vertsOf H := fun i hi => by
        have : 1 ≤ s := Finset.card_pos.mpr ⟨Y i, Finset.mem_inter.mpr ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
        omega
      have hpYI0 : ∀ i : Fin M, H ∩ pYI i = ∅ := fun i => by
        by_contra hne; exact hY_all_out i ((hpath_full H hH hmd i).2.2.1 hne).1
      have hpYO0 : ∀ i : Fin M, H ∩ pYO i = ∅ := fun i => by
        by_contra hne; exact hY_all_out i ((hpath_full H hH hmd i).2.2.2.1 hne).1
      have hEY0 : (H ∩ E_Y).card = 0 := by
        have := hEY_le_s; omega
      have hsum_ge4 : 4 ≤ ∑ i : Fin M, sl i := by
        by_cases hex_c : ∃ i₀ : Fin M, H ∩ pC i₀ ≠ ∅
        · obtain ⟨i₀, hi0⟩ := hex_c
          obtain ⟨hO0, hI1⟩ := (hpath_full H hH hmd i₀).2.2.2.2 hi0
          have hsl_O : 2 * F - 2 ≤ sl i₀ := by
            have hrem : 0 ≤ (if I_v i₀ ∈ vertsOf H ∧ H ∩ pXI i₀ = ∅ then 2 * A else 0) +
                (if O_v i₀ ∈ vertsOf H ∧ H ∩ pXO i₀ = ∅ then 2 * F else 0) +
                (if I_v i₀ ∈ vertsOf H ∧ H ∩ pYI i₀ = ∅ then 2 * A - 2 else 0) +
                (if Y i₀ ∈ vertsOf H ∧ H ∩ pYI i₀ = ∅ then 2 else 0) +
                (if Y i₀ ∈ vertsOf H ∧ H ∩ pYO i₀ = ∅ then 2 else 0) +
                (if O_v i₀ ∈ vertsOf H ∧ H ∩ pC i₀ = ∅ then cO else 0) +
                (if I_v (finNext i₀) ∈ vertsOf H ∧ H ∩ pC i₀ = ∅ then cI else 0) := by
              repeat' first | apply add_nonneg | split_ifs <;> omega
            dsimp only [sl]
            have hYO_on : (if O_v i₀ ∈ vertsOf H ∧ H ∩ pYO i₀ = ∅ then 2 * F - 2 else 0) = 2 * F - 2 :=
              ite_eq_left_iff.mpr (fun h => absurd ⟨hO0, hpYO0 i₀⟩ h)
            rw [hYO_on]
            linarith
          have hsl_I : 2 * A - 2 ≤ sl (finNext i₀) := by
            have hrem : 0 ≤ (if I_v (finNext i₀) ∈ vertsOf H ∧ H ∩ pXI (finNext i₀) = ∅ then 2 * A else 0) +
                (if O_v (finNext i₀) ∈ vertsOf H ∧ H ∩ pXO (finNext i₀) = ∅ then 2 * F else 0) +
                (if O_v (finNext i₀) ∈ vertsOf H ∧ H ∩ pYO (finNext i₀) = ∅ then 2 * F - 2 else 0) +
                (if Y (finNext i₀) ∈ vertsOf H ∧ H ∩ pYI (finNext i₀) = ∅ then 2 else 0) +
                (if Y (finNext i₀) ∈ vertsOf H ∧ H ∩ pYO (finNext i₀) = ∅ then 2 else 0) +
                (if O_v (finNext i₀) ∈ vertsOf H ∧ H ∩ pC (finNext i₀) = ∅ then cO else 0) +
                (if I_v (finNext (finNext i₀)) ∈ vertsOf H ∧ H ∩ pC (finNext i₀) = ∅ then cI else 0) := by
              repeat' first | apply add_nonneg | split_ifs <;> omega
            dsimp only [sl]
            have hYI_on : (if I_v (finNext i₀) ∈ vertsOf H ∧ H ∩ pYI (finNext i₀) = ∅ then 2 * A - 2 else 0) = 2 * A - 2 :=
              ite_eq_left_iff.mpr (fun h => absurd ⟨hI1, hpYI0 (finNext i₀)⟩ h)
            rw [hYI_on]
            linarith
          have hne_i : i₀ ≠ finNext i₀ := (finNext_ne_self (by omega) i₀).symm
          have hpair : sl i₀ + sl (finNext i₀) ≤ ∑ i : Fin M, sl i := by
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i₀, finNext i₀} : Finset (Fin M)))
              (fun i _ _ => hsl_nn i)
            rw [Finset.sum_pair hne_i] at h1; exact h1
          linarith
        · push Not at hex_c
          -- ALL `pC i` are empty! Every selected hub contributes `≥ 2`, and `hX_deg_hubs` gives `≥ 2` selected hubs!
          obtain ⟨x₀, hx0⟩ := Finset.card_pos.mp (show 0 < r by omega)
          have hhub2 := hX_deg_hubs H hH hmd x₀ hx0
          have hsl_ge_hubs : ∀ i : Fin M,
              (if I_v i ∈ vertsOf H then 2 * A - 2 else 0) +
              (if O_v i ∈ vertsOf H then 2 * F - 2 + cO else 0) +
              (if I_v (finNext i) ∈ vertsOf H then cI else 0) ≤ sl i := by
            intro i
            have hrem : 0 ≤ (if I_v i ∈ vertsOf H ∧ H ∩ pXI i = ∅ then 2 * A else 0) +
                (if O_v i ∈ vertsOf H ∧ H ∩ pXO i = ∅ then 2 * F else 0) +
                (if Y i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 else 0) +
                (if Y i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 else 0) := by
              repeat' first | apply add_nonneg | split_ifs <;> omega
            dsimp only [sl]
            have h1 : (if I_v i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 * A - 2 else 0) =
                if I_v i ∈ vertsOf H then 2 * A - 2 else 0 := by simp [hpYI0 i]
            have h2 : (if O_v i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 * F - 2 else 0) =
                if O_v i ∈ vertsOf H then 2 * F - 2 else 0 := by simp [hpYO0 i]
            have h3 : (if O_v i ∈ vertsOf H ∧ H ∩ pC i = ∅ then cO else 0) =
                if O_v i ∈ vertsOf H then cO else 0 := by simp [hex_c i]
            have h4 : (if I_v (finNext i) ∈ vertsOf H ∧ H ∩ pC i = ∅ then cI else 0) =
                if I_v (finNext i) ∈ vertsOf H then cI else 0 := by simp [hex_c i]
            rw [h1, h2, h3, h4]
            have hO_m : (if O_v i ∈ vertsOf H then 2 * F - 2 + cO else 0) =
                (if O_v i ∈ vertsOf H then 2 * F - 2 else 0) + (if O_v i ∈ vertsOf H then cO else 0) := by
              split_ifs <;> ring
            linarith
          have hsum_step := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) => hsl_ge_hubs i
          simp only [Finset.sum_add_distrib] at hsum_step
          have hshift : ∑ i : Fin M, (if I_v (finNext i) ∈ vertsOf H then cI else 0) =
              ∑ i : Fin M, (if I_v i ∈ vertsOf H then cI else 0) :=
            Fintype.sum_bijective (@finNext M)
              ⟨finNext_inj (by omega), fun j => ⟨finPrev j, finNext_finPrev (by omega) j⟩⟩ _ _ fun _ => rfl
          rw [hshift] at hsum_step
          have hI_cnt : 2 * ((Finset.univ.filter (fun i : Fin M => I_v i ∈ vertsOf H)).card : ℤ) ≤
              (∑ i : Fin M, if I_v i ∈ vertsOf H then 2 * A - 2 else 0) +
              (∑ i : Fin M, if I_v i ∈ vertsOf H then cI else 0) := by
            rw [← Finset.sum_add_distrib]
            calc 2 * ((Finset.univ.filter (fun i : Fin M => I_v i ∈ vertsOf H)).card : ℤ)
                = ∑ i : Fin M, (if I_v i ∈ vertsOf H then (2 : ℤ) else 0) := by
                  have h1 : ((Finset.univ.filter (fun i : Fin M => I_v i ∈ vertsOf H)).card : ℤ) =
                      ∑ i : Fin M, (if I_v i ∈ vertsOf H then (1 : ℤ) else 0) := by simp [Finset.sum_boole]
                  rw [h1, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
              _ ≤ ∑ i : Fin M, ((if I_v i ∈ vertsOf H then 2 * A - 2 else 0) +
                  (if I_v i ∈ vertsOf H then cI else 0)) :=
                  Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
          have hO_cnt : 2 * ((Finset.univ.filter (fun i : Fin M => O_v i ∈ vertsOf H)).card : ℤ) ≤
              ∑ i : Fin M, if O_v i ∈ vertsOf H then 2 * F - 2 + cO else 0 := by
            calc 2 * ((Finset.univ.filter (fun i : Fin M => O_v i ∈ vertsOf H)).card : ℤ)
                = ∑ i : Fin M, (if O_v i ∈ vertsOf H then (2 : ℤ) else 0) := by
                  have h1 : ((Finset.univ.filter (fun i : Fin M => O_v i ∈ vertsOf H)).card : ℤ) =
                      ∑ i : Fin M, (if O_v i ∈ vertsOf H then (1 : ℤ) else 0) := by simp [Finset.sum_boole]
                  rw [h1, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
              _ ≤ ∑ i : Fin M, if O_v i ∈ vertsOf H then 2 * F - 2 + cO else 0 :=
                  Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
          have hhub2Z : (2 : ℤ) ≤ ((Finset.univ.filter (fun i : Fin M => I_v i ∈ vertsOf H)).card : ℤ) +
              ((Finset.univ.filter (fun i : Fin M => O_v i ∈ vertsOf H)).card : ℤ) := by exact_mod_cast hhub2
          linarith
      rw [hr1Z, hs0, hEY0]; push_cast; linarith
    · by_cases hsM : s = M
      · -- Subcase `r = 1, s = M`: since `X 0 ≠ X (finNext 0)` and `r = 1`, some `i₀` has `X i₀ ∉ vertsOf H`,
        -- while `Y i₀ ∈ vertsOf H` → `sl i₀ ≥ 4`!
        have hex_i0 : ∃ i₀ : Fin M, X i₀ ∉ vertsOf H := by
          by_contra hall; push Not at hall
          have h0 : X ⟨0, by omega⟩ ∈ vertsOf H ∩ Finset.univ.image X :=
            Finset.mem_inter.mpr ⟨hall _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          have h1 : X (finNext ⟨0, by omega⟩) ∈ vertsOf H ∩ Finset.univ.image X :=
            Finset.mem_inter.mpr ⟨hall _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          have hsub : ({X ⟨0, by omega⟩, X (finNext ⟨0, by omega⟩)} : Finset ℕ) ⊆
              vertsOf H ∩ Finset.univ.image X := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair (hX_step ⟨0, by omega⟩)] at h2; omega
        obtain ⟨i₀, hi0_out⟩ := hex_i0
        have hi0_Y : Y i₀ ∈ vertsOf H := by
          have hEq : vertsOf H ∩ Finset.univ.image Y = Finset.univ.image Y :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [Finset.card_image_of_injective _ hY_inj, Finset.card_univ, Fintype.card_fin]; exact hsM.ge)
          have : Y i₀ ∈ vertsOf H ∩ Finset.univ.image Y := by
            rw [hEq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          exact (Finset.mem_inter.mp this).1
        have hsum_ge : 4 ≤ ∑ i : Fin M, sl i :=
          (hsl_ge4 i₀ hi0_out hi0_Y).trans (Finset.single_le_sum (fun i _ => hsl_nn i) (Finset.mem_univ i₀))
        have h1 : ((H ∩ E_Y).card : ℤ) ≤ (s : ℤ) := by exact_mod_cast hEY_le_s
        have h2 : (0 : ℤ) ≤ 2 * ((ℓ : ℤ) - 2) * ((s : ℤ) - ((H ∩ E_Y).card : ℤ)) :=
          mul_nonneg (by omega) (by linarith)
        rw [hr1Z]; linarith
      · -- Subcase `r = 1, 0 < s < M`: `E_Y` saves `2 * (ℓ - 2) ≥ 4`!
        have hprop := hEY_proper (by omega) (by omega)
        have h1 : (1 : ℤ) ≤ (s : ℤ) - ((H ∩ E_Y).card : ℤ) := by omega
        have h2 : 2 * ((ℓ : ℤ) - 2) ≤ 2 * ((ℓ : ℤ) - 2) * ((s : ℤ) - ((H ∩ E_Y).card : ℤ)) := by nlinarith
        have hsum_nn : 0 ≤ ∑ i : Fin M, sl i := Finset.sum_nonneg fun i _ => hsl_nn i
        rw [hr1Z]; linarith

set_option maxHeartbeats 4000000 in
/-- **Cycle Transformer Gadget (`CYCLES.md` §§2–3, 4-Residue Table):**
For `ℓ ≥ 4`, `M ≥ 2 * ℓ`, and two vertex-disjoint Euler tours `X` (of `E_X`) and `Y` (of `E_Y`),
both lying strictly below `base`, constructs a transformer `(E_T, V_T, H_T, B_L, B_R)` using
fresh vertices with tags in `[tag0, tag0 + 7]` at `base` such that:
- `IsCycleDecomp ℓ (E_T ∪ E_X) B_L` and `IsCycleDecomp ℓ (E_T ∪ E_Y) B_R`,
- `V_T.card ≤ 2 * ℓ * M`, `H_T ⊆ V_T`,
- Standalone potential: `∀ H ⊆ E_T, (ℓ - 2) * |H| ≤ ℓ * |vertsOf H ∩ V_T| + |vertsOf H ∩ H_T|`,
- Forward directional potential (if `Y` is injective):
  `∀ H ⊆ E_T ∪ E_Y, (ℓ - 2) * |H| ≤ ℓ * |vertsOf H ∩ (V_T ∪ Finset.univ.image Y)|`,
- Reverse directional potential (if `X` is injective):
  `∀ H ⊆ E_T ∪ E_X, (ℓ - 2) * |H| ≤ ℓ * |vertsOf H ∩ (V_T ∪ Finset.univ.image X)|`. -/
lemma exists_cycle_transformer {ℓ M : ℕ} (hℓ : 4 ≤ ℓ) (hM : 2 * ℓ ≤ M)
    {E_X E_Y : Finset (Finset ℕ)} {X Y : Fin M → ℕ}
    (hTourX : IsEulerTour E_X X) (hTourY : IsEulerTour E_Y Y)
    (hXY_disj : ∀ i j : Fin M, X i ≠ Y j)
    (base tag0 : ℕ) (hX_lt : ∀ i, X i < base) (hY_lt : ∀ i, Y i < base) :
    ∃ (E_T : Finset (Finset ℕ)) (V_T H_T : Finset ℕ)
      (B_L B_R : Finset (Finset (Finset ℕ))),
      IsSimpleEdgeSet E_T ∧
      H_T ⊆ V_T ∧
      (∀ v ∈ V_T, ∃ r < 8, ∃ idx, v = freshVtx base (tag0 + r) idx) ∧
      vertsOf E_T ⊆ Finset.univ.image X ∪ Finset.univ.image Y ∪ V_T ∧
      (∀ e ∈ E_T, ∃ v ∈ e, base ≤ v) ∧
      Disjoint E_T E_X ∧
      Disjoint E_T E_Y ∧
      V_T.card ≤ 2 * ℓ * M ∧
      IsCycleDecomp ℓ (E_T ∪ E_X) B_L ∧
      IsCycleDecomp ℓ (E_T ∪ E_Y) B_R ∧
      (∀ H ⊆ E_T, (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ V_T).card + (vertsOf H ∩ H_T).card) ∧
      (Function.Injective Y → ∀ H ⊆ E_T ∪ E_Y,
        (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ (V_T ∪ Finset.univ.image Y)).card) ∧
      (Function.Injective X → ∀ H ⊆ E_T ∪ E_X,
        (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ (V_T ∪ Finset.univ.image X)).card) ∧
      (Function.Injective Y → ∀ H ⊆ E_T ∪ E_Y, H.Nonempty →
        (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card) ∧
      (Function.Injective X → ∀ H ⊆ E_T ∪ E_X, H.Nonempty →
        (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card) := by
  classical
  let a : ℕ := (ℓ + 2) / 4
  let f : ℕ := (ℓ + 3) / 4
  let b : ℕ := ℓ - a - f
  let c : ℕ := b - 1
  have ha : 1 ≤ a := by omega
  have hf : 1 ≤ f := by omega
  have hb : 2 ≤ b := by omega
  have hc : 1 ≤ c := by omega
  have habf : a + b + f = ℓ := by omega
  have hfc1 : f + c + a + 1 = ℓ := by omega
  -- 8 local tags: 0 = I_i, 1 = O_i, 2 = armXI, 3 = armXO, 4 = armYI, 5 = armYO, 6 = connB, 7 = connC
  let I_v (i : Fin M) : ℕ := freshVtx base (tag0 + 0) i.1
  let O_v (i : Fin M) : ℕ := freshVtx base (tag0 + 1) i.1
  let intXI (i : Fin M) (k : Fin (a - 1)) : ℕ := freshVtx base (tag0 + 2) (Nat.pair i.1 k.1)
  let intXO (i : Fin M) (k : Fin (f - 1)) : ℕ := freshVtx base (tag0 + 3) (Nat.pair i.1 k.1)
  let intYI (i : Fin M) (k : Fin (a - 1)) : ℕ := freshVtx base (tag0 + 4) (Nat.pair i.1 k.1)
  let intYO (i : Fin M) (k : Fin (f - 1)) : ℕ := freshVtx base (tag0 + 5) (Nat.pair i.1 k.1)
  let intB (i : Fin M) (k : Fin (b - 1)) : ℕ := freshVtx base (tag0 + 6) (Nat.pair i.1 k.1)
  let intC (i : Fin M) (k : Fin (c - 1)) : ℕ := freshVtx base (tag0 + 7) (Nat.pair i.1 k.1)
  -- The 6 edge-disjoint path families at each `i : Fin M`:
  let pXI (i : Fin M) := pathEdgeSet (I_v i) (X i) a (intXI i)
  let pXO (i : Fin M) := pathEdgeSet (X i) (O_v i) f (intXO i)
  let pYI (i : Fin M) := pathEdgeSet (Y i) (I_v i) a (intYI i)
  let pYO (i : Fin M) := pathEdgeSet (O_v i) (Y i) f (intYO i)
  let pB (i : Fin M) := pathEdgeSet (I_v i) (O_v i) b (intB i)
  let pC (i : Fin M) := pathEdgeSet (O_v i) (I_v (finNext i)) c (intC i)
  let E_i (i : Fin M) : Finset (Finset ℕ) := pXI i ∪ pXO i ∪ pYI i ∪ pYO i ∪ pB i ∪ pC i
  let E_T : Finset (Finset ℕ) := Finset.univ.biUnion E_i
  let H_T : Finset ℕ := Finset.univ.image I_v ∪ Finset.univ.image O_v
  let V_i (i : Fin M) : Finset ℕ :=
    {I_v i, O_v i} ∪ Finset.univ.image (intXI i) ∪ Finset.univ.image (intXO i) ∪
      Finset.univ.image (intYI i) ∪ Finset.univ.image (intYO i) ∪
      Finset.univ.image (intB i) ∪ Finset.univ.image (intC i)
  let V_T : Finset ℕ := Finset.univ.biUnion V_i
  -- Helper non-equalities:
  have hne_X : ∀ i : Fin M, ∀ r idx, freshVtx base (tag0 + r) idx ≠ X i := fun i r idx h =>
    Nat.not_lt.mpr (freshVtx_ge base (tag0 + r) idx) (h ▸ hX_lt i)
  have hne_Y : ∀ i : Fin M, ∀ r idx, freshVtx base (tag0 + r) idx ≠ Y i := fun i r idx h =>
    Nat.not_lt.mpr (freshVtx_ge base (tag0 + r) idx) (h ▸ hY_lt i)
  have htag_ne : ∀ {r₁ r₂ i₁ i₂ : ℕ}, r₁ ≠ r₂ →
      freshVtx base (tag0 + r₁) i₁ ≠ freshVtx base (tag0 + r₂) i₂ := fun hr =>
    freshVtx_ne_of_tag (by omega)
  have hI_inj : Function.Injective I_v := fun i j h => Fin.ext (freshVtx_inj h).2
  have hO_inj : Function.Injective O_v := fun i j h => Fin.ext (freshVtx_inj h).2
  have hint_inj : ∀ {m : ℕ} {r : ℕ} (i : Fin M),
      Function.Injective (fun k : Fin m => freshVtx base (tag0 + r) (Nat.pair i.1 k.1)) :=
    fun {m} {r} i a b h => Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).2
  -- Every vertex in `V_T` has tag in `[tag0, tag0 + 7]`:
  have hVT_tags : ∀ v ∈ V_T, ∃ r < 8, ∃ idx, v = freshVtx base (tag0 + r) idx := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    simp only [V_i, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hvi
    rcases hvi with ((((((rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · exact ⟨0, by omega, i.1, rfl⟩
    · exact ⟨1, by omega, i.1, rfl⟩
    · exact ⟨2, by omega, Nat.pair i.1 k.1, rfl⟩
    · exact ⟨3, by omega, Nat.pair i.1 k.1, rfl⟩
    · exact ⟨4, by omega, Nat.pair i.1 k.1, rfl⟩
    · exact ⟨5, by omega, Nat.pair i.1 k.1, rfl⟩
    · exact ⟨6, by omega, Nat.pair i.1 k.1, rfl⟩
    · exact ⟨7, by omega, Nat.pair i.1 k.1, rfl⟩
  have hHT_sub : H_T ⊆ V_T := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [V_i]⟩
    · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [V_i]⟩
  -- Simplicity of all 6 path families:
  have hpXI_s : ∀ i, IsSimpleEdgeSet (pXI i) := fun i =>
    pathEdgeSet_simple ha (hne_X i 0 i.1) (hint_inj i) (fun _ => htag_ne (by decide)) (fun _ => hne_X i 2 _)
  have hpXO_s : ∀ i, IsSimpleEdgeSet (pXO i) := fun i =>
    pathEdgeSet_simple hf (hne_X i 1 i.1).symm (hint_inj i) (fun _ => hne_X i 3 _) (fun _ => htag_ne (by decide))
  have hpYI_s : ∀ i, IsSimpleEdgeSet (pYI i) := fun i =>
    pathEdgeSet_simple ha (hne_Y i 0 i.1).symm (hint_inj i) (fun _ => hne_Y i 4 _) (fun _ => htag_ne (by decide))
  have hpYO_s : ∀ i, IsSimpleEdgeSet (pYO i) := fun i =>
    pathEdgeSet_simple hf (hne_Y i 1 i.1) (hint_inj i) (fun _ => htag_ne (by decide)) (fun _ => hne_Y i 5 _)
  have hpB_s : ∀ i, IsSimpleEdgeSet (pB i) := fun i =>
    pathEdgeSet_simple (by omega) (htag_ne (by decide)) (hint_inj i)
      (fun _ => htag_ne (by decide)) (fun _ => htag_ne (by decide))
  have hpC_s : ∀ i, IsSimpleEdgeSet (pC i) := fun i =>
    pathEdgeSet_simple hc (htag_ne (by decide)) (hint_inj i)
      (fun _ => htag_ne (by decide)) (fun _ => htag_ne (by decide))
  have hET_simple : IsSimpleEdgeSet E_T := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    simp only [E_i, Finset.mem_union] at hei
    rcases hei with (((((h | h) | h) | h) | h) | h)
    · exact hpXI_s i e h
    · exact hpXO_s i e h
    · exact hpYI_s i e h
    · exact hpYO_s i e h
    · exact hpB_s i e h
    · exact hpC_s i e h
  -- Every edge in `E_T` has at least one vertex `≥ base`:
  have hET_ge : ∀ e ∈ E_T, ∃ v ∈ e, base ≤ v := by
    have hpath_ge : ∀ {u w : ℕ} {j : ℕ} (hj : 1 ≤ j) (intV : Fin (j - 1) → ℕ),
        (base ≤ u ∨ base ≤ w) → (∀ k, base ≤ intV k) →
        ∀ e ∈ pathEdgeSet u w j intV, ∃ v ∈ e, base ≤ v := by
      intro u w j hj intV huw hint e he
      rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
      rcases huw with hu | hw
      · refine ⟨pathVerts u w j intV ⟨k.1, by omega⟩, by simp, ?_⟩
        unfold pathVerts; dsimp only
        by_cases h0 : k.1 = 0
        · rw [dite_eq_left h0]; exact hu
        · rw [dite_eq_right h0, dite_eq_right (by omega)]; exact hint _
      · refine ⟨pathVerts u w j intV ⟨k.1 + 1, by omega⟩, by simp, ?_⟩
        unfold pathVerts; dsimp only; rw [dite_eq_right (by omega)]
        by_cases h1 : k.1 + 1 = j
        · rw [dite_eq_left h1]; exact hw
        · rw [dite_eq_right h1]; exact hint _
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    simp only [E_i, Finset.mem_union] at hei
    rcases hei with (((((h | h) | h) | h) | h) | h)
    · exact hpath_ge ha (intXI i) (Or.inl (freshVtx_ge _ _ _)) (fun _ => freshVtx_ge _ _ _) e h
    · exact hpath_ge hf (intXO i) (Or.inr (freshVtx_ge _ _ _)) (fun _ => freshVtx_ge _ _ _) e h
    · exact hpath_ge ha (intYI i) (Or.inr (freshVtx_ge _ _ _)) (fun _ => freshVtx_ge _ _ _) e h
    · exact hpath_ge hf (intYO i) (Or.inl (freshVtx_ge _ _ _)) (fun _ => freshVtx_ge _ _ _) e h
    · exact hpath_ge (by omega) (intB i) (Or.inl (freshVtx_ge _ _ _)) (fun _ => freshVtx_ge _ _ _) e h
    · exact hpath_ge hc (intC i) (Or.inl (freshVtx_ge _ _ _)) (fun _ => freshVtx_ge _ _ _) e h
  have hET_disj_EX : Disjoint E_T E_X := by
    rw [Finset.disjoint_left]
    intro e heT heX
    obtain ⟨v, hve, hvge⟩ := hET_ge e heT
    rw [← hTourX.2.2] at heX
    rcases Finset.mem_image.mp heX with ⟨i, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact Nat.not_lt.mpr hvge (hX_lt i)
    · exact Nat.not_lt.mpr hvge (hX_lt (finNext i))
  have hET_disj_EY : Disjoint E_T E_Y := by
    rw [Finset.disjoint_left]
    intro e heT heY
    obtain ⟨v, hve, hvge⟩ := hET_ge e heT
    rw [← hTourY.2.2] at heY
    rcases Finset.mem_image.mp heY with ⟨i, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact Nat.not_lt.mpr hvge (hY_lt i)
    · exact Nat.not_lt.mpr hvge (hY_lt (finNext i))
  -- Vertices of `E_T`:
  have hET_verts : vertsOf E_T ⊆ Finset.univ.image X ∪ Finset.univ.image Y ∪ V_T := by
    intro v hv
    rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩
    rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
    have hmem_I : ∀ j : Fin M, I_v j ∈ Finset.univ.image X ∪ Finset.univ.image Y ∪ V_T := fun j =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [V_i]⟩)
    have hmem_O : ∀ j : Fin M, O_v j ∈ Finset.univ.image X ∪ Finset.univ.image Y ∪ V_T := fun j =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [V_i]⟩)
    have hmem_X : ∀ j : Fin M, X j ∈ Finset.univ.image X ∪ Finset.univ.image Y ∪ V_T := fun j =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hmem_Y : ∀ j : Fin M, Y j ∈ Finset.univ.image X ∪ Finset.univ.image Y ∪ V_T := fun j =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simp only [E_i, Finset.mem_union] at hei
    rcases hei with (((((h | h) | h) | h) | h) | h)
    · have h1 := pathEdgeSet_verts_subset (intXI i) (mem_vertsOf_iff.mpr ⟨e, h, hve⟩)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with (rfl | rfl) | h1
      · exact hmem_I i
      · exact hmem_X i
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1)))))⟩)
    · have h1 := pathEdgeSet_verts_subset (intXO i) (mem_vertsOf_iff.mpr ⟨e, h, hve⟩)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with (rfl | rfl) | h1
      · exact hmem_X i
      · exact hmem_O i
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ h1))))⟩)
    · have h1 := pathEdgeSet_verts_subset (intYI i) (mem_vertsOf_iff.mpr ⟨e, h, hve⟩)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with (rfl | rfl) | h1
      · exact hmem_Y i
      · exact hmem_I i
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ h1)))⟩)
    · have h1 := pathEdgeSet_verts_subset (intYO i) (mem_vertsOf_iff.mpr ⟨e, h, hve⟩)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with (rfl | rfl) | h1
      · exact hmem_O i
      · exact hmem_Y i
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1))⟩)
    · have h1 := pathEdgeSet_verts_subset (intB i) (mem_vertsOf_iff.mpr ⟨e, h, hve⟩)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with (rfl | rfl) | h1
      · exact hmem_I i
      · exact hmem_O i
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_union_left _ (Finset.mem_union_right _ h1)⟩)
    · have h1 := pathEdgeSet_verts_subset (intC i) (mem_vertsOf_iff.mpr ⟨e, h, hve⟩)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with (rfl | rfl) | h1
      · exact hmem_O i
      · exact hmem_I (finNext i)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_union_right _ h1⟩)
  -- Vertex count of `V_T`:
  have hVT_card : V_T.card ≤ 2 * ℓ * M := by
    have hVi_le : ∀ i : Fin M, (V_i i).card ≤ 2 * ℓ := by
      intro i
      have h1 := Finset.card_union_le ({I_v i, O_v i} ∪ Finset.univ.image (intXI i) ∪
        Finset.univ.image (intXO i) ∪ Finset.univ.image (intYI i) ∪
        Finset.univ.image (intYO i) ∪ Finset.univ.image (intB i)) (Finset.univ.image (intC i))
      have h2 := Finset.card_union_le ({I_v i, O_v i} ∪ Finset.univ.image (intXI i) ∪
        Finset.univ.image (intXO i) ∪ Finset.univ.image (intYI i) ∪
        Finset.univ.image (intYO i)) (Finset.univ.image (intB i))
      have h3 := Finset.card_union_le ({I_v i, O_v i} ∪ Finset.univ.image (intXI i) ∪
        Finset.univ.image (intXO i) ∪ Finset.univ.image (intYI i)) (Finset.univ.image (intYO i))
      have h4 := Finset.card_union_le ({I_v i, O_v i} ∪ Finset.univ.image (intXI i) ∪
        Finset.univ.image (intXO i)) (Finset.univ.image (intYI i))
      have h5 := Finset.card_union_le ({I_v i, O_v i} ∪ Finset.univ.image (intXI i))
        (Finset.univ.image (intXO i))
      have h6 := Finset.card_union_le ({I_v i, O_v i} : Finset ℕ) (Finset.univ.image (intXI i))
      have h0 : ({I_v i, O_v i} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      have hi1 : (Finset.univ.image (intXI i)).card ≤ a - 1 :=
        (Finset.card_image_le).trans (by simp)
      have hi2 : (Finset.univ.image (intXO i)).card ≤ f - 1 :=
        (Finset.card_image_le).trans (by simp)
      have hi3 : (Finset.univ.image (intYI i)).card ≤ a - 1 :=
        (Finset.card_image_le).trans (by simp)
      have hi4 : (Finset.univ.image (intYO i)).card ≤ f - 1 :=
        (Finset.card_image_le).trans (by simp)
      have hi5 : (Finset.univ.image (intB i)).card ≤ b - 1 :=
        (Finset.card_image_le).trans (by simp)
      have hi6 : (Finset.univ.image (intC i)).card ≤ c - 1 :=
        (Finset.card_image_le).trans (by simp)
      dsimp only [V_i]
      omega
    calc V_T.card ≤ ∑ i : Fin M, (V_i i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin M, 2 * ℓ := Finset.sum_le_sum fun i _ => hVi_le i
      _ = 2 * ℓ * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  -- Pairwise disjointness across ALL 6 path families × `Fin M`!
  -- Every edge `e ∈ pFam i` determines its `(fam : Fin 6, i : Fin M)` uniquely!
  -- Specifically, check the 6 × 6 vertex-signature tags on edges!
  have hpath_sig : ∀ (i : Fin M),
      (∀ e ∈ pXI i, (∃ x ∈ e, x = I_v i ∨ ∃ k, x = intXI i k) ∧
        ∀ x ∈ e, x = X i ∨ x = I_v i ∨ ∃ k, x = intXI i k) ∧
      (∀ e ∈ pXO i, (∃ x ∈ e, x = O_v i ∨ ∃ k, x = intXO i k) ∧
        ∀ x ∈ e, x = X i ∨ x = O_v i ∨ ∃ k, x = intXO i k) ∧
      (∀ e ∈ pYI i, (∃ x ∈ e, x = I_v i ∨ ∃ k, x = intYI i k) ∧
        ∀ x ∈ e, x = Y i ∨ x = I_v i ∨ ∃ k, x = intYI i k) ∧
      (∀ e ∈ pYO i, (∃ x ∈ e, x = O_v i ∨ ∃ k, x = intYO i k) ∧
        ∀ x ∈ e, x = Y i ∨ x = O_v i ∨ ∃ k, x = intYO i k) ∧
      (∀ e ∈ pB i, (∃ x ∈ e, x = I_v i ∨ ∃ k, x = intB i k) ∧
        (∃ x ∈ e, x = O_v i ∨ ∃ k, x = intB i k) ∧
        ∀ x ∈ e, x = I_v i ∨ x = O_v i ∨ ∃ k, x = intB i k) ∧
      (∀ e ∈ pC i, (∃ x ∈ e, x = O_v i ∨ ∃ k, x = intC i k) ∧
        (∃ x ∈ e, x = I_v (finNext i) ∨ ∃ k, x = intC i k) ∧
        ∀ x ∈ e, x = O_v i ∨ x = I_v (finNext i) ∨ ∃ k, x = intC i k) := by
    have hmem_p : ∀ {u w : ℕ} {j : ℕ} (hj : 1 ≤ j) (intV : Fin (j - 1) → ℕ),
        ∀ e ∈ pathEdgeSet u w j intV,
          (∃ x ∈ e, x = u ∨ ∃ k, x = intV k) ∧
          (∃ x ∈ e, x = w ∨ ∃ k, x = intV k) ∧
          (∀ x ∈ e, x = u ∨ x = w ∨ ∃ k, x = intV k) := by
      intro u w j hj intV e he
      rcases Finset.mem_image.mp he with ⟨m, _, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨pathVerts u w j intV ⟨m.1, by omega⟩, by simp, ?_⟩
        unfold pathVerts; dsimp only
        by_cases h0 : m.1 = 0
        · left; rw [dite_eq_left h0]
        · right; rw [dite_eq_right h0, dite_eq_right (by omega)]; exact ⟨_, rfl⟩
      · refine ⟨pathVerts u w j intV ⟨m.1 + 1, by omega⟩, by simp, ?_⟩
        unfold pathVerts; dsimp only; rw [dite_eq_right (by omega)]
        by_cases h1 : m.1 + 1 = j
        · left; rw [dite_eq_left h1]
        · right; rw [dite_eq_right h1]; exact ⟨_, rfl⟩
      · intro x hx
        have h1 := pathEdgeSet_verts_subset intV (mem_vertsOf_iff.mpr ⟨_, he, hx⟩)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and] at h1
        rcases h1 with (rfl | rfl) | ⟨k, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨k, rfl⟩)
    intro i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; obtain ⟨h1, _, h3⟩ := hmem_p ha (intXI i) e he
      exact ⟨h1, fun x hx => by
        rcases h3 x hx with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)⟩
    · intro e he; obtain ⟨_, h2, h3⟩ := hmem_p hf (intXO i) e he
      exact ⟨h2, fun x hx => h3 x hx⟩
    · intro e he; obtain ⟨_, h2, h3⟩ := hmem_p ha (intYI i) e he
      exact ⟨h2, fun x hx => h3 x hx⟩
    · intro e he; obtain ⟨h1, _, h3⟩ := hmem_p hf (intYO i) e he
      exact ⟨h1, fun x hx => by
        rcases h3 x hx with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)⟩
    · intro e he; exact hmem_p (by omega) (intB i) e he
    · intro e he; exact hmem_p hc (intC i) e he
  -- Classify EVERY edge into its unique `(fam : Fin 6, i : Fin M)` via a clean tag-pair check!
  let pFam (fam : Fin 6) (i : Fin M) : Finset (Finset ℕ) :=
    match fam with
    | ⟨0, _⟩ => pXI i
    | ⟨1, _⟩ => pXO i
    | ⟨2, _⟩ => pYI i
    | ⟨3, _⟩ => pYO i
    | ⟨4, _⟩ => pB i
    | ⟨5, _⟩ => pC i
  have hpfam_disj : ∀ (f₁ f₂ : Fin 6) (i₁ i₂ : Fin M), (f₁ ≠ f₂ ∨ i₁ ≠ i₂) →
      Disjoint (pFam f₁ i₁) (pFam f₂ i₂) := by
    -- Helper: if every `x ∈ e` is in `S₁` and `S₂`, and `e.card = 2`, then `e` has 2 distinct elements in `S₁ ∩ S₂`!
    intro f₁ f₂ i₁ i₂ hneq
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hcard2 : e.card = 2 := by
      fin_cases f₁
      · exact hpXI_s i₁ e he1
      · exact hpXO_s i₁ e he1
      · exact hpYI_s i₁ e he1
      · exact hpYO_s i₁ e he1
      · exact hpB_s i₁ e he1
      · exact hpC_s i₁ e he1
    obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair hcard2
    -- Note: every edge in `pXI i` has BOTH vertices in `{X i, I_v i} ∪ intXI i`, etc.,
    -- AND we can directly inspect `(u, v)` on each of the 36 cases (or just check `∀ x ∈ {u, v}`)!
    -- Even cleaner: prove `pFam f i` has a unique `(f, i)` by inspecting the vertex tags of `{u, v}`!
    have htag_u_or_v : ∀ (S₁ S₂ : Finset ℕ), u ∈ S₁ → v ∈ S₁ → u ∈ S₂ → v ∈ S₂ →
        (S₁ ∩ S₂).card ≤ 1 → False := by
      intro S₁ S₂ hu1 hv1 hu2 hv2 hle
      have hsub : ({u, v} : Finset ℕ) ⊆ S₁ ∩ S₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨‹_›, ‹_›⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair huv] at this; omega
    -- Wait: for `pB i` and `pC j` with `j = finPrev i` (or `i = j`), they share ONLY `O_v i` or `I_v i`
    -- (when `b ≥ 2` and `c ≥ 1`, wait: `pB i` has endpoints `I_v i, O_v i`, `pC i` has `O_v i, I_v (finNext i)`!
    -- Since `M ≥ 8 > 1`, `finNext i ≠ i`, so `pB i` and `pC j` ALWAYS share ≤ 1 vertex!!).
    -- In fact, EVERY pair `(pFam f₁ i₁, pFam f₂ i₂)` with `(f₁, i₁) ≠ (f₂, i₂)` shares AT MOST ONE VERTEX!!
    -- CHECK THAT!!
    -- Wait: what about `pXI i` (endpoints `I_v i, X i`) and `pXI j` (`i ≠ j`, endpoints `I_v j, X j`)?
    -- They can share `X i` (if `X i = X j`), and NOTHING ELSE (since `I_v i ≠ I_v j` and interiors have disjoint `i`)! So ≤ 1 shared vertex!
    -- What about `pXI i` and `pXO j`? Can share `X i` (if `X i = X j`), and NOTHING ELSE! ≤ 1 shared vertex!
    -- What about `pXI i` and `pYI j`? Can share `I_v i` (if `i = j`), and NOTHING ELSE (since `X i ≠ Y j`)! ≤ 1 shared vertex!
    -- What about `pB i` and `pC j`? Endpoints `{I_v i, O_v i}` vs `{O_v j, I_v (finNext j)}`.
    -- Can they share BOTH? Only if `j = i` AND `finNext j = i`, impossible since `M ≥ 8 ≥ 2`! So ≤ 1 shared vertex!
    -- EVERY SINGLE ONE OF THE 36 PAIRS SHARES AT MOST ONE VERTEX!!
    have hVsub : ∀ (f : Fin 6) (i : Fin M), ∀ x ∈ ({u, v} : Finset ℕ), ({u, v} : Finset ℕ) ∈ pFam f i →
        match f with
        | ⟨0, _⟩ => x = X i ∨ x = I_v i ∨ ∃ k, x = intXI i k
        | ⟨1, _⟩ => x = X i ∨ x = O_v i ∨ ∃ k, x = intXO i k
        | ⟨2, _⟩ => x = Y i ∨ x = I_v i ∨ ∃ k, x = intYI i k
        | ⟨3, _⟩ => x = Y i ∨ x = O_v i ∨ ∃ k, x = intYO i k
        | ⟨4, _⟩ => x = I_v i ∨ x = O_v i ∨ ∃ k, x = intB i k
        | ⟨5, _⟩ => x = O_v i ∨ x = I_v (finNext i) ∨ ∃ k, x = intC i k := by
      intro f i x hx he
      fin_cases f
      · exact (hpath_sig i).1 _ he |>.2 x hx
      · exact (hpath_sig i).2.1 _ he |>.2 x hx
      · exact (hpath_sig i).2.2.1 _ he |>.2 x hx
      · exact (hpath_sig i).2.2.2.1 _ he |>.2 x hx
      · exact (hpath_sig i).2.2.2.2.1 _ he |>.2.2 x hx
      · exact (hpath_sig i).2.2.2.2.2 _ he |>.2.2 x hx
    -- Show `u` and `v` would have to be EQUAL by checking that for any `x` satisfying both `f₁, i₁` and `f₂, i₂`,
    -- `x` is uniquely determined!
    have huniq : ∃ c_val : ℕ, ∀ x ∈ ({u, v} : Finset ℕ), x = c_val := by
      have h1 := fun x hx => hVsub f₁ i₁ x hx he1
      have h2 := fun x hx => hVsub f₂ i₂ x hx he2
      have hfinNext_ne : ∀ j : Fin M, finNext j ≠ j := finNext_ne_self (by omega)
      fin_cases f₁ <;> fin_cases f₂
      -- 0 vs 0: both `pXI`, so `i₁ ≠ i₂`, only `X i₁` can match!
      · have hne : i₁ ≠ i₂ := hneq.resolve_left (not_not.mpr rfl)
        refine ⟨X i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_X _ _ _) |
            exact absurd (hI_inj h) hne | exact absurd (freshVtx_inj h).1 (by omega) |
            exact absurd (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).1) hne
      -- 0 vs 1: `pXI` vs `pXO`, only `X i₁`!
      · refine ⟨X i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_X _ _ _) |
            exact absurd (freshVtx_inj h).1 (by omega)
      -- 0 vs 2: `pXI` vs `pYI`, only `I_v i₁`!
      · refine ⟨I_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hXY_disj _ _) |
            exact absurd h.symm (hne_X _ _ _) | exact absurd h (hne_Y _ _ _) |
            exact absurd (freshVtx_inj h).1 (by omega)
      -- 0 vs 3: `pXI` vs `pYO`, empty!
      · refine ⟨0, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | exact absurd h (hXY_disj _ _) |
            exact absurd h.symm (hne_X _ _ _) | exact absurd h (hne_Y _ _ _) |
            exact absurd (freshVtx_inj h).1 (by omega)
      -- 0 vs 4: `pXI` vs `pB`, only `I_v i₁`!
      · refine ⟨I_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hne_X _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 0 vs 5: `pXI` vs `pC`, only `I_v i₁`!
      · refine ⟨I_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hne_X _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 1 vs 0: `pXO` vs `pXI`, only `X i₁`!
      · refine ⟨X i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_X _ _ _) |
            exact absurd (freshVtx_inj h).1 (by omega)
      -- 1 vs 1: both `pXO`, `i₁ ≠ i₂`, only `X i₁`!
      · have hne : i₁ ≠ i₂ := hneq.resolve_left (not_not.mpr rfl)
        refine ⟨X i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_X _ _ _) |
            exact absurd (hO_inj h) hne | exact absurd (freshVtx_inj h).1 (by omega) |
            exact absurd (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).1) hne
      -- 1 vs 2: `pXO` vs `pYI`, empty!
      · refine ⟨0, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | exact absurd h (hXY_disj _ _) |
            exact absurd h.symm (hne_X _ _ _) | exact absurd h (hne_Y _ _ _) |
            exact absurd (freshVtx_inj h).1 (by omega)
      -- 1 vs 3: `pXO` vs `pYO`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hXY_disj _ _) |
            exact absurd h.symm (hne_X _ _ _) | exact absurd h (hne_Y _ _ _) |
            exact absurd (freshVtx_inj h).1 (by omega)
      -- 1 vs 4: `pXO` vs `pB`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hne_X _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 1 vs 5: `pXO` vs `pC`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hne_X _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 2 vs 0: `pYI` vs `pXI`, only `I_v i₁`!
      · refine ⟨I_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hXY_disj _ _) | exact absurd h (hne_X _ _ _) |
            exact absurd h.symm (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 2 vs 1: `pYI` vs `pXO`, empty!
      · refine ⟨0, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | exact absurd h.symm (hXY_disj _ _) | exact absurd h (hne_X _ _ _) |
            exact absurd h.symm (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 2 vs 2: both `pYI`, `i₁ ≠ i₂`, only `Y i₁`!
      · have hne : i₁ ≠ i₂ := hneq.resolve_left (not_not.mpr rfl)
        refine ⟨Y i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_Y _ _ _) |
            exact absurd (hI_inj h) hne | exact absurd (freshVtx_inj h).1 (by omega) |
            exact absurd (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).1) hne
      -- 2 vs 3: `pYI` vs `pYO`, only `Y i₁`!
      · refine ⟨Y i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_Y _ _ _) |
            exact absurd (freshVtx_inj h).1 (by omega)
      -- 2 vs 4: `pYI` vs `pB`, only `I_v i₁`!
      · refine ⟨I_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 2 vs 5: `pYI` vs `pC`, only `I_v i₁`!
      · refine ⟨I_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 3 vs 0: `pYO` vs `pXI`, empty!
      · refine ⟨0, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | exact absurd h.symm (hXY_disj _ _) | exact absurd h (hne_X _ _ _) |
            exact absurd h.symm (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 3 vs 1: `pYO` vs `pXO`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hXY_disj _ _) | exact absurd h (hne_X _ _ _) |
            exact absurd h.symm (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 3 vs 2: `pYO` vs `pYI`, only `Y i₁`!
      · refine ⟨Y i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_Y _ _ _) |
            exact absurd (freshVtx_inj h).1 (by omega)
      -- 3 vs 3: both `pYO`, `i₁ ≠ i₂`, only `Y i₁`!
      · have hne : i₁ ≠ i₂ := hneq.resolve_left (not_not.mpr rfl)
        refine ⟨Y i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_Y _ _ _) |
            exact absurd (hO_inj h) hne | exact absurd (freshVtx_inj h).1 (by omega) |
            exact absurd (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).1) hne
      -- 3 vs 4: `pYO` vs `pB`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 3 vs 5: `pYO` vs `pC`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h.symm (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 4 vs 0: `pB` vs `pXI`, only `I_v i₁`!
      · refine ⟨I_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_X _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 4 vs 1: `pB` vs `pXO`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_X _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 4 vs 2: `pB` vs `pYI`, only `I_v i₁`!
      · refine ⟨I_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 4 vs 3: `pB` vs `pYO`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 4 vs 4: both `pB`, `i₁ ≠ i₂`, empty!
      · have hne : i₁ ≠ i₂ := hneq.resolve_left (not_not.mpr rfl)
        refine ⟨0, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | exact absurd (hI_inj h) hne | exact absurd (hO_inj h) hne |
            exact absurd (freshVtx_inj h).1 (by omega) |
            exact absurd (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).1) hne
      -- 4 vs 5: `pB i₁` vs `pC i₂` — if `i₁ = i₂` only `O_v i₁`, else only `I_v i₁`!
      · by_cases hi : i₁ = i₂
        · refine ⟨O_v i₁, fun x hx => ?_⟩
          have h1x := h1 x hx; have h2x := h2 x hx
          rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
            first | rfl | exact absurd (hI_inj h) (by rw [hi]; exact (hfinNext_ne i₂).symm) |
              exact absurd (freshVtx_inj h).1 (by omega)
        · refine ⟨I_v i₁, fun x hx => ?_⟩
          have h1x := h1 x hx; have h2x := h2 x hx
          rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
            first | rfl | exact absurd (hO_inj h) hi | exact absurd (freshVtx_inj h).1 (by omega)
      -- 5 vs 0: `pC` vs `pXI`, only `I_v (finNext i₁)`!
      · refine ⟨I_v (finNext i₁), fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_X _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 5 vs 1: `pC` vs `pXO`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_X _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 5 vs 2: `pC` vs `pYI`, only `I_v (finNext i₁)`!
      · refine ⟨I_v (finNext i₁), fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 5 vs 3: `pC` vs `pYO`, only `O_v i₁`!
      · refine ⟨O_v i₁, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | rfl | exact absurd h (hne_Y _ _ _) | exact absurd (freshVtx_inj h).1 (by omega)
      -- 5 vs 4: `pC i₁` vs `pB i₂`!
      · by_cases hi : i₁ = i₂
        · refine ⟨O_v i₁, fun x hx => ?_⟩
          have h1x := h1 x hx; have h2x := h2 x hx
          rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
            first | rfl | exact absurd (hI_inj h) (by rw [hi]; exact hfinNext_ne i₂) |
              exact absurd (freshVtx_inj h).1 (by omega)
        · refine ⟨I_v (finNext i₁), fun x hx => ?_⟩
          have h1x := h1 x hx; have h2x := h2 x hx
          rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
            first | rfl | exact absurd (hO_inj h) hi | exact absurd (freshVtx_inj h).1 (by omega)
      -- 5 vs 5: both `pC`, `i₁ ≠ i₂`, empty!
      · have hne : i₁ ≠ i₂ := hneq.resolve_left (not_not.mpr rfl)
        refine ⟨0, fun x hx => ?_⟩
        have h1x := h1 x hx; have h2x := h2 x hx
        rcases h1x with rfl | rfl | ⟨k, rfl⟩ <;> rcases h2x with h | h | ⟨k', h⟩ <;>
          first | exact absurd (hO_inj h) hne |
            exact absurd (finNext_inj (by omega) (hI_inj h)) hne |
            exact absurd (freshVtx_inj h).1 (by omega) |
            exact absurd (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).1) hne
    obtain ⟨c_val, hc_val⟩ := huniq
    have hu_eq : u = c_val := hc_val u (by simp)
    have hv_eq : v = c_val := hc_val v (by simp)
    exact huv (hu_eq.trans hv_eq.symm)
  -- Now construct the two `C_ℓ`-decompositions `B_L` (for `E_T ∪ E_X`) and `B_R` (for `E_T ∪ E_Y`)!
  -- Left decomposition `B_L`:
  --   * `CY i` (3-path cycle at Y position `i`): `Y i --(a)--> I_v i --(b)--> O_v i --(f)--> Y i`
  --   * `CXe i` (3-path + X-edge cycle at `i`): `X i --(f)--> O_v i --(c)--> I_v (finNext i) --(a)--> X (finNext i) --(1)--> X i`
  let CY (i : Fin M) : Finset (Finset ℕ) := pYI i ∪ pB i ∪ pYO i
  let CXe (i : Fin M) : Finset (Finset ℕ) :=
    pXO i ∪ pC i ∪ pXI (finNext i) ∪ {{X (finNext i), X i}}
  let B_L : Finset (Finset (Finset ℕ)) := Finset.univ.image CY ∪ Finset.univ.image CXe
  -- Right decomposition `B_R`:
  --   * `CX i` (3-path cycle at X position `i`): `X i --(f)--> O_v i --(b)--> I_v i --(a)--> X i`
  --     Wait: `pB i` goes `I_v i → O_v i`, so reverse orientation `pB i` = `pathEdgeSet (O_v i) (I_v i)`?
  --     Actually `pXI i` goes `I_v i → X i`, `pXO i` goes `X i → O_v i`, `pB i` goes `I_v i → O_v i`!
  --     Wait: reversing `pB i` uses `intB_rev k = intB i ⟨b - 2 - k, _⟩`, whose edge set is IDENTICAL to `pB i`!
  --     Even better: prove a 10-line helper `pathEdgeSet_rev` (`pathEdgeSet u w j intV = pathEdgeSet w u j (fun k => intV ⟨j - 2 - k.1, _⟩)`)!
  have hpath_rev : ∀ {u w : ℕ} {j : ℕ} (hj : 1 ≤ j) (intV : Fin (j - 1) → ℕ),
      pathEdgeSet u w j intV = pathEdgeSet w u j (fun k => intV ⟨j - 2 - k.1, by omega⟩) := by
    intro u w j hj intV
    have hrev_v : ∀ k : Fin (j + 1),
        pathVerts u w j intV ⟨j - k.1, by omega⟩ =
        pathVerts w u j (fun r => intV ⟨j - 2 - r.1, by omega⟩) k := by
      intro k; unfold pathVerts; dsimp only
      by_cases hk0 : k.1 = 0
      · rw [dite_eq_left hk0, dite_eq_right (by omega), dite_eq_left (by omega)]
      · by_cases hkj : k.1 = j
        · rw [dite_eq_right hk0, dite_eq_left hkj, dite_eq_left (by omega)]
        · rw [dite_eq_right hk0, dite_eq_right hkj, dite_eq_right (by omega), dite_eq_right (by omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
    ext e; simp only [pathEdgeSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨j - 1 - i.1, by omega⟩, ?_⟩
      rw [← hrev_v ⟨j - 1 - i.1, by omega⟩, ← hrev_v ⟨j - 1 - i.1 + 1, by omega⟩, Finset.pair_comm]
      have h1 : (⟨j - (j - 1 - i.1 + 1), by omega⟩ : Fin (j + 1)) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨j - (j - 1 - i.1), by omega⟩ : Fin (j + 1)) = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2]
    · rintro ⟨i, rfl⟩
      refine ⟨⟨j - 1 - i.1, by omega⟩, ?_⟩
      rw [← hrev_v ⟨i.1, by omega⟩, ← hrev_v ⟨i.1 + 1, by omega⟩, Finset.pair_comm]
      have h1 : (⟨j - 1 - i.1 + 1, by omega⟩ : Fin (j + 1)) = ⟨j - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨j - 1 - i.1, by omega⟩ : Fin (j + 1)) = ⟨j - (i.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2]
  let CX (i : Fin M) : Finset (Finset ℕ) := pXO i ∪ pB i ∪ pXI i
  let CYe (i : Fin M) : Finset (Finset ℕ) :=
    pYO i ∪ pC i ∪ pYI (finNext i) ∪ {{Y (finNext i), Y i}}
  let B_R : Finset (Finset (Finset ℕ)) := Finset.univ.image CX ∪ Finset.univ.image CYe
  -- Verify `IsCycle ℓ` for `CY i`, `CXe i`, `CX i`, `CYe i`:
  have hCY_cyc : ∀ i : Fin M, IsCycle ℓ (CY i) := fun i =>
    isCycle_of_three_paths (by omega) ha (by omega) hf habf
      (hne_Y i 0 i.1).symm (hne_Y i 1 i.1).symm (htag_ne (by decide))
      (hint_inj i) (hint_inj i) (hint_inj i)
      (fun _ => ⟨hne_Y i 4 _, htag_ne (by decide), htag_ne (by decide)⟩)
      (fun _ => ⟨hne_Y i 6 _, htag_ne (by decide), htag_ne (by decide)⟩)
      (fun _ => ⟨hne_Y i 5 _, htag_ne (by decide), htag_ne (by decide)⟩)
      (fun _ _ => htag_ne (by decide)) (fun _ _ => htag_ne (by decide)) (fun _ _ => htag_ne (by decide))
  have hCXe_cyc : ∀ i : Fin M, IsCycle ℓ (CXe i) := fun i =>
    isCycle_of_three_paths_plus_edge hℓ hf hc ha hfc1
      (hne_X i 1 i.1).symm (hne_X i 0 _).symm (hTourX.1 i)
      (htag_ne (by decide)) (hne_X (finNext i) 1 i.1) (hne_X (finNext i) 0 _)
      (hint_inj i) (hint_inj i) (hint_inj (finNext i))
      (fun _ => ⟨hne_X i 3 _, htag_ne (by decide), htag_ne (by decide), hne_X (finNext i) 3 _⟩)
      (fun _ => ⟨hne_X i 7 _, htag_ne (by decide), htag_ne (by decide), hne_X (finNext i) 7 _⟩)
      (fun _ => ⟨hne_X i 2 _, htag_ne (by decide), htag_ne (by decide), hne_X (finNext i) 2 _⟩)
      (fun _ _ => htag_ne (by decide)) (fun _ _ => htag_ne (by decide)) (fun _ _ => htag_ne (by decide))
  have hCX_cyc : ∀ i : Fin M, IsCycle ℓ (CX i) := by
    intro i
    have hEq : CX i = pXO i ∪ pathEdgeSet (O_v i) (I_v i) b (fun k => intB i ⟨b - 2 - k.1, by omega⟩) ∪ pXI i := by
      dsimp only [CX]; rw [← hpath_rev (by omega) (intB i)]
    rw [hEq]
    refine isCycle_of_three_paths (by omega) hf (by omega) ha (by omega)
      (hne_X i 1 i.1).symm (hne_X i 0 i.1).symm (htag_ne (by decide))
      (hint_inj i) (fun r₁ r₂ h => by
        have := congrArg Fin.val (hint_inj i h); dsimp at this; exact Fin.ext (by omega)) (hint_inj i)
      (fun _ => ⟨hne_X i 3 _, htag_ne (by decide), htag_ne (by decide)⟩)
      (fun _ => ⟨hne_X i 6 _, htag_ne (by decide), htag_ne (by decide)⟩)
      (fun _ => ⟨hne_X i 2 _, htag_ne (by decide), htag_ne (by decide)⟩)
      (fun _ _ => htag_ne (by decide)) (fun _ _ => htag_ne (by decide)) (fun _ _ => htag_ne (by decide))
  have hCYe_cyc : ∀ i : Fin M, IsCycle ℓ (CYe i) := by
    intro i
    -- Reorder `pYO i` (O_v → Y) reversed to `Y → O_v` and `pYI (finNext i)` (Y → I_v) reversed to `I_v → Y`!
    have hEq : CYe i =
        pathEdgeSet (Y i) (O_v i) f (fun k => intYO i ⟨f - 2 - k.1, by omega⟩) ∪
        pC i ∪
        pathEdgeSet (I_v (finNext i)) (Y (finNext i)) a (fun k => intYI (finNext i) ⟨a - 2 - k.1, by omega⟩) ∪
        {{Y (finNext i), Y i}} := by
      dsimp only [CYe]; rw [← hpath_rev hf (intYO i), ← hpath_rev ha (intYI (finNext i))]
    rw [hEq]
    refine isCycle_of_three_paths_plus_edge hℓ hf hc ha hfc1
      (hne_Y i 1 i.1).symm (hne_Y i 0 _).symm (hTourY.1 i)
      (htag_ne (by decide)) (hne_Y (finNext i) 1 i.1) (hne_Y (finNext i) 0 _)
      (fun r₁ r₂ h => by have := congrArg Fin.val (hint_inj i h); dsimp at this; exact Fin.ext (by omega))
      (hint_inj i)
      (fun r₁ r₂ h => by have := congrArg Fin.val (hint_inj (finNext i) h); dsimp at this; exact Fin.ext (by omega))
      (fun _ => ⟨hne_Y i 5 _, htag_ne (by decide), htag_ne (by decide), hne_Y (finNext i) 5 _⟩)
      (fun _ => ⟨hne_Y i 7 _, htag_ne (by decide), htag_ne (by decide), hne_Y (finNext i) 7 _⟩)
      (fun _ => ⟨hne_Y i 4 _, htag_ne (by decide), htag_ne (by decide), hne_Y (finNext i) 4 _⟩)
      (fun _ _ => htag_ne (by decide)) (fun _ _ => htag_ne (by decide)) (fun _ _ => htag_ne (by decide))
  have hpfam_unique : ∀ (f₁ f₂ : Fin 6) (i j : Fin M) (e : Finset ℕ),
      e ∈ pFam f₁ i → e ∈ pFam f₂ j → f₁ = f₂ ∧ i = j := by
    intro f₁ f₂ i j e h1 h2
    by_contra hne
    have hor : f₁ ≠ f₂ ∨ i ≠ j := by tauto
    exact Finset.disjoint_left.mp (hpfam_disj f₁ f₂ i j hor) h1 h2
  -- Verify `IsCycleDecomp ℓ (E_T ∪ E_X) B_L`:
  have hBL_decomp : IsCycleDecomp ℓ (E_T ∪ E_X) B_L := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_union.mp hC with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; exact hCY_cyc i
      · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩; exact hCXe_cyc i
    · ext e
      simp only [B_L, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, id_eq, E_T, E_i, CY, CXe]
      constructor
      · rintro ⟨C, ⟨i, rfl⟩ | ⟨i, rfl⟩, heC⟩
        · simp only [Finset.mem_union] at heC
          left; refine ⟨i, ?_⟩; rcases heC with (h | h) | h <;> simp [h]
        · simp only [Finset.mem_union, Finset.mem_singleton] at heC
          rcases heC with ((h | h) | h) | rfl
          · left; exact ⟨i, by simp [h]⟩
          · left; exact ⟨i, by simp [h]⟩
          · left; exact ⟨finNext i, by simp [h]⟩
          · right; rw [← hTourX.2.2]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Finset.pair_comm _ _⟩
      · rintro (⟨i, he⟩ | heX)
        · rcases he with (((((h | h) | h) | h) | h) | h)
          · refine ⟨CXe (finPrev i), Or.inr ⟨finPrev i, rfl⟩, ?_⟩
            dsimp only [CXe]
            rw [finNext_finPrev (by omega)]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact ⟨CXe i, Or.inr ⟨i, rfl⟩, by simp [CXe, h]⟩
          · exact ⟨CY i, Or.inl ⟨i, rfl⟩, by simp [CY, h]⟩
          · exact ⟨CY i, Or.inl ⟨i, rfl⟩, by simp [CY, h]⟩
          · exact ⟨CY i, Or.inl ⟨i, rfl⟩, by simp [CY, h]⟩
          · exact ⟨CXe i, Or.inr ⟨i, rfl⟩, by simp [CXe, h]⟩
        · rw [← hTourX.2.2] at heX
          rcases Finset.mem_image.mp heX with ⟨i, _, rfl⟩
          exact ⟨CXe i, Or.inr ⟨i, rfl⟩, by simp [CXe, Finset.pair_comm]⟩
    · intro C₁ h1 C₂ h2 hne_C
      have hX_not_p : ∀ (f : Fin 6) (i j : Fin M) (e : Finset ℕ),
          e ∈ pFam f i → e = {X (finNext j), X j} → False := by
        intro f i j e h1e h2e
        have heT : e ∈ E_T := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          fin_cases f <;> simp [pFam, E_i, h1e]⟩
        have heX : e ∈ E_X := by
          rw [h2e, Finset.pair_comm, ← hTourX.2.2]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hET_disj_EX heT heX
      rcases Finset.mem_union.mp h1 with h1a | h1b <;>
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · rcases Finset.mem_image.mp h1a with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2a with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => hne_C (h ▸ rfl)
        rw [Finset.disjoint_left]; intro e he1 he2
        simp only [CY, Finset.mem_union] at he1 he2
        have hp1 : ∃ f : Fin 6, e ∈ pFam f i := by
          rcases he1 with (h | h) | h; exact ⟨2, h⟩; exact ⟨4, h⟩; exact ⟨3, h⟩
        have hp2 : ∃ f : Fin 6, e ∈ pFam f j := by
          rcases he2 with (h | h) | h; exact ⟨2, h⟩; exact ⟨4, h⟩; exact ⟨3, h⟩
        rcases hp1 with ⟨f1, hf1⟩; rcases hp2 with ⟨f2, hf2⟩
        exact hij (hpfam_unique f1 f2 i j e hf1 hf2).2
      · rcases Finset.mem_image.mp h1a with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2b with ⟨j, _, rfl⟩
        rw [Finset.disjoint_left]; intro e he1 he2
        simp only [CY, CXe, Finset.mem_union, Finset.mem_singleton] at he1 he2
        have hp1 : ∃ f : Fin 6, (f = 2 ∨ f = 3 ∨ f = 4) ∧ e ∈ pFam f i := by
          rcases he1 with (h | h) | h
          · exact ⟨2, Or.inl rfl, h⟩
          · exact ⟨4, Or.inr (Or.inr rfl), h⟩
          · exact ⟨3, Or.inr (Or.inl rfl), h⟩
        rcases hp1 with ⟨f1, hf1c, hf1⟩
        rcases he2 with ((h | h) | h) | rfl
        · have := (hpfam_unique f1 1 i j e hf1 h).1; rcases hf1c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := (hpfam_unique f1 5 i j e hf1 h).1; rcases hf1c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := (hpfam_unique f1 0 i (finNext j) e hf1 h).1; rcases hf1c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · exact hX_not_p f1 i j _ hf1 rfl
      · rcases Finset.mem_image.mp h1b with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2a with ⟨j, _, rfl⟩
        rw [Finset.disjoint_left]; intro e he1 he2
        simp only [CY, CXe, Finset.mem_union, Finset.mem_singleton] at he1 he2
        have hp2 : ∃ f : Fin 6, (f = 2 ∨ f = 3 ∨ f = 4) ∧ e ∈ pFam f j := by
          rcases he2 with (h | h) | h
          · exact ⟨2, Or.inl rfl, h⟩
          · exact ⟨4, Or.inr (Or.inr rfl), h⟩
          · exact ⟨3, Or.inr (Or.inl rfl), h⟩
        rcases hp2 with ⟨f2, hf2c, hf2⟩
        rcases he1 with ((h | h) | h) | rfl
        · have := (hpfam_unique 1 f2 i j e h hf2).1; rcases hf2c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := (hpfam_unique 5 f2 i j e h hf2).1; rcases hf2c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := (hpfam_unique 0 f2 (finNext i) j e h hf2).1; rcases hf2c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · exact hX_not_p f2 j i _ hf2 rfl
      · rcases Finset.mem_image.mp h1b with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2b with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => hne_C (h ▸ rfl)
        have hnij : finNext i ≠ finNext j := fun h => hij (finNext_inj (by omega) h)
        rw [Finset.disjoint_left]; intro e he1 he2
        simp only [CXe, Finset.mem_union, Finset.mem_singleton] at he1 he2
        have hcls : ∀ (k : Fin M), (((e ∈ pXO k ∨ e ∈ pC k) ∨ e ∈ pXI (finNext k)) ∨ e = {X (finNext k), X k}) →
            (∃ f : Fin 6, ∃ idx : Fin M, ((f = 1 ∧ idx = k) ∨ (f = 5 ∧ idx = k) ∨ (f = 0 ∧ idx = finNext k)) ∧ e ∈ pFam f idx) ∨
            e = {X (finNext k), X k} := by
          intro k hk
          rcases hk with ((h | h) | h) | rfl
          · exact Or.inl ⟨1, k, Or.inl ⟨rfl, rfl⟩, h⟩
          · exact Or.inl ⟨5, k, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
          · exact Or.inl ⟨0, finNext k, Or.inr (Or.inr ⟨rfl, rfl⟩), h⟩
          · exact Or.inr rfl
        rcases hcls i he1 with ⟨f1, k1, hk1, hf1⟩ | rfl
        · rcases hcls j he2 with ⟨f2, k2, hk2, hf2⟩ | rfl
          · obtain ⟨rfl, rfl⟩ := hpfam_unique f1 f2 k1 k2 e hf1 hf2
            rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hk2 with ⟨hfa, hka⟩ | ⟨hfa, hka⟩ | ⟨hfa, hka⟩
            · exact hij hka
            · exact absurd hfa (by decide)
            · exact absurd hfa (by decide)
            · exact absurd hfa (by decide)
            · exact hij hka
            · exact absurd hfa (by decide)
            · exact absurd hfa (by decide)
            · exact absurd hfa (by decide)
            · exact hnij hka
          · exact hX_not_p f1 k1 j _ hf1 rfl
        · rcases hcls j he2 with ⟨f2, k2, _, hf2⟩ | hEq
          · exact hX_not_p f2 k2 i _ hf2 rfl
          · rw [Finset.pair_comm (X (finNext i)), Finset.pair_comm (X (finNext j))] at hEq
            exact hij (hTourX.2.1 hEq)
  -- Verify `IsCycleDecomp ℓ (E_T ∪ E_Y) B_R`:
  have hBR_decomp : IsCycleDecomp ℓ (E_T ∪ E_Y) B_R := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_union.mp hC with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩; exact hCX_cyc i
      · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩; exact hCYe_cyc i
    · ext e
      simp only [B_R, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, id_eq, E_T, E_i, CX, CYe]
      constructor
      · rintro ⟨C, ⟨i, rfl⟩ | ⟨i, rfl⟩, heC⟩
        · simp only [Finset.mem_union] at heC
          left; refine ⟨i, ?_⟩; rcases heC with (h | h) | h <;> simp [h]
        · simp only [Finset.mem_union, Finset.mem_singleton] at heC
          rcases heC with ((h | h) | h) | rfl
          · left; exact ⟨i, by simp [h]⟩
          · left; exact ⟨i, by simp [h]⟩
          · left; exact ⟨finNext i, by simp [h]⟩
          · right; rw [← hTourY.2.2]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Finset.pair_comm _ _⟩
      · rintro (⟨i, he⟩ | heY)
        · rcases he with (((((h | h) | h) | h) | h) | h)
          · exact ⟨CX i, Or.inl ⟨i, rfl⟩, by simp [CX, h]⟩
          · exact ⟨CX i, Or.inl ⟨i, rfl⟩, by simp [CX, h]⟩
          · refine ⟨CYe (finPrev i), Or.inr ⟨finPrev i, rfl⟩, ?_⟩
            dsimp only [CYe]
            rw [finNext_finPrev (by omega)]
            exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
          · exact ⟨CYe i, Or.inr ⟨i, rfl⟩, by simp [CYe, h]⟩
          · exact ⟨CX i, Or.inl ⟨i, rfl⟩, by simp [CX, h]⟩
          · exact ⟨CYe i, Or.inr ⟨i, rfl⟩, by simp [CYe, h]⟩
        · rw [← hTourY.2.2] at heY
          rcases Finset.mem_image.mp heY with ⟨i, _, rfl⟩
          exact ⟨CYe i, Or.inr ⟨i, rfl⟩, by simp [CYe, Finset.pair_comm]⟩
    · intro C₁ h1 C₂ h2 hne_C
      have hY_not_p : ∀ (f : Fin 6) (i j : Fin M) (e : Finset ℕ),
          e ∈ pFam f i → e = {Y (finNext j), Y j} → False := by
        intro f i j e h1e h2e
        have heT : e ∈ E_T := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          fin_cases f <;> simp [pFam, E_i, h1e]⟩
        have heY : e ∈ E_Y := by
          rw [h2e, Finset.pair_comm, ← hTourY.2.2]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hET_disj_EY heT heY
      rcases Finset.mem_union.mp h1 with h1a | h1b <;>
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · rcases Finset.mem_image.mp h1a with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2a with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => hne_C (h ▸ rfl)
        rw [Finset.disjoint_left]; intro e he1 he2
        simp only [CX, Finset.mem_union] at he1 he2
        have hp1 : ∃ f : Fin 6, e ∈ pFam f i := by
          rcases he1 with (h | h) | h; exact ⟨1, h⟩; exact ⟨4, h⟩; exact ⟨0, h⟩
        have hp2 : ∃ f : Fin 6, e ∈ pFam f j := by
          rcases he2 with (h | h) | h; exact ⟨1, h⟩; exact ⟨4, h⟩; exact ⟨0, h⟩
        rcases hp1 with ⟨f1, hf1⟩; rcases hp2 with ⟨f2, hf2⟩
        exact hij (hpfam_unique f1 f2 i j e hf1 hf2).2
      · rcases Finset.mem_image.mp h1a with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2b with ⟨j, _, rfl⟩
        rw [Finset.disjoint_left]; intro e he1 he2
        simp only [CX, CYe, Finset.mem_union, Finset.mem_singleton] at he1 he2
        have hp1 : ∃ f : Fin 6, (f = 0 ∨ f = 1 ∨ f = 4) ∧ e ∈ pFam f i := by
          rcases he1 with (h | h) | h
          · exact ⟨1, Or.inr (Or.inl rfl), h⟩
          · exact ⟨4, Or.inr (Or.inr rfl), h⟩
          · exact ⟨0, Or.inl rfl, h⟩
        rcases hp1 with ⟨f1, hf1c, hf1⟩
        rcases he2 with ((h | h) | h) | rfl
        · have := (hpfam_unique f1 3 i j e hf1 h).1; rcases hf1c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := (hpfam_unique f1 5 i j e hf1 h).1; rcases hf1c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := (hpfam_unique f1 2 i (finNext j) e hf1 h).1; rcases hf1c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · exact hY_not_p f1 i j _ hf1 rfl
      · rcases Finset.mem_image.mp h1b with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2a with ⟨j, _, rfl⟩
        rw [Finset.disjoint_left]; intro e he1 he2
        simp only [CX, CYe, Finset.mem_union, Finset.mem_singleton] at he1 he2
        have hp2 : ∃ f : Fin 6, (f = 0 ∨ f = 1 ∨ f = 4) ∧ e ∈ pFam f j := by
          rcases he2 with (h | h) | h
          · exact ⟨1, Or.inr (Or.inl rfl), h⟩
          · exact ⟨4, Or.inr (Or.inr rfl), h⟩
          · exact ⟨0, Or.inl rfl, h⟩
        rcases hp2 with ⟨f2, hf2c, hf2⟩
        rcases he1 with ((h | h) | h) | rfl
        · have := (hpfam_unique 3 f2 i j e h hf2).1; rcases hf2c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := (hpfam_unique 5 f2 i j e h hf2).1; rcases hf2c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · have := (hpfam_unique 2 f2 (finNext i) j e h hf2).1; rcases hf2c with rfl | rfl | rfl <;> exact absurd this (by decide)
        · exact hY_not_p f2 j i _ hf2 rfl
      · rcases Finset.mem_image.mp h1b with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h2b with ⟨j, _, rfl⟩
        have hij : i ≠ j := fun h => hne_C (h ▸ rfl)
        have hnij : finNext i ≠ finNext j := fun h => hij (finNext_inj (by omega) h)
        rw [Finset.disjoint_left]; intro e he1 he2
        simp only [CYe, Finset.mem_union, Finset.mem_singleton] at he1 he2
        have hcls : ∀ (k : Fin M), (((e ∈ pYO k ∨ e ∈ pC k) ∨ e ∈ pYI (finNext k)) ∨ e = {Y (finNext k), Y k}) →
            (∃ f : Fin 6, ∃ idx : Fin M, ((f = 3 ∧ idx = k) ∨ (f = 5 ∧ idx = k) ∨ (f = 2 ∧ idx = finNext k)) ∧ e ∈ pFam f idx) ∨
            e = {Y (finNext k), Y k} := by
          intro k hk
          rcases hk with ((h | h) | h) | rfl
          · exact Or.inl ⟨3, k, Or.inl ⟨rfl, rfl⟩, h⟩
          · exact Or.inl ⟨5, k, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
          · exact Or.inl ⟨2, finNext k, Or.inr (Or.inr ⟨rfl, rfl⟩), h⟩
          · exact Or.inr rfl
        rcases hcls i he1 with ⟨f1, k1, hk1, hf1⟩ | rfl
        · rcases hcls j he2 with ⟨f2, k2, hk2, hf2⟩ | rfl
          · obtain ⟨rfl, rfl⟩ := hpfam_unique f1 f2 k1 k2 e hf1 hf2
            rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hk2 with ⟨hfa, hka⟩ | ⟨hfa, hka⟩ | ⟨hfa, hka⟩
            · exact hij hka
            · exact absurd hfa (by decide)
            · exact absurd hfa (by decide)
            · exact absurd hfa (by decide)
            · exact hij hka
            · exact absurd hfa (by decide)
            · exact absurd hfa (by decide)
            · exact absurd hfa (by decide)
            · exact hnij hka
          · exact hY_not_p f1 k1 j _ hf1 rfl
        · rcases hcls j he2 with ⟨f2, k2, _, hf2⟩ | hEq
          · exact hY_not_p f2 k2 i _ hf2 rfl
          · rw [Finset.pair_comm (Y (finNext i)), Finset.pair_comm (Y (finNext j))] at hEq
            exact hij (hTourY.2.1 hEq)
  -- **Master 4-Residue Potential Inequality for ANY `H_T_sub ⊆ E_T`!**
  -- **Master Slack-Tracking 4-Residue Potential Inequality for ANY `H ⊆ E_T` and `vertsOf H ⊆ W`!**
  -- Parameterized by transfer weights `tX, tY ∈ {0, 2}`:
  --   * Standalone (`tX = 0, tY = 0`): hub budget `2ℓ + 2`, X/Y receive `0`.
  --   * Forward (`tX = 0, tY = 2`): hub budget `2ℓ`, each `Y i` receives `4` (2 from `I_i`, 2 from `O_i`).
  --   * Reverse (`tX = 2, tY = 0`): hub budget `2ℓ`, each `X i` receives `4` (2 from `I_i`, 2 from `O_i`).
  have hmaster_pot : ∀ (H : Finset (Finset ℕ)) (hH : H ⊆ E_T) (W : Finset ℕ) (hW : vertsOf H ⊆ W)
      (tX tY : ℤ), (tX = 0 ∨ tX = 2) → (tY = 0 ∨ tY = 2) →
      let A : ℤ := (ℓ : ℤ) - 2 * (a : ℤ); let F : ℤ := (ℓ : ℤ) - 2 * (f : ℤ)
      let C : ℤ := (ℓ : ℤ) - 2 * (c : ℤ)
      let cI : ℤ := if ℓ % 4 = 1 then 0 else C; let cO : ℤ := if ℓ % 4 = 1 then 2 * C else C
      2 * (((ℓ : ℤ) - 2) * (H.card : ℤ) - (ℓ : ℤ) * ((W ∩ V_T).card : ℤ)) +
        ∑ i : Fin M,
          ((if I_v i ∈ W ∧ H ∩ pXI i = ∅ then 2 * A - tX else 0) +
           (if O_v i ∈ W ∧ H ∩ pXO i = ∅ then 2 * F - tX else 0) +
           (if I_v i ∈ W ∧ H ∩ pYI i = ∅ then 2 * A - tY else 0) +
           (if O_v i ∈ W ∧ H ∩ pYO i = ∅ then 2 * F - tY else 0) +
           (if X i ∈ W ∧ H ∩ pXI i = ∅ then tX else 0) +
           (if X i ∈ W ∧ H ∩ pXO i = ∅ then tX else 0) +
           (if Y i ∈ W ∧ H ∩ pYI i = ∅ then tY else 0) +
           (if Y i ∈ W ∧ H ∩ pYO i = ∅ then tY else 0) +
           (if O_v i ∈ W ∧ H ∩ pC i = ∅ then cO else 0) +
           (if I_v (finNext i) ∈ W ∧ H ∩ pC i = ∅ then cI else 0)) ≤
        (2 - tX - tY) * ((W ∩ H_T).card : ℤ) +
        (2 * tX) * ∑ i : Fin M, (if X i ∈ W then (1 : ℤ) else 0) +
        (2 * tY) * ∑ i : Fin M, (if Y i ∈ W then (1 : ℤ) else 0) := by
    intro H hH W hW tX tY htX htY
    let A : ℤ := (ℓ : ℤ) - 2 * (a : ℤ)
    let F : ℤ := (ℓ : ℤ) - 2 * (f : ℤ)
    let B : ℤ := (ℓ : ℤ) - 2 * (b : ℤ)
    let C : ℤ := (ℓ : ℤ) - 2 * (c : ℤ)
    let bI : ℤ := if ℓ % 4 = 1 then 0 else B
    let bO : ℤ := if ℓ % 4 = 1 then 2 * B else B
    let cI : ℤ := if ℓ % 4 = 1 then 0 else C
    let cO : ℤ := if ℓ % 4 = 1 then 2 * C else C
    have hA_ge : 1 ≤ A := by omega
    have hF_ge : 1 ≤ F := by omega
    have hB_nn : 0 ≤ B := by omega
    have hC_nn : 0 ≤ C := by omega
    have hbI_nn : 0 ≤ bI := by dsimp [bI]; split_ifs <;> omega
    have hbO_nn : 0 ≤ bO := by dsimp [bO]; split_ifs <;> omega
    have hcI_nn : 0 ≤ cI := by dsimp [cI]; split_ifs <;> omega
    have hcO_nn : 0 ≤ cO := by dsimp [cO]; split_ifs <;> omega
    have hb_sum : 2 * B = bI + bO := by dsimp [bI, bO]; split_ifs <;> omega
    have hc_sum : 2 * C = cO + cI := by dsimp [cI, cO]; split_ifs <;> omega
    have hI_tot : 2 * A + 2 * A + bI + cI = 2 * (ℓ : ℤ) + 2 := by dsimp [A, B, C, bI, cI, a, f, b, c]; split_ifs <;> omega
    have hO_tot : 2 * F + 2 * F + bO + cO = 2 * (ℓ : ℤ) + 2 := by dsimp [F, B, C, bO, cO, a, f, b, c]; split_ifs <;> omega
    -- Partition `H` into the `6 * M` disjoint path sets `H ∩ pFam f i`:
    have hH_card : H.card = ∑ i : Fin M,
        ((H ∩ pXI i).card + (H ∩ pXO i).card + (H ∩ pYI i).card +
         (H ∩ pYO i).card + (H ∩ pB i).card + (H ∩ pC i).card) := by
      have hEq : H = Finset.univ.biUnion (fun i : Fin M => H ∩ E_i i) := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro heH; rcases Finset.mem_biUnion.mp (hH heH) with ⟨i, _, hi⟩; exact ⟨i, heH, hi⟩
        · rintro ⟨_, heH, _⟩; exact heH
      conv_lhs => rw [hEq]
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro i _
        simp only [E_i, Finset.inter_union_distrib_left]
        have hdu : ∀ (f₁ f₂ : Fin 6), f₁ ≠ f₂ → Disjoint (H ∩ pFam f₁ i) (H ∩ pFam f₂ i) := fun f₁ f₂ hfne =>
          (hpfam_disj f₁ f₂ i i (Or.inl hfne)).mono Finset.inter_subset_right Finset.inter_subset_right
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdu 0 5 (by decide), hdu 1 5 (by decide)⟩,
               hdu 2 5 (by decide)⟩, hdu 3 5 (by decide)⟩, hdu 4 5 (by decide)⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr ⟨hdu 0 4 (by decide), hdu 1 4 (by decide)⟩,
               hdu 2 4 (by decide)⟩, hdu 3 4 (by decide)⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
              ⟨hdu 0 3 (by decide), hdu 1 3 (by decide)⟩, hdu 2 3 (by decide)⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdu 0 2 (by decide), hdu 1 2 (by decide)⟩),
            Finset.card_union_of_disjoint (hdu 0 1 (by decide))]
      · intro i _ j _ hij
        refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
        rw [Finset.disjoint_left]; intro e he1 he2
        have hclsE : ∀ (k : Fin M), e ∈ E_i k → ∃ f : Fin 6, e ∈ pFam f k := by
          intro k hk; simp only [E_i, Finset.mem_union] at hk
          rcases hk with (((((h | h) | h) | h) | h) | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
          · exact ⟨4, h⟩
          · exact ⟨5, h⟩
        obtain ⟨f1, hf1⟩ := hclsE i he1
        obtain ⟨f2, hf2⟩ := hclsE j he2
        exact hij (hpfam_unique f1 f2 i j e hf1 hf2).2
    -- Partition `vertsOf H ∩ V_T` and `vertsOf H ∩ H_T` over `i : Fin M`!
    have hdisj_Vi : ∀ i j : Fin M, i ≠ j → Disjoint (V_i i) (V_i j) := by
      intro i j hij; rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [V_i, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hx1 hx2
      rcases hx1 with ((((((rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩ <;>
      rcases hx2 with ((((((h | h) | ⟨k', h⟩) | ⟨k', h⟩) | ⟨k', h⟩) | ⟨k', h⟩) | ⟨k', h⟩) | ⟨k', h⟩ <;>
      first | exact hij (hI_inj h) | exact hij (hO_inj h) |
        exact absurd (freshVtx_inj h).1 (by omega) |
        exact hij (Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h).2).1).symm
    have hVT_card_H : (W ∩ V_T).card = ∑ i : Fin M,
        ((if I_v i ∈ W then 1 else 0) + (if O_v i ∈ W then 1 else 0) +
         (W ∩ Finset.univ.image (intXI i)).card +
         (W ∩ Finset.univ.image (intXO i)).card +
         (W ∩ Finset.univ.image (intYI i)).card +
         (W ∩ Finset.univ.image (intYO i)).card +
         (W ∩ Finset.univ.image (intB i)).card +
         (W ∩ Finset.univ.image (intC i)).card) := by
      have hEq : W ∩ V_T = Finset.univ.biUnion (fun i : Fin M => W ∩ V_i i) := by
        ext x; simp [V_T, Finset.mem_inter, Finset.mem_biUnion]
      rw [hEq, Finset.card_biUnion (fun i _ j _ hij =>
        (hdisj_Vi i j hij).mono Finset.inter_subset_right Finset.inter_subset_right)]
      apply Finset.sum_congr rfl; intro i _
      have hdt : ∀ (s₁ s₂ : Finset ℕ) (r₁ r₂ : ℕ), r₁ ≠ r₂ →
          (∀ x ∈ s₁, ∃ idx, x = freshVtx base (tag0 + r₁) idx) →
          (∀ x ∈ s₂, ∃ idx, x = freshVtx base (tag0 + r₂) idx) → Disjoint s₁ s₂ := by
        intro s₁ s₂ r₁ r₂ hr hs1 hs2; rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨i1, h1'⟩ := hs1 x h1; obtain ⟨i2, h2'⟩ := hs2 x h2
        exact htag_ne hr (h1'.symm.trans h2')
      have htag_s : ∀ (r : ℕ) {m : ℕ} (fn : Fin m → ℕ),
          (∀ k, ∃ idx, fn k = freshVtx base (tag0 + r) idx) →
          ∀ x ∈ Finset.univ.image fn, ∃ idx, x = freshVtx base (tag0 + r) idx := by
        intro r m fn hfn x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hfn k
      let bkt (r : Fin 8) : Finset ℕ :=
        match r with
        | ⟨0, _⟩ => {I_v i}
        | ⟨1, _⟩ => {O_v i}
        | ⟨2, _⟩ => Finset.univ.image (intXI i)
        | ⟨3, _⟩ => Finset.univ.image (intXO i)
        | ⟨4, _⟩ => Finset.univ.image (intYI i)
        | ⟨5, _⟩ => Finset.univ.image (intYO i)
        | ⟨6, _⟩ => Finset.univ.image (intB i)
        | ⟨7, _⟩ => Finset.univ.image (intC i)
      have hbkt_tag : ∀ (r : Fin 8), ∀ x ∈ bkt r, ∃ idx, x = freshVtx base (tag0 + r.1) idx := by
        intro r x hx
        fin_cases r
        · exact ⟨i.1, by simpa [bkt, I_v] using hx⟩
        · exact ⟨i.1, by simpa [bkt, O_v] using hx⟩
        · exact htag_s 2 (intXI i) (fun k => ⟨_, rfl⟩) x hx
        · exact htag_s 3 (intXO i) (fun k => ⟨_, rfl⟩) x hx
        · exact htag_s 4 (intYI i) (fun k => ⟨_, rfl⟩) x hx
        · exact htag_s 5 (intYO i) (fun k => ⟨_, rfl⟩) x hx
        · exact htag_s 6 (intB i) (fun k => ⟨_, rfl⟩) x hx
        · exact htag_s 7 (intC i) (fun k => ⟨_, rfl⟩) x hx
      have hVi_eq : W ∩ V_i i = Finset.univ.biUnion (fun r : Fin 8 => W ∩ bkt r) := by
        ext x; simp only [V_i, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxH, h⟩
          rcases h with ((((((rfl | rfl) | h) | h) | h) | h) | h) | h
          · exact ⟨⟨0, by decide⟩, hxH, by simp [bkt]⟩
          · exact ⟨⟨1, by decide⟩, hxH, by simp [bkt]⟩
          · exact ⟨⟨2, by decide⟩, hxH, h⟩
          · exact ⟨⟨3, by decide⟩, hxH, h⟩
          · exact ⟨⟨4, by decide⟩, hxH, h⟩
          · exact ⟨⟨5, by decide⟩, hxH, h⟩
          · exact ⟨⟨6, by decide⟩, hxH, h⟩
          · exact ⟨⟨7, by decide⟩, hxH, h⟩
        · rintro ⟨r, hxH, hxr⟩
          refine ⟨hxH, ?_⟩
          fin_cases r <;> simp only [bkt, Finset.mem_singleton] at hxr <;> simp [hxr]
      rw [hVi_eq, Finset.card_biUnion (fun r₁ _ r₂ _ hne =>
        (hdt (bkt r₁) (bkt r₂) r₁.1 r₂.1 (fun h => hne (Fin.ext h)) (hbkt_tag r₁) (hbkt_tag r₂)).mono
          Finset.inter_subset_right Finset.inter_subset_right)]
      rw [Fin.sum_univ_eight]
      have hsing : ∀ z : ℕ, (W ∩ {z}).card = if z ∈ W then 1 else 0 := fun z => by
        split_ifs with h
        · rw [show W ∩ {z} = {z} by ext x; simp [h]]; simp
        · rw [show W ∩ {z} = ∅ by ext x; simp; rintro hx rfl; exact h hx]; simp
      simp only [bkt, hsing]
    have hHT_card_H : (W ∩ H_T).card =
        ∑ i : Fin M, ((if I_v i ∈ W then 1 else 0) + (if O_v i ∈ W then 1 else 0)) := by
      have hEq : W ∩ H_T =
          Finset.univ.biUnion (fun i : Fin M => (W ∩ {I_v i}) ∪ (W ∩ {O_v i})) := by
        ext x
        simp only [H_T, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
          Finset.mem_singleton, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxW, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
          · exact ⟨i, Or.inl ⟨hxW, rfl⟩⟩
          · exact ⟨i, Or.inr ⟨hxW, rfl⟩⟩
        · rintro ⟨i, ⟨hxW, rfl⟩ | ⟨hxW, rfl⟩⟩
          · exact ⟨hxW, Or.inl ⟨i, rfl⟩⟩
          · exact ⟨hxW, Or.inr ⟨i, rfl⟩⟩
      rw [hEq, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro i _
        have hd : Disjoint (W ∩ {I_v i}) (W ∩ {O_v i}) :=
          (Finset.disjoint_singleton.mpr (htag_ne (by decide))).mono
            Finset.inter_subset_right Finset.inter_subset_right
        rw [Finset.card_union_of_disjoint hd]
        have hsing : ∀ z : ℕ, (W ∩ {z}).card = if z ∈ W then 1 else 0 := fun z => by
          split_ifs with h
          · rw [show W ∩ {z} = {z} by ext x; simp [h]]; simp
          · rw [show W ∩ {z} = ∅ by ext x; simp; rintro hx rfl; exact h hx]; simp
        rw [hsing, hsing]
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hx2 with ⟨_, h⟩ | ⟨_, h⟩
        · exact hij (hI_inj h)
        · exact htag_ne (by decide) h
        · exact htag_ne (by decide) h
        · exact hij (hO_inj h)
    -- Apply `pathEdgeSet_excess_le` to each of the 6 paths at each `i : Fin M`, tracking slack!
    have hi_bound : ∀ i : Fin M,
        2 * (((ℓ : ℤ) - 2) * (((H ∩ pXI i).card + (H ∩ pXO i).card + (H ∩ pYI i).card +
              (H ∩ pYO i).card + (H ∩ pB i).card + (H ∩ pC i).card : ℕ) : ℤ) -
            (ℓ : ℤ) * (((W ∩ Finset.univ.image (intXI i)).card +
              (W ∩ Finset.univ.image (intXO i)).card +
              (W ∩ Finset.univ.image (intYI i)).card +
              (W ∩ Finset.univ.image (intYO i)).card +
              (W ∩ Finset.univ.image (intB i)).card +
              (W ∩ Finset.univ.image (intC i)).card : ℕ) : ℤ)) +
        ((if I_v i ∈ W ∧ H ∩ pXI i = ∅ then 2 * A - tX else 0) +
         (if O_v i ∈ W ∧ H ∩ pXO i = ∅ then 2 * F - tX else 0) +
         (if I_v i ∈ W ∧ H ∩ pYI i = ∅ then 2 * A - tY else 0) +
         (if O_v i ∈ W ∧ H ∩ pYO i = ∅ then 2 * F - tY else 0) +
         (if X i ∈ W ∧ H ∩ pXI i = ∅ then tX else 0) +
         (if X i ∈ W ∧ H ∩ pXO i = ∅ then tX else 0) +
         (if Y i ∈ W ∧ H ∩ pYI i = ∅ then tY else 0) +
         (if Y i ∈ W ∧ H ∩ pYO i = ∅ then tY else 0) +
         (if O_v i ∈ W ∧ H ∩ pC i = ∅ then cO else 0) +
         (if I_v (finNext i) ∈ W ∧ H ∩ pC i = ∅ then cI else 0)) ≤
        (if I_v i ∈ W then 2 * A - tX + (2 * A - tY) + bI else 0) +
        (if O_v i ∈ W then 2 * F - tX + (2 * F - tY) + bO + cO else 0) +
        (if I_v (finNext i) ∈ W then cI else 0) +
        (2 * tX) * (if X i ∈ W then (1 : ℤ) else 0) +
        (2 * tY) * (if Y i ∈ W then (1 : ℤ) else 0) := by
      intro i
      have hsub_v : ∀ P : Finset (Finset ℕ), vertsOf (H ∩ P) ⊆ W := fun P =>
        (vertsOf_subset_of_subset Finset.inter_subset_left).trans hW
      have h2ℓ_nn : (0 : ℤ) ≤ 2 * (ℓ : ℤ) := by omega
      have hmono_int : ∀ {m : ℕ} (P : Finset (Finset ℕ)) (fn : Fin m → ℕ),
          2 * (ℓ : ℤ) * ((vertsOf (H ∩ P) ∩ Finset.univ.image fn).card : ℤ) ≤
          2 * (ℓ : ℤ) * ((W ∩ Finset.univ.image fn).card : ℤ) := fun P fn =>
        mul_le_mul_of_nonneg_left
          (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right (hsub_v P))) h2ℓ_nn
      have hmono_if : ∀ (P : Finset (Finset ℕ)) (z : ℕ) (w : ℤ), 0 ≤ w →
          (if z ∈ vertsOf (H ∩ P) then w else 0) ≤ if z ∈ W then w else 0 := by
        intro P z w hw; split_ifs with h1 h2 <;> first | linarith | exact absurd (hsub_v P h1) h2
      have hmono_if_slack : ∀ (P : Finset (Finset ℕ)) (z : ℕ) (w : ℤ), 0 ≤ w →
          (if z ∈ vertsOf (H ∩ P) then w else 0) + (if z ∈ W ∧ H ∩ P = ∅ then w else 0) ≤
          if z ∈ W then w else 0 := by
        intro P z w hw
        by_cases h1 : z ∈ vertsOf (H ∩ P)
        · have hzW : z ∈ W := hsub_v P h1
          have hneP : H ∩ P ≠ ∅ := by
            rcases mem_vertsOf_iff.mp h1 with ⟨e, he, _⟩
            exact Finset.ne_empty_iff_nonempty.mpr ⟨e, he⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
              ite_eq_right_iff.mpr (fun h => absurd h.2 hneP),
              ite_eq_left_iff.mpr (fun h => absurd hzW h)]; linarith
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_add]
          split_ifs with ha hb <;> first | linarith | exact absurd ha.1 hb
      have h2AtX_nn : 0 ≤ 2 * A - tX := by rcases htX with rfl | rfl <;> linarith
      have h2FtX_nn : 0 ≤ 2 * F - tX := by rcases htX with rfl | rfl <;> linarith
      have h2AtY_nn : 0 ≤ 2 * A - tY := by rcases htY with rfl | rfl <;> linarith
      have h2FtY_nn : 0 ≤ 2 * F - tY := by rcases htY with rfl | rfl <;> linarith
      have htX_nn : 0 ≤ tX := by rcases htX with rfl | rfl <;> norm_num
      have htY_nn : 0 ≤ tY := by rcases htY with rfl | rfl <;> norm_num
      have hℓ3 : 3 ≤ ℓ := Nat.le_of_succ_le hℓ
      have hb1 : 1 ≤ b := Nat.le_of_succ_le hb
      have h1 := pathEdgeSet_excess_le (ℓ := ℓ) hℓ3 ha (hne_X i 0 i.1) (hint_inj i)
        (fun _ => htag_ne (by decide)) (fun _ => hne_X i 2 _)
        (Finset.inter_subset_right (s₁ := H) (s₂ := pXI i))
        (aU := 2 * A - tX) (aW := tX) h2AtX_nn htX_nn (by dsimp only [A]; linarith)
      have h2 := pathEdgeSet_excess_le (ℓ := ℓ) hℓ3 hf (hne_X i 1 i.1).symm (hint_inj i)
        (fun _ => hne_X i 3 _) (fun _ => htag_ne (by decide))
        (Finset.inter_subset_right (s₁ := H) (s₂ := pXO i))
        (aU := tX) (aW := 2 * F - tX) htX_nn h2FtX_nn (by dsimp only [F]; linarith)
      have h3 := pathEdgeSet_excess_le (ℓ := ℓ) hℓ3 ha (hne_Y i 0 i.1).symm (hint_inj i)
        (fun _ => hne_Y i 4 _) (fun _ => htag_ne (by decide))
        (Finset.inter_subset_right (s₁ := H) (s₂ := pYI i))
        (aU := tY) (aW := 2 * A - tY) htY_nn h2AtY_nn (by dsimp only [A]; linarith)
      have h4 := pathEdgeSet_excess_le (ℓ := ℓ) hℓ3 hf (hne_Y i 1 i.1) (hint_inj i)
        (fun _ => htag_ne (by decide)) (fun _ => hne_Y i 5 _)
        (Finset.inter_subset_right (s₁ := H) (s₂ := pYO i))
        (aU := 2 * F - tY) (aW := tY) h2FtY_nn htY_nn (by dsimp only [F]; linarith)
      have h5 := pathEdgeSet_excess_le (ℓ := ℓ) hℓ3 hb1 (htag_ne (by decide)) (hint_inj i)
        (fun _ => htag_ne (by decide)) (fun _ => htag_ne (by decide))
        (Finset.inter_subset_right (s₁ := H) (s₂ := pB i))
        (aU := bI) (aW := bO) hbI_nn hbO_nn (by dsimp only [B] at hb_sum; linarith)
      have h6 := pathEdgeSet_excess_le (ℓ := ℓ) hℓ3 hc (htag_ne (by decide)) (hint_inj i)
        (fun _ => htag_ne (by decide)) (fun _ => htag_ne (by decide))
        (Finset.inter_subset_right (s₁ := H) (s₂ := pC i))
        (aU := cO) (aW := cI) hcO_nn hcI_nn (by dsimp only [C] at hc_sum; linarith)
      have hm1 := hmono_int (pXI i) (intXI i)
      have hm2 := hmono_int (pXO i) (intXO i)
      have hm3 := hmono_int (pYI i) (intYI i)
      have hm4 := hmono_int (pYO i) (intYO i)
      have hm5 := hmono_int (pB i) (intB i)
      have hm6 := hmono_int (pC i) (intC i)
      have hi1a := hmono_if_slack (pXI i) (I_v i) (2 * A - tX) h2AtX_nn
      have hi1b := hmono_if_slack (pXI i) (X i) tX htX_nn
      have hi2a := hmono_if_slack (pXO i) (X i) tX htX_nn
      have hi2b := hmono_if_slack (pXO i) (O_v i) (2 * F - tX) h2FtX_nn
      have hi3a := hmono_if_slack (pYI i) (Y i) tY htY_nn
      have hi3b := hmono_if_slack (pYI i) (I_v i) (2 * A - tY) h2AtY_nn
      have hi4a := hmono_if_slack (pYO i) (O_v i) (2 * F - tY) h2FtY_nn
      have hi4b := hmono_if_slack (pYO i) (Y i) tY htY_nn
      have hi5a := hmono_if (pB i) (I_v i) bI hbI_nn
      have hi5b := hmono_if (pB i) (O_v i) bO hbO_nn
      have hi6a := hmono_if_slack (pC i) (O_v i) cO hcO_nn
      have hi6b := hmono_if_slack (pC i) (I_v (finNext i)) cI hcI_nn
      have hcombI : (if I_v i ∈ W then 2 * A - tX else 0) +
          (if I_v i ∈ W then 2 * A - tY else 0) + (if I_v i ∈ W then bI else 0) =
          if I_v i ∈ W then 2 * A - tX + (2 * A - tY) + bI else 0 := by split_ifs <;> ring
      have hcombO : (if O_v i ∈ W then 2 * F - tX else 0) +
          (if O_v i ∈ W then 2 * F - tY else 0) + (if O_v i ∈ W then bO else 0) +
          (if O_v i ∈ W then cO else 0) =
          if O_v i ∈ W then 2 * F - tX + (2 * F - tY) + bO + cO else 0 := by split_ifs <;> ring
      have hcombX : (if X i ∈ W then tX else 0) + (if X i ∈ W then tX else 0) =
          (2 * tX) * (if X i ∈ W then (1 : ℤ) else 0) := by split_ifs <;> ring
      have hcombY : (if Y i ∈ W then tY else 0) + (if Y i ∈ W then tY else 0) =
          (2 * tY) * (if Y i ∈ W then (1 : ℤ) else 0) := by split_ifs <;> ring
      have h1' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ pXI i).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ pXI i) ∩ Finset.univ.image (intXI i)).card : ℤ)) ≤
          (if I_v i ∈ vertsOf (H ∩ pXI i) then 2 * A - tX else 0) + (if X i ∈ vertsOf (H ∩ pXI i) then tX else 0) := h1
      have h2' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ pXO i).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ pXO i) ∩ Finset.univ.image (intXO i)).card : ℤ)) ≤
          (if X i ∈ vertsOf (H ∩ pXO i) then tX else 0) + (if O_v i ∈ vertsOf (H ∩ pXO i) then 2 * F - tX else 0) := h2
      have h3' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ pYI i).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ pYI i) ∩ Finset.univ.image (intYI i)).card : ℤ)) ≤
          (if Y i ∈ vertsOf (H ∩ pYI i) then tY else 0) + (if I_v i ∈ vertsOf (H ∩ pYI i) then 2 * A - tY else 0) := h3
      have h4' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ pYO i).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ pYO i) ∩ Finset.univ.image (intYO i)).card : ℤ)) ≤
          (if O_v i ∈ vertsOf (H ∩ pYO i) then 2 * F - tY else 0) + (if Y i ∈ vertsOf (H ∩ pYO i) then tY else 0) := h4
      have h5' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ pB i).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ pB i) ∩ Finset.univ.image (intB i)).card : ℤ)) ≤
          (if I_v i ∈ vertsOf (H ∩ pB i) then bI else 0) + (if O_v i ∈ vertsOf (H ∩ pB i) then bO else 0) := h5
      have h6' : 2 * (((ℓ : ℤ) - 2) * ((H ∩ pC i).card : ℤ) -
          (ℓ : ℤ) * ((vertsOf (H ∩ pC i) ∩ Finset.univ.image (intC i)).card : ℤ)) ≤
          (if O_v i ∈ vertsOf (H ∩ pC i) then cO else 0) + (if I_v (finNext i) ∈ vertsOf (H ∩ pC i) then cI else 0) := h6
      push_cast
      linarith [h1', h2', h3', h4', h5', h6', hm1, hm2, hm3, hm4, hm5, hm6,
        hi1a, hi1b, hi2a, hi2b, hi3a, hi3b, hi4a, hi4b, hi5a, hi5b, hi6a, hi6b,
        hcombI, hcombO, hcombX, hcombY]
    have hshift : ∑ i : Fin M, (if I_v (finNext i) ∈ W then cI else 0) =
        ∑ i : Fin M, (if I_v i ∈ W then cI else 0) := by
      refine Fintype.sum_bijective (@finNext M)
        ⟨finNext_inj (by omega), fun j => ⟨finPrev j, finNext_finPrev (by omega) j⟩⟩ _ _ fun _ => rfl
    have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) => hi_bound i
    rw [Finset.sum_add_distrib] at hsum_all
    simp only [Finset.sum_add_distrib] at hsum_all
    rw [hshift] at hsum_all
    have hI_combine : ∀ i : Fin M,
        (if I_v i ∈ W then 2 * A - tX + (2 * A - tY) + bI else 0) +
        (if I_v i ∈ W then cI else 0) =
        (2 * (ℓ : ℤ) + (2 - tX - tY)) * (if I_v i ∈ W then (1 : ℤ) else 0) := by
      intro i; split_ifs <;> linarith [hI_tot]
    have hO_combine : ∀ i : Fin M,
        (if O_v i ∈ W then 2 * F - tX + (2 * F - tY) + bO + cO else 0) =
        (2 * (ℓ : ℤ) + (2 - tX - tY)) * (if O_v i ∈ W then (1 : ℤ) else 0) := by
      intro i; split_ifs <;> linarith [hO_tot]
    have hlhs : ∑ i : Fin M, 2 * (((ℓ : ℤ) - 2) * (((H ∩ pXI i).card + (H ∩ pXO i).card +
          (H ∩ pYI i).card + (H ∩ pYO i).card + (H ∩ pB i).card + (H ∩ pC i).card : ℕ) : ℤ) -
        (ℓ : ℤ) * (((W ∩ Finset.univ.image (intXI i)).card +
          (W ∩ Finset.univ.image (intXO i)).card +
          (W ∩ Finset.univ.image (intYI i)).card +
          (W ∩ Finset.univ.image (intYO i)).card +
          (W ∩ Finset.univ.image (intB i)).card +
          (W ∩ Finset.univ.image (intC i)).card : ℕ) : ℤ)) =
        2 * (((ℓ : ℤ) - 2) * (H.card : ℤ) - (ℓ : ℤ) * ((W ∩ V_T).card : ℤ)) +
        2 * (ℓ : ℤ) * ((W ∩ H_T).card : ℤ) := by
      rw [hH_card, hVT_card_H, hHT_card_H]
      push_cast
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hlhs] at hsum_all
    have hrhs_IO : (∑ i : Fin M, if I_v i ∈ W then 2 * A - tX + (2 * A - tY) + bI else 0) +
        (∑ i : Fin M, if O_v i ∈ W then 2 * F - tX + (2 * F - tY) + bO + cO else 0) +
        (∑ i : Fin M, if I_v i ∈ W then cI else 0) =
        (2 * (ℓ : ℤ) + (2 - tX - tY)) * ((W ∩ H_T).card : ℤ) := by
      rw [hHT_card_H]; push_cast
      rw [Finset.mul_sum]
      calc (∑ i : Fin M, if I_v i ∈ W then 2 * A - tX + (2 * A - tY) + bI else 0) +
           (∑ i : Fin M, if O_v i ∈ W then 2 * F - tX + (2 * F - tY) + bO + cO else 0) +
           (∑ i : Fin M, if I_v i ∈ W then cI else 0)
          = ∑ i : Fin M, (((if I_v i ∈ W then 2 * A - tX + (2 * A - tY) + bI else 0) +
              (if I_v i ∈ W then cI else 0)) +
              (if O_v i ∈ W then 2 * F - tX + (2 * F - tY) + bO + cO else 0)) := by
            simp only [Finset.sum_add_distrib]; ring
        _ = ∑ i : Fin M, (2 * (ℓ : ℤ) + (2 - tX - tY)) *
              ((if I_v i ∈ W then (1 : ℤ) else 0) + (if O_v i ∈ W then (1 : ℤ) else 0)) := by
            apply Finset.sum_congr rfl; intro i _; rw [hI_combine i, hO_combine i]; ring
    rw [hrhs_IO, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
    dsimp only [A, F, C, cI, cO] at hsum_all ⊢
    simp only [Finset.sum_add_distrib]
    linarith
  -- Helper: dropping the nonnegative 10-term slack sum from `hmaster_pot`!
  have hmaster_noslack : ∀ (H : Finset (Finset ℕ)) (hH : H ⊆ E_T) (W : Finset ℕ) (hW : vertsOf H ⊆ W)
      (tX tY : ℤ), (tX = 0 ∨ tX = 2) → (tY = 0 ∨ tY = 2) →
      2 * (((ℓ : ℤ) - 2) * (H.card : ℤ) - (ℓ : ℤ) * ((W ∩ V_T).card : ℤ)) ≤
        (2 - tX - tY) * ((W ∩ H_T).card : ℤ) +
        (2 * tX) * ∑ i : Fin M, (if X i ∈ W then (1 : ℤ) else 0) +
        (2 * tY) * ∑ i : Fin M, (if Y i ∈ W then (1 : ℤ) else 0) := by
    intro H hH W hW tX tY htX htY
    have hm := hmaster_pot H hH W hW tX tY htX htY
    have hnn : 0 ≤ ∑ i : Fin M,
        ((if I_v i ∈ W ∧ H ∩ pXI i = ∅ then 2 * ((ℓ : ℤ) - 2 * a) - tX else 0) +
         (if O_v i ∈ W ∧ H ∩ pXO i = ∅ then 2 * ((ℓ : ℤ) - 2 * f) - tX else 0) +
         (if I_v i ∈ W ∧ H ∩ pYI i = ∅ then 2 * ((ℓ : ℤ) - 2 * a) - tY else 0) +
         (if O_v i ∈ W ∧ H ∩ pYO i = ∅ then 2 * ((ℓ : ℤ) - 2 * f) - tY else 0) +
         (if X i ∈ W ∧ H ∩ pXI i = ∅ then tX else 0) +
         (if X i ∈ W ∧ H ∩ pXO i = ∅ then tX else 0) +
         (if Y i ∈ W ∧ H ∩ pYI i = ∅ then tY else 0) +
         (if Y i ∈ W ∧ H ∩ pYO i = ∅ then tY else 0) +
         (if O_v i ∈ W ∧ H ∩ pC i = ∅ then (if ℓ % 4 = 1 then 2 * ((ℓ : ℤ) - 2 * c) else (ℓ : ℤ) - 2 * c) else 0) +
         (if I_v (finNext i) ∈ W ∧ H ∩ pC i = ∅ then (if ℓ % 4 = 1 then 0 else (ℓ : ℤ) - 2 * c) else 0)) := by
      refine Finset.sum_nonneg fun i _ => ?_
      have h1 : (2 : ℤ) ≤ 2 * ((ℓ : ℤ) - 2 * a) := by dsimp [a]; omega
      have h2 : (2 : ℤ) ≤ 2 * ((ℓ : ℤ) - 2 * f) := by dsimp [f]; omega
      have h3 : (0 : ℤ) ≤ (ℓ : ℤ) - 2 * c := by dsimp [c, b, a, f]; omega
      repeat' first | apply add_nonneg | split_ifs <;> omega
    dsimp only at hm
    linarith
  -- Deduce the 3 rooted potential bounds cleanly from `hmaster_noslack`!
  have hpot_stand : ∀ H ⊆ E_T, (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ V_T).card + (vertsOf H ∩ H_T).card := by
    intro H hH
    have hm := hmaster_noslack H hH (vertsOf H) Subset.rfl 0 0 (Or.inl rfl) (Or.inl rfl)
    have hZ : (((ℓ - 2) * H.card : ℕ) : ℤ) ≤
        ((ℓ * (vertsOf H ∩ V_T).card + (vertsOf H ∩ H_T).card : ℕ) : ℤ) := by
      push_cast; rw [Nat.cast_sub (by omega : 2 ≤ ℓ)]; push_cast; linarith
    exact_mod_cast hZ
  have hVT_Y_disj : Disjoint V_T (Finset.univ.image Y) := by
    rw [Finset.disjoint_left]; intro x hxT hxY
    obtain ⟨r, _, idx, rfl⟩ := hVT_tags x hxT
    rcases Finset.mem_image.mp hxY with ⟨i, _, hEq⟩
    exact hne_Y i r idx hEq.symm
  have hVT_X_disj : Disjoint V_T (Finset.univ.image X) := by
    rw [Finset.disjoint_left]; intro x hxT hxX
    obtain ⟨r, _, idx, rfl⟩ := hVT_tags x hxT
    rcases Finset.mem_image.mp hxX with ⟨i, _, hEq⟩
    exact hne_X i r idx hEq.symm
  have hXY_img_disj : Disjoint (Finset.univ.image X) (Finset.univ.image Y) := by
    rw [Finset.disjoint_left]; intro x hxX hxY
    rcases Finset.mem_image.mp hxX with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxY with ⟨j, _, hEq⟩
    exact hXY_disj i j hEq.symm
  have hpot_fwd : Function.Injective Y → ∀ H ⊆ E_T ∪ E_Y,
      (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ (V_T ∪ Finset.univ.image Y)).card := by
    intro hY_inj H hH
    have hHT_eq : H = (H ∩ E_T) ∪ (H ∩ E_Y) := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun he => (Finset.mem_union.mp (hH he)).elim (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩),
        fun h => h.elim And.left And.left⟩
    have hH_card : H.card = (H ∩ E_T).card + (H ∩ E_Y).card := by
      conv_lhs => rw [hHT_eq]
      exact Finset.card_union_of_disjoint (hET_disj_EY.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hV_card : (vertsOf H ∩ (V_T ∪ Finset.univ.image Y)).card =
        (vertsOf H ∩ V_T).card + (vertsOf H ∩ Finset.univ.image Y).card := by
      rw [Finset.inter_union_distrib_left]
      exact Finset.card_union_of_disjoint (hVT_Y_disj.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hY_cnt : ∑ i : Fin M, (if Y i ∈ vertsOf H then (1 : ℤ) else 0) =
        ((vertsOf H ∩ Finset.univ.image Y).card : ℤ) := by
      have hEq : vertsOf H ∩ Finset.univ.image Y =
          (Finset.univ.filter (fun i : Fin M => Y i ∈ vertsOf H)).image Y := by
        ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hxH, i, hi⟩ => ⟨i, hi.symm ▸ hxH, hi⟩, fun ⟨i, hi, hEq⟩ => ⟨hEq ▸ hi, i, hEq⟩⟩
      rw [hEq, Finset.card_image_of_injective _ hY_inj]
      simp [Finset.sum_boole]
    have hm := hmaster_noslack (H ∩ E_T) Finset.inter_subset_right (vertsOf H)
      (vertsOf_subset_of_subset Finset.inter_subset_left) 0 2 (Or.inl rfl) (Or.inr rfl)
    have heY := simple_tour_edge_charge (by omega) hTourY hY_inj
      (Finset.inter_subset_right (s₁ := H) (s₂ := E_Y))
    have hmono_Y2 : ∑ i : Fin M, (if Y i ∈ vertsOf (H ∩ E_Y) then (2 : ℤ) else 0) ≤
        ∑ i : Fin M, (if Y i ∈ vertsOf H then (2 : ℤ) else 0) :=
      Finset.sum_le_sum fun i _ => by
        split_ifs with h1 h2 <;> first | linarith | exact absurd (vertsOf_subset_of_subset Finset.inter_subset_left h1) h2
    have hY2_eq : ∑ i : Fin M, (if Y i ∈ vertsOf H then (2 : ℤ) else 0) =
        2 * ((vertsOf H ∩ Finset.univ.image Y).card : ℤ) := by
      rw [← hY_cnt, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
    have heY_scaled : 2 * (((ℓ : ℤ) - 2) * ((H ∩ E_Y).card : ℤ)) ≤
        (2 * (ℓ : ℤ) - 4) * ((vertsOf H ∩ Finset.univ.image Y).card : ℤ) := by
      have h1 : 2 * ((H ∩ E_Y).card : ℤ) ≤ 2 * ((vertsOf H ∩ Finset.univ.image Y).card : ℤ) := by
        linarith [heY, hmono_Y2, hY2_eq]
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ (ℓ : ℤ) - 2 by omega)
      linarith
    have hZ : (((ℓ - 2) * H.card : ℕ) : ℤ) ≤ ((ℓ * (vertsOf H ∩ (V_T ∪ Finset.univ.image Y)).card : ℕ) : ℤ) := by
      rw [hH_card, hV_card]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ ℓ)]; push_cast
      linarith [hm, hY_cnt, heY_scaled]
    exact_mod_cast hZ
  have hpot_rev : Function.Injective X → ∀ H ⊆ E_T ∪ E_X,
      (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ (V_T ∪ Finset.univ.image X)).card := by
    intro hX_inj H hH
    have hHT_eq : H = (H ∩ E_T) ∪ (H ∩ E_X) := by
      ext e; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun he => (Finset.mem_union.mp (hH he)).elim (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩),
        fun h => h.elim And.left And.left⟩
    have hH_card : H.card = (H ∩ E_T).card + (H ∩ E_X).card := by
      conv_lhs => rw [hHT_eq]
      exact Finset.card_union_of_disjoint (hET_disj_EX.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hV_card : (vertsOf H ∩ (V_T ∪ Finset.univ.image X)).card =
        (vertsOf H ∩ V_T).card + (vertsOf H ∩ Finset.univ.image X).card := by
      rw [Finset.inter_union_distrib_left]
      exact Finset.card_union_of_disjoint (hVT_X_disj.mono Finset.inter_subset_right Finset.inter_subset_right)
    have hX_cnt : ∑ i : Fin M, (if X i ∈ vertsOf H then (1 : ℤ) else 0) =
        ((vertsOf H ∩ Finset.univ.image X).card : ℤ) := by
      have hEq : vertsOf H ∩ Finset.univ.image X =
          (Finset.univ.filter (fun i : Fin M => X i ∈ vertsOf H)).image X := by
        ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hxH, i, hi⟩ => ⟨i, hi.symm ▸ hxH, hi⟩, fun ⟨i, hi, hEq⟩ => ⟨hEq ▸ hi, i, hEq⟩⟩
      rw [hEq, Finset.card_image_of_injective _ hX_inj]
      simp [Finset.sum_boole]
    have hm := hmaster_noslack (H ∩ E_T) Finset.inter_subset_right (vertsOf H)
      (vertsOf_subset_of_subset Finset.inter_subset_left) 2 0 (Or.inr rfl) (Or.inl rfl)
    have heX := simple_tour_edge_charge (by omega) hTourX hX_inj
      (Finset.inter_subset_right (s₁ := H) (s₂ := E_X))
    have hmono_X2 : ∑ i : Fin M, (if X i ∈ vertsOf (H ∩ E_X) then (2 : ℤ) else 0) ≤
        ∑ i : Fin M, (if X i ∈ vertsOf H then (2 : ℤ) else 0) :=
      Finset.sum_le_sum fun i _ => by
        split_ifs with h1 h2 <;> first | linarith | exact absurd (vertsOf_subset_of_subset Finset.inter_subset_left h1) h2
    have hX2_eq : ∑ i : Fin M, (if X i ∈ vertsOf H then (2 : ℤ) else 0) =
        2 * ((vertsOf H ∩ Finset.univ.image X).card : ℤ) := by
      rw [← hX_cnt, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
    have heX_scaled : 2 * (((ℓ : ℤ) - 2) * ((H ∩ E_X).card : ℤ)) ≤
        (2 * (ℓ : ℤ) - 4) * ((vertsOf H ∩ Finset.univ.image X).card : ℤ) := by
      have h1 : 2 * ((H ∩ E_X).card : ℤ) ≤ 2 * ((vertsOf H ∩ Finset.univ.image X).card : ℤ) := by
        linarith [heX, hmono_X2, hX2_eq]
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ (ℓ : ℤ) - 2 by omega)
      linarith
    have hZ : (((ℓ - 2) * H.card : ℕ) : ℤ) ≤ ((ℓ * (vertsOf H ∩ (V_T ∪ Finset.univ.image X)).card : ℕ) : ℤ) := by
      rw [hH_card, hV_card]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ ℓ)]; push_cast
      linarith [hm, hX_cnt, heX_scaled]
    exact_mod_cast hZ
  -- **Ordinary 2-density bounds `hord_fwd` and `hord_rev` via `cycle_transformer_layer_ordinary`!**
  -- Helper 1: The `(b + c)`-ring `⋃ i, pB i ∪ pC i` is a simple cycle of length `M * (b + c)`:
  have hbc_cycle : IsCycle (M * (b + c)) (Finset.univ.biUnion fun i : Fin M => pB i ∪ pC i) := by
    let L := M * (b + c)
    have hbc_pos : 0 < b + c := by omega
    have hL3 : 3 ≤ L := by dsimp [L]; nlinarith
    let bcV (k : Fin L) : ℕ :=
      let i : Fin M := ⟨k.1 / (b + c), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
      let r : ℕ := k.1 % (b + c)
      if h0 : r = 0 then I_v i
      else if hb' : r < b then intB i ⟨r - 1, by omega⟩
      else if hbe : r = b then O_v i
      else intC i ⟨r - b - 1, by have := Nat.mod_lt k.1 hbc_pos; omega⟩
    have hbcV_inj : Function.Injective bcV := by
      intro k₁ k₂ hEq
      dsimp only [bcV] at hEq
      have hr1 := Nat.mod_lt k₁.1 hbc_pos; have hr2 := Nat.mod_lt k₂.1 hbc_pos
      have hd1 := Nat.div_add_mod k₁.1 (b + c); have hd2 := Nat.div_add_mod k₂.1 (b + c)
      split_ifs at hEq with a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4
      all_goals try exact absurd hEq (htag_ne (by decide))
      · have hi : k₁.1 / (b + c) = k₂.1 / (b + c) := congrArg Fin.val (hI_inj hEq)
        exact Fin.ext (by nlinarith)
      · have hp := Nat.pair_eq_pair.mp (freshVtx_inj hEq).2
        dsimp only at hp
        have hmod : k₁.1 % (b + c) = k₂.1 % (b + c) := by omega
        exact Fin.ext (by nlinarith [hp.1, hmod, hd1, hd2])
      · have hi : k₁.1 / (b + c) = k₂.1 / (b + c) := congrArg Fin.val (hO_inj hEq)
        exact Fin.ext (by nlinarith)
      · have hp := Nat.pair_eq_pair.mp (freshVtx_inj hEq).2
        dsimp only at hp
        have hmod : k₁.1 % (b + c) = k₂.1 % (b + c) := by omega
        exact Fin.ext (by nlinarith [hp.1, hmod, hd1, hd2])
    have hbc_step : ∀ (i : Fin M) (r : ℕ) (hr : r < b + c),
        let k : Fin L := ⟨i.1 * (b + c) + r, by
          dsimp [L]; have : (i.1 + 1) * (b + c) ≤ M * (b + c) := Nat.mul_le_mul_right _ i.2; nlinarith⟩
        bcV k = if h0 : r = 0 then I_v i
          else if hb' : r < b then intB i ⟨r - 1, by omega⟩
          else if hbe : r = b then O_v i
          else intC i ⟨r - b - 1, by omega⟩ := by
      intro i r hr
      dsimp only [bcV]
      have hdiv : (i.1 * (b + c) + r) / (b + c) = i.1 := by
        rw [mul_comm, Nat.mul_add_div hbc_pos, Nat.div_eq_of_lt hr, add_zero]
      have hmod : (i.1 * (b + c) + r) % (b + c) = r := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hi_eq : (⟨(i.1 * (b + c) + r) / (b + c),
          Nat.div_lt_of_lt_mul (show i.1 * (b + c) + r < (b + c) * M by
            have : (i.1 + 1) * (b + c) ≤ M * (b + c) := Nat.mul_le_mul_right _ i.2; nlinarith)⟩ : Fin M) = i :=
        Fin.ext hdiv
      simp only [hmod, hi_eq]
    have hbc_pB : ∀ (i : Fin M) (r : ℕ) (hr : r ≤ b),
        bcV ⟨i.1 * (b + c) + r, by
          dsimp [L]; have : (i.1 + 1) * (b + c) ≤ M * (b + c) := Nat.mul_le_mul_right _ i.2; nlinarith⟩ =
        pathVerts (I_v i) (O_v i) b (intB i) ⟨r, by omega⟩ := by
      intro i r hr
      rw [hbc_step i r (by omega)]; unfold pathVerts; dsimp only
      split_ifs <;> first | rfl | omega
    have hbc_pC : ∀ (i : Fin M) (r : ℕ) (hr : r < c),
        bcV ⟨i.1 * (b + c) + (b + r), by
          dsimp [L]; have : (i.1 + 1) * (b + c) ≤ M * (b + c) := Nat.mul_le_mul_right _ i.2; nlinarith⟩ =
        pathVerts (O_v i) (I_v (finNext i)) c (intC i) ⟨r, by omega⟩ := by
      intro i r hr
      rw [hbc_step i (b + r) (by omega)]; unfold pathVerts; dsimp only
      split_ifs <;> first | rfl | omega | (congr 1; exact Fin.ext (by dsimp; omega))
    have hbc_pC_end : ∀ (i : Fin M),
        bcV ⟨(finNext i).1 * (b + c) + 0, by
          dsimp [L]; have : ((finNext i).1 + 1) * (b + c) ≤ M * (b + c) := Nat.mul_le_mul_right _ (finNext i).2
          nlinarith⟩ =
        pathVerts (O_v i) (I_v (finNext i)) c (intC i) ⟨c, by omega⟩ := by
      intro i
      rw [hbc_step (finNext i) 0 hbc_pos]; unfold pathVerts; dsimp only
      rw [dite_eq_left rfl, dite_eq_right (by omega), dite_eq_left rfl]
    have hnxt_inner : ∀ (i : Fin M) (r : ℕ) (hr : r + 1 < b + c),
        finNext (⟨i.1 * (b + c) + r, by
          dsimp [L]; have : (i.1 + 1) * (b + c) ≤ M * (b + c) := Nat.mul_le_mul_right _ i.2; nlinarith⟩ : Fin L) =
        ⟨i.1 * (b + c) + (r + 1), by
          dsimp [L]; have : (i.1 + 1) * (b + c) ≤ M * (b + c) := Nat.mul_le_mul_right _ i.2; nlinarith⟩ := by
      intro i r hr
      apply Fin.ext; dsimp only [finNext]
      have hltL : i.1 * (b + c) + r + 1 < L := by
        dsimp [L]; have : (i.1 + 1) * (b + c) ≤ M * (b + c) := Nat.mul_le_mul_right _ i.2; nlinarith
      rw [Nat.mod_eq_of_lt hltL]; omega
    have hlt_L : ∀ (i : Fin M) (x : ℕ), x < b + c → i.1 * (b + c) + x < M * (b + c) := fun i x hx => by
      have h1 : (i.1 + 1) * (b + c) ≤ M * (b + c) := Nat.mul_le_mul_right _ i.2
      rw [Nat.add_mul, one_mul] at h1; omega
    have hnxt_wrap : ∀ (i : Fin M),
        finNext (⟨i.1 * (b + c) + (b + (c - 1)), hlt_L i _ (by omega)⟩ : Fin L) =
        ⟨(finNext i).1 * (b + c) + 0, hlt_L (finNext i) 0 hbc_pos⟩ := by
      intro i
      apply Fin.ext; dsimp only [finNext, L]
      have hsum : i.1 * (b + c) + (b + (c - 1)) + 1 = (i.1 + 1) * (b + c) := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hsum, add_zero]
      by_cases hi1 : i.1 + 1 < M
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hi1 hbc_pos)]
      · have hiM : i.1 + 1 = M := by omega
        rw [hiM, Nat.mod_self, Nat.mod_self, zero_mul]
    refine ⟨hL3, ⟨bcV, hbcV_inj⟩, ?_⟩
    ext e
    simp only [cycleEdgesEmb, Function.Embedding.coeFn_mk, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨i, heB | heC⟩
      · rcases Finset.mem_image.mp heB with ⟨r, _, rfl⟩
        refine ⟨⟨i.1 * (b + c) + r.1, hlt_L i r.1 (by omega)⟩, ?_⟩
        rw [hnxt_inner i r.1 (by omega), hbc_pB i r.1 (by omega), hbc_pB i (r.1 + 1) (by omega)]
      · rcases Finset.mem_image.mp heC with ⟨r, _, rfl⟩
        let k : Fin L := ⟨i.1 * (b + c) + (b + r.1), hlt_L i (b + r.1) (by omega)⟩
        refine ⟨k, ?_⟩
        have hv1 : bcV k = pathVerts (O_v i) (I_v (finNext i)) c (intC i) ⟨r.1, by omega⟩ :=
          hbc_pC i r.1 r.2
        by_cases hlast : r.1 + 1 < c
        · have h1' : finNext k = ⟨i.1 * (b + c) + (b + (r.1 + 1)), hlt_L i (b + (r.1 + 1)) (by omega)⟩ :=
            (hnxt_inner i (b + r.1) (by omega)).trans (Fin.ext (by dsimp; omega))
          have hv2 : bcV (finNext k) = pathVerts (O_v i) (I_v (finNext i)) c (intC i) ⟨r.1 + 1, by omega⟩ :=
            (congrArg bcV h1').trans (hbc_pC i (r.1 + 1) hlast)
          rw [hv1, hv2]
        · have hk_eq : k = ⟨i.1 * (b + c) + (b + (c - 1)), hlt_L i _ (by omega)⟩ :=
            Fin.ext (by dsimp [k]; omega)
          have hv2 : bcV (finNext k) = pathVerts (O_v i) (I_v (finNext i)) c (intC i) ⟨r.1 + 1, by omega⟩ := by
            have h := (congrArg bcV ((congrArg finNext hk_eq).trans (hnxt_wrap i))).trans (hbc_pC_end i)
            have hfin : (⟨c, by omega⟩ : Fin (c + 1)) = ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            exact h.trans (congrArg (pathVerts (O_v i) (I_v (finNext i)) c (intC i)) hfin)
          rw [hv1, hv2]
    · rintro ⟨k, rfl⟩
      let i : Fin M := ⟨k.1 / (b + c), Nat.div_lt_of_lt_mul (Nat.mul_comm M (b + c) ▸ k.2)⟩
      let r : ℕ := k.1 % (b + c)
      have hr : r < b + c := Nat.mod_lt k.1 hbc_pos
      have hk_eq : k = ⟨i.1 * (b + c) + r, hlt_L i r hr⟩ :=
        Fin.ext (by dsimp [i, r]; have := Nat.div_add_mod k.1 (b + c); linarith)
      refine ⟨i, ?_⟩
      by_cases hrb : r < b
      · left
        refine Finset.mem_image.mpr ⟨⟨r, hrb⟩, Finset.mem_univ _, ?_⟩
        have hv1 : bcV k = pathVerts (I_v i) (O_v i) b (intB i) ⟨r, by omega⟩ :=
          (congrArg bcV hk_eq).trans (hbc_pB i r (by omega))
        have hv2 : bcV (finNext k) = pathVerts (I_v i) (O_v i) b (intB i) ⟨r + 1, by omega⟩ :=
          (congrArg bcV ((congrArg finNext hk_eq).trans (hnxt_inner i r (by omega)))).trans (hbc_pB i (r + 1) (by omega))
        rw [hv1, hv2]
      · right
        refine Finset.mem_image.mpr ⟨⟨r - b, by omega⟩, Finset.mem_univ _, ?_⟩
        have hk_eq' : k = ⟨i.1 * (b + c) + (b + (r - b)), hlt_L i _ (by omega)⟩ :=
          hk_eq.trans (Fin.ext (by dsimp; omega))
        have hv1 : bcV k = pathVerts (O_v i) (I_v (finNext i)) c (intC i) ⟨r - b, by omega⟩ :=
          (congrArg bcV hk_eq').trans (hbc_pC i (r - b) (by omega))
        by_cases hlast : r - b + 1 < c
        · have h1' : finNext k = ⟨i.1 * (b + c) + (b + (r - b + 1)), hlt_L i _ (by omega)⟩ :=
            (congrArg finNext hk_eq').trans ((hnxt_inner i (b + (r - b)) (by omega)).trans (Fin.ext (by dsimp; omega)))
          have hv2 : bcV (finNext k) = pathVerts (O_v i) (I_v (finNext i)) c (intC i) ⟨r - b + 1, by omega⟩ :=
            (congrArg bcV h1').trans (hbc_pC i (r - b + 1) hlast)
          rw [hv1, hv2]
        · have hk_wrap : k = ⟨i.1 * (b + c) + (b + (c - 1)), hlt_L i _ (by omega)⟩ :=
            hk_eq.trans (Fin.ext (by dsimp; omega))
          have hv2 : bcV (finNext k) = pathVerts (O_v i) (I_v (finNext i)) c (intC i) ⟨r - b + 1, by omega⟩ := by
            have h := (congrArg bcV ((congrArg finNext hk_wrap).trans (hnxt_wrap i))).trans (hbc_pC_end i)
            have hfin : (⟨c, by omega⟩ : Fin (c + 1)) = ⟨r - b + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            exact h.trans (congrArg (pathVerts (O_v i) (I_v (finNext i)) c (intC i)) hfin)
          rw [hv1, hv2]
  -- Helper 2: Every edge in `E_T ∪ E_X ∪ E_Y` touching an interior vertex of any of the 6 path families belongs to that path!
  have hpriv_all : ∀ (H : Finset (Finset ℕ)), H ⊆ E_T ∪ E_X ∪ E_Y → ∀ i : Fin M,
      (∀ k : Fin (a - 1), ∀ e ∈ H, intXI i k ∈ e → e ∈ pXI i) ∧
      (∀ k : Fin (f - 1), ∀ e ∈ H, intXO i k ∈ e → e ∈ pXO i) ∧
      (∀ k : Fin (a - 1), ∀ e ∈ H, intYI i k ∈ e → e ∈ pYI i) ∧
      (∀ k : Fin (f - 1), ∀ e ∈ H, intYO i k ∈ e → e ∈ pYO i) ∧
      (∀ k : Fin (c - 1), ∀ e ∈ H, intC i k ∈ e → e ∈ pC i) := by
    intro H hH i
    have hnot_tour : ∀ (r : ℕ) (idx : ℕ) (e : Finset ℕ), freshVtx base (tag0 + r) idx ∈ e →
        e ∉ E_X ∧ e ∉ E_Y := by
      intro r idx e hmem
      constructor
      · intro heX; rw [← hTourX.2.2] at heX
        rcases Finset.mem_image.mp heX with ⟨j, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> exact hne_X _ r idx h
      · intro heY; rw [← hTourY.2.2] at heY
        rcases Finset.mem_image.mp heY with ⟨j, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> exact hne_Y _ r idx h
    have hchk : ∀ (r : ℕ) (idx : ℕ) (e : Finset ℕ), e ∈ H → freshVtx base (tag0 + r) idx ∈ e →
        ∃ j : Fin M, e ∈ E_i j := by
      intro r idx e heH hmem
      have h1 := hH heH
      rcases Finset.mem_union.mp h1 with hTX | hY
      · rcases Finset.mem_union.mp hTX with hT | hX
        · rcases Finset.mem_biUnion.mp hT with ⟨j, _, hj⟩; exact ⟨j, hj⟩
        · exact absurd hX (hnot_tour r idx e hmem).1
      · exact absurd hY (hnot_tour r idx e hmem).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k e heH hmem
      obtain ⟨j, hj⟩ := hchk 2 (Nat.pair i.1 k.1) e heH hmem
      simp only [E_i, Finset.mem_union] at hj
      rcases hj with (((((h | h) | h) | h) | h) | h)
      · rcases (hpath_sig j).1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact absurd h1 (hne_X j 2 _)
        · exact absurd h1 (htag_ne (by decide))
        · have hij : i = j := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h1).2).1
          rwa [hij]
      · exfalso; rcases (hpath_sig j).2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_X j 2 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_Y j 2 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_Y j 2 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.2.1 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.2.2 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
    · intro k e heH hmem
      obtain ⟨j, hj⟩ := hchk 3 (Nat.pair i.1 k.1) e heH hmem
      simp only [E_i, Finset.mem_union] at hj
      rcases hj with (((((h | h) | h) | h) | h) | h)
      · exfalso; rcases (hpath_sig j).1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_X j 3 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · rcases (hpath_sig j).2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact absurd h1 (hne_X j 3 _)
        · exact absurd h1 (htag_ne (by decide))
        · have hij : i = j := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h1).2).1
          rwa [hij]
      · exfalso; rcases (hpath_sig j).2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_Y j 3 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_Y j 3 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.2.1 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.2.2 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
    · intro k e heH hmem
      obtain ⟨j, hj⟩ := hchk 4 (Nat.pair i.1 k.1) e heH hmem
      simp only [E_i, Finset.mem_union] at hj
      rcases hj with (((((h | h) | h) | h) | h) | h)
      · exfalso; rcases (hpath_sig j).1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_X j 4 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_X j 4 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · rcases (hpath_sig j).2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact absurd h1 (hne_Y j 4 _)
        · exact absurd h1 (htag_ne (by decide))
        · have hij : i = j := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h1).2).1
          rwa [hij]
      · exfalso; rcases (hpath_sig j).2.2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_Y j 4 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.2.1 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.2.2 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
    · intro k e heH hmem
      obtain ⟨j, hj⟩ := hchk 5 (Nat.pair i.1 k.1) e heH hmem
      simp only [E_i, Finset.mem_union] at hj
      rcases hj with (((((h | h) | h) | h) | h) | h)
      · exfalso; rcases (hpath_sig j).1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_X j 5 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_X j 5 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_Y j 5 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · rcases (hpath_sig j).2.2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact absurd h1 (hne_Y j 5 _)
        · exact absurd h1 (htag_ne (by decide))
        · have hij : i = j := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h1).2).1
          rwa [hij]
      · exfalso; rcases (hpath_sig j).2.2.2.2.1 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.2.2 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
    · intro k e heH hmem
      obtain ⟨j, hj⟩ := hchk 7 (Nat.pair i.1 k.1) e heH hmem
      simp only [E_i, Finset.mem_union] at hj
      rcases hj with (((((h | h) | h) | h) | h) | h)
      · exfalso; rcases (hpath_sig j).1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_X j 7 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_X j 7 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_Y j 7 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.1 e h |>.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact hne_Y j 7 _ h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · exfalso; rcases (hpath_sig j).2.2.2.2.1 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
        · exact htag_ne (by decide) h1
      · rcases (hpath_sig j).2.2.2.2.2 e h |>.2.2 _ hmem with h1 | h1 | ⟨k', h1⟩
        · exact absurd h1 (htag_ne (by decide))
        · exact absurd h1 (htag_ne (by decide))
        · have hij : i = j := Fin.ext (Nat.pair_eq_pair.mp (freshVtx_inj h1).2).1
          rwa [hij]
  have hpath_ends_in : ∀ {u w : ℕ} {j : ℕ} (hj : 1 ≤ j) (intV : Fin (j - 1) → ℕ)
      {H : Finset (Finset ℕ)}, H ∩ pathEdgeSet u w j intV = pathEdgeSet u w j intV →
      u ∈ vertsOf H ∧ w ∈ vertsOf H := by
    intro u w j hj intV H hfull
    have h0 : ({pathVerts u w j intV ⟨0, by omega⟩, pathVerts u w j intV ⟨1, by omega⟩} : Finset ℕ) ∈ H := by
      have : ({pathVerts u w j intV ⟨0, by omega⟩, pathVerts u w j intV ⟨1, by omega⟩} : Finset ℕ) ∈
          H ∩ pathEdgeSet u w j intV := by
        rw [hfull]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_inter.mp this).1
    have hlast : ({pathVerts u w j intV ⟨j - 1, by omega⟩, pathVerts u w j intV ⟨j, by omega⟩} : Finset ℕ) ∈ H := by
      have : ({pathVerts u w j intV ⟨j - 1, by omega⟩, pathVerts u w j intV ⟨j, by omega⟩} : Finset ℕ) ∈
          H ∩ pathEdgeSet u w j intV := by
        rw [hfull]; exact Finset.mem_image.mpr ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by
          have : (⟨j - 1 + 1, by omega⟩ : Fin (j + 1)) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]⟩
      exact (Finset.mem_inter.mp this).1
    constructor
    · refine mem_vertsOf_iff.mpr ⟨_, h0, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; left
      unfold pathVerts; dsimp only; rw [dite_eq_left rfl]
    · refine mem_vertsOf_iff.mpr ⟨_, hlast, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; right
      unfold pathVerts; dsimp only; rw [dite_eq_right (by omega), dite_eq_left rfl]
  have hpath_full_all : ∀ H ⊆ E_T ∪ E_X ∪ E_Y, (∀ v ∈ vertsOf H, 2 ≤ degOf H v) → ∀ i : Fin M,
      (H ∩ pXI i ≠ ∅ → X i ∈ vertsOf H ∧ I_v i ∈ vertsOf H) ∧
      (H ∩ pXO i ≠ ∅ → X i ∈ vertsOf H ∧ O_v i ∈ vertsOf H) ∧
      (H ∩ pYI i ≠ ∅ → Y i ∈ vertsOf H ∧ I_v i ∈ vertsOf H) ∧
      (H ∩ pYO i ≠ ∅ → Y i ∈ vertsOf H ∧ O_v i ∈ vertsOf H) ∧
      (H ∩ pC i ≠ ∅ → O_v i ∈ vertsOf H ∧ I_v (finNext i) ∈ vertsOf H) := by
    intro H hH hmd i
    have hp := hpriv_all H hH i
    refine ⟨fun hne => ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_⟩
    · rcases path_empty_or_full_of_min_deg_two ha (hne_X i 0 i.1) (hint_inj i)
        (fun _ => htag_ne (by decide)) (fun _ => hne_X i 2 _) hmd hp.1 with h | h
      · exact absurd h hne
      · exact (hpath_ends_in ha (intXI i) h).symm
    · rcases path_empty_or_full_of_min_deg_two hf (hne_X i 1 i.1).symm (hint_inj i)
        (fun _ => hne_X i 3 _) (fun _ => htag_ne (by decide)) hmd hp.2.1 with h | h
      · exact absurd h hne
      · exact hpath_ends_in hf (intXO i) h
    · rcases path_empty_or_full_of_min_deg_two ha (hne_Y i 0 i.1).symm (hint_inj i)
        (fun _ => hne_Y i 4 _) (fun _ => htag_ne (by decide)) hmd hp.2.2.1 with h | h
      · exact absurd h hne
      · exact hpath_ends_in ha (intYI i) h
    · rcases path_empty_or_full_of_min_deg_two hf (hne_Y i 1 i.1) (hint_inj i)
        (fun _ => htag_ne (by decide)) (fun _ => hne_Y i 5 _) hmd hp.2.2.2.1 with h | h
      · exact absurd h hne
      · exact (hpath_ends_in hf (intYO i) h).symm
    · rcases path_empty_or_full_of_min_deg_two hc (htag_ne (by decide)) (hint_inj i)
        (fun _ => htag_ne (by decide)) (fun _ => htag_ne (by decide)) hmd hp.2.2.2.2 with h | h
      · exact absurd h hne
      · exact hpath_ends_in hc (intC i) h
  -- Helper 3: At any `x ∈ image X` in a min-deg ≥ 2 subgraph `H ⊆ E_T ∪ E_Y` (no `E_X` edges!),
  -- each incident edge of `H` at `x` comes from a distinct arm `pXI i` or `pXO i` → ≥ 2 hubs in `vertsOf H`!
  have hdeg_at_X : ∀ H ⊆ E_T ∪ E_Y, (∀ v ∈ vertsOf H, 2 ≤ degOf H v) →
      ∀ x ∈ vertsOf H ∩ Finset.univ.image X,
        2 ≤ (Finset.univ.filter (fun i : Fin M => I_v i ∈ vertsOf H)).card +
            (Finset.univ.filter (fun i : Fin M => O_v i ∈ vertsOf H)).card := by
    intro H hH hmd x hx
    rcases Finset.mem_inter.mp hx with ⟨hxH, hxX⟩
    rcases Finset.mem_image.mp hxX with ⟨ix, _, rfl⟩
    have hdeg : 2 ≤ (H.filter (X ix ∈ ·)).card := hmd (X ix) hxH
    -- Every edge `e ∈ H.filter (X ix ∈ ·)` is the unique `X`-incident edge of some `pXI i` or `pXO i`!
    -- Specifically, `e` belongs to `pXI i` (with `e = {pathVerts (I_v i) (X i) a (intXI i) (a-1), X i}`)
    -- or `pXO i` (with `e = {X i, pathVerts (X i) (O_v i) f (intXO i) 1}`), uniquely determined by `(Sum.inl i | Sum.inr i)`!
    let eXI (i : Fin M) : Finset ℕ :=
      {pathVerts (I_v i) (X i) a (intXI i) ⟨a - 1, by omega⟩, X i}
    let eXO (i : Fin M) : Finset ℕ :=
      {X i, pathVerts (X i) (O_v i) f (intXO i) ⟨1, by omega⟩}
    let S_I := Finset.univ.filter (fun i : Fin M => I_v i ∈ vertsOf H)
    let S_O := Finset.univ.filter (fun i : Fin M => O_v i ∈ vertsOf H)
    have hsub : H.filter (X ix ∈ ·) ⊆ S_I.image eXI ∪ S_O.image eXO := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hx_in_e⟩
      rcases Finset.mem_union.mp (hH heH) with heT | heY
      · rcases Finset.mem_biUnion.mp heT with ⟨i, _, hei⟩
        simp only [E_i, Finset.mem_union] at hei
        rcases hei with (((((h | h) | h) | h) | h) | h)
        · -- `e ∈ pXI i` and `X ix ∈ e`
          have hI_in : I_v i ∈ vertsOf H :=
            ((hpath_full_all H (hH.trans fun z hz => by
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
              · exact Finset.mem_union_right _ h2) hmd i).1
              (Finset.ne_empty_iff_nonempty.mpr ⟨e, Finset.mem_inter.mpr ⟨heH, h⟩⟩)).2
          rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
          have hm : m.1 = a - 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in_e
            rcases hx_in_e with h1 | h1
            · exfalso; unfold pathVerts at h1; dsimp only at h1
              split_ifs at h1
              · exact hne_X ix 0 i.1 h1.symm
              · omega
              · exact hne_X ix 2 _ h1.symm
            · unfold pathVerts at h1; dsimp only at h1
              rw [dite_eq_right (by omega)] at h1
              by_cases hlast : m.1 + 1 = a
              · omega
              · rw [dite_eq_right hlast] at h1; exact absurd h1.symm (hne_X ix 2 _)
          have hXi_eq : X ix = X i := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in_e
            rcases hx_in_e with h1 | h1
            · exfalso; unfold pathVerts at h1; dsimp only at h1
              split_ifs at h1
              · exact hne_X ix 0 i.1 h1.symm
              · omega
              · exact hne_X ix 2 _ h1.symm
            · unfold pathVerts at h1; dsimp only at h1
              rw [dite_eq_right (by omega), dite_eq_left (by omega)] at h1; exact h1
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_in⟩, ?_⟩
          dsimp only [eXI]
          have hm1 : (⟨m.1, by omega⟩ : Fin (a + 1)) = ⟨a - 1, by omega⟩ := Fin.ext hm
          have hm2 : pathVerts (I_v i) (X i) a (intXI i) ⟨m.1 + 1, by omega⟩ = X i := by
            unfold pathVerts; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          rw [hm1, hm2]
        · -- `e ∈ pXO i` and `X ix ∈ e`
          have hO_in : O_v i ∈ vertsOf H :=
            ((hpath_full_all H (hH.trans fun z hz => by
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
              · exact Finset.mem_union_right _ h2) hmd i).2.1
              (Finset.ne_empty_iff_nonempty.mpr ⟨e, Finset.mem_inter.mpr ⟨heH, h⟩⟩)).2
          rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
          have hm : m.1 = 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in_e
            rcases hx_in_e with h1 | h1
            · unfold pathVerts at h1; dsimp only at h1
              by_cases h0 : m.1 = 0
              · exact h0
              · rw [dite_eq_right h0, dite_eq_right (by omega)] at h1; exact absurd h1.symm (hne_X ix 3 _)
            · exfalso; unfold pathVerts at h1; dsimp only at h1
              rw [dite_eq_right (by omega)] at h1
              split_ifs at h1
              · exact hne_X ix 1 i.1 h1.symm
              · exact hne_X ix 3 _ h1.symm
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO_in⟩, ?_⟩
          dsimp only [eXO]
          have hm1 : pathVerts (X i) (O_v i) f (intXO i) ⟨m.1, by omega⟩ = X i := by
            unfold pathVerts; dsimp only; rw [dite_eq_left hm]
          have hm2 : (⟨m.1 + 1, by omega⟩ : Fin (f + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hm1, hm2]
        · exfalso; rcases (hpath_sig i).2.2.1 e h |>.2 _ hx_in_e with h1 | h1 | ⟨k, h1⟩
          · exact hXY_disj ix i h1
          · exact hne_X ix 0 i.1 h1.symm
          · exact hne_X ix 4 _ h1.symm
        · exfalso; rcases (hpath_sig i).2.2.2.1 e h |>.2 _ hx_in_e with h1 | h1 | ⟨k, h1⟩
          · exact hXY_disj ix i h1
          · exact hne_X ix 1 i.1 h1.symm
          · exact hne_X ix 5 _ h1.symm
        · exfalso; rcases (hpath_sig i).2.2.2.2.1 e h |>.2.2 _ hx_in_e with h1 | h1 | ⟨k, h1⟩
          · exact hne_X ix 0 i.1 h1.symm
          · exact hne_X ix 1 i.1 h1.symm
          · exact hne_X ix 6 _ h1.symm
        · exfalso; rcases (hpath_sig i).2.2.2.2.2 e h |>.2.2 _ hx_in_e with h1 | h1 | ⟨k, h1⟩
          · exact hne_X ix 1 i.1 h1.symm
          · exact hne_X ix 0 _ h1.symm
          · exact hne_X ix 7 _ h1.symm
      · exfalso; rw [← hTourY.2.2] at heY
        rcases Finset.mem_image.mp heY with ⟨j, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in_e
        rcases hx_in_e with h | h <;> exact hXY_disj ix _ h
    calc 2 ≤ (H.filter (X ix ∈ ·)).card := hdeg
      _ ≤ (S_I.image eXI ∪ S_O.image eXO).card := Finset.card_le_card hsub
      _ ≤ (S_I.image eXI).card + (S_O.image eXO).card := Finset.card_union_le _ _
      _ ≤ S_I.card + S_O.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  -- Symmetric helper for `Y`: at any `y ∈ image Y` in a min-deg ≥ 2 subgraph `H ⊆ E_T ∪ E_X`!
  have hdeg_at_Y : ∀ H ⊆ E_T ∪ E_X, (∀ v ∈ vertsOf H, 2 ≤ degOf H v) →
      ∀ y ∈ vertsOf H ∩ Finset.univ.image Y,
        2 ≤ (Finset.univ.filter (fun i : Fin M => I_v i ∈ vertsOf H)).card +
            (Finset.univ.filter (fun i : Fin M => O_v i ∈ vertsOf H)).card := by
    intro H hH hmd y hy
    rcases Finset.mem_inter.mp hy with ⟨hyH, hyY⟩
    rcases Finset.mem_image.mp hyY with ⟨iy, _, rfl⟩
    have hdeg : 2 ≤ (H.filter (Y iy ∈ ·)).card := hmd (Y iy) hyH
    let eYI (i : Fin M) : Finset ℕ :=
      {Y i, pathVerts (Y i) (I_v i) a (intYI i) ⟨1, by omega⟩}
    let eYO (i : Fin M) : Finset ℕ :=
      {pathVerts (O_v i) (Y i) f (intYO i) ⟨f - 1, by omega⟩, Y i}
    let S_I := Finset.univ.filter (fun i : Fin M => I_v i ∈ vertsOf H)
    let S_O := Finset.univ.filter (fun i : Fin M => O_v i ∈ vertsOf H)
    have hsub : H.filter (Y iy ∈ ·) ⊆ S_I.image eYI ∪ S_O.image eYO := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hy_in_e⟩
      rcases Finset.mem_union.mp (hH heH) with heT | heX
      · rcases Finset.mem_biUnion.mp heT with ⟨i, _, hei⟩
        simp only [E_i, Finset.mem_union] at hei
        rcases hei with (((((h | h) | h) | h) | h) | h)
        · exfalso; rcases (hpath_sig i).1 e h |>.2 _ hy_in_e with h1 | h1 | ⟨k, h1⟩
          · exact hXY_disj i iy h1.symm
          · exact hne_Y iy 0 i.1 h1.symm
          · exact hne_Y iy 2 _ h1.symm
        · exfalso; rcases (hpath_sig i).2.1 e h |>.2 _ hy_in_e with h1 | h1 | ⟨k, h1⟩
          · exact hXY_disj i iy h1.symm
          · exact hne_Y iy 1 i.1 h1.symm
          · exact hne_Y iy 3 _ h1.symm
        · have hI_in : I_v i ∈ vertsOf H :=
            ((hpath_full_all H (hH.trans Finset.subset_union_left) hmd i).2.2.1
              (Finset.ne_empty_iff_nonempty.mpr ⟨e, Finset.mem_inter.mpr ⟨heH, h⟩⟩)).2
          rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
          have hm : m.1 = 0 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_e
            rcases hy_in_e with h1 | h1
            · unfold pathVerts at h1; dsimp only at h1
              by_cases h0 : m.1 = 0
              · exact h0
              · rw [dite_eq_right h0, dite_eq_right (by omega)] at h1; exact absurd h1.symm (hne_Y iy 4 _)
            · exfalso; unfold pathVerts at h1; dsimp only at h1
              rw [dite_eq_right (by omega)] at h1
              split_ifs at h1
              · exact hne_Y iy 0 i.1 h1.symm
              · exact hne_Y iy 4 _ h1.symm
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_in⟩, ?_⟩
          dsimp only [eYI]
          have hm1 : pathVerts (Y i) (I_v i) a (intYI i) ⟨m.1, by omega⟩ = Y i := by
            unfold pathVerts; dsimp only; rw [dite_eq_left hm]
          have hm2 : (⟨m.1 + 1, by omega⟩ : Fin (a + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hm1, hm2]
        · have hO_in : O_v i ∈ vertsOf H :=
            ((hpath_full_all H (hH.trans Finset.subset_union_left) hmd i).2.2.2.1
              (Finset.ne_empty_iff_nonempty.mpr ⟨e, Finset.mem_inter.mpr ⟨heH, h⟩⟩)).2
          rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
          have hm : m.1 = f - 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_e
            rcases hy_in_e with h1 | h1
            · exfalso; unfold pathVerts at h1; dsimp only at h1
              split_ifs at h1
              · exact hne_Y iy 1 i.1 h1.symm
              · omega
              · exact hne_Y iy 5 _ h1.symm
            · unfold pathVerts at h1; dsimp only at h1
              rw [dite_eq_right (by omega)] at h1
              by_cases hlast : m.1 + 1 = f
              · omega
              · rw [dite_eq_right hlast] at h1; exact absurd h1.symm (hne_Y iy 5 _)
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hO_in⟩, ?_⟩
          dsimp only [eYO]
          have hm1 : (⟨m.1, by omega⟩ : Fin (f + 1)) = ⟨f - 1, by omega⟩ := Fin.ext hm
          have hm2 : pathVerts (O_v i) (Y i) f (intYO i) ⟨m.1 + 1, by omega⟩ = Y i := by
            unfold pathVerts; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          rw [hm1, hm2]
        · exfalso; rcases (hpath_sig i).2.2.2.2.1 e h |>.2.2 _ hy_in_e with h1 | h1 | ⟨k, h1⟩
          · exact hne_Y iy 0 i.1 h1.symm
          · exact hne_Y iy 1 i.1 h1.symm
          · exact hne_Y iy 6 _ h1.symm
        · exfalso; rcases (hpath_sig i).2.2.2.2.2 e h |>.2.2 _ hy_in_e with h1 | h1 | ⟨k, h1⟩
          · exact hne_Y iy 1 i.1 h1.symm
          · exact hne_Y iy 0 _ h1.symm
          · exact hne_Y iy 7 _ h1.symm
      · exfalso; rw [← hTourX.2.2] at heX
        rcases Finset.mem_image.mp heX with ⟨j, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_e
        rcases hy_in_e with h | h <;> exact hXY_disj _ iy h.symm
    calc 2 ≤ (H.filter (Y iy ∈ ·)).card := hdeg
      _ ≤ (S_I.image eYI ∪ S_O.image eYO).card := Finset.card_le_card hsub
      _ ≤ (S_I.image eYI).card + (S_O.image eYO).card := Finset.card_union_le _ _
      _ ≤ S_I.card + S_O.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  -- Now invoke `cycle_transformer_layer_ordinary` for BOTH `hord_fwd` and `hord_rev`!
  have hEY_simple : IsSimpleEdgeSet E_Y := by
    intro e he; rw [← hTourY.2.2] at he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact Finset.card_pair (hTourY.1 i)
  have hEX_simple : IsSimpleEdgeSet E_X := by
    intro e he; rw [← hTourX.2.2] at he; rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact Finset.card_pair (hTourX.1 i)
  have hI_in_VT : ∀ i, I_v i ∈ V_T := fun i => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [V_i]⟩
  have hO_in_VT : ∀ i, O_v i ∈ V_T := fun i => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [V_i]⟩
  have hord_fwd : Function.Injective Y → ∀ H ⊆ E_T ∪ E_Y, H.Nonempty →
      (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card := by
    intro hY_inj
    refine cycle_transformer_layer_ordinary hℓ hM hET_simple hEY_simple hET_disj_EY hTourY hY_inj
      hTourX.1 hI_inj hO_inj (fun i j => htag_ne (by decide)) hXY_img_disj hVT_X_disj.symm hVT_Y_disj.symm
      hET_verts hI_in_VT hO_in_VT (hpot_fwd hY_inj) hbc_cycle rfl
      (fun H hH hmd i => hpath_full_all H (hH.trans fun z hz => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · exact Finset.mem_union_right _ h2) hmd i)
      hdeg_at_X ?_ ?_
    · -- `hY_deg_arms`: when `Y` is injective and `H ∩ E_Y = ∅`, `Y i` has only 2 incident edges in `E_T` (one in `pYI i`, one in `pYO i`)!
      intro H hH hmd hEY0 i hyH
      have hdeg2 : 2 ≤ (H.filter (Y i ∈ ·)).card := hmd (Y i) hyH
      let eYI_0 : Finset ℕ := {Y i, pathVerts (Y i) (I_v i) a (intYI i) ⟨1, by omega⟩}
      let eYO_0 : Finset ℕ := {pathVerts (O_v i) (Y i) f (intYO i) ⟨f - 1, by omega⟩, Y i}
      have hsub2 : ∀ e ∈ H.filter (Y i ∈ ·), e = eYI_0 ∧ e ∈ pYI i ∨ e = eYO_0 ∧ e ∈ pYO i := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heH, hy_in_e⟩
        rcases Finset.mem_union.mp (hH heH) with heT | heY
        · rcases Finset.mem_biUnion.mp heT with ⟨j, _, hej⟩
          simp only [E_i, Finset.mem_union] at hej
          rcases hej with (((((h | h) | h) | h) | h) | h)
          · exfalso; rcases (hpath_sig j).1 e h |>.2 _ hy_in_e with h1 | h1 | ⟨_, h1⟩
            · exact hXY_disj j i h1.symm
            · exact hne_Y i 0 j.1 h1.symm
            · exact hne_Y i 2 _ h1.symm
          · exfalso; rcases (hpath_sig j).2.1 e h |>.2 _ hy_in_e with h1 | h1 | ⟨_, h1⟩
            · exact hXY_disj j i h1.symm
            · exact hne_Y i 1 j.1 h1.symm
            · exact hne_Y i 3 _ h1.symm
          · left
            have hij : j = i := by
              rcases (hpath_sig j).2.2.1 e h |>.2 _ hy_in_e with h1 | h1 | ⟨_, h1⟩
              · exact hY_inj h1.symm
              · exact absurd h1.symm (hne_Y i 0 j.1)
              · exact absurd h1.symm (hne_Y i 4 _)
            subst hij
            rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
            have hm0 : m.1 = 0 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_e
              rcases hy_in_e with h1 | h1
              · unfold pathVerts at h1; dsimp only at h1
                by_cases h0 : m.1 = 0
                · exact h0
                · rw [dite_eq_right h0, dite_eq_right (by omega)] at h1; exact absurd h1.symm (hne_Y j 4 _)
              · exfalso; unfold pathVerts at h1; dsimp only at h1
                rw [dite_eq_right (by omega)] at h1
                split_ifs at h1
                · exact hne_Y j 0 j.1 h1.symm
                · exact hne_Y j 4 _ h1.symm
            refine ⟨?_, h⟩
            dsimp only [eYI_0]
            have hm1 : pathVerts (Y j) (I_v j) a (intYI j) ⟨m.1, by omega⟩ = Y j := by
              unfold pathVerts; dsimp only; rw [dite_eq_left hm0]
            have hm2 : (⟨m.1 + 1, by omega⟩ : Fin (a + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hm1, hm2]
          · right
            have hij : j = i := by
              rcases (hpath_sig j).2.2.2.1 e h |>.2 _ hy_in_e with h1 | h1 | ⟨_, h1⟩
              · exact hY_inj h1.symm
              · exact absurd h1.symm (hne_Y i 1 j.1)
              · exact absurd h1.symm (hne_Y i 5 _)
            subst hij
            rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
            have hmf : m.1 = f - 1 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_e
              rcases hy_in_e with h1 | h1
              · exfalso; unfold pathVerts at h1; dsimp only at h1
                split_ifs at h1
                · exact hne_Y j 1 j.1 h1.symm
                · omega
                · exact hne_Y j 5 _ h1.symm
              · unfold pathVerts at h1; dsimp only at h1
                rw [dite_eq_right (by omega)] at h1
                by_cases hlast : m.1 + 1 = f
                · omega
                · rw [dite_eq_right hlast] at h1; exact absurd h1.symm (hne_Y j 5 _)
            refine ⟨?_, h⟩
            dsimp only [eYO_0]
            have hm1 : (⟨m.1, by omega⟩ : Fin (f + 1)) = ⟨f - 1, by omega⟩ := Fin.ext hmf
            have hm2 : pathVerts (O_v j) (Y j) f (intYO j) ⟨m.1 + 1, by omega⟩ = Y j := by
              unfold pathVerts; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            rw [hm1, hm2]
          · exfalso; rcases (hpath_sig j).2.2.2.2.1 e h |>.2.2 _ hy_in_e with h1 | h1 | ⟨_, h1⟩
            · exact hne_Y i 0 j.1 h1.symm
            · exact hne_Y i 1 j.1 h1.symm
            · exact hne_Y i 6 _ h1.symm
          · exfalso; rcases (hpath_sig j).2.2.2.2.2 e h |>.2.2 _ hy_in_e with h1 | h1 | ⟨_, h1⟩
            · exact hne_Y i 1 j.1 h1.symm
            · exact hne_Y i 0 _ h1.symm
            · exact hne_Y i 7 _ h1.symm
        · exact absurd (Finset.mem_inter.mpr ⟨heH, heY⟩) (by rw [hEY0]; simp)
      constructor
      · intro h0
        have hsub1 : H.filter (Y i ∈ ·) ⊆ {eYO_0} := fun e he => by
          rcases hsub2 e he with ⟨_, hp⟩ | ⟨rfl, _⟩
          · exact absurd (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).1, hp⟩) (by rw [h0]; simp)
          · exact Finset.mem_singleton_self _
        have := (Finset.card_le_card hsub1).trans (by simp : ({eYO_0} : Finset (Finset ℕ)).card ≤ 1); omega
      · intro h0
        have hsub1 : H.filter (Y i ∈ ·) ⊆ {eYI_0} := fun e he => by
          rcases hsub2 e he with ⟨rfl, _⟩ | ⟨_, hp⟩
          · exact Finset.mem_singleton_self _
          · exact absurd (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).1, hp⟩) (by rw [h0]; simp)
        have := (Finset.card_le_card hsub1).trans (by simp : ({eYI_0} : Finset (Finset ℕ)).card ≤ 1); omega
    · -- `hmaster_slack`: directly `hmaster_pot (H ∩ E_T) ... (vertsOf H) ... 0 2`!
      intro H hH
      have hm := hmaster_pot (H ∩ E_T) Finset.inter_subset_right (vertsOf H)
        (vertsOf_subset_of_subset Finset.inter_subset_left) 0 2 (Or.inl rfl) (Or.inr rfl)
      have hY_cnt : ∑ i : Fin M, (if Y i ∈ vertsOf H then (1 : ℤ) else 0) =
          ((vertsOf H ∩ Finset.univ.image Y).card : ℤ) := by
        have hEq : vertsOf H ∩ Finset.univ.image Y =
            (Finset.univ.filter (fun i : Fin M => Y i ∈ vertsOf H)).image Y := by
          ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hxH, i, hi⟩ => ⟨i, hi.symm ▸ hxH, hi⟩, fun ⟨i, hi, hEq⟩ => ⟨hEq ▸ hi, i, hEq⟩⟩
        rw [hEq, Finset.card_image_of_injective _ hY_inj]; simp [Finset.sum_boole]
      have hp_eq : ∀ (f : Fin 6) (i : Fin M), (H ∩ E_T) ∩ pFam f i = H ∩ pFam f i := fun f i => by
        have hsub : pFam f i ⊆ E_T := fun e he => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          fin_cases f <;> simp [pFam, E_i, he]⟩
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
      dsimp only at hm ⊢
      have hsum_eq :
          ∑ i : Fin M,
            ((if I_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pXI i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑a) - 0 else 0) +
             (if O_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pXO i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑f) - 0 else 0) +
             (if I_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pYI i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑a) - 2 else 0) +
             (if O_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pYO i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑f) - 2 else 0) +
             (if X i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pXI i = ∅ then (0 : ℤ) else 0) +
             (if X i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pXO i = ∅ then (0 : ℤ) else 0) +
             (if Y i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pYI i = ∅ then (2 : ℤ) else 0) +
             (if Y i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pYO i = ∅ then (2 : ℤ) else 0) +
             (if O_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pC i = ∅ then (if ℓ % 4 = 1 then 2 * ((ℓ : ℤ) - 2 * ↑c) else (ℓ : ℤ) - 2 * ↑c) else 0) +
             (if I_v (finNext i) ∈ vertsOf H ∧ (H ∩ E_T) ∩ pC i = ∅ then (if ℓ % 4 = 1 then 0 else (ℓ : ℤ) - 2 * ↑c) else 0)) =
          ∑ i : Fin M,
            ((if I_v i ∈ vertsOf H ∧ H ∩ pXI i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑((ℓ + 2) / 4)) else 0) +
             (if O_v i ∈ vertsOf H ∧ H ∩ pXO i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑((ℓ + 3) / 4)) else 0) +
             (if I_v i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑((ℓ + 2) / 4)) - 2 else 0) +
             (if O_v i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑((ℓ + 3) / 4)) - 2 else 0) +
             (if Y i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then (2 : ℤ) else 0) +
             (if Y i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then (2 : ℤ) else 0) +
             (if O_v i ∈ vertsOf H ∧ H ∩ pC i = ∅ then (if ℓ % 4 = 1 then 2 * ((ℓ : ℤ) - 2 * ↑(ℓ - (ℓ + 2) / 4 - (ℓ + 3) / 4 - 1)) else (ℓ : ℤ) - 2 * ↑(ℓ - (ℓ + 2) / 4 - (ℓ + 3) / 4 - 1)) else 0) +
             (if I_v (finNext i) ∈ vertsOf H ∧ H ∩ pC i = ∅ then (if ℓ % 4 = 1 then 0 else (ℓ : ℤ) - 2 * ↑(ℓ - (ℓ + 2) / 4 - (ℓ + 3) / 4 - 1)) else 0)) := by
        apply Finset.sum_congr rfl; intro i _
        have h0 := hp_eq 0 i; have h1 := hp_eq 1 i; have h2 := hp_eq 2 i; have h3 := hp_eq 3 i; have h5 := hp_eq 5 i
        dsimp only [pFam] at h0 h1 h2 h3 h5
        rw [h0, h1, h2, h3, h5]
        simp only [sub_zero, ite_self, add_zero, a, f, b, c]
      rw [hsum_eq, hY_cnt] at hm
      linarith
  have hord_rev : Function.Injective X → ∀ H ⊆ E_T ∪ E_X, H.Nonempty →
      (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card := by
    intro hX_inj
    have hET_verts_sw : vertsOf E_T ⊆ Finset.univ.image Y ∪ Finset.univ.image X ∪ V_T := fun v hv => by
      have := hET_verts hv; simp only [Finset.mem_union] at this ⊢; tauto
    have hET_union_sw : E_T = Finset.univ.biUnion (fun i : Fin M => pYI i ∪ pYO i ∪ pXI i ∪ pXO i ∪ pB i ∪ pC i) := by
      dsimp only [E_T, E_i]; apply Finset.biUnion_congr rfl; intro i _; ext e
      simp only [Finset.mem_union]
      constructor <;> rintro (((((h | h) | h) | h) | h) | h) <;> simp [h]
    refine cycle_transformer_layer_ordinary hℓ hM hET_simple hEX_simple hET_disj_EX hTourX hX_inj
      hTourY.1 hI_inj hO_inj (fun i j => htag_ne (by decide)) hXY_img_disj.symm hVT_Y_disj.symm hVT_X_disj.symm
      hET_verts_sw hI_in_VT hO_in_VT (hpot_rev hX_inj) hbc_cycle hET_union_sw
      (fun H hH hmd i => by
        have h := hpath_full_all H (hH.trans Finset.subset_union_left) hmd i
        exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2⟩)
      hdeg_at_Y ?_ ?_
    · intro H hH hmd hEX0 i hxH
      have hdeg2 : 2 ≤ (H.filter (X i ∈ ·)).card := hmd (X i) hxH
      let eXI_0 : Finset ℕ := {pathVerts (I_v i) (X i) a (intXI i) ⟨a - 1, by omega⟩, X i}
      let eXO_0 : Finset ℕ := {X i, pathVerts (X i) (O_v i) f (intXO i) ⟨1, by omega⟩}
      have hsub2 : ∀ e ∈ H.filter (X i ∈ ·), e = eXI_0 ∧ e ∈ pXI i ∨ e = eXO_0 ∧ e ∈ pXO i := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heH, hx_in_e⟩
        rcases Finset.mem_union.mp (hH heH) with heT | heX
        · rcases Finset.mem_biUnion.mp heT with ⟨j, _, hej⟩
          simp only [E_i, Finset.mem_union] at hej
          rcases hej with (((((h | h) | h) | h) | h) | h)
          · left
            have hij : j = i := by
              rcases (hpath_sig j).1 e h |>.2 _ hx_in_e with h1 | h1 | ⟨_, h1⟩
              · exact hX_inj h1.symm
              · exact absurd h1.symm (hne_X i 0 j.1)
              · exact absurd h1.symm (hne_X i 2 _)
            subst hij
            rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
            have hma : m.1 = a - 1 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in_e
              rcases hx_in_e with h1 | h1
              · exfalso; unfold pathVerts at h1; dsimp only at h1
                split_ifs at h1
                · exact hne_X j 0 j.1 h1.symm
                · omega
                · exact hne_X j 2 _ h1.symm
              · unfold pathVerts at h1; dsimp only at h1
                rw [dite_eq_right (by omega)] at h1
                by_cases hlast : m.1 + 1 = a
                · omega
                · rw [dite_eq_right hlast] at h1; exact absurd h1.symm (hne_X j 2 _)
            refine ⟨?_, h⟩
            dsimp only [eXI_0]
            have hm1 : (⟨m.1, by omega⟩ : Fin (a + 1)) = ⟨a - 1, by omega⟩ := Fin.ext hma
            have hm2 : pathVerts (I_v j) (X j) a (intXI j) ⟨m.1 + 1, by omega⟩ = X j := by
              unfold pathVerts; dsimp only; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            rw [hm1, hm2]
          · right
            have hij : j = i := by
              rcases (hpath_sig j).2.1 e h |>.2 _ hx_in_e with h1 | h1 | ⟨_, h1⟩
              · exact hX_inj h1.symm
              · exact absurd h1.symm (hne_X i 1 j.1)
              · exact absurd h1.symm (hne_X i 3 _)
            subst hij
            rcases Finset.mem_image.mp h with ⟨m, _, rfl⟩
            have hm0 : m.1 = 0 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in_e
              rcases hx_in_e with h1 | h1
              · unfold pathVerts at h1; dsimp only at h1
                by_cases h0 : m.1 = 0
                · exact h0
                · rw [dite_eq_right h0, dite_eq_right (by omega)] at h1; exact absurd h1.symm (hne_X j 3 _)
              · exfalso; unfold pathVerts at h1; dsimp only at h1
                rw [dite_eq_right (by omega)] at h1
                split_ifs at h1
                · exact hne_X j 1 j.1 h1.symm
                · exact hne_X j 3 _ h1.symm
            refine ⟨?_, h⟩
            dsimp only [eXO_0]
            have hm1 : pathVerts (X j) (O_v j) f (intXO j) ⟨m.1, by omega⟩ = X j := by
              unfold pathVerts; dsimp only; rw [dite_eq_left hm0]
            have hm2 : (⟨m.1 + 1, by omega⟩ : Fin (f + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hm1, hm2]
          · exfalso; rcases (hpath_sig j).2.2.1 e h |>.2 _ hx_in_e with h1 | h1 | ⟨_, h1⟩
            · exact hXY_disj i j h1
            · exact hne_X i 0 j.1 h1.symm
            · exact hne_X i 4 _ h1.symm
          · exfalso; rcases (hpath_sig j).2.2.2.1 e h |>.2 _ hx_in_e with h1 | h1 | ⟨_, h1⟩
            · exact hXY_disj i j h1
            · exact hne_X i 1 j.1 h1.symm
            · exact hne_X i 5 _ h1.symm
          · exfalso; rcases (hpath_sig j).2.2.2.2.1 e h |>.2.2 _ hx_in_e with h1 | h1 | ⟨_, h1⟩
            · exact hne_X i 0 j.1 h1.symm
            · exact hne_X i 1 j.1 h1.symm
            · exact hne_X i 6 _ h1.symm
          · exfalso; rcases (hpath_sig j).2.2.2.2.2 e h |>.2.2 _ hx_in_e with h1 | h1 | ⟨_, h1⟩
            · exact hne_X i 1 j.1 h1.symm
            · exact hne_X i 0 _ h1.symm
            · exact hne_X i 7 _ h1.symm
        · exact absurd (Finset.mem_inter.mpr ⟨heH, heX⟩) (by rw [hEX0]; simp)
      constructor
      · intro h0
        have hsub1 : H.filter (X i ∈ ·) ⊆ {eXO_0} := fun e he => by
          rcases hsub2 e he with ⟨_, hp⟩ | ⟨rfl, _⟩
          · exact absurd (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).1, hp⟩) (by rw [h0]; simp)
          · exact Finset.mem_singleton_self _
        have := (Finset.card_le_card hsub1).trans (by simp : ({eXO_0} : Finset (Finset ℕ)).card ≤ 1); omega
      · intro h0
        have hsub1 : H.filter (X i ∈ ·) ⊆ {eXI_0} := fun e he => by
          rcases hsub2 e he with ⟨rfl, _⟩ | ⟨_, hp⟩
          · exact Finset.mem_singleton_self _
          · exact absurd (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).1, hp⟩) (by rw [h0]; simp)
        have := (Finset.card_le_card hsub1).trans (by simp : ({eXI_0} : Finset (Finset ℕ)).card ≤ 1); omega
    · intro H hH
      have hm := hmaster_pot (H ∩ E_T) Finset.inter_subset_right (vertsOf H)
        (vertsOf_subset_of_subset Finset.inter_subset_left) 2 0 (Or.inr rfl) (Or.inl rfl)
      have hX_cnt : ∑ i : Fin M, (if X i ∈ vertsOf H then (1 : ℤ) else 0) =
          ((vertsOf H ∩ Finset.univ.image X).card : ℤ) := by
        have hEq : vertsOf H ∩ Finset.univ.image X =
            (Finset.univ.filter (fun i : Fin M => X i ∈ vertsOf H)).image X := by
          ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hxH, i, hi⟩ => ⟨i, hi.symm ▸ hxH, hi⟩, fun ⟨i, hi, hEq⟩ => ⟨hEq ▸ hi, i, hEq⟩⟩
        rw [hEq, Finset.card_image_of_injective _ hX_inj]; simp [Finset.sum_boole]
      have hp_eq : ∀ (f : Fin 6) (i : Fin M), (H ∩ E_T) ∩ pFam f i = H ∩ pFam f i := fun f i => by
        have hsub : pFam f i ⊆ E_T := fun e he => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          fin_cases f <;> simp [pFam, E_i, he]⟩
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
      dsimp only at hm ⊢
      have hsum_eq :
          ∑ i : Fin M,
            ((if I_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pXI i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑a) - 2 else 0) +
             (if O_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pXO i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑f) - 2 else 0) +
             (if I_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pYI i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑a) - 0 else 0) +
             (if O_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pYO i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑f) - 0 else 0) +
             (if X i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pXI i = ∅ then (2 : ℤ) else 0) +
             (if X i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pXO i = ∅ then (2 : ℤ) else 0) +
             (if Y i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pYI i = ∅ then (0 : ℤ) else 0) +
             (if Y i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pYO i = ∅ then (0 : ℤ) else 0) +
             (if O_v i ∈ vertsOf H ∧ (H ∩ E_T) ∩ pC i = ∅ then (if ℓ % 4 = 1 then 2 * ((ℓ : ℤ) - 2 * ↑c) else (ℓ : ℤ) - 2 * ↑c) else 0) +
             (if I_v (finNext i) ∈ vertsOf H ∧ (H ∩ E_T) ∩ pC i = ∅ then (if ℓ % 4 = 1 then 0 else (ℓ : ℤ) - 2 * ↑c) else 0)) =
          ∑ i : Fin M,
            ((if I_v i ∈ vertsOf H ∧ H ∩ pYI i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑((ℓ + 2) / 4)) else 0) +
             (if O_v i ∈ vertsOf H ∧ H ∩ pYO i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑((ℓ + 3) / 4)) else 0) +
             (if I_v i ∈ vertsOf H ∧ H ∩ pXI i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑((ℓ + 2) / 4)) - 2 else 0) +
             (if O_v i ∈ vertsOf H ∧ H ∩ pXO i = ∅ then 2 * ((ℓ : ℤ) - 2 * ↑((ℓ + 3) / 4)) - 2 else 0) +
             (if X i ∈ vertsOf H ∧ H ∩ pXI i = ∅ then (2 : ℤ) else 0) +
             (if X i ∈ vertsOf H ∧ H ∩ pXO i = ∅ then (2 : ℤ) else 0) +
             (if O_v i ∈ vertsOf H ∧ H ∩ pC i = ∅ then (if ℓ % 4 = 1 then 2 * ((ℓ : ℤ) - 2 * ↑(ℓ - (ℓ + 2) / 4 - (ℓ + 3) / 4 - 1)) else (ℓ : ℤ) - 2 * ↑(ℓ - (ℓ + 2) / 4 - (ℓ + 3) / 4 - 1)) else 0) +
             (if I_v (finNext i) ∈ vertsOf H ∧ H ∩ pC i = ∅ then (if ℓ % 4 = 1 then 0 else (ℓ : ℤ) - 2 * ↑(ℓ - (ℓ + 2) / 4 - (ℓ + 3) / 4 - 1)) else 0)) := by
        apply Finset.sum_congr rfl; intro i _
        have h0 := hp_eq 0 i; have h1 := hp_eq 1 i; have h2 := hp_eq 2 i; have h3 := hp_eq 3 i; have h5 := hp_eq 5 i
        dsimp only [pFam] at h0 h1 h2 h3 h5
        rw [h0, h1, h2, h3, h5]
        simp only [sub_zero, ite_self, add_zero, a, f, b, c]
        ring
      rw [hsum_eq, hX_cnt] at hm
      linarith
  exact ⟨E_T, V_T, H_T, B_L, B_R, hET_simple, hHT_sub, hVT_tags, hET_verts, hET_ge,
    hET_disj_EX, hET_disj_EY, hVT_card, hBL_decomp, hBR_decomp, hpot_stand, hpot_fwd, hpot_rev,
    hord_fwd, hord_rev⟩

set_option maxHeartbeats 1200000 in
/-- **Full Transformer-Chain `C_ℓ`-Absorber for `ℓ ≥ 4` (`CYCLES.md` §§2–3):**
For every `ℓ ≥ 4`, `t ≥ 2`, and `C_ℓ`-divisible leave `(E_L, V_L)` on `ℕ`, constructs an explicit
`C_ℓ`-absorber `(E_A, V_A, B₁, B₂)` with:
- `DensLe E_A V_L ((ℓ : ℝ) / ((ℓ : ℝ) - 2) + 3 / (((ℓ : ℝ) - 2) * (t : ℝ)))` (both rooted AND ordinary 2-density!),
- linear-in-`m` vertex count `V_A.card ≤ V_L.card + 2 * ℓ * V_L.card + 1 + (2 * ℓ + 2) * t * (E_L.card + 4 * ℓ * V_L.card + 2)`! -/
theorem exists_cycle_absorber_ge_four {ℓ t : ℕ} (hℓ : 4 ≤ ℓ) (ht : 2 ≤ t)
    {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ} (hDiv : IsCycleDivisible ℓ E_L V_L) :
    ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset (Finset ℕ))),
      V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧
      V_A.card ≤ V_L.card + 2 * ℓ * V_L.card + 1 + (2 * ℓ + 2) * t * (E_L.card + 4 * ℓ * V_L.card + 2) ∧
      IsCycleAbsorber ℓ E_L E_A V_L B₁ B₂ ∧
      DensLe E_A V_L ((ℓ : ℝ) / ((ℓ : ℝ) - 2) + 3 / (((ℓ : ℝ) - 2) * (t : ℝ))) := by
  classical
  -- Handle `E_L = ∅` trivially:
  by_cases hEL_empty : E_L = ∅
  · subst hEL_empty
    refine ⟨∅, V_L, ∅, ∅, Subset.rfl, by simp [vertsOf], by omega, ?_, ?_⟩
    · refine ⟨hDiv.1, by simp [IsSimpleEdgeSet], hDiv.2.1, by simp, by simp,
        ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩⟩
    · refine ⟨fun E_H hH hUne => ?_, fun E_H hH h3 => ?_⟩
      · have : E_H = ∅ := Finset.subset_empty.mp hH
        subst this; simp [vertsOf] at hUne
      · have : E_H = ∅ := Finset.subset_empty.mp hH
        subst this; simp [vertsOf] at h3
  have hEL_ne : E_L.Nonempty := Finset.ne_empty_iff_nonempty.mp hEL_empty
  -- Step 1: Padding `Z` strictly above `V_L`:
  let baseZ : ℕ := V_L.sup id + 1
  have hbaseZ : ∀ v ∈ V_L, v < baseZ := fun v hv =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
  obtain ⟨E_Z, B_Z, V_Z, hEZ_s, hEZ_verts, hVZ_disj, hVZ_ge, hEZ_no_VL, hEL_EZ_disj,
    hBZ_decomp, hVZ_card, hUnion_ge, hUnion_dvd, hUnion_even, hUnion_conn, hEZ_pot, hEZ_ord⟩ :=
    exists_cycle_padding_Z hℓ hDiv hEL_ne baseZ hbaseZ
  let E₀ : Finset (Finset ℕ) := E_L ∪ E_Z
  have hE0_simple : IsSimpleEdgeSet E₀ := fun e he => (Finset.mem_union.mp he).elim (hDiv.1 e) (hEZ_s e)
  have hE0_ne : E₀.Nonempty := hEL_ne.mono Finset.subset_union_left
  -- Step 2: Euler tour `X₀ : Fin M → ℕ` of `E₀`:
  obtain ⟨hM3, X₀, hTour0⟩ := exists_euler_tour_of_connected_even hE0_simple hE0_ne hUnion_conn hUnion_even
  let M : ℕ := E₀.card
  have hM_ge : 2 * ℓ ≤ M := hUnion_ge
  have hM_dvd : ℓ ∣ M := hUnion_dvd
  let K : ℕ := M / ℓ
  have hMK : K * ℓ = M := Nat.div_mul_cancel hM_dvd
  have hK_ge : 2 ≤ K := by
    have : 2 * ℓ ≤ K * ℓ := by rw [hMK]; exact hM_ge
    nlinarith
  have hM_le : M ≤ E_L.card + 4 * ℓ * V_L.card + 2 := by
    have hEZ_c : E_Z.card ≤ 4 * ℓ * V_L.card + 2 := by
      have h1 := hEZ_pot E_Z Subset.rfl
      have h2 : (vertsOf E_Z ∩ V_Z).card ≤ V_Z.card := Finset.card_le_card Finset.inter_subset_right
      have h3 : ℓ ≤ 2 * (ℓ - 2) := by omega
      have h4 : (ℓ - 2) * E_Z.card ≤ (ℓ - 2) * (2 * V_Z.card) := by nlinarith
      have h5 : E_Z.card ≤ 2 * V_Z.card := Nat.le_of_mul_le_mul_left h4 (by omega)
      have h2VZ : 2 * (2 * ℓ * V_L.card + 1) = 4 * ℓ * V_L.card + 2 := by ring
      have := hVZ_card
      omega
    rw [show M = E_L.card + E_Z.card from Finset.card_union_of_disjoint hEL_EZ_disj]; omega
  -- Step 3: Bouquet `X_t` strictly above `V_L ∪ V_Z`:
  let baseB : ℕ := (V_L ∪ V_Z).sup id + 1
  have hlt_baseB : ∀ v ∈ V_L ∪ V_Z, v < baseB := fun v hv =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
  obtain ⟨E_B, B_B, V_B, Y_B_raw, hEB_s, hEB_verts, hVB_ge, hVB_card, hBB_decomp, hTourB_raw, hEB_pot, hEB_ord⟩ :=
    exists_cycle_bouquet hℓ hK_ge baseB
  -- Cast `Y_B_raw : Fin (K * ℓ) → ℕ` to `Fin M → ℕ`:
  let Y_B : Fin M → ℕ := fun i => Y_B_raw ⟨i.1, hMK.symm ▸ i.2⟩
  have hTourB : IsEulerTour E_B Y_B := by
    refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
    · have h1 := hTourB_raw.1 ⟨i.1, hMK.symm ▸ i.2⟩
      have hfn : finNext (⟨i.1, hMK.symm ▸ i.2⟩ : Fin (K * ℓ)) = ⟨(finNext i).1, hMK.symm ▸ (finNext i).2⟩ := by
        apply Fin.ext; dsimp [finNext]; rw [hMK]
      simpa [Y_B, hfn] using h1
    · have hfn : ∀ r : Fin M, finNext (⟨r.1, hMK.symm ▸ r.2⟩ : Fin (K * ℓ)) =
          ⟨(finNext r).1, hMK.symm ▸ (finNext r).2⟩ := fun r => Fin.ext (by dsimp [finNext]; rw [hMK])
      have hij' : ({Y_B_raw ⟨i.1, hMK.symm ▸ i.2⟩, Y_B_raw (finNext ⟨i.1, hMK.symm ▸ i.2⟩)} : Finset ℕ) =
          {Y_B_raw ⟨j.1, hMK.symm ▸ j.2⟩, Y_B_raw (finNext ⟨j.1, hMK.symm ▸ j.2⟩)} := by
        simpa [Y_B, hfn] using hij
      exact Fin.ext (Fin.mk.inj (hTourB_raw.2.1 hij'))
    · rw [← hTourB_raw.2.2]
      ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hfn : ∀ r : Fin M, finNext (⟨r.1, hMK.symm ▸ r.2⟩ : Fin (K * ℓ)) =
          ⟨(finNext r).1, hMK.symm ▸ (finNext r).2⟩ := fun r => Fin.ext (by dsimp [finNext]; rw [hMK])
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, hMK.symm ▸ i.2⟩, by simp [Y_B, hfn]⟩
      · rintro ⟨i, rfl⟩
        refine ⟨⟨i.1, hMK ▸ i.2⟩, ?_⟩
        have hmod_eq : ∀ a : ℕ, a % M = a % (K * ℓ) := fun a => by rw [hMK]
        have h2 : Y_B (finNext ⟨i.1, hMK ▸ i.2⟩) = Y_B_raw (finNext i) :=
          congrArg Y_B_raw (Fin.ext (hmod_eq (i.1 + 1)))
        rw [h2]
  -- Step 4: Fresh simple `M`-cycles `X_1, ..., X_{t-1}` strictly above `V_L ∪ V_Z ∪ V_B`:
  let baseC : ℕ := (V_L ∪ V_Z ∪ V_B).sup id + 1
  have hlt_baseC : ∀ v ∈ V_L ∪ V_Z ∪ V_B, v < baseC := fun v hv =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
  let cycF (k : ℕ) (i : Fin M) : ℕ := freshVtx baseC k i.1
  have hcycF_inj : ∀ k, Function.Injective (cycF k) := fun k _ _ h => Fin.ext (freshVtx_inj h).2
  let E_cyc (k : ℕ) : Finset (Finset ℕ) := cycleEdgesEmb ⟨cycF k, hcycF_inj k⟩
  let V_cyc (k : ℕ) : Finset ℕ := Finset.univ.image (cycF k)
  have hTourC : ∀ k, IsEulerTour (E_cyc k) (cycF k) := fun k =>
    ⟨fun i h => finNext_ne_self (by omega) i (hcycF_inj k h).symm,
     finNext_edge_inj (by omega) ⟨cycF k, hcycF_inj k⟩, rfl⟩
  -- Tour family `tours : Fin (t + 1) → (Fin M → ℕ)` and edge sets `Etours : Fin (t + 1) → Finset (Finset ℕ)`:
  let tours (k : Fin (t + 1)) : Fin M → ℕ :=
    if k.1 = 0 then X₀ else if k.1 = t then Y_B else cycF k.1
  let Etours (k : Fin (t + 1)) : Finset (Finset ℕ) :=
    if k.1 = 0 then E₀ else if k.1 = t then E_B else E_cyc k.1
  have hTour_all : ∀ k : Fin (t + 1), IsEulerTour (Etours k) (tours k) := by
    intro k; dsimp only [tours, Etours]; split_ifs with h0 h1
    · exact hTour0
    · exact hTourB
    · exact hTourC k.1
  -- Vertex containment of `tours k`:
  have htours_mem : ∀ (k : Fin (t + 1)) (i : Fin M),
      if k.1 = 0 then tours k i ∈ V_L ∪ V_Z
      else if k.1 = t then tours k i ∈ V_B
      else tours k i ∈ V_cyc k.1 := by
    intro k i; dsimp only [tours]; split_ifs with h0 h1
    · have he : ({X₀ i, X₀ (finNext i)} : Finset ℕ) ∈ E₀ := by
        have h1 : ({X₀ i, X₀ (finNext i)} : Finset ℕ) ∈
            (Finset.univ : Finset (Fin M)).image (fun j : Fin M => ({X₀ j, X₀ (finNext j)} : Finset ℕ)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rwa [hTour0.2.2] at h1
      have hv : X₀ i ∈ vertsOf E₀ := mem_vertsOf_iff.mpr ⟨_, he, by simp⟩
      rw [vertsOf_union] at hv
      rcases Finset.mem_union.mp hv with hL | hZ
      · exact Finset.mem_union_left _ (hDiv.2.1 hL)
      · exact hEZ_verts hZ
    · have he : ({Y_B i, Y_B (finNext i)} : Finset ℕ) ∈ E_B := by
        have h1 : ({Y_B i, Y_B (finNext i)} : Finset ℕ) ∈
            (Finset.univ : Finset (Fin M)).image (fun j : Fin M => ({Y_B j, Y_B (finNext j)} : Finset ℕ)) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rwa [hTourB.2.2] at h1
      exact hEB_verts (mem_vertsOf_iff.mpr ⟨_, he, by simp⟩)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have htours_disj : ∀ k₁ k₂ : Fin (t + 1), k₁ ≠ k₂ → ∀ i j : Fin M, tours k₁ i ≠ tours k₂ j := by
    intro k₁ k₂ hne i j hEq
    have h1 := htours_mem k₁ i; have h2 := htours_mem k₂ j
    split_ifs at h1 h2 with a0 b0 b1 a1 b2 b3
    · exact hne (Fin.ext (by omega))
    · exact Nat.not_lt.mpr (hVB_ge _ h2) (hEq ▸ hlt_baseB _ h1)
    · rcases Finset.mem_image.mp h2 with ⟨r, _, hr⟩
      have hlt : freshVtx baseC k₂.1 r.1 < baseC := by
        rw [show freshVtx baseC k₂.1 r.1 = tours k₂ j from hr, ← hEq]
        exact hlt_baseC _ (Finset.mem_union_left _ h1)
      exact Nat.not_lt.mpr (freshVtx_ge baseC k₂.1 r.1) hlt
    · exact Nat.not_lt.mpr (hVB_ge _ h1) (hEq.symm ▸ hlt_baseB _ h2)
    · exact hne (Fin.ext (by omega))
    · rcases Finset.mem_image.mp h2 with ⟨r, _, hr⟩
      have hlt : freshVtx baseC k₂.1 r.1 < baseC := by
        rw [show freshVtx baseC k₂.1 r.1 = tours k₂ j from hr, ← hEq]
        exact hlt_baseC _ (Finset.mem_union_right _ h1)
      exact Nat.not_lt.mpr (freshVtx_ge baseC k₂.1 r.1) hlt
    · rcases Finset.mem_image.mp h1 with ⟨r, _, hr⟩
      have hlt : freshVtx baseC k₁.1 r.1 < baseC := by
        rw [show freshVtx baseC k₁.1 r.1 = tours k₁ i from hr, hEq]
        exact hlt_baseC _ (Finset.mem_union_left _ h2)
      exact Nat.not_lt.mpr (freshVtx_ge baseC k₁.1 r.1) hlt
    · rcases Finset.mem_image.mp h1 with ⟨r, _, hr⟩
      have hlt : freshVtx baseC k₁.1 r.1 < baseC := by
        rw [show freshVtx baseC k₁.1 r.1 = tours k₁ i from hr, hEq]
        exact hlt_baseC _ (Finset.mem_union_right _ h2)
      exact Nat.not_lt.mpr (freshVtx_ge baseC k₁.1 r.1) hlt
    · rcases Finset.mem_image.mp h1 with ⟨r₁, _, hr1⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, _, hr2⟩
      exact hne (Fin.ext (freshVtx_inj (hr1.trans (hEq.trans hr2.symm))).1)
  -- Step 5: Build all `t` transformers `T_0, ..., T_{t-1}` at `baseT` with disjoint tag blocks `10 * k`!
  let allTourV : Finset ℕ := (V_L ∪ V_Z ∪ V_B) ∪ (Finset.univ : Finset (Fin (t + 1))).biUnion (fun k => Finset.univ.image (tours k))
  let baseT : ℕ := allTourV.sup id + 1
  have hlt_baseT : ∀ v ∈ allTourV, v < baseT := fun v hv =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
  have htours_lt_baseT : ∀ (k : Fin (t + 1)) (i : Fin M), tours k i < baseT := fun k i =>
    hlt_baseT _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
  -- Apply `exists_cycle_transformer` to each `k : Fin t` via `Classical.choose`:
  have hex_T : ∀ k : Fin t,
      ∃ (E_T : Finset (Finset ℕ)) (V_T H_T : Finset ℕ) (B_L B_R : Finset (Finset (Finset ℕ))),
        IsSimpleEdgeSet E_T ∧ H_T ⊆ V_T ∧
        (∀ v ∈ V_T, ∃ r < 8, ∃ idx, v = freshVtx baseT (10 * k.1 + r) idx) ∧
        vertsOf E_T ⊆ Finset.univ.image (tours ⟨k.1, by omega⟩) ∪
          Finset.univ.image (tours ⟨k.1 + 1, by omega⟩) ∪ V_T ∧
        (∀ e ∈ E_T, ∃ v ∈ e, baseT ≤ v) ∧
        Disjoint E_T (Etours ⟨k.1, by omega⟩) ∧
        Disjoint E_T (Etours ⟨k.1 + 1, by omega⟩) ∧
        V_T.card ≤ 2 * ℓ * M ∧
        IsCycleDecomp ℓ (E_T ∪ Etours ⟨k.1, by omega⟩) B_L ∧
        IsCycleDecomp ℓ (E_T ∪ Etours ⟨k.1 + 1, by omega⟩) B_R ∧
        (∀ H ⊆ E_T, (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ V_T).card + (vertsOf H ∩ H_T).card) ∧
        (Function.Injective (tours ⟨k.1 + 1, by omega⟩) → ∀ H ⊆ E_T ∪ Etours ⟨k.1 + 1, by omega⟩,
          (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ (V_T ∪ Finset.univ.image (tours ⟨k.1 + 1, by omega⟩))).card) ∧
        (Function.Injective (tours ⟨k.1, by omega⟩) → ∀ H ⊆ E_T ∪ Etours ⟨k.1, by omega⟩,
          (ℓ - 2) * H.card ≤ ℓ * (vertsOf H ∩ (V_T ∪ Finset.univ.image (tours ⟨k.1, by omega⟩))).card) ∧
        (Function.Injective (tours ⟨k.1 + 1, by omega⟩) → ∀ H ⊆ E_T ∪ Etours ⟨k.1 + 1, by omega⟩, H.Nonempty →
          (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card) ∧
        (Function.Injective (tours ⟨k.1, by omega⟩) → ∀ H ⊆ E_T ∪ Etours ⟨k.1, by omega⟩, H.Nonempty →
          (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card) := by
    intro k
    exact exists_cycle_transformer hℓ hM_ge (hTour_all ⟨k.1, by omega⟩) (hTour_all ⟨k.1 + 1, by omega⟩)
      (htours_disj ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ (fun h => by have := Fin.mk.inj h; omega))
      baseT (10 * k.1) (htours_lt_baseT ⟨k.1, by omega⟩) (htours_lt_baseT ⟨k.1 + 1, by omega⟩)
  choose ET VT HT BL BR hET_s hHT_sub hVT_tags hET_verts hET_ge hET_dL hET_dR hVT_card
    hBL_dec hBR_dec hpot_st hpot_fw hpot_rv hord_fw hord_rv using hex_T
  -- Step 6: Assemble `E_A`, `V_A`, `B₁`, `B₂`!
  let midIdx : Finset (Fin (t + 1)) := Finset.univ.filter (fun k : Fin (t + 1) => 0 < k.1 ∧ k.1 < t)
  let E_mid : Finset (Finset ℕ) := midIdx.biUnion Etours
  let E_trans : Finset (Finset ℕ) := Finset.univ.biUnion ET
  let E_A : Finset (Finset ℕ) := E_Z ∪ E_B ∪ E_mid ∪ E_trans
  let V_mid : Finset ℕ := midIdx.biUnion (fun k => V_cyc k.1)
  let V_trans : Finset ℕ := Finset.univ.biUnion VT
  let V_A : Finset ℕ := V_L ∪ V_Z ∪ V_B ∪ V_mid ∪ V_trans
  let B₁ : Finset (Finset (Finset ℕ)) := B_Z ∪ Finset.univ.biUnion BR
  let B₂ : Finset (Finset (Finset ℕ)) := Finset.univ.biUnion BL ∪ B_B
  -- Pairwise disjointness of all edge components (`E_L, E_Z, E_B, E_cyc k, ET k`):
  have hVT_disj_allTour : ∀ k : Fin t, Disjoint (VT k) allTourV := by
    intro k; rw [Finset.disjoint_left]; intro v hvT hvA
    obtain ⟨r, _, idx, rfl⟩ := hVT_tags k v hvT
    exact Nat.not_lt.mpr (freshVtx_ge baseT _ _) (hlt_baseT _ hvA)
  have hVT_disj_VT : ∀ k₁ k₂ : Fin t, k₁ ≠ k₂ → Disjoint (VT k₁) (VT k₂) := by
    intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro v hv1 hv2
    obtain ⟨r₁, hr1, i₁, rfl⟩ := hVT_tags k₁ v hv1
    obtain ⟨r₂, hr2, i₂, hEq⟩ := hVT_tags k₂ _ hv2
    have := (freshVtx_inj hEq).1
    exact hne (Fin.ext (by omega))
  have hET_disj_ET : ∀ k₁ k₂ : Fin t, k₁ ≠ k₂ → Disjoint (ET k₁) (ET k₂) := by
    intro k₁ k₂ hne; rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨v, hve, hvge⟩ := hET_ge k₁ e he1
    have hv1 := hET_verts k₁ (mem_vertsOf_iff.mpr ⟨e, he1, hve⟩)
    have hv2 := hET_verts k₂ (mem_vertsOf_iff.mpr ⟨e, he2, hve⟩)
    have hvT1 : v ∈ VT k₁ := by
      rcases Finset.mem_union.mp hv1 with h | h
      · exfalso; rcases Finset.mem_union.mp h with h' | h' <;>
        · rcases Finset.mem_image.mp h' with ⟨i, _, rfl⟩
          exact Nat.not_lt.mpr hvge (htours_lt_baseT _ i)
      · exact h
    have hvT2 : v ∈ VT k₂ := by
      rcases Finset.mem_union.mp hv2 with h | h
      · exfalso; rcases Finset.mem_union.mp h with h' | h' <;>
        · rcases Finset.mem_image.mp h' with ⟨i, _, rfl⟩
          exact Nat.not_lt.mpr hvge (htours_lt_baseT _ i)
      · exact h
    exact Finset.disjoint_left.mp (hVT_disj_VT k₁ k₂ hne) hvT1 hvT2
  have hET_disj_Etour : ∀ (k : Fin t) (m : Fin (t + 1)), Disjoint (ET k) (Etours m) := by
    intro k m; rw [Finset.disjoint_left]; intro e heT heM
    obtain ⟨v, hve, hvge⟩ := hET_ge k e heT
    rw [← (hTour_all m).2.2] at heM
    rcases Finset.mem_image.mp heM with ⟨i, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact Nat.not_lt.mpr hvge (htours_lt_baseT m i)
    · exact Nat.not_lt.mpr hvge (htours_lt_baseT m (finNext i))
  have hEtour_disj : ∀ m₁ m₂ : Fin (t + 1), m₁ ≠ m₂ → Disjoint (Etours m₁) (Etours m₂) := by
    intro m₁ m₂ hne; rw [Finset.disjoint_left]; intro e he1 he2
    rw [← (hTour_all m₁).2.2] at he1; rw [← (hTour_all m₂).2.2] at he2
    rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨j, _, hEq⟩
    have hmem : tours m₁ i ∈ ({tours m₂ j, tours m₂ (finNext j)} : Finset ℕ) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact htours_disj m₁ m₂ hne i j h
    · exact htours_disj m₁ m₂ hne i (finNext j) h
  -- Note `Etours 0 = E₀ = E_L ∪ E_Z` and `Etours t = E_B`:
  have hEtour_0 : Etours ⟨0, by omega⟩ = E_L ∪ E_Z := by simp [Etours, E₀]
  have hEtour_t : Etours ⟨t, by omega⟩ = E_B := by simp [Etours, show ¬ (t = 0) by omega]
  have hEZ_sub_E0 : E_Z ⊆ Etours ⟨0, by omega⟩ := by rw [hEtour_0]; exact Finset.subset_union_right
  have hEL_sub_E0 : E_L ⊆ Etours ⟨0, by omega⟩ := by rw [hEtour_0]; exact Finset.subset_union_left
  -- Check `IsCycleAbsorber`:
  have hEA_simple : IsSimpleEdgeSet E_A := by
    intro e he
    simp only [E_A, Finset.mem_union] at he
    rcases he with ((h | h) | h) | h
    · exact hEZ_s e h
    · exact hEB_s e h
    · rcases Finset.mem_biUnion.mp h with ⟨k, hk, hek⟩
      have h0 : ¬ (k.1 = 0) := by have := (Finset.mem_filter.mp hk).2; omega
      have h1 : ¬ (k.1 = t) := by have := (Finset.mem_filter.mp hk).2; omega
      simp only [Etours, h0, h1, ↓reduceIte] at hek
      exact isCycle_simple ⟨by omega, ⟨cycF k.1, hcycF_inj k.1⟩, rfl⟩ e hek
    · rcases Finset.mem_biUnion.mp h with ⟨k, _, hek⟩
      exact hET_s k e hek
  have hEA_no_VL : ∀ e ∈ E_A, ¬ (e ⊆ V_L) := by
    intro e he hsub
    simp only [E_A, Finset.mem_union] at he
    rcases he with ((h | h) | h) | h
    · exact hEZ_no_VL e h hsub
    · obtain ⟨u, _, _, rfl⟩ := edge_eq_pair (hEB_s e h)
      have huB : u ∈ V_B := hEB_verts (mem_vertsOf_iff.mpr ⟨_, h, by simp⟩)
      exact Nat.not_lt.mpr (hVB_ge u huB) (hlt_baseB u (Finset.mem_union_left _ (hsub (by simp))))
    · rcases Finset.mem_biUnion.mp h with ⟨k, hk, hek⟩
      have h0 : ¬ (k.1 = 0) := by have := (Finset.mem_filter.mp hk).2; omega
      have h1 : ¬ (k.1 = t) := by have := (Finset.mem_filter.mp hk).2; omega
      simp only [Etours, h0, h1, ↓reduceIte] at hek
      rcases Finset.mem_image.mp hek with ⟨i, _, rfl⟩
      have hiL : cycF k.1 i ∈ V_L := hsub (by simp)
      exact Nat.not_lt.mpr (freshVtx_ge baseC k.1 i.1)
        (hlt_baseC _ (Finset.mem_union_left _ (Finset.mem_union_left _ hiL)))
    · rcases Finset.mem_biUnion.mp h with ⟨k, _, hek⟩
      obtain ⟨v, hve, hvge⟩ := hET_ge k e hek
      exact Nat.not_lt.mpr hvge
        (hlt_baseT v (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hsub hve)))))
  have hEL_EA_disj : Disjoint E_L E_A := by
    rw [Finset.disjoint_left]; intro e heL heA
    exact hEA_no_VL e heA fun x hx => hDiv.2.1 (mem_vertsOf_iff.mpr ⟨e, heL, hx⟩)
  -- Verify `IsCycleDecomp ℓ E_A B₁`:
  have hB1_decomp : IsCycleDecomp ℓ E_A B₁ := by
    -- Helper: `Finset.univ.biUnion BR` decomposes `E_trans ∪ E_B ∪ E_mid`:
    have hBR_union : IsCycleDecomp ℓ (E_trans ∪ E_B ∪ E_mid) (Finset.univ.biUnion BR) := by
      refine ⟨?_, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_biUnion.mp hC with ⟨k, _, hCk⟩
        exact (hBR_dec k).1 C hCk
      · ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq, Finset.mem_union,
          E_trans, E_mid, midIdx, Finset.mem_filter]
        constructor
        · rintro ⟨C, ⟨k, hCk⟩, heC⟩
          have heU : e ∈ ET k ∪ Etours ⟨k.1 + 1, by omega⟩ := by
            rw [← (hBR_dec k).2.1]; exact Finset.mem_biUnion.mpr ⟨C, hCk, heC⟩
          rcases Finset.mem_union.mp heU with hT | hTour
          · exact Or.inl (Or.inl ⟨k, hT⟩)
          · by_cases hkt : k.1 + 1 = t
            · left; right; have : (⟨k.1 + 1, by omega⟩ : Fin (t + 1)) = ⟨t, by omega⟩ := Fin.ext hkt
              rwa [this, hEtour_t] at hTour
            · right; exact ⟨⟨k.1 + 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hTour⟩
        · rintro ((⟨k, heT⟩ | heB) | ⟨m, ⟨hm0, hmt⟩, heM⟩)
          · have heU : e ∈ (BR k).biUnion id := by rw [(hBR_dec k).2.1]; exact Finset.mem_union_left _ heT
            rcases Finset.mem_biUnion.mp heU with ⟨C, hCk, heC⟩
            exact ⟨C, ⟨k, hCk⟩, heC⟩
          · have heU : e ∈ (BR ⟨t - 1, by omega⟩).biUnion id := by
              rw [(hBR_dec ⟨t - 1, by omega⟩).2.1]
              have hEq : (⟨(⟨t - 1, by omega⟩ : Fin t).1 + 1, by omega⟩ : Fin (t + 1)) = ⟨t, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hEq, hEtour_t]; exact Finset.mem_union_right _ heB
            rcases Finset.mem_biUnion.mp heU with ⟨C, hCk, heC⟩
            exact ⟨C, ⟨⟨t - 1, by omega⟩, hCk⟩, heC⟩
          · have heU : e ∈ (BR ⟨m.1 - 1, by omega⟩).biUnion id := by
              rw [(hBR_dec ⟨m.1 - 1, by omega⟩).2.1]
              have hEq : (⟨(⟨m.1 - 1, by omega⟩ : Fin t).1 + 1, by omega⟩ : Fin (t + 1)) = m :=
                Fin.ext (by dsimp; omega)
              rw [hEq]; exact Finset.mem_union_right _ heM
            rcases Finset.mem_biUnion.mp heU with ⟨C, hCk, heC⟩
            exact ⟨C, ⟨⟨m.1 - 1, by omega⟩, hCk⟩, heC⟩
      · intro C₁ h1 C₂ h2 hne
        rcases Finset.mem_biUnion.mp h1 with ⟨k₁, _, hC1⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨k₂, _, hC2⟩
        by_cases hk : k₁ = k₂
        · subst hk; exact (hBR_dec k₁).2.2 C₁ hC1 C₂ hC2 hne
        · have hsub1 : C₁ ⊆ ET k₁ ∪ Etours ⟨k₁.1 + 1, by omega⟩ := fun e he => by
            rw [← (hBR_dec k₁).2.1]; exact Finset.mem_biUnion.mpr ⟨C₁, hC1, he⟩
          have hsub2 : C₂ ⊆ ET k₂ ∪ Etours ⟨k₂.1 + 1, by omega⟩ := fun e he => by
            rw [← (hBR_dec k₂).2.1]; exact Finset.mem_biUnion.mpr ⟨C₂, hC2, he⟩
          refine Disjoint.mono hsub1 hsub2 ?_
          exact Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hET_disj_ET k₁ k₂ hk, hET_disj_Etour k₁ _⟩,
             Finset.disjoint_union_right.mpr ⟨(hET_disj_Etour k₂ _).symm,
               hEtour_disj _ _ fun h => hk (Fin.ext (by have := Fin.mk.inj h; omega))⟩⟩
    have hEZ_disj_rest : Disjoint E_Z (E_trans ∪ E_B ∪ E_mid) := by
      refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.disjoint_right]; intro e heT heZ
        rcases Finset.mem_biUnion.mp heT with ⟨k, _, hek⟩
        exact Finset.disjoint_left.mp (hET_disj_Etour k ⟨0, by omega⟩) hek (hEZ_sub_E0 heZ)
      · exact (hEtour_disj ⟨0, by omega⟩ ⟨t, by omega⟩ (fun h => by have := Fin.mk.inj h; omega)).mono
          hEZ_sub_E0 (by rw [hEtour_t])
      · rw [Finset.disjoint_right]; intro e heM heZ
        rcases Finset.mem_biUnion.mp heM with ⟨m, hm, hem⟩
        have hm0 : m ≠ ⟨0, by omega⟩ := fun h => by
          have hmf := (Finset.mem_filter.mp hm).2; rw [h] at hmf; dsimp at hmf; omega
        exact Finset.disjoint_left.mp (hEtour_disj ⟨0, by omega⟩ m hm0.symm) (hEZ_sub_E0 heZ) hem
    have hEq_EA : E_A = E_Z ∪ (E_trans ∪ E_B ∪ E_mid) := by
      ext e; simp only [E_A, Finset.mem_union]; tauto
    rw [hEq_EA]
    exact isCycleDecomp_union hBZ_decomp hBR_union hEZ_disj_rest
  -- Verify `IsCycleDecomp ℓ (E_A ∪ E_L) B₂`:
  have hB2_decomp : IsCycleDecomp ℓ (E_A ∪ E_L) B₂ := by
    have hBL_union : IsCycleDecomp ℓ (E_trans ∪ E₀ ∪ E_mid) (Finset.univ.biUnion BL) := by
      refine ⟨?_, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_biUnion.mp hC with ⟨k, _, hCk⟩
        exact (hBL_dec k).1 C hCk
      · ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, id_eq, Finset.mem_union,
          E_trans, E_mid, midIdx, Finset.mem_filter]
        constructor
        · rintro ⟨C, ⟨k, hCk⟩, heC⟩
          have heU : e ∈ ET k ∪ Etours ⟨k.1, by omega⟩ := by
            rw [← (hBL_dec k).2.1]; exact Finset.mem_biUnion.mpr ⟨C, hCk, heC⟩
          rcases Finset.mem_union.mp heU with hT | hTour
          · exact Or.inl (Or.inl ⟨k, hT⟩)
          · by_cases hk0 : k.1 = 0
            · left; right; have : (⟨k.1, by omega⟩ : Fin (t + 1)) = ⟨0, by omega⟩ := Fin.ext hk0
              rwa [this, hEtour_0] at hTour
            · right; exact ⟨⟨k.1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hTour⟩
        · rintro ((⟨k, heT⟩ | he0) | ⟨m, ⟨hm0, hmt⟩, heM⟩)
          · have heU : e ∈ (BL k).biUnion id := by rw [(hBL_dec k).2.1]; exact Finset.mem_union_left _ heT
            rcases Finset.mem_biUnion.mp heU with ⟨C, hCk, heC⟩
            exact ⟨C, ⟨k, hCk⟩, heC⟩
          · have heU : e ∈ (BL ⟨0, by omega⟩).biUnion id := by
              rw [(hBL_dec ⟨0, by omega⟩).2.1, hEtour_0]; exact Finset.mem_union_right _ he0
            rcases Finset.mem_biUnion.mp heU with ⟨C, hCk, heC⟩
            exact ⟨C, ⟨⟨0, by omega⟩, hCk⟩, heC⟩
          · have heU : e ∈ (BL ⟨m.1, by omega⟩).biUnion id := by
              rw [(hBL_dec ⟨m.1, by omega⟩).2.1]; exact Finset.mem_union_right _ heM
            rcases Finset.mem_biUnion.mp heU with ⟨C, hCk, heC⟩
            exact ⟨C, ⟨⟨m.1, by omega⟩, hCk⟩, heC⟩
      · intro C₁ h1 C₂ h2 hne
        rcases Finset.mem_biUnion.mp h1 with ⟨k₁, _, hC1⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨k₂, _, hC2⟩
        by_cases hk : k₁ = k₂
        · subst hk; exact (hBL_dec k₁).2.2 C₁ hC1 C₂ hC2 hne
        · have hsub1 : C₁ ⊆ ET k₁ ∪ Etours ⟨k₁.1, by omega⟩ := fun e he => by
            rw [← (hBL_dec k₁).2.1]; exact Finset.mem_biUnion.mpr ⟨C₁, hC1, he⟩
          have hsub2 : C₂ ⊆ ET k₂ ∪ Etours ⟨k₂.1, by omega⟩ := fun e he => by
            rw [← (hBL_dec k₂).2.1]; exact Finset.mem_biUnion.mpr ⟨C₂, hC2, he⟩
          refine Disjoint.mono hsub1 hsub2 ?_
          exact Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hET_disj_ET k₁ k₂ hk, hET_disj_Etour k₁ _⟩,
             Finset.disjoint_union_right.mpr ⟨(hET_disj_Etour k₂ _).symm,
               hEtour_disj _ _ fun h => hk (Fin.ext (Fin.mk.inj h))⟩⟩
    have hEB_disj_rest : Disjoint (E_trans ∪ E₀ ∪ E_mid) E_B := by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.disjoint_left]; intro e heT heB
        rcases Finset.mem_biUnion.mp heT with ⟨k, _, hek⟩
        exact Finset.disjoint_left.mp (hET_disj_Etour k ⟨t, by omega⟩) hek (hEtour_t.symm ▸ heB)
      · exact (hEtour_disj ⟨0, by omega⟩ ⟨t, by omega⟩ (fun h => by have := Fin.mk.inj h; omega)).mono
          (by rw [hEtour_0]) (by rw [hEtour_t])
      · rw [Finset.disjoint_left]; intro e heM heB
        rcases Finset.mem_biUnion.mp heM with ⟨m, hm, hem⟩
        have hmt : m ≠ ⟨t, by omega⟩ := fun h => by
          have hmf := (Finset.mem_filter.mp hm).2; rw [h] at hmf; dsimp at hmf; omega
        exact Finset.disjoint_left.mp (hEtour_disj m ⟨t, by omega⟩ hmt) hem (hEtour_t.symm ▸ heB)
    have hEq_EAL : E_A ∪ E_L = (E_trans ∪ E₀ ∪ E_mid) ∪ E_B := by
      dsimp only [E_A, E₀]; ac_rfl
    rw [hEq_EAL]
    exact isCycleDecomp_union hBL_union hBB_decomp hEB_disj_rest
  -- Verify `V_L ⊆ V_A`, `vertsOf E_A ⊆ V_A`, and `V_A.card ≤ ...`:
  have hVL_sub_VA : V_L ⊆ V_A := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
  have hEA_verts_VA : vertsOf E_A ⊆ V_A := by
    have htours_VA : ∀ (k : Fin (t + 1)) (i : Fin M), tours k i ∈ V_A := by
      intro k i
      have h := htours_mem k i
      split_ifs at h with h0 h1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, h⟩))
    intro v hv
    rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩
    simp only [E_A, Finset.mem_union] at he
    rcases he with ((h | h) | h) | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (hEZ_verts (mem_vertsOf_iff.mpr ⟨e, h, hve⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (hEB_verts (mem_vertsOf_iff.mpr ⟨e, h, hve⟩))))
    · rcases Finset.mem_biUnion.mp h with ⟨k, hk, hek⟩
      have h0 : ¬ (k.1 = 0) := by have := (Finset.mem_filter.mp hk).2; omega
      have h1 : ¬ (k.1 = t) := by have := (Finset.mem_filter.mp hk).2; omega
      simp only [Etours, h0, h1, ↓reduceIte] at hek
      rcases Finset.mem_image.mp hek with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
    · rcases Finset.mem_biUnion.mp h with ⟨k, _, hek⟩
      have h1 := hET_verts k (mem_vertsOf_iff.mpr ⟨e, hek, hve⟩)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1
      rcases h1 with (⟨i, rfl⟩ | ⟨i, rfl⟩) | hT
      · exact htours_VA _ i
      · exact htours_VA _ i
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hT⟩)
  -- Step 7: Averaging Density Proof (`DensLe E_A V_L (ℓ/(ℓ-2) + 3/((ℓ-2)*t))`, BOTH rooted and ordinary 2-density)!
  have hDens : DensLe E_A V_L ((ℓ : ℝ) / ((ℓ : ℝ) - 2) + 3 / (((ℓ : ℝ) - 2) * (t : ℝ))) := by
    have hVC_disj_VC : ∀ a b : ℕ, a ≠ b → Disjoint (V_cyc a) (V_cyc b) := by
      intro a b hab; rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, hEq⟩
      exact hab (freshVtx_inj hEq).1.symm
    have hVT_disj_VC : ∀ (k : Fin t) (m : ℕ), 0 < m → m < t → Disjoint (VT k) (V_cyc m) := by
      intro k m hm0 hmt; rw [Finset.disjoint_left]; intro v hvT hvC
      rcases Finset.mem_image.mp hvC with ⟨i, _, rfl⟩
      have hmt' : tours ⟨m, by omega⟩ i = cycF m i := by
        dsimp only [tours]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      exact Finset.disjoint_left.mp (hVT_disj_allTour k) hvT
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨⟨m, by omega⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hmt'⟩⟩))
    have hVZ_VB : Disjoint V_Z V_B := by
      rw [Finset.disjoint_left]; intro v hvZ hvB
      exact Nat.not_lt.mpr (hVB_ge v hvB) (hlt_baseB v (Finset.mem_union_right _ hvZ))
    have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    refine ⟨?_, ?_⟩
    · -- **Half 1: Rooted 2-density (`≤ ℓ/(ℓ-2) + 1/((ℓ-2)*t) ≤ ℓ/(ℓ-2) + 3/((ℓ-2)*t)`)**
      intro H hH hUne
      have hHT_sub_diff : ∀ k : Fin t, vertsOf H ∩ HT k ⊆ vertsOf H \ V_L := by
        intro k v hv
        rcases Finset.mem_inter.mp hv with ⟨hvH, hvHk⟩
        refine Finset.mem_sdiff.mpr ⟨hvH, fun hvL => ?_⟩
        exact Finset.disjoint_left.mp (hVT_disj_allTour k) (hHT_sub k hvHk)
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvL)))
      have hHT_sum_le : ∑ k : Fin t, (vertsOf H ∩ HT k).card ≤ (vertsOf H \ V_L).card := by
        have hsub : Finset.univ.biUnion (fun k : Fin t => vertsOf H ∩ HT k) ⊆ vertsOf H \ V_L := by
          intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨k, _, hvk⟩; exact hHT_sub_diff k hvk
        have hcard : (Finset.univ.biUnion (fun k : Fin t => vertsOf H ∩ HT k)).card =
            ∑ k : Fin t, (vertsOf H ∩ HT k).card :=
          Finset.card_biUnion fun k₁ _ k₂ _ hne =>
            ((hVT_disj_VT k₁ k₂ hne).mono (hHT_sub k₁) (hHT_sub k₂)).mono
              Finset.inter_subset_right Finset.inter_subset_right
        rw [← hcard]; exact Finset.card_le_card hsub
      have huniv_ne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨kStar, _, hkStar_min⟩ :=
        Finset.exists_min_image (Finset.univ : Finset (Fin t)) (fun k => (vertsOf H ∩ HT k).card) huniv_ne
      have hkStar_bound : t * (vertsOf H ∩ HT kStar).card ≤ (vertsOf H \ V_L).card := by
        calc t * (vertsOf H ∩ HT kStar).card
            = ∑ _k : Fin t, (vertsOf H ∩ HT kStar).card := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ k : Fin t, (vertsOf H ∩ HT k).card :=
              Finset.sum_le_sum fun k _ => hkStar_min k (Finset.mem_univ _)
          _ ≤ (vertsOf H \ V_L).card := hHT_sum_le
      let pieceE (k : Fin t) : Finset (Finset ℕ) :=
        if k.1 < kStar.1 then ET k ∪ Etours ⟨k.1 + 1, by omega⟩
        else if kStar.1 < k.1 then ET k ∪ Etours ⟨k.1, by omega⟩
        else ET k
      let pieceV (k : Fin t) : Finset ℕ :=
        if k.1 < kStar.1 then VT k ∪ V_cyc (k.1 + 1)
        else if kStar.1 < k.1 then VT k ∪ V_cyc k.1
        else VT k
      have hpiece_pot : ∀ k : Fin t,
          (ℓ - 2) * (H ∩ pieceE k).card ≤
            ℓ * (vertsOf H ∩ pieceV k).card + (if k = kStar then (vertsOf H ∩ HT kStar).card else 0) := by
        intro k
        dsimp only [pieceE, pieceV]
        by_cases hlt : k.1 < kStar.1
        · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), ite_eq_left_iff.mpr (fun h => absurd hlt h),
            ite_eq_right_iff.mpr (fun h => by rw [h] at hlt; omega), add_zero]
          have htour_eq : tours ⟨k.1 + 1, by omega⟩ = cycF (k.1 + 1) := by
            funext i; dsimp only [tours]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          have h1 := hpot_fw k (htour_eq ▸ hcycF_inj (k.1 + 1)) (H ∩ (ET k ∪ Etours ⟨k.1 + 1, by omega⟩))
            Finset.inter_subset_right
          rw [htour_eq] at h1
          exact h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card
            (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt), ite_eq_right_iff.mpr (fun h => absurd h hlt)]
          by_cases hgt : kStar.1 < k.1
          · rw [ite_eq_left_iff.mpr (fun h => absurd hgt h), ite_eq_left_iff.mpr (fun h => absurd hgt h),
              ite_eq_right_iff.mpr (fun h => by rw [h] at hgt; omega), add_zero]
            have htour_eq : tours ⟨k.1, by omega⟩ = cycF k.1 := by
              funext i; dsimp only [tours]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            have h1 := hpot_rv k (htour_eq ▸ hcycF_inj k.1) (H ∩ (ET k ∪ Etours ⟨k.1, by omega⟩))
              Finset.inter_subset_right
            rw [htour_eq] at h1
            exact h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card
              (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
          · have hk_eq : k = kStar := Fin.ext (by omega)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hgt), ite_eq_right_iff.mpr (fun h => absurd h hgt),
              ite_eq_left_iff.mpr (fun h => absurd hk_eq h)]
            subst hk_eq
            have h1 := hpot_st k (H ∩ ET k) Finset.inter_subset_right
            exact h1.trans (Nat.add_le_add
              (Nat.mul_le_mul_left _ (Finset.card_le_card
                (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
              (Finset.card_le_card
                (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
      have hH_le_sum : H.card ≤ (H ∩ E_Z).card + (H ∩ E_B).card + ∑ k : Fin t, (H ∩ pieceE k).card := by
        have hsub : H ⊆ (H ∩ E_Z) ∪ (H ∩ E_B) ∪ Finset.univ.biUnion (fun k : Fin t => H ∩ pieceE k) := by
          intro e heH
          have heA := hH heH
          simp only [E_A, Finset.mem_union] at heA
          rcases heA with ((h | h) | h) | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heH, h⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨heH, h⟩))
          · rcases Finset.mem_biUnion.mp h with ⟨m, hm, hem⟩
            have hm_rng := (Finset.mem_filter.mp hm).2
            apply Finset.mem_union_right
            by_cases hle : m.1 ≤ kStar.1
            · refine Finset.mem_biUnion.mpr ⟨⟨m.1 - 1, by omega⟩, Finset.mem_univ _,
                Finset.mem_inter.mpr ⟨heH, ?_⟩⟩
              dsimp only [pieceE]
              rw [ite_eq_left_iff.mpr (by omega)]
              have hmEq : (⟨m.1 - 1 + 1, by omega⟩ : Fin (t + 1)) = m := Fin.ext (by dsimp; omega)
              rw [hmEq]; exact Finset.mem_union_right _ hem
            · refine Finset.mem_biUnion.mpr ⟨⟨m.1, by omega⟩, Finset.mem_univ _,
                Finset.mem_inter.mpr ⟨heH, ?_⟩⟩
              dsimp only [pieceE]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
              have hmEq : (⟨m.1, by omega⟩ : Fin (t + 1)) = m := Fin.ext rfl
              rw [hmEq]; exact Finset.mem_union_right _ hem
          · rcases Finset.mem_biUnion.mp h with ⟨k, _, hek⟩
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
              Finset.mem_inter.mpr ⟨heH, ?_⟩⟩)
            dsimp only [pieceE]; split_ifs <;> simp [hek]
        calc H.card
            ≤ ((H ∩ E_Z) ∪ (H ∩ E_B) ∪ Finset.univ.biUnion (fun k : Fin t => H ∩ pieceE k)).card :=
              Finset.card_le_card hsub
          _ ≤ ((H ∩ E_Z) ∪ (H ∩ E_B)).card + (Finset.univ.biUnion (fun k : Fin t => H ∩ pieceE k)).card :=
              Finset.card_union_le _ _
          _ ≤ (H ∩ E_Z).card + (H ∩ E_B).card + ∑ k : Fin t, (H ∩ pieceE k).card := by
              have h1 := Finset.card_union_le (H ∩ E_Z) (H ∩ E_B)
              have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin t))) (t := fun k => H ∩ pieceE k)
              omega
      have hV_disj_VL : ∀ S ∈ ({V_Z, V_B} : Finset (Finset ℕ)), Disjoint S V_L := by
        intro S hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with rfl | rfl
        · exact hVZ_disj
        · rw [Finset.disjoint_left]; intro v hvB hvL
          exact Nat.not_lt.mpr (hVB_ge v hvB) (hlt_baseB v (Finset.mem_union_left _ hvL))
      have hpieceV_sub_diff : ∀ k : Fin t, vertsOf H ∩ pieceV k ⊆ vertsOf H \ V_L := by
        intro k v hv; rcases Finset.mem_inter.mp hv with ⟨hvH, hvP⟩
        refine Finset.mem_sdiff.mpr ⟨hvH, fun hvL => ?_⟩
        dsimp only [pieceV] at hvP
        split_ifs at hvP with hlt hgt
        · rcases Finset.mem_union.mp hvP with hT | hC
          · exact Finset.disjoint_left.mp (hVT_disj_allTour k) hT
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvL)))
          · rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
            exact Nat.not_lt.mpr (freshVtx_ge baseC _ _)
              (hlt_baseC _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvL)))
        · rcases Finset.mem_union.mp hvP with hT | hC
          · exact Finset.disjoint_left.mp (hVT_disj_allTour k) hT
              (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvL)))
          · rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
            exact Nat.not_lt.mpr (freshVtx_ge baseC _ _)
              (hlt_baseC _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvL)))
        · exact Finset.disjoint_left.mp (hVT_disj_allTour k) hvP
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvL)))
      have hpieceV_disj : ∀ k₁ k₂ : Fin t, k₁ ≠ k₂ → Disjoint (pieceV k₁) (pieceV k₂) := by
        intro k₁ k₂ hne
        dsimp only [pieceV]
        split_ifs with h1 h2 h3 h4 h5 h6
        · exact Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hVT_disj_VT k₁ k₂ hne, hVT_disj_VC k₁ _ (by omega) (by omega)⟩,
             Finset.disjoint_union_right.mpr ⟨(hVT_disj_VC k₂ _ (by omega) (by omega)).symm,
               hVC_disj_VC _ _ (by intro h; exact hne (Fin.ext (by omega)))⟩⟩
        · exact Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hVT_disj_VT k₁ k₂ hne, hVT_disj_VC k₁ _ (by omega) (by omega)⟩,
             Finset.disjoint_union_right.mpr ⟨(hVT_disj_VC k₂ _ (by omega) (by omega)).symm,
               hVC_disj_VC _ _ (by omega)⟩⟩
        · exact Finset.disjoint_union_left.mpr
            ⟨hVT_disj_VT k₁ k₂ hne, (hVT_disj_VC k₂ _ (by omega) (by omega)).symm⟩
        · exact Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hVT_disj_VT k₁ k₂ hne, hVT_disj_VC k₁ _ (by omega) (by omega)⟩,
             Finset.disjoint_union_right.mpr ⟨(hVT_disj_VC k₂ _ (by omega) (by omega)).symm,
               hVC_disj_VC _ _ (by omega)⟩⟩
        · exact Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_right.mpr ⟨hVT_disj_VT k₁ k₂ hne, hVT_disj_VC k₁ _ (by omega) (by omega)⟩,
             Finset.disjoint_union_right.mpr ⟨(hVT_disj_VC k₂ _ (by omega) (by omega)).symm,
               hVC_disj_VC _ _ (by intro h; exact hne (Fin.ext h))⟩⟩
        · exact Finset.disjoint_union_left.mpr
            ⟨hVT_disj_VT k₁ k₂ hne, (hVT_disj_VC k₂ _ (by omega) (by omega)).symm⟩
        · exact Finset.disjoint_union_right.mpr
            ⟨hVT_disj_VT k₁ k₂ hne, hVT_disj_VC k₁ _ (by omega) (by omega)⟩
        · exact Finset.disjoint_union_right.mpr
            ⟨hVT_disj_VT k₁ k₂ hne, hVT_disj_VC k₁ _ (by omega) (by omega)⟩
        · exact hVT_disj_VT k₁ k₂ hne
      have hV_sum_le : (vertsOf H ∩ V_Z).card + (vertsOf H ∩ V_B).card +
          ∑ k : Fin t, (vertsOf H ∩ pieceV k).card ≤ (vertsOf H \ V_L).card := by
        have hZB_pV : ∀ k : Fin t, Disjoint (V_Z ∪ V_B) (pieceV k) := by
          intro k; rw [Finset.disjoint_left]; intro v hvZB hvP
          have hv_ltC : v < baseC := hlt_baseC v (by
            rcases Finset.mem_union.mp hvZB with hZ | hB
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hZ)
            · exact Finset.mem_union_right _ hB)
          have hv_allT : v ∈ allTourV := Finset.mem_union_left _ (by
            rcases Finset.mem_union.mp hvZB with hZ | hB
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hZ)
            · exact Finset.mem_union_right _ hB)
          dsimp only [pieceV] at hvP; split_ifs at hvP
          · rcases Finset.mem_union.mp hvP with hT | hC
            · exact Finset.disjoint_left.mp (hVT_disj_allTour k) hT hv_allT
            · rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
              exact Nat.not_lt.mpr (freshVtx_ge baseC _ _) hv_ltC
          · rcases Finset.mem_union.mp hvP with hT | hC
            · exact Finset.disjoint_left.mp (hVT_disj_allTour k) hT hv_allT
            · rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
              exact Nat.not_lt.mpr (freshVtx_ge baseC _ _) hv_ltC
          · exact Finset.disjoint_left.mp (hVT_disj_allTour k) hvP hv_allT
        let U_all := (vertsOf H ∩ V_Z) ∪ (vertsOf H ∩ V_B) ∪
          Finset.univ.biUnion (fun k : Fin t => vertsOf H ∩ pieceV k)
        have hU_sub : U_all ⊆ vertsOf H \ V_L := by
          intro v hv
          simp only [U_all, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv
          rcases hv with (hZ | hB) | ⟨k, hk⟩
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hZ).1,
              Finset.disjoint_left.mp hVZ_disj (Finset.mem_inter.mp hZ).2⟩
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hB).1,
              Finset.disjoint_left.mp (hV_disj_VL V_B (by simp)) (Finset.mem_inter.mp hB).2⟩
          · exact hpieceV_sub_diff k hk
        have hU_card : U_all.card = (vertsOf H ∩ V_Z).card + (vertsOf H ∩ V_B).card +
            ∑ k : Fin t, (vertsOf H ∩ pieceV k).card := by
          dsimp only [U_all]
          rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint
              (hVZ_VB.mono Finset.inter_subset_right Finset.inter_subset_right),
              Finset.card_biUnion (fun k₁ _ k₂ _ hne =>
                (hpieceV_disj k₁ k₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right)]
          rw [Finset.disjoint_right]
          intro v hvP hvZB
          rcases Finset.mem_biUnion.mp hvP with ⟨k, _, hvk⟩
          have h1 : v ∈ V_Z ∪ V_B := by
            rcases Finset.mem_union.mp hvZB with h | h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).2
            · exact Finset.mem_union_right _ (Finset.mem_inter.mp h).2
          exact Finset.disjoint_left.mp (hZB_pV k) h1 (Finset.mem_inter.mp hvk).2
        rw [← hU_card]; exact Finset.card_le_card hU_sub
      have hpot_Z := (hEZ_pot (H ∩ E_Z) Finset.inter_subset_right).trans
        (Nat.mul_le_mul_left _ (Finset.card_le_card
          (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
      have hpot_B := (hEB_pot (H ∩ E_B) Finset.inter_subset_right).trans
        (Nat.mul_le_mul_left _ (Finset.card_le_card
          (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
      have hpot_P : ∑ k : Fin t, (ℓ - 2) * (H ∩ pieceE k).card ≤
          ℓ * (∑ k : Fin t, (vertsOf H ∩ pieceV k).card) + (vertsOf H ∩ HT kStar).card := by
        calc ∑ k : Fin t, (ℓ - 2) * (H ∩ pieceE k).card
            ≤ ∑ k : Fin t, (ℓ * (vertsOf H ∩ pieceV k).card +
                if k = kStar then (vertsOf H ∩ HT kStar).card else 0) :=
              Finset.sum_le_sum fun k _ => hpiece_pot k
          _ = (∑ k : Fin t, ℓ * (vertsOf H ∩ pieceV k).card) +
              ∑ k : Fin t, (if k = kStar then (vertsOf H ∩ HT kStar).card else 0) :=
              Finset.sum_add_distrib
          _ = ℓ * (∑ k : Fin t, (vertsOf H ∩ pieceV k).card) + (vertsOf H ∩ HT kStar).card := by
              rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ kStar,
                ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ kStar) h)]
      have hcomb_nat : (ℓ - 2) * H.card ≤ ℓ * (vertsOf H \ V_L).card + (vertsOf H ∩ HT kStar).card := by
        calc (ℓ - 2) * H.card
            ≤ (ℓ - 2) * ((H ∩ E_Z).card + (H ∩ E_B).card + ∑ k : Fin t, (H ∩ pieceE k).card) :=
              Nat.mul_le_mul_left _ hH_le_sum
          _ = (ℓ - 2) * (H ∩ E_Z).card + (ℓ - 2) * (H ∩ E_B).card +
              ∑ k : Fin t, (ℓ - 2) * (H ∩ pieceE k).card := by
              rw [Nat.mul_add, Nat.mul_add, Finset.mul_sum]
          _ ≤ ℓ * (vertsOf H ∩ V_Z).card + ℓ * (vertsOf H ∩ V_B).card +
              (ℓ * (∑ k : Fin t, (vertsOf H ∩ pieceV k).card) + (vertsOf H ∩ HT kStar).card) := by
              omega
          _ = ℓ * ((vertsOf H ∩ V_Z).card + (vertsOf H ∩ V_B).card +
              ∑ k : Fin t, (vertsOf H ∩ pieceV k).card) + (vertsOf H ∩ HT kStar).card := by ring
          _ ≤ ℓ * (vertsOf H \ V_L).card + (vertsOf H ∩ HT kStar).card :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hV_sum_le) _
      have hfinal_nat : t * ((ℓ - 2) * H.card) ≤ (t * ℓ + 1) * (vertsOf H \ V_L).card := by
        have h1 := Nat.mul_le_mul_left t hcomb_nat
        nlinarith [hkStar_bound]
      have hu_pos : (0 : ℝ) < ((vertsOf H \ V_L).card : ℝ) := by exact_mod_cast hUne.card_pos
      have hfinal_R : (t : ℝ) * (((ℓ : ℝ) - 2) * (H.card : ℝ)) ≤
          ((t : ℝ) * (ℓ : ℝ) + 1) * ((vertsOf H \ V_L).card : ℝ) := by
        have hcast : ((t * ((ℓ - 2) * H.card) : ℕ) : ℝ) ≤
            (((t * ℓ + 1) * (vertsOf H \ V_L).card : ℕ) : ℝ) := by exact_mod_cast hfinal_nat
        push_cast at hcast; rw [Nat.cast_sub (by omega : 2 ≤ ℓ)] at hcast; push_cast at hcast; linarith
      have h1_le_3 : (ℓ : ℝ) / ((ℓ : ℝ) - 2) + 1 / (((ℓ : ℝ) - 2) * (t : ℝ)) ≤
          (ℓ : ℝ) / ((ℓ : ℝ) - 2) + 3 / (((ℓ : ℝ) - 2) * (t : ℝ)) := by
        have hd : (0 : ℝ) < ((ℓ : ℝ) - 2) * (t : ℝ) := mul_pos hℓ2_pos ht_pos
        linarith [div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 3 by norm_num) hd.le]
      refine le_trans ?_ h1_le_3
      rw [div_le_iff₀ hu_pos]
      have hRHS_eq : ((ℓ : ℝ) / ((ℓ : ℝ) - 2) + 1 / (((ℓ : ℝ) - 2) * (t : ℝ))) =
          ((t : ℝ) * (ℓ : ℝ) + 1) / ((t : ℝ) * ((ℓ : ℝ) - 2)) := by
        field_simp [hℓ2_pos.ne', ht_pos.ne']
      rw [hRHS_eq]
      have hdenom_pos : (0 : ℝ) < (t : ℝ) * ((ℓ : ℝ) - 2) := mul_pos ht_pos hℓ2_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
      linarith
    · -- **Half 2: Ordinary 2-density (`3 ≤ |vertsOf H| → (|H| - 1) / (|V(H)| - 2) ≤ ℓ/(ℓ-2) + 3/((ℓ-2)*t)`)**
      intro H hH h3
      have hH_ne : H.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at h3
        simp [vertsOf] at h3
      -- Pick `kStar : Fin t` minimizing `(vertsOf H ∩ HT k).card` ⇒ `t * |V(H) ∩ HT kStar| ≤ |V(H)|`!
      have hHT_sum_le : ∑ k : Fin t, (vertsOf H ∩ HT k).card ≤ (vertsOf H).card := by
        have hsub : Finset.univ.biUnion (fun k : Fin t => vertsOf H ∩ HT k) ⊆ vertsOf H := by
          intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨_, _, hvk⟩; exact (Finset.mem_inter.mp hvk).1
        have hcard : (Finset.univ.biUnion (fun k : Fin t => vertsOf H ∩ HT k)).card =
            ∑ k : Fin t, (vertsOf H ∩ HT k).card :=
          Finset.card_biUnion fun k₁ _ k₂ _ hne =>
            ((hVT_disj_VT k₁ k₂ hne).mono (hHT_sub k₁) (hHT_sub k₂)).mono
              Finset.inter_subset_right Finset.inter_subset_right
        rw [← hcard]; exact Finset.card_le_card hsub
      have huniv_ne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨kStar, _, hkStar_min⟩ :=
        Finset.exists_min_image (Finset.univ : Finset (Fin t)) (fun k => (vertsOf H ∩ HT k).card) huniv_ne
      have hkStar_bound : t * (vertsOf H ∩ HT kStar).card ≤ (vertsOf H).card := by
        calc t * (vertsOf H ∩ HT kStar).card
            = ∑ _k : Fin t, (vertsOf H ∩ HT kStar).card := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ k : Fin t, (vertsOf H ∩ HT k).card :=
              Finset.sum_le_sum fun k _ => hkStar_min k (Finset.mem_univ _)
          _ ≤ (vertsOf H).card := hHT_sum_le
      -- Order the `t + 2` layers so every later layer's new vertices are disjoint from all earlier layers' vertices!
      --   0: E_Z (V_Z)
      --   1: E_B (V_B)
      --   2 .. 2+kStar-1: forward k = j - 2 < kStar (`ET k ∪ Etours (k+1)`, `VT k ∪ V_cyc (k+1)`)
      --   2+kStar .. t: reverse k = t + 1 + kStar - j > kStar (`ET k ∪ Etours k`, `VT k ∪ V_cyc k`)
      --   t+1: kStar (`ET kStar`, `VT kStar`)
      let layerE (j : Fin (t + 2)) : Finset (Finset ℕ) :=
        if j.1 = 0 then E_Z
        else if j.1 = 1 then E_B
        else if h1 : j.1 < 2 + kStar.1 then ET ⟨j.1 - 2, by omega⟩ ∪ Etours ⟨j.1 - 1, by omega⟩
        else if h2 : j.1 < t + 1 then ET ⟨t + 1 + kStar.1 - j.1, by omega⟩ ∪ Etours ⟨t + 1 + kStar.1 - j.1, by omega⟩
        else ET kStar
      let layerV (j : Fin (t + 2)) : Finset ℕ :=
        if j.1 = 0 then V_Z
        else if j.1 = 1 then V_B
        else if h1 : j.1 < 2 + kStar.1 then VT ⟨j.1 - 2, by omega⟩ ∪ V_cyc (j.1 - 1)
        else if h2 : j.1 < t + 1 then VT ⟨t + 1 + kStar.1 - j.1, by omega⟩ ∪ V_cyc (t + 1 + kStar.1 - j.1)
        else VT kStar
      -- Coverage: `H ⊆ Finset.univ.biUnion layerE`!
      have hcov : H ⊆ Finset.univ.biUnion layerE := by
        intro e heH
        have heA := hH heH
        simp only [E_A, Finset.mem_union] at heA
        rcases heA with ((h | h) | h) | h
        · exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simpa [layerE] using h⟩
        · exact Finset.mem_biUnion.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by simpa [layerE] using h⟩
        · rcases Finset.mem_biUnion.mp h with ⟨m, hm, hem⟩
          have hm_rng := (Finset.mem_filter.mp hm).2
          by_cases hle : m.1 ≤ kStar.1
          · refine Finset.mem_biUnion.mpr ⟨⟨m.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [layerE]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), dite_eq_left (by omega)]
            have hmEq : (⟨m.1 + 1 - 1, by omega⟩ : Fin (t + 1)) = m := Fin.ext (Nat.add_sub_cancel m.1 1)
            rw [hmEq]; exact Finset.mem_union_right _ hem
          · refine Finset.mem_biUnion.mpr ⟨⟨t + 1 + kStar.1 - m.1, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [layerE]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega)]
            have hmEq : (⟨t + 1 + kStar.1 - (t + 1 + kStar.1 - m.1), by omega⟩ : Fin (t + 1)) = m :=
              Fin.ext (by dsimp; omega)
            rw [hmEq]; exact Finset.mem_union_right _ hem
        · rcases Finset.mem_biUnion.mp h with ⟨k, _, hek⟩
          by_cases hlt : k.1 < kStar.1
          · refine Finset.mem_biUnion.mpr ⟨⟨k.1 + 2, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [layerE]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), dite_eq_left (by omega)]
            have hkEq : (⟨k.1 + 2 - 2, by omega⟩ : Fin t) = k := Fin.ext (by dsimp; omega)
            rw [hkEq]; exact Finset.mem_union_left _ hek
          · by_cases hgt : kStar.1 < k.1
            · refine Finset.mem_biUnion.mpr ⟨⟨t + 1 + kStar.1 - k.1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [layerE]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                dite_eq_right (by omega), dite_eq_left (by omega)]
              have hkEq : (⟨t + 1 + kStar.1 - (t + 1 + kStar.1 - k.1), by omega⟩ : Fin t) = k :=
                Fin.ext (by dsimp; omega)
              rw [hkEq]; exact Finset.mem_union_left _ hek
            · have hkEq : k = kStar := Fin.ext (by omega)
              subst hkEq
              refine Finset.mem_biUnion.mpr ⟨⟨t + 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [layerE]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                dite_eq_right (by omega), dite_eq_right (by omega)]
              exact hek
      -- Helper: vertex containment of `layerE j`!
      have hEtour_verts : ∀ (m : Fin (t + 1)), vertsOf (Etours m) ⊆ Finset.univ.image (tours m) := by
        intro m v hv
        rcases mem_vertsOf_iff.mp hv with ⟨e, he, hve⟩
        rw [← (hTour_all m).2.2] at he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have htour_img_sub : ∀ (m : Fin (t + 1)),
          (if m.1 = 0 then Finset.univ.image (tours m) ⊆ V_L ∪ V_Z
           else if m.1 = t then Finset.univ.image (tours m) ⊆ V_B
           else Finset.univ.image (tours m) ⊆ V_cyc m.1) := by
        intro m; split_ifs with h0 h1 <;> intro v hv <;> rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        · have := htours_mem m i; rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)] at this; exact this
        · have := htours_mem m i; rw [ite_eq_right_iff.mpr (fun h => absurd h h0),
            ite_eq_left_iff.mpr (fun h => absurd h1 h)] at this; exact this
        · have := htours_mem m i; rw [ite_eq_right_iff.mpr (fun h => absurd h h0),
            ite_eq_right_iff.mpr (fun h => absurd h h1)] at this; exact this
      -- Disjointness 1: `∀ j₁ j₂, j₁.1 < j₂.1 → Disjoint (vertsOf (layerE j₁)) (layerV j₂)`!
      have hlayer_disj_prev : ∀ j₁ j₂ : Fin (t + 2), j₁.1 < j₂.1 →
          Disjoint (vertsOf (layerE j₁)) (layerV j₂) := by
        intro j₁ j₂ hlt12
        -- First classify any `v ∈ layerV j₂` (note `j₂.1 ≥ 1`):
        -- Either `v ∈ V_B` (only if `j₂.1 = 1`), OR `v ∈ VT k₂` (for the unique `k₂` of `j₂`), OR `v ∈ V_cyc m₂`!
        rw [Finset.disjoint_left]; intro v hv1 hv2
        -- Helper: `v ∈ V_L ∪ V_Z ∪ V_B` cannot be in `VT k` or `V_cyc m`!
        have hnot_old_VT : ∀ k : Fin t, v ∈ V_L ∪ V_Z ∪ V_B → v ∈ VT k → False := fun k ho hT =>
          Finset.disjoint_left.mp (hVT_disj_allTour k) hT (Finset.mem_union_left _ ho)
        have hnot_old_VC : ∀ m : ℕ, v ∈ V_L ∪ V_Z ∪ V_B → v ∈ V_cyc m → False := fun m ho hC => by
          rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
          exact Nat.not_lt.mpr (freshVtx_ge baseC m i.1) (hlt_baseC _ ho)
        -- Helper: `v ∈ V_L ∪ V_Z` cannot be in `V_B`:
        have hnot_LZ_VB : v ∈ V_L ∪ V_Z → v ∈ V_B → False := fun ho hB =>
          Nat.not_lt.mpr (hVB_ge v hB) (hlt_baseB v ho)
        -- Helper: `v ∈ image (tours m)` classification:
        have htour_cases : ∀ m : Fin (t + 1), v ∈ Finset.univ.image (tours m) →
            v ∈ V_L ∪ V_Z ∪ V_B ∨ (0 < m.1 ∧ m.1 < t ∧ v ∈ V_cyc m.1) := by
          intro m hm
          have h := htour_img_sub m
          split_ifs at h with h0 h1
          · exact Or.inl (Finset.mem_union_left _ (h hm))
          · exact Or.inl (Finset.mem_union_right _ (h hm))
          · exact Or.inr ⟨by omega, by omega, h hm⟩
        -- Helper: `v ∈ VT k₁` vs `layerV j₂` (`j₂ ≥ 2`):
        -- Classify `hv1` into `v ∈ V_L ∪ V_Z` or `v ∈ V_B` or `(v ∈ VT k₁)` or `(v ∈ V_cyc m₁)`:
        dsimp only [layerE] at hv1; dsimp only [layerV] at hv2
        by_cases hj1_0 : j₁.1 = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hj1_0 h)] at hv1
          have ho : v ∈ V_L ∪ V_Z := hEZ_verts hv1
          rw [ite_eq_right_iff.mpr (by omega)] at hv2
          split_ifs at hv2 with h2_1 h2_f h2_r
          · exact hnot_LZ_VB ho hv2
          · rcases Finset.mem_union.mp hv2 with hT | hC
            · exact hnot_old_VT _ (Finset.mem_union_left _ ho) hT
            · exact hnot_old_VC _ (Finset.mem_union_left _ ho) hC
          · rcases Finset.mem_union.mp hv2 with hT | hC
            · exact hnot_old_VT _ (Finset.mem_union_left _ ho) hT
            · exact hnot_old_VC _ (Finset.mem_union_left _ ho) hC
          · exact hnot_old_VT _ (Finset.mem_union_left _ ho) hv2
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hj1_0)] at hv1
          by_cases hj1_1 : j₁.1 = 1
          · rw [ite_eq_left_iff.mpr (fun h => absurd hj1_1 h)] at hv1
            have ho : v ∈ V_L ∪ V_Z ∪ V_B := Finset.mem_union_right _ (hEB_verts hv1)
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at hv2
            split_ifs at hv2 with h2_f h2_r
            · rcases Finset.mem_union.mp hv2 with hT | hC
              · exact hnot_old_VT _ ho hT
              · exact hnot_old_VC _ ho hC
            · rcases Finset.mem_union.mp hv2 with hT | hC
              · exact hnot_old_VT _ ho hT
              · exact hnot_old_VC _ ho hC
            · exact hnot_old_VT _ ho hv2
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hj1_1)] at hv1
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)] at hv2
            by_cases hj1_f : j₁.1 < 2 + kStar.1
            · rw [dite_eq_left hj1_f] at hv1
              let k₁ : Fin t := ⟨j₁.1 - 2, by omega⟩
              have hv1' : v ∈ V_L ∪ V_Z ∪ V_B ∨ v ∈ VT k₁ ∨
                  (0 < k₁.1 ∧ v ∈ V_cyc k₁.1) ∨ v ∈ V_cyc (k₁.1 + 1) := by
                rw [vertsOf_union] at hv1
                rcases Finset.mem_union.mp hv1 with hT | hTr
                · have hsub := hET_verts k₁ hT
                  rcases Finset.mem_union.mp hsub with h12 | hVT
                  · rcases Finset.mem_union.mp h12 with hm1 | hm2
                    · rcases htour_cases _ hm1 with ho | ⟨hpos, _, hC⟩
                      · exact Or.inl ho
                      · exact Or.inr (Or.inr (Or.inl ⟨hpos, hC⟩))
                    · rcases htour_cases _ hm2 with ho | ⟨_, _, hC⟩
                      · exact Or.inl ho
                      · exact Or.inr (Or.inr (Or.inr hC))
                  · exact Or.inr (Or.inl hVT)
                · have hm2 := hEtour_verts ⟨j₁.1 - 1, by omega⟩ hTr
                  have heqM : (⟨j₁.1 - 1, by omega⟩ : Fin (t + 1)) = ⟨k₁.1 + 1, by omega⟩ := Fin.ext (by dsimp [k₁]; omega)
                  rw [heqM] at hm2
                  rcases htour_cases _ hm2 with ho | ⟨_, _, hC⟩
                  · exact Or.inl ho
                  · exact Or.inr (Or.inr (Or.inr hC))
              split_ifs at hv2 with h2_f h2_r
              · let k₂ : Fin t := ⟨j₂.1 - 2, by omega⟩
                have hk12 : k₁ ≠ k₂ := fun h => by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
                rcases Finset.mem_union.mp hv2 with hT2 | hC2
                · rcases hv1' with ho | hT1 | ⟨hpos, hC1⟩ | hC1
                  · exact hnot_old_VT k₂ ho hT2
                  · exact Finset.disjoint_left.mp (hVT_disj_VT k₁ k₂ hk12) hT1 hT2
                  · exact Finset.disjoint_left.mp (hVT_disj_VC k₂ k₁.1 hpos (by omega)) hT2 hC1
                  · exact Finset.disjoint_left.mp (hVT_disj_VC k₂ (k₁.1 + 1) (by omega) (by dsimp [k₁]; omega)) hT2 hC1
                · rcases hv1' with ho | hT1 | ⟨_, hC1⟩ | hC1
                  · exact hnot_old_VC _ ho hC2
                  · exact Finset.disjoint_left.mp (hVT_disj_VC k₁ (j₂.1 - 1) (by omega) (by omega)) hT1 hC2
                  · exact Finset.disjoint_left.mp (hVC_disj_VC k₁.1 (j₂.1 - 1) (by dsimp [k₁]; omega)) hC1 hC2
                  · exact Finset.disjoint_left.mp (hVC_disj_VC (k₁.1 + 1) (j₂.1 - 1) (by dsimp [k₁]; omega)) hC1 hC2
              · let k₂ : Fin t := ⟨t + 1 + kStar.1 - j₂.1, by omega⟩
                have hk12 : k₁ ≠ k₂ := fun h => by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
                rcases Finset.mem_union.mp hv2 with hT2 | hC2
                · rcases hv1' with ho | hT1 | ⟨hpos, hC1⟩ | hC1
                  · exact hnot_old_VT k₂ ho hT2
                  · exact Finset.disjoint_left.mp (hVT_disj_VT k₁ k₂ hk12) hT1 hT2
                  · exact Finset.disjoint_left.mp (hVT_disj_VC k₂ k₁.1 hpos (by omega)) hT2 hC1
                  · exact Finset.disjoint_left.mp (hVT_disj_VC k₂ (k₁.1 + 1) (by omega) (by dsimp [k₁]; omega)) hT2 hC1
                · rcases hv1' with ho | hT1 | ⟨_, hC1⟩ | hC1
                  · exact hnot_old_VC _ ho hC2
                  · exact Finset.disjoint_left.mp (hVT_disj_VC k₁ k₂.1 (by dsimp [k₂]; omega) (by dsimp [k₂]; omega)) hT1 hC2
                  · exact Finset.disjoint_left.mp (hVC_disj_VC k₁.1 k₂.1 (by dsimp [k₁, k₂]; omega)) hC1 hC2
                  · exact Finset.disjoint_left.mp (hVC_disj_VC (k₁.1 + 1) k₂.1 (by dsimp [k₁, k₂]; omega)) hC1 hC2
              · have hk12 : k₁ ≠ kStar := fun h => by have := congrArg Fin.val h; dsimp [k₁] at this; omega
                rcases hv1' with ho | hT1 | ⟨hpos, hC1⟩ | hC1
                · exact hnot_old_VT kStar ho hv2
                · exact Finset.disjoint_left.mp (hVT_disj_VT k₁ kStar hk12) hT1 hv2
                · exact Finset.disjoint_left.mp (hVT_disj_VC kStar k₁.1 hpos (by omega)) hv2 hC1
                · exact Finset.disjoint_left.mp (hVT_disj_VC kStar (k₁.1 + 1) (by omega) (by dsimp [k₁]; omega)) hv2 hC1
            · rw [dite_eq_right hj1_f] at hv1
              have hj1_r : j₁.1 < t + 1 := by omega
              rw [dite_eq_left hj1_r] at hv1
              let k₁ : Fin t := ⟨t + 1 + kStar.1 - j₁.1, by omega⟩
              have hv1' : v ∈ V_L ∪ V_Z ∪ V_B ∨ v ∈ VT k₁ ∨
                  v ∈ V_cyc k₁.1 ∨ (k₁.1 + 1 < t ∧ v ∈ V_cyc (k₁.1 + 1)) := by
                rw [vertsOf_union] at hv1
                rcases Finset.mem_union.mp hv1 with hT | hTr
                · have hsub := hET_verts k₁ hT
                  rcases Finset.mem_union.mp hsub with h12 | hVT
                  · rcases Finset.mem_union.mp h12 with hm1 | hm2
                    · rcases htour_cases _ hm1 with ho | ⟨_, _, hC⟩
                      · exact Or.inl ho
                      · exact Or.inr (Or.inr (Or.inl hC))
                    · rcases htour_cases _ hm2 with ho | ⟨_, hlt, hC⟩
                      · exact Or.inl ho
                      · exact Or.inr (Or.inr (Or.inr ⟨hlt, hC⟩))
                  · exact Or.inr (Or.inl hVT)
                · have hm1 := hEtour_verts ⟨t + 1 + kStar.1 - j₁.1, by omega⟩ hTr
                  rcases htour_cases _ hm1 with ho | ⟨_, _, hC⟩
                  · exact Or.inl ho
                  · exact Or.inr (Or.inr (Or.inl hC))
              rw [dite_eq_right (by omega)] at hv2
              by_cases hj2_r : j₂.1 < t + 1
              · rw [dite_eq_left hj2_r] at hv2
                let k₂ : Fin t := ⟨t + 1 + kStar.1 - j₂.1, by omega⟩
                have hk12 : k₁ ≠ k₂ := fun h => by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
                rcases Finset.mem_union.mp hv2 with hT2 | hC2
                · rcases hv1' with ho | hT1 | hC1 | ⟨hlt, hC1⟩
                  · exact hnot_old_VT k₂ ho hT2
                  · exact Finset.disjoint_left.mp (hVT_disj_VT k₁ k₂ hk12) hT1 hT2
                  · exact Finset.disjoint_left.mp (hVT_disj_VC k₂ k₁.1 (by dsimp [k₁]; omega) (by dsimp [k₁]; omega)) hT2 hC1
                  · exact Finset.disjoint_left.mp (hVT_disj_VC k₂ (k₁.1 + 1) (by omega) hlt) hT2 hC1
                · rcases hv1' with ho | hT1 | hC1 | ⟨_, hC1⟩
                  · exact hnot_old_VC _ ho hC2
                  · exact Finset.disjoint_left.mp (hVT_disj_VC k₁ k₂.1 (by dsimp [k₂]; omega) (by dsimp [k₂]; omega)) hT1 hC2
                  · exact Finset.disjoint_left.mp (hVC_disj_VC k₁.1 k₂.1 (by dsimp [k₁, k₂]; omega)) hC1 hC2
                  · exact Finset.disjoint_left.mp (hVC_disj_VC (k₁.1 + 1) k₂.1 (by dsimp [k₁, k₂]; omega)) hC1 hC2
              · rw [dite_eq_right hj2_r] at hv2
                have hk12 : k₁ ≠ kStar := fun h => by have := congrArg Fin.val h; dsimp [k₁] at this; omega
                rcases hv1' with ho | hT1 | hC1 | ⟨hlt, hC1⟩
                · exact hnot_old_VT kStar ho hv2
                · exact Finset.disjoint_left.mp (hVT_disj_VT k₁ kStar hk12) hT1 hv2
                · exact Finset.disjoint_left.mp (hVT_disj_VC kStar k₁.1 (by dsimp [k₁]; omega) (by dsimp [k₁]; omega)) hv2 hC1
                · exact Finset.disjoint_left.mp (hVT_disj_VC kStar (k₁.1 + 1) (by omega) hlt) hv2 hC1
      -- Disjointness 2: `layerV j` are pairwise disjoint for `j₁ ≠ j₂`!
      have hlayerV_disj : ∀ j₁ j₂ : Fin (t + 2), j₁ ≠ j₂ → Disjoint (layerV j₁) (layerV j₂) := by
        have hlt_disj : ∀ j₁ j₂ : Fin (t + 2), j₁.1 < j₂.1 → Disjoint (layerV j₁) (layerV j₂) := by
          intro j₁ j₂ hlt12
          rw [Finset.disjoint_left]; intro v hv1 hv2
          dsimp only [layerV] at hv1 hv2
          have hnot_old_VT : ∀ k : Fin t, v ∈ V_L ∪ V_Z ∪ V_B → v ∈ VT k → False := fun k ho hT =>
            Finset.disjoint_left.mp (hVT_disj_allTour k) hT (Finset.mem_union_left _ ho)
          have hnot_old_VC : ∀ m : ℕ, v ∈ V_L ∪ V_Z ∪ V_B → v ∈ V_cyc m → False := fun m ho hC => by
            rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
            exact Nat.not_lt.mpr (freshVtx_ge baseC m i.1) (hlt_baseC _ ho)
          split_ifs at hv1 with a0 a1 af ar <;> split_ifs at hv2 with b0 b1 bf br
          all_goals try omega
          · exact Finset.disjoint_left.mp hVZ_VB hv1 hv2
          · rcases Finset.mem_union.mp hv2 with hT | hC
            · exact hnot_old_VT _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv1)) hT
            · exact hnot_old_VC _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv1)) hC
          · rcases Finset.mem_union.mp hv2 with hT | hC
            · exact hnot_old_VT _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv1)) hT
            · exact hnot_old_VC _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv1)) hC
          · exact hnot_old_VT _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv1)) hv2
          · rcases Finset.mem_union.mp hv2 with hT | hC
            · exact hnot_old_VT _ (Finset.mem_union_right _ hv1) hT
            · exact hnot_old_VC _ (Finset.mem_union_right _ hv1) hC
          · rcases Finset.mem_union.mp hv2 with hT | hC
            · exact hnot_old_VT _ (Finset.mem_union_right _ hv1) hT
            · exact hnot_old_VC _ (Finset.mem_union_right _ hv1) hC
          · exact hnot_old_VT _ (Finset.mem_union_right _ hv1) hv2
          · rcases Finset.mem_union.mp hv1 with hT1 | hC1 <;> rcases Finset.mem_union.mp hv2 with hT2 | hC2
            · exact Finset.disjoint_left.mp (hVT_disj_VT _ _ (fun h => by have := Fin.mk.inj h; omega)) hT1 hT2
            · exact Finset.disjoint_left.mp (hVT_disj_VC _ _ (by omega) (by omega)) hT1 hC2
            · exact Finset.disjoint_left.mp (hVT_disj_VC _ _ (by omega) (by omega)) hT2 hC1
            · exact Finset.disjoint_left.mp (hVC_disj_VC _ _ (by omega)) hC1 hC2
          · rcases Finset.mem_union.mp hv1 with hT1 | hC1 <;> rcases Finset.mem_union.mp hv2 with hT2 | hC2
            · exact Finset.disjoint_left.mp (hVT_disj_VT _ _ (fun h => by have := Fin.mk.inj h; omega)) hT1 hT2
            · exact Finset.disjoint_left.mp (hVT_disj_VC _ _ (by omega) (by omega)) hT1 hC2
            · exact Finset.disjoint_left.mp (hVT_disj_VC _ _ (by omega) (by omega)) hT2 hC1
            · exact Finset.disjoint_left.mp (hVC_disj_VC _ _ (by omega)) hC1 hC2
          · rcases Finset.mem_union.mp hv1 with hT1 | hC1
            · exact Finset.disjoint_left.mp (hVT_disj_VT _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) hT1 hv2
            · exact Finset.disjoint_left.mp (hVT_disj_VC kStar _ (by omega) (by omega)) hv2 hC1
          · rcases Finset.mem_union.mp hv1 with hT1 | hC1 <;> rcases Finset.mem_union.mp hv2 with hT2 | hC2
            · exact Finset.disjoint_left.mp (hVT_disj_VT _ _ (fun h => by have := Fin.mk.inj h; omega)) hT1 hT2
            · exact Finset.disjoint_left.mp (hVT_disj_VC _ _ (by omega) (by omega)) hT1 hC2
            · exact Finset.disjoint_left.mp (hVT_disj_VC _ _ (by omega) (by omega)) hT2 hC1
            · exact Finset.disjoint_left.mp (hVC_disj_VC _ _ (by omega)) hC1 hC2
          · rcases Finset.mem_union.mp hv1 with hT1 | hC1
            · exact Finset.disjoint_left.mp (hVT_disj_VT _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)) hT1 hv2
            · exact Finset.disjoint_left.mp (hVT_disj_VC kStar _ (by omega) (by omega)) hv2 hC1
        intro j₁ j₂ hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact hlt_disj j₁ j₂ hlt
        · exact (hlt_disj j₂ j₁ hgt).symm
      -- Ordinary bound on ANY nonempty layer `H ∩ layerE j`:
      have hlayer_ord : ∀ j : Fin (t + 2), (H ∩ layerE j).Nonempty →
          (ℓ - 2) * (H ∩ layerE j).card + (ℓ + 2) ≤ ℓ * (vertsOf (H ∩ layerE j)).card := by
        intro j hneJ
        dsimp only [layerE] at hneJ ⊢
        split_ifs at hneJ ⊢ with h0 h1 hf hr
        · exact hEZ_ord _ Finset.inter_subset_right hneJ
        · exact hEB_ord _ Finset.inter_subset_right hneJ
        · have htour_eq : tours ⟨(⟨j.1 - 2, by omega⟩ : Fin t).1 + 1, by omega⟩ = cycF (j.1 - 1) := by
            funext i; dsimp only [tours]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            congr 1; omega
          have hsub : H ∩ (ET ⟨j.1 - 2, by omega⟩ ∪ Etours ⟨j.1 - 1, by omega⟩) ⊆
              ET ⟨j.1 - 2, by omega⟩ ∪ Etours ⟨(⟨j.1 - 2, by omega⟩ : Fin t).1 + 1, by omega⟩ := by
            have hEq : (⟨(⟨j.1 - 2, by omega⟩ : Fin t).1 + 1, by omega⟩ : Fin (t + 1)) = ⟨j.1 - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hEq]; exact Finset.inter_subset_right
          exact hord_fw ⟨j.1 - 2, by omega⟩ (htour_eq ▸ hcycF_inj (j.1 - 1)) _ hsub hneJ
        · have htour_eq : tours ⟨(⟨t + 1 + kStar.1 - j.1, by omega⟩ : Fin t).1, by omega⟩ =
              cycF (t + 1 + kStar.1 - j.1) := by
            funext i; dsimp only [tours]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          exact hord_rv ⟨t + 1 + kStar.1 - j.1, by omega⟩ (htour_eq ▸ hcycF_inj _) _
            Finset.inter_subset_right hneJ
        · by_cases hk_lt : kStar.1 + 1 < t
          · have htour_eq : tours ⟨kStar.1 + 1, by omega⟩ = cycF (kStar.1 + 1) := by
              funext i; dsimp only [tours]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            exact hord_fw kStar (htour_eq ▸ hcycF_inj (kStar.1 + 1)) _
              (Finset.inter_subset_right.trans Finset.subset_union_left) hneJ
          · have htour_eq : tours ⟨kStar.1, by omega⟩ = cycF kStar.1 := by
              funext i; dsimp only [tours]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            exact hord_rv kStar (htour_eq ▸ hcycF_inj kStar.1) _
              (Finset.inter_subset_right.trans Finset.subset_union_left) hneJ
      -- Rooted bound on ANY layer `j : Fin (t + 2)`:
      have hlayer_pot : ∀ j : Fin (t + 2),
          (ℓ - 2) * (H ∩ layerE j).card ≤
            ℓ * (vertsOf H ∩ layerV j).card + (if j.1 = t + 1 then (vertsOf H ∩ HT kStar).card else 0) := by
        intro j
        dsimp only [layerE, layerV]
        by_cases h0 : j.1 = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h), ite_eq_left_iff.mpr (fun h => absurd h0 h),
            ite_eq_right_iff.mpr (by omega), add_zero]
          exact (hEZ_pot _ Finset.inter_subset_right).trans
            (Nat.mul_le_mul_left _ (Finset.card_le_card
              (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_right_iff.mpr (fun h => absurd h h0)]
          by_cases h1 : j.1 = 1
          · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_left_iff.mpr (fun h => absurd h1 h),
              ite_eq_right_iff.mpr (by omega), add_zero]
            exact (hEB_pot _ Finset.inter_subset_right).trans
              (Nat.mul_le_mul_left _ (Finset.card_le_card
                (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_right_iff.mpr (fun h => absurd h h1)]
            by_cases hf : j.1 < 2 + kStar.1
            · rw [dite_eq_left hf, dite_eq_left hf, ite_eq_right_iff.mpr (by omega), add_zero]
              have htour_eq : tours ⟨(⟨j.1 - 2, by omega⟩ : Fin t).1 + 1, by omega⟩ = cycF (j.1 - 1) := by
                funext i; dsimp only [tours]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
                congr 1; omega
              have hsub : H ∩ (ET ⟨j.1 - 2, by omega⟩ ∪ Etours ⟨j.1 - 1, by omega⟩) ⊆
                  ET ⟨j.1 - 2, by omega⟩ ∪ Etours ⟨(⟨j.1 - 2, by omega⟩ : Fin t).1 + 1, by omega⟩ := by
                have hEq : (⟨(⟨j.1 - 2, by omega⟩ : Fin t).1 + 1, by omega⟩ : Fin (t + 1)) = ⟨j.1 - 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hEq]; exact Finset.inter_subset_right
              have h1 := hpot_fw ⟨j.1 - 2, by omega⟩ (htour_eq ▸ hcycF_inj (j.1 - 1)) _ hsub
              rw [htour_eq] at h1
              exact h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card
                (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
            · rw [dite_eq_right hf, dite_eq_right hf]
              by_cases hr : j.1 < t + 1
              · rw [dite_eq_left hr, dite_eq_left hr, ite_eq_right_iff.mpr (by omega), add_zero]
                have htour_eq : tours ⟨(⟨t + 1 + kStar.1 - j.1, by omega⟩ : Fin t).1, by omega⟩ =
                    cycF (t + 1 + kStar.1 - j.1) := by
                  funext i; dsimp only [tours]
                  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
                have h1 := hpot_rv ⟨t + 1 + kStar.1 - j.1, by omega⟩ (htour_eq ▸ hcycF_inj _)
                  (H ∩ (ET ⟨t + 1 + kStar.1 - j.1, by omega⟩ ∪ Etours ⟨t + 1 + kStar.1 - j.1, by omega⟩))
                  Finset.inter_subset_right
                rw [htour_eq] at h1
                exact h1.trans (Nat.mul_le_mul_left _ (Finset.card_le_card
                  (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
              · rw [dite_eq_right hr, dite_eq_right hr, ite_eq_left_iff.mpr (by omega)]
                exact (hpot_st kStar _ Finset.inter_subset_right).trans
                  (Nat.add_le_add
                    (Nat.mul_le_mul_left _ (Finset.card_le_card
                      (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
                    (Finset.card_le_card
                      (Finset.inter_subset_inter_right (vertsOf_subset_of_subset Finset.inter_subset_left))))
      -- Pick the FIRST nonempty layer `j₀ : Fin (t + 2)`!
      let neIdx : Finset (Fin (t + 2)) := Finset.univ.filter (fun j => (H ∩ layerE j).Nonempty)
      have hneIdx : neIdx.Nonempty := by
        obtain ⟨e₀, he0⟩ := hH_ne
        rcases Finset.mem_biUnion.mp (hcov he0) with ⟨j, _, hej⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e₀, Finset.mem_inter.mpr ⟨he0, hej⟩⟩⟩⟩
      obtain ⟨j₀, hj0_mem, hj0_min⟩ := Finset.exists_min_image neIdx Fin.val hneIdx
      have hj0_ne : (H ∩ layerE j₀).Nonempty := (Finset.mem_filter.mp hj0_mem).2
      let afterJ0 : Finset (Fin (t + 2)) := Finset.univ.filter (fun j => j₀.1 < j.1)
      have hH_le_after : H.card ≤ (H ∩ layerE j₀).card + ∑ j ∈ afterJ0, (H ∩ layerE j).card := by
        have hsub : H ⊆ (H ∩ layerE j₀) ∪ afterJ0.biUnion (fun j => H ∩ layerE j) := by
          intro e heH
          rcases Finset.mem_biUnion.mp (hcov heH) with ⟨j, _, hej⟩
          have hj_in : j ∈ neIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, Finset.mem_inter.mpr ⟨heH, hej⟩⟩⟩
          have hle : j₀.1 ≤ j.1 := hj0_min j hj_in
          rcases Nat.eq_or_lt_of_le hle with hEq | hlt
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heH, (Fin.ext hEq) ▸ hej⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_inter.mpr ⟨heH, hej⟩⟩)
        calc H.card ≤ ((H ∩ layerE j₀) ∪ afterJ0.biUnion (fun j => H ∩ layerE j)).card :=
              Finset.card_le_card hsub
          _ ≤ (H ∩ layerE j₀).card + (afterJ0.biUnion (fun j => H ∩ layerE j)).card :=
              Finset.card_union_le _ _
          _ ≤ (H ∩ layerE j₀).card + ∑ j ∈ afterJ0, (H ∩ layerE j).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
      have hV_le_after : (vertsOf (H ∩ layerE j₀)).card +
          ∑ j ∈ afterJ0, (vertsOf H ∩ layerV j).card ≤ (vertsOf H).card := by
        let U := vertsOf (H ∩ layerE j₀) ∪ afterJ0.biUnion (fun j => vertsOf H ∩ layerV j)
        have hU_sub : U ⊆ vertsOf H := by
          intro v hv; rcases Finset.mem_union.mp hv with h0 | hR
          · exact vertsOf_subset_of_subset Finset.inter_subset_left h0
          · rcases Finset.mem_biUnion.mp hR with ⟨_, _, hvj⟩; exact (Finset.mem_inter.mp hvj).1
        have hU_card : U.card = (vertsOf (H ∩ layerE j₀)).card +
            ∑ j ∈ afterJ0, (vertsOf H ∩ layerV j).card := by
          dsimp only [U]
          rw [Finset.card_union_of_disjoint, Finset.card_biUnion (fun j₁ _ j₂ _ hne =>
            (hlayerV_disj j₁ j₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right)]
          rw [Finset.disjoint_right]
          intro v hvR hv0
          rcases Finset.mem_biUnion.mp hvR with ⟨j, hj, hvj⟩
          have hlt : j₀.1 < j.1 := (Finset.mem_filter.mp hj).2
          exact Finset.disjoint_left.mp (hlayer_disj_prev j₀ j hlt)
            (vertsOf_subset_of_subset Finset.inter_subset_right hv0) (Finset.mem_inter.mp hvj).2
        rw [← hU_card]; exact Finset.card_le_card hU_sub
      have hslack_sum : ∑ j ∈ afterJ0, (if j.1 = t + 1 then (vertsOf H ∩ HT kStar).card else 0) ≤
          (vertsOf H ∩ HT kStar).card := by
        have h1 := Finset.sum_le_sum_of_subset (f := fun j : Fin (t + 2) =>
          if j.1 = t + 1 then (vertsOf H ∩ HT kStar).card else 0) (Finset.subset_univ afterJ0)
        have h2 : ∑ j : Fin (t + 2), (if j.1 = t + 1 then (vertsOf H ∩ HT kStar).card else 0) =
            (vertsOf H ∩ HT kStar).card := by
          have hEq : ∀ j : Fin (t + 2), (if j.1 = t + 1 then (vertsOf H ∩ HT kStar).card else 0) =
              if j = (⟨t + 1, by omega⟩ : Fin (t + 2)) then (vertsOf H ∩ HT kStar).card else 0 := fun j => by
            by_cases h : j.1 = t + 1
            · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
                ite_eq_left_iff.mpr (fun hn => absurd (Fin.ext h) hn)]
            · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h),
                ite_eq_right_iff.mpr (fun hn => absurd (congrArg Fin.val hn) h)]
          have hsum_eq : (∑ j : Fin (t + 2), if j.1 = t + 1 then (vertsOf H ∩ HT kStar).card else 0) =
              ∑ j : Fin (t + 2), if j = (⟨t + 1, by omega⟩ : Fin (t + 2)) then (vertsOf H ∩ HT kStar).card else 0 :=
            Finset.sum_congr rfl fun j _ => hEq j
          rw [hsum_eq, Finset.sum_ite_eq' Finset.univ (⟨t + 1, by omega⟩ : Fin (t + 2))]
          simp
        exact h1.trans h2.le
      have hcomb_ord : (ℓ - 2) * H.card + (ℓ + 2) ≤ ℓ * (vertsOf H).card + (vertsOf H ∩ HT kStar).card := by
        have h0 := hlayer_ord j₀ hj0_ne
        have hR : ∑ j ∈ afterJ0, (ℓ - 2) * (H ∩ layerE j).card ≤
            ℓ * (∑ j ∈ afterJ0, (vertsOf H ∩ layerV j).card) + (vertsOf H ∩ HT kStar).card := by
          calc ∑ j ∈ afterJ0, (ℓ - 2) * (H ∩ layerE j).card
              ≤ ∑ j ∈ afterJ0, (ℓ * (vertsOf H ∩ layerV j).card +
                  if j.1 = t + 1 then (vertsOf H ∩ HT kStar).card else 0) :=
                Finset.sum_le_sum fun j _ => hlayer_pot j
            _ = ℓ * (∑ j ∈ afterJ0, (vertsOf H ∩ layerV j).card) +
                ∑ j ∈ afterJ0, (if j.1 = t + 1 then (vertsOf H ∩ HT kStar).card else 0) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ ≤ ℓ * (∑ j ∈ afterJ0, (vertsOf H ∩ layerV j).card) + (vertsOf H ∩ HT kStar).card :=
                Nat.add_le_add_left hslack_sum _
        have hmulH : (ℓ - 2) * H.card ≤ (ℓ - 2) * (H ∩ layerE j₀).card +
            ∑ j ∈ afterJ0, (ℓ - 2) * (H ∩ layerE j).card := by
          calc (ℓ - 2) * H.card
              ≤ (ℓ - 2) * ((H ∩ layerE j₀).card + ∑ j ∈ afterJ0, (H ∩ layerE j).card) :=
                Nat.mul_le_mul_left _ hH_le_after
            _ = (ℓ - 2) * (H ∩ layerE j₀).card + ∑ j ∈ afterJ0, (ℓ - 2) * (H ∩ layerE j).card := by
                rw [Nat.mul_add, Finset.mul_sum]
        have hmulV := Nat.mul_le_mul_left ℓ hV_le_after
        rw [Nat.mul_add] at hmulV
        omega
      -- Convert `(ℓ - 2) * |H| + (ℓ + 2) ≤ ℓ * |V(H)| + slack` with `t * slack ≤ |V(H)| ≤ 3 * (|V(H)| - 2)`!
      have hV_le3 : (vertsOf H).card ≤ 3 * ((vertsOf H).card - 2) := by omega
      have hH_ge1 : 1 ≤ H.card := hH_ne.card_pos
      have hcomb_sub : (ℓ - 2) * (H.card - 1) ≤ ℓ * ((vertsOf H).card - 2) + (vertsOf H ∩ HT kStar).card := by
        have h1 : (ℓ - 2) * (H.card - 1) + (ℓ - 2) = (ℓ - 2) * H.card := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hH_ge1]
        have h2 : ℓ * ((vertsOf H).card - 2) + 2 * ℓ = ℓ * (vertsOf H).card := by
          have : ℓ * ((vertsOf H).card - 2) + ℓ * 2 = ℓ * ((vertsOf H).card - 2 + 2) := (Nat.mul_add _ _ _).symm
          rw [Nat.sub_add_cancel (by omega : 2 ≤ (vertsOf H).card)] at this
          linarith
        omega
      have hfinal_nat : t * ((ℓ - 2) * (H.card - 1)) ≤ (t * ℓ + 3) * ((vertsOf H).card - 2) := by
        have h1 := Nat.mul_le_mul_left t hcomb_sub
        rw [Nat.mul_add] at h1
        have h2 : t * (vertsOf H ∩ HT kStar).card ≤ 3 * ((vertsOf H).card - 2) :=
          hkStar_bound.trans hV_le3
        have h3 : t * (ℓ * ((vertsOf H).card - 2)) + 3 * ((vertsOf H).card - 2) =
            (t * ℓ + 3) * ((vertsOf H).card - 2) := by ring
        omega
      have hv2_pos : (0 : ℝ) < ((vertsOf H).card : ℝ) - 2 := by
        have : (3 : ℝ) ≤ ((vertsOf H).card : ℝ) := by exact_mod_cast h3
        linarith
      have hfinal_R : (t : ℝ) * (((ℓ : ℝ) - 2) * ((H.card : ℝ) - 1)) ≤
          ((t : ℝ) * (ℓ : ℝ) + 3) * (((vertsOf H).card : ℝ) - 2) := by
        have hcast : ((t * ((ℓ - 2) * (H.card - 1)) : ℕ) : ℝ) ≤
            (((t * ℓ + 3) * ((vertsOf H).card - 2) : ℕ) : ℝ) := by exact_mod_cast hfinal_nat
        push_cast at hcast
        rw [Nat.cast_sub (by omega : 2 ≤ ℓ), Nat.cast_sub hH_ge1,
          Nat.cast_sub (by omega : 2 ≤ (vertsOf H).card)] at hcast
        push_cast at hcast; linarith
      rw [div_le_iff₀ hv2_pos]
      have hRHS_eq : ((ℓ : ℝ) / ((ℓ : ℝ) - 2) + 3 / (((ℓ : ℝ) - 2) * (t : ℝ))) =
          ((t : ℝ) * (ℓ : ℝ) + 3) / ((t : ℝ) * ((ℓ : ℝ) - 2)) := by
        field_simp [hℓ2_pos.ne', ht_pos.ne']
      rw [hRHS_eq]
      have hdenom_pos : (0 : ℝ) < (t : ℝ) * ((ℓ : ℝ) - 2) := mul_pos ht_pos hℓ2_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
      linarith
  -- Step 8: Vertex count bound on `V_A`:
  have hVA_card : V_A.card ≤ V_L.card + 2 * ℓ * V_L.card + 1 +
      (2 * ℓ + 2) * t * (E_L.card + 4 * ℓ * V_L.card + 2) := by
    have hVmid_le : V_mid.card ≤ t * M := by
      have hcard_mid : midIdx.card ≤ t := by
        have hsub : midIdx ⊆ Finset.univ.filter (fun k : Fin (t + 1) => k.1 < t) := fun k hk =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩
        have hlt_card : (Finset.univ.filter (fun k : Fin (t + 1) => k.1 < t)).card = t := by
          have hbij : (Finset.univ : Finset (Fin t)).image (fun k : Fin t => (⟨k.1, by omega⟩ : Fin (t + 1))) =
              Finset.univ.filter (fun k : Fin (t + 1) => k.1 < t) := by
            ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; exact j.2, fun hk => ⟨⟨k.1, hk⟩, Fin.ext rfl⟩⟩
          rw [← hbij, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj h)),
            Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_le_card hsub).trans hlt_card.le
      calc V_mid.card ≤ ∑ k ∈ midIdx, (V_cyc k.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ midIdx, M := Finset.sum_le_sum fun k _ => (Finset.card_image_le).trans (by simp)
        _ = midIdx.card * M := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ t * M := Nat.mul_le_mul_right M hcard_mid
    have hVtrans_le : V_trans.card ≤ 2 * ℓ * M * t := by
      calc V_trans.card ≤ ∑ k : Fin t, (VT k).card := Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin t, 2 * ℓ * M := Finset.sum_le_sum fun k _ => hVT_card k
        _ = 2 * ℓ * M * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have h1 := Finset.card_union_le (V_L ∪ V_Z ∪ V_B ∪ V_mid) V_trans
    have h2 := Finset.card_union_le (V_L ∪ V_Z ∪ V_B) V_mid
    have h3 := Finset.card_union_le (V_L ∪ V_Z) V_B
    have h4 := Finset.card_union_le V_L V_Z
    have hVB_M : V_B.card ≤ M := by rw [← hMK]; exact hVB_card
    have hM_le_tM : M ≤ t * M := Nat.le_mul_of_pos_left M (by omega)
    have hM_sum : M + t * M + 2 * ℓ * M * t ≤ (2 * ℓ + 2) * t * M := by
      have hEq : t * M + t * M + 2 * ℓ * M * t = (2 * ℓ + 2) * t * M := by ring
      omega
    have hM_mul : (2 * ℓ + 2) * t * M ≤ (2 * ℓ + 2) * t * (E_L.card + 4 * ℓ * V_L.card + 2) :=
      Nat.mul_le_mul_left _ hM_le
    dsimp only [V_A]
    have := hVZ_card
    omega
  exact ⟨E_A, V_A, B₁, B₂, hVL_sub_VA, hEA_verts_VA, hVA_card,
    ⟨hDiv.1, hEA_simple, hDiv.2.1, hEA_no_VL, hEL_EA_disj, hB1_decomp, hB2_decomp⟩, hDens⟩

/-- **Exact Upper Bound for All `ℓ ≥ 3` (`CYCLES.md`):**
For every `ℓ ≥ 3` and every `ε > 0`, `ℓ / (ℓ - 2) + ε` is admissible for `C_ℓ`-absorbers! -/
theorem admissibleCycle_add_eps {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    AdmissibleCycle ℓ ((ℓ : ℝ) / ((ℓ : ℝ) - 2) + ε) := by
  by_cases h3 : ℓ = 3
  · subst h3; exact admissibleCycle_three_add_eps hε
  have hℓ4 : 4 ≤ ℓ := by omega
  have hℓ2_pos : (0 : ℝ) < (ℓ : ℝ) - 2 := by
    have h4R : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
    linarith
  have hr_pos : 0 < (ℓ : ℝ) / ((ℓ : ℝ) - 2) + ε := by positivity
  let t : ℕ := max 2 (Nat.ceil (3 / (((ℓ : ℝ) - 2) * ε)) + 1)
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht_ge : 3 / (((ℓ : ℝ) - 2) * ε) ≤ (t : ℝ) := by
    have h1_nat : Nat.ceil (3 / (((ℓ : ℝ) - 2) * ε)) ≤ t :=
      (Nat.le_succ _).trans (le_max_right 2 _)
    have h1 : (Nat.ceil (3 / (((ℓ : ℝ) - 2) * ε)) : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1_nat
    exact (Nat.le_ceil _).trans h1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have h2R : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    linarith
  have hslack : 3 / (((ℓ : ℝ) - 2) * (t : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hℓ2_pos ht_pos)]
    have h1 := (div_le_iff₀ (mul_pos hℓ2_pos hε)).mp ht_ge
    nlinarith
  refine ⟨hr_pos, fun C₁ => ?_⟩
  refine ⟨C₁ + 2 * ℓ * C₁ + 1 + (2 * ℓ + 2) * t * (C₁ * C₁ + 4 * ℓ * C₁ + 2), fun E_L V_L hVL hDiv => ?_⟩
  obtain ⟨E_A, V_A, B₁, B₂, hsub, hverts, hcard, hAbs, hDens⟩ :=
    exists_cycle_absorber_ge_four hℓ4 ht2 hDiv
  have hEL_card : E_L.card ≤ C₁ * C₁ := by
    have hsub_p : E_L ⊆ (V_L ×ˢ V_L).image (fun p => ({p.1, p.2} : Finset ℕ)) := by
      intro e he
      obtain ⟨u, v, _, rfl⟩ := edge_eq_pair (hDiv.1 e he)
      exact Finset.mem_image.mpr ⟨(u, v),
        Finset.mem_product.mpr ⟨hDiv.2.1 (mem_vertsOf_iff.mpr ⟨_, he, by simp⟩),
          hDiv.2.1 (mem_vertsOf_iff.mpr ⟨_, he, by simp⟩)⟩, rfl⟩
    calc E_L.card ≤ ((V_L ×ˢ V_L).image (fun p => ({p.1, p.2} : Finset ℕ))).card := Finset.card_le_card hsub_p
      _ ≤ (V_L ×ˢ V_L).card := Finset.card_image_le
      _ = V_L.card * V_L.card := Finset.card_product V_L V_L
      _ ≤ C₁ * C₁ := Nat.mul_le_mul hVL hVL
  have hcard_C2 : V_A.card ≤ C₁ + 2 * ℓ * C₁ + 1 + (2 * ℓ + 2) * t * (C₁ * C₁ + 4 * ℓ * C₁ + 2) := by
    have h1 : E_L.card + 4 * ℓ * V_L.card + 2 ≤ C₁ * C₁ + 4 * ℓ * C₁ + 2 := by
      have := Nat.mul_le_mul_left (4 * ℓ) hVL; omega
    have h2 : (2 * ℓ + 2) * t * (E_L.card + 4 * ℓ * V_L.card + 2) ≤
        (2 * ℓ + 2) * t * (C₁ * C₁ + 4 * ℓ * C₁ + 2) := Nat.mul_le_mul_left _ h1
    have h3 : 2 * ℓ * V_L.card ≤ 2 * ℓ * C₁ := Nat.mul_le_mul_left _ hVL
    omega
  refine ⟨E_A, V_A, B₁, B₂, hsub, hverts, hcard_C2, hAbs, ?_⟩
  exact ⟨fun H hH hUne => (hDens.1 H hH hUne).trans (by linarith),
         fun H hH h3 => (hDens.2 H hH h3).trans (by linarith)⟩

/-- **MAIN THEOREM (`CYCLES.md`):**
For EVERY cycle length `ℓ ≥ 3`, the exact cycle absorber density threshold is
`d_abs(C_ℓ) = ℓ / (ℓ - 2)` (and the infimum is strictly unattained by `admissibleCycle_gt_all_l`)! -/
theorem dAbsCycle_eq_all_l {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    dAbsCycle ℓ = (ℓ : ℝ) / ((ℓ : ℝ) - 2) := by
  have hne : {r | AdmissibleCycle ℓ r}.Nonempty := ⟨_, admissibleCycle_add_eps hℓ zero_lt_one⟩
  have hge : (ℓ : ℝ) / ((ℓ : ℝ) - 2) ≤ dAbsCycle ℓ := dAbsCycle_ge_all_l hℓ hne
  have hle : dAbsCycle ℓ ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 2) := by
    by_contra hgt
    push Not at hgt
    set ε := (dAbsCycle ℓ - (ℓ : ℝ) / ((ℓ : ℝ) - 2)) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have hadm : AdmissibleCycle ℓ ((ℓ : ℝ) / ((ℓ : ℝ) - 2) + ε) := admissibleCycle_add_eps hℓ hε
    have hbdd : BddBelow {r | AdmissibleCycle ℓ r} :=
      ⟨(ℓ : ℝ) / ((ℓ : ℝ) - 2), fun _ hr => (admissibleCycle_gt_all_l hℓ hr).le⟩
    have hcs : dAbsCycle ℓ ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 2) + ε := csInf_le hbdd hadm
    linarith
  exact le_antisymm hle hge

end UpperGeFour

end DKPAbsorberBarrier.CycleDensityBarrier

end
