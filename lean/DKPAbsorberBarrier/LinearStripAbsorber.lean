module

public import DKPAbsorberBarrier.UpperBoundAllQ
public import Mathlib.Tactic

/-!
# Linear-Order Constant-Width Strip Star Transformers & `O_q((m + 1) / ε)` `K_q`-Absorbers

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Replaces the exponentially branching tree construction `D(d, ℓ)` of `StarTransformer.lean`
(`M = d (d - 1)^{ℓ - 1}` leaves) with the constant-width `d`-regular simple bipartite strip
`S(d, ℓ)` (`w = d(d - 1)` width, `O_q(ℓ)` edges, `RANDOM.md` §1 + Referee #1 §5), proving:

1. **Part 1 (`LinearStripStar`):** Explicit constant-width strip star transformer
   `exists_linear_strip_star_transformer_nat` for every `q ≥ 4` and `ℓ ≥ 2` with
   `HasRooted2Density E_T R (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1))` AND explicit linear
   non-root vertex count `(vertsOf E_T \ R).card ≤ 2 * q * q * q * ℓ`.
2. **Part 2 (`LinearAntiClique`):** Linear-order anti-clique absorbers for all `q ≥ 3`
   (`(vertsOf E_A \ V_S1).card ≤ C_ac(q) * k`).
3. **Part 3 (`LinearInitialAndMain`):** Linear-order anchor integral `K_q`-decomposition
   (`∑ |w Q| ≤ C_int(q) * m`), linear-order initial `K_q`-absorber, and the flagship theorem
   **`exists_linear_dense_kq_absorber`**: every `K_q`-divisible `m`-edge simple graph `(E_L, V_L)`
   admits a `K_q`-absorber with `HasRooted2Density E_A V_L (q * k + 1) k` and
   `(vertsOf E_A \ V_L).card ≤ C_q * (E_L.card + 1) * k`!
-/

@[expose] public section

namespace DKPAbsorberBarrier.LinearStripAbsorber

open Finset RankAndUpperBound UpperBase

/-! ### Part 1: Constant-Width Simple `d`-Regular Bipartite Strip `S(d, ℓ)` & Star Transformer -/

section LinearStripStar

open scoped Classical

/-- Flat vertex type of the constant-width `d`-regular bipartite strip `S(d, ℓ)` (`d ≥ 3, ℓ ≥ 2`):
- `Sum.inl c`: root of half `c : Fin 2` (level `0`);
- `Sum.inr (Sum.inl (c, i))`: level-`1` vertex `i : Fin d` of half `c`;
- `Sum.inr (Sum.inr (c, k, j))`: level-`(k + 2)` vertex `j : Fin (d * (d - 1))` of half `c`
  (`k : Fin (ℓ - 1)` covers levels `2, ..., ℓ`). -/
abbrev SNode (d ℓ : ℕ) :=
  Fin 2 ⊕ (Fin 2 × Fin d) ⊕ (Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)))

/-- Flat edge type of the constant-width strip `S(d, ℓ)`:
- `Sum.inl (c, i)`: level `0 → 1` edge;
- `Sum.inr (Sum.inl (c, i, r))`: level `1 → 2` edge (`j = i * (d - 1) + r`);
- `Sum.inr (Sum.inr (Sum.inl (c, j, ⟨k, s⟩)))`: level `(k + 2) → (k + 3)` edge (`k : Fin (ℓ - 2)`),
  using `(d - 1)` cyclic shifts when `k` is even and the identity matching (`s = 0`) when `k` is odd;
- `Sum.inr (Sum.inr (Sum.inr (j, s)))`: level `ℓ` cross-edge between half `0` and half `1`,
  using `(d - 1)` cyclic shifts when `ℓ` is even and the identity matching (`s = 0`) when `ℓ` is odd. -/
abbrev SEdge (d ℓ : ℕ) :=
  (Fin 2 × Fin d) ⊕
  (Fin 2 × Fin d × Fin (d - 1)) ⊕
  (Fin 2 × Fin (d * (d - 1)) × ((k : Fin (ℓ - 2)) × Fin (if k.1 % 2 = 0 then d - 1 else 1))) ⊕
  (Fin (d * (d - 1)) × Fin (if ℓ % 2 = 0 then d - 1 else 1))

/-- Vertex type of the linear-strip star transformer `T_strip(q, ℓ)`:
`Sum.inl 0, Sum.inl 1` are the two star centers and `Sum.inr e` are the edge-vertices of `S(q - 1, ℓ)`. -/
abbrev StripVert (q ℓ : ℕ) := Fin 2 ⊕ SEdge (q - 1) ℓ

/-- Bipartition color `Fin 2` of a vertex of `S(d, ℓ)`. -/
def sNodeColor {d ℓ : ℕ} (z : SNode d ℓ) : Fin 2 :=
  match z with
  | Sum.inl c => c
  | Sum.inr (Sum.inl (c, _)) => c + 1
  | Sum.inr (Sum.inr (c, k, _)) => c + ⟨k.1 % 2, Nat.mod_lt _ (by decide)⟩

/-- Width positivity helper `0 < d * (d - 1)` for `d ≥ 3`. -/
lemma width_pos {d : ℕ} (hd : 3 ≤ d) : 0 < d * (d - 1) :=
  Nat.mul_pos (by omega) (by omega)

/-- Shift bound helper `d - 1 < d * (d - 1)` for `d ≥ 3`. -/
lemma shift_lt_width {d : ℕ} (hd : 3 ≤ d) : d - 1 < d * (d - 1) := by
  have h1 : 1 * (d - 1) < d * (d - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  simpa using h1

/-- Dependent-`Fin` sigma equality helper for step edges. -/
lemma step_sigma_eq {d ℓ : ℕ} {k₁ k₂ : Fin (ℓ - 2)}
    {s₁ : Fin (if k₁.1 % 2 = 0 then d - 1 else 1)}
    {s₂ : Fin (if k₂.1 % 2 = 0 then d - 1 else 1)} (hk : k₁ = k₂) (hs : s₁.1 = s₂.1) :
    (⟨k₁, s₁⟩ : (k : Fin (ℓ - 2)) × Fin (if k.1 % 2 = 0 then d - 1 else 1)) = ⟨k₂, s₂⟩ := by
  subst hk; congr 1; exact Fin.ext hs

/-- First endpoint of an edge `e : SEdge d ℓ`. -/
def sEdgeEnd0 {d ℓ : ℕ} (_hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) (e : SEdge d ℓ) : SNode d ℓ :=
  match e with
  | Sum.inl (c, _) => Sum.inl c
  | Sum.inr (Sum.inl (c, i, _)) => Sum.inr (Sum.inl (c, i))
  | Sum.inr (Sum.inr (Sum.inl (c, j, ⟨k, _⟩))) => Sum.inr (Sum.inr (c, ⟨k.1, by omega⟩, j))
  | Sum.inr (Sum.inr (Sum.inr (j, _))) => Sum.inr (Sum.inr (0, ⟨ℓ - 2, by omega⟩, j))

/-- Second endpoint of an edge `e : SEdge d ℓ`. -/
def sEdgeEnd1 {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) (e : SEdge d ℓ) : SNode d ℓ :=
  match e with
  | Sum.inl (c, i) => Sum.inr (Sum.inl (c, i))
  | Sum.inr (Sum.inl (c, i, r)) =>
      Sum.inr (Sum.inr (c, ⟨0, by omega⟩,
        ⟨i.1 * (d - 1) + r.1, by
          have hi : i.1 + 1 ≤ d := i.2
          have h1 : i.1 * (d - 1) + (d - 1) ≤ d * (d - 1) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (d - 1) hi
          omega⟩))
  | Sum.inr (Sum.inr (Sum.inl (c, j, ⟨k, s⟩))) =>
      Sum.inr (Sum.inr (c, ⟨k.1 + 1, by omega⟩,
        ⟨(j.1 + s.1) % (d * (d - 1)), Nat.mod_lt _ (width_pos hd)⟩))
  | Sum.inr (Sum.inr (Sum.inr (j, s))) =>
      Sum.inr (Sum.inr (1, ⟨ℓ - 2, by omega⟩,
        ⟨(j.1 + s.1) % (d * (d - 1)), Nat.mod_lt _ (width_pos hd)⟩))

/-- Every edge of `S(d, ℓ)` connects opposite bipartition colors. -/
lemma sEdgeEnds_opp_color {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) (e : SEdge d ℓ) :
    sNodeColor (sEdgeEnd0 hd hℓ e) ≠ sNodeColor (sEdgeEnd1 hd hℓ e) := by
  rcases e with ⟨c, i⟩ | ⟨c, i, r⟩ | ⟨c, j, ⟨k, s⟩⟩ | ⟨j, s⟩
  · dsimp only [sEdgeEnd0, sEdgeEnd1, sNodeColor]
    fin_cases c <;> simp
  · dsimp only [sEdgeEnd0, sEdgeEnd1, sNodeColor]
    fin_cases c <;> simp
  · dsimp only [sEdgeEnd0, sEdgeEnd1, sNodeColor]
    intro hEq
    have h1 := add_left_cancel hEq
    have h2 := congrArg Fin.val h1
    dsimp only at h2
    omega
  · dsimp only [sEdgeEnd0, sEdgeEnd1, sNodeColor]
    intro hEq
    have h1 := add_right_cancel hEq
    exact absurd h1 (by decide)

/-- Cyclic shift injectivity mod `w` when `s₁, s₂ < w`. -/
lemma mod_add_cancel_of_lt {w a s₁ s₂ : ℕ} (ha : a < w) (h1 : s₁ < w) (h2 : s₂ < w)
    (hmod : (a + s₁) % w = (a + s₂) % w) : s₁ = s₂ := by
  by_cases ha1 : a + s₁ < w <;> by_cases ha2 : a + s₂ < w
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod; omega
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Cyclic shift subtraction inverse: `((a + w - s) % w + s) % w = a` for `a, s < w`. -/
lemma mod_sub_add_cancel {w a s : ℕ} (ha : a < w) (hs : s < w) :
    ((a + w - s) % w + s) % w = a := by
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Cyclic shift recovery: if `(b + s) % w = a` with `a, b, s < w`, then `b = (a + w - s) % w`. -/
lemma eq_mod_sub_of_mod_add {w a b s : ℕ} (_ha : a < w) (hb : b < w) (hs : s < w)
    (hmod : (b + s) % w = a) : b = (a + w - s) % w := by
  by_cases hlt : b + s < w
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    have h1 : a + w - s = b + w := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have h1 : a + w - s = b := by omega
    rw [h1, Nat.mod_eq_of_lt hb]

/-- Simplicity of `S(d, ℓ)`: no two distinct edges share the same unordered endpoint pair. -/
lemma sEdges_simple {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) {e₁ e₂ : SEdge d ℓ}
    (h : ({sEdgeEnd0 hd hℓ e₁, sEdgeEnd1 hd hℓ e₁} : Finset (SNode d ℓ)) =
         {sEdgeEnd0 hd hℓ e₂, sEdgeEnd1 hd hℓ e₂}) : e₁ = e₂ := by
  have hw := shift_lt_width hd
  rw [pair_eq_pair_iff] at h
  rcases e₁ with ⟨c₁, i₁⟩ | ⟨c₁, i₁, r₁⟩ | ⟨c₁, j₁, ⟨k₁, s₁⟩⟩ | ⟨j₁, s₁⟩ <;>
  rcases e₂ with ⟨c₂, i₂⟩ | ⟨c₂, i₂, r₂⟩ | ⟨c₂, j₂, ⟨k₂, s₂⟩⟩ | ⟨j₂, s₂⟩ <;>
  dsimp only [sEdgeEnd0, sEdgeEnd1] at h
  · rcases h with ⟨h0, h1⟩ | ⟨h0, _⟩
    · have hc := Sum.inl.inj h0
      have hi := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h1))
      subst hc; subst hi; rfl
    · simp at h0
  · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
  · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
  · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
  · rcases h with ⟨h0, _⟩ | ⟨_, h1⟩
    · simp at h0
    · simp at h1
  · rcases h with ⟨h0, h1⟩ | ⟨h0, _⟩
    · have hci := Sum.inl.inj (Sum.inr.inj h0)
      have hc : c₁ = c₂ := congrArg Prod.fst hci
      have hi : i₁ = i₂ := congrArg Prod.snd hci
      subst hc; subst hi
      have hj := congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2.1)
        (Sum.inr.inj (Sum.inr.inj h1))
      dsimp only at hj
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr; rfl
    · simp at h0
  · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
  · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
  · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
  · rcases h with ⟨h0, _⟩ | ⟨_, h1⟩
    · simp at h0
    · simp at h1
  · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hp0 := Sum.inr.inj (Sum.inr.inj h0)
      have hp1 := Sum.inr.inj (Sum.inr.inj h1)
      have hc : c₁ = c₂ := congrArg Prod.fst hp0
      have hk : k₁ = k₂ := Fin.ext (congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.1.1) hp0)
      have hj : j₁ = j₂ := congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2) hp0
      have hmod : (j₁.1 + s₁.1) % (d * (d - 1)) = (j₂.1 + s₂.1) % (d * (d - 1)) :=
        congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2.1) hp1
      rw [hj] at hmod
      have hs1_lt : s₁.1 < d * (d - 1) := by have := s₁.2; split_ifs at this <;> omega
      have hs2_lt : s₂.1 < d * (d - 1) := by have := s₂.2; split_ifs at this <;> omega
      have hs : s₁.1 = s₂.1 := mod_add_cancel_of_lt j₂.2 hs1_lt hs2_lt hmod
      subst hc; subst hj
      exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inl (c₁, j₁, x)))) (step_sigma_eq hk hs)
    · exfalso
      have hA := congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.1.1) (Sum.inr.inj (Sum.inr.inj h0))
      have hB := congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.1.1) (Sum.inr.inj (Sum.inr.inj h1))
      dsimp only at hA hB; omega
  · exfalso
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      (have hc0 := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h0));
       have hc1 := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h1));
       dsimp only at hc0 hc1; rw [hc0] at hc1; exact absurd hc1 (by decide))
  · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
  · rcases h with ⟨h0, _⟩ | ⟨_, h1⟩
    · simp at h0
    · simp at h1
  · exfalso
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      (have hc0 := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h0));
       have hc1 := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h1));
       dsimp only at hc0 hc1; rw [← hc0] at hc1; exact absurd hc1 (by decide))
  · rcases h with ⟨h0, h1⟩ | ⟨h0, _⟩
    · have hp0 := Sum.inr.inj (Sum.inr.inj h0)
      have hp1 := Sum.inr.inj (Sum.inr.inj h1)
      have hj : j₁ = j₂ := congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2) hp0
      subst hj
      have hmod : (j₁.1 + s₁.1) % (d * (d - 1)) = (j₁.1 + s₂.1) % (d * (d - 1)) :=
        congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2.1) hp1
      have hs1_lt : s₁.1 < d * (d - 1) := by have := s₁.2; split_ifs at this <;> omega
      have hs2_lt : s₂.1 < d * (d - 1) := by have := s₂.2; split_ifs at this <;> omega
      have hs : s₁ = s₂ := Fin.ext (mod_add_cancel_of_lt j₁.2 hs1_lt hs2_lt hmod)
      subst hs; rfl
    · exfalso
      have hc0 := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h0))
      dsimp only at hc0; exact absurd hc0 (by decide)

/-- Incident edges of `S(d, ℓ)` at vertex `z`. -/
noncomputable def incSEdges {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) (z : SNode d ℓ) : Finset (SEdge d ℓ) :=
  Finset.univ.filter (fun e => sEdgeEnd0 hd hℓ e = z ∨ sEdgeEnd1 hd hℓ e = z)

lemma mem_incSEdges_iff {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) (z : SNode d ℓ) (e : SEdge d ℓ) :
    e ∈ incSEdges hd hℓ z ↔ sEdgeEnd0 hd hℓ e = z ∨ sEdgeEnd1 hd hℓ e = z := by
  simp [incSEdges]

/-- Exact `d`-regularity of `S(d, ℓ)`: EVERY vertex `z : SNode d ℓ` has degree `d`. -/
lemma card_incSEdges {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) (z : SNode d ℓ) :
    (incSEdges hd hℓ z).card = d := by
  have hw_pos := width_pos hd
  have hw_gt := shift_lt_width hd
  rcases z with c | ⟨c, i⟩ | ⟨c, k, j⟩
  · -- Level `0` root: `d` edges `Sum.inl (c, i)`!
    have hbij : incSEdges hd hℓ (Sum.inl c) =
        (Finset.univ : Finset (Fin d)).image (fun i => (Sum.inl (c, i) : SEdge d ℓ)) := by
      ext e; simp only [mem_incSEdges_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases e with ⟨c', i'⟩ | ⟨c', i', r'⟩ | ⟨c', j', ⟨k', s'⟩⟩ | ⟨j', s'⟩
        · rcases h with h0 | h1
          · exact ⟨i', by rw [Sum.inl.inj h0]⟩
          · simp [sEdgeEnd1] at h1
        · rcases h with h0 | h0 <;> simp [sEdgeEnd0, sEdgeEnd1] at h0
        · rcases h with h0 | h0 <;> simp [sEdgeEnd0, sEdgeEnd1] at h0
        · rcases h with h0 | h0 <;> simp [sEdgeEnd0, sEdgeEnd1] at h0
      · rintro ⟨i, rfl⟩; left; rfl
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))]
    simp
  · -- Level `1` node `(c, i)`: `1` edge `Sum.inl (c, i)` + `d - 1` edges `Sum.inr (Sum.inl (c, i, r))`!
    have hbij : incSEdges hd hℓ (Sum.inr (Sum.inl (c, i))) =
        insert (Sum.inl (c, i) : SEdge d ℓ)
          ((Finset.univ : Finset (Fin (d - 1))).image (fun r => Sum.inr (Sum.inl (c, i, r)))) := by
      ext e; simp only [mem_incSEdges_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases e with ⟨c', i'⟩ | ⟨c', i', r'⟩ | ⟨c', j', ⟨k', s'⟩⟩ | ⟨j', s'⟩
        · rcases h with h0 | h1
          · simp [sEdgeEnd0] at h0
          · left; exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj h1))
        · rcases h with h0 | h1
          · right
            have hci := Sum.inl.inj (Sum.inr.inj h0)
            have hc : c' = c := congrArg Prod.fst hci
            have hi : i' = i := congrArg Prod.snd hci
            subst hc; subst hi; exact ⟨r', rfl⟩
          · simp [sEdgeEnd1] at h1
        · rcases h with h0 | h0 <;> simp [sEdgeEnd0, sEdgeEnd1] at h0
        · rcases h with h0 | h0 <;> simp [sEdgeEnd0, sEdgeEnd1] at h0
      · rintro (rfl | ⟨r, rfl⟩)
        · right; rfl
        · left; rfl
    rw [hbij, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
    · simp; omega
    · intro r₁ r₂ h; exact congrArg (fun p => p.2.2) (Sum.inl.inj (Sum.inr.inj h))
    · intro hm; rcases Finset.mem_image.mp hm with ⟨_, _, h⟩; simp at h
  · -- Level `k + 2` body node `(c, k, j)`: split into incoming (`InE`) and outgoing (`OutE`)!
    let InE : Finset (SEdge d ℓ) :=
      if hk0 : k.1 = 0 then
        {Sum.inr (Sum.inl (c, ⟨j.1 / (d - 1),
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.2 (mul_comm d (d - 1)))⟩,
          ⟨j.1 % (d - 1), Nat.mod_lt _ (by omega)⟩))}
      else
        let kP : Fin (ℓ - 2) := ⟨k.1 - 1, by omega⟩
        (Finset.univ : Finset (Fin (if kP.1 % 2 = 0 then d - 1 else 1))).image fun s =>
          Sum.inr (Sum.inr (Sum.inl (c, ⟨(j.1 + d * (d - 1) - s.1) % (d * (d - 1)), Nat.mod_lt _ hw_pos⟩, ⟨kP, s⟩)))
    let OutE : Finset (SEdge d ℓ) :=
      if hkl : k.1 < ℓ - 2 then
        let kC : Fin (ℓ - 2) := ⟨k.1, hkl⟩
        (Finset.univ : Finset (Fin (if kC.1 % 2 = 0 then d - 1 else 1))).image fun s =>
          Sum.inr (Sum.inr (Sum.inl (c, j, ⟨kC, s⟩)))
      else
        (Finset.univ : Finset (Fin (if ℓ % 2 = 0 then d - 1 else 1))).image fun s =>
          if c = 0 then Sum.inr (Sum.inr (Sum.inr (j, s)))
          else Sum.inr (Sum.inr (Sum.inr (⟨(j.1 + d * (d - 1) - s.1) % (d * (d - 1)), Nat.mod_lt _ hw_pos⟩, s)))
    have hIn_card : InE.card = if k.1 % 2 = 0 then 1 else d - 1 := by
      dsimp only [InE]
      by_cases hk0 : k.1 = 0
      · simp only [hk0, ↓reduceDIte, Finset.card_singleton, Nat.zero_mod, ↓reduceIte]
      · simp only [hk0, ↓reduceDIte]
        rw [Finset.card_image_of_injective]
        · simp only [Finset.card_univ, Fintype.card_fin]
          by_cases hkpar : k.1 % 2 = 0
          · have hodd : ¬ (k.1 - 1) % 2 = 0 := by omega
            simp only [hkpar, hodd, ↓reduceIte]
          · have hev : (k.1 - 1) % 2 = 0 := by omega
            simp only [hkpar, hev, ↓reduceIte]
        · intro s₁ s₂ hEq
          have hs := congrArg (fun p => p.2.2) (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hEq)))
          exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    have hOut_card : OutE.card = if k.1 % 2 = 0 then d - 1 else 1 := by
      dsimp only [OutE]
      by_cases hkl : k.1 < ℓ - 2
      · simp only [hkl, ↓reduceDIte]
        rw [Finset.card_image_of_injective]
        · simp only [Finset.card_univ, Fintype.card_fin]
        · intro s₁ s₂ hEq
          have hs := congrArg (fun p => p.2.2) (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hEq)))
          exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
      · simp only [hkl, ↓reduceDIte]
        have hkeq : k.1 = ℓ - 2 := by omega
        rw [Finset.card_image_of_injective]
        · simp only [Finset.card_univ, Fintype.card_fin]
          by_cases hl : ℓ % 2 = 0
          · have hkpar : k.1 % 2 = 0 := by omega
            simp only [hl, hkpar, ↓reduceIte]
          · have hkpar : ¬ k.1 % 2 = 0 := by omega
            simp only [hl, hkpar, ↓reduceIte]
        · intro s₁ s₂ hEq
          by_cases hc0 : c = 0
          · simp only [hc0, ↓reduceIte] at hEq
            exact congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hEq)))
          · simp only [hc0, ↓reduceIte] at hEq
            exact congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hEq)))
    have hDisj : Disjoint InE OutE := by
      rw [Finset.disjoint_left]; intro e h1 h2
      dsimp only [InE] at h1; dsimp only [OutE] at h2
      by_cases hk0 : k.1 = 0 <;> by_cases hkl : k.1 < ℓ - 2
      · simp only [hk0, ↓reduceDIte, Finset.mem_singleton] at h1; subst h1
        simp only [hkl, ↓reduceDIte] at h2
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; simp at hEq
      · simp only [hk0, ↓reduceDIte, Finset.mem_singleton] at h1; subst h1
        simp only [hkl, ↓reduceDIte] at h2
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        by_cases hc0 : c = 0 <;> simp only [hc0, ↓reduceIte] at hEq <;> simp at hEq
      · simp only [hk0, ↓reduceDIte] at h1; simp only [hkl, ↓reduceDIte] at h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        have hs := congrArg (fun p => p.2.2) (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hEq)))
        have hkEq := congrArg Fin.val (Sigma.mk.inj_iff.mp hs).1
        dsimp only at hkEq; omega
      · simp only [hk0, ↓reduceDIte] at h1; simp only [hkl, ↓reduceDIte] at h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        by_cases hc0 : c = 0 <;> simp only [hc0, ↓reduceIte] at hEq <;> simp at hEq
    have hbij : incSEdges hd hℓ (Sum.inr (Sum.inr (c, k, j))) = InE ∪ OutE := by
      ext e; simp only [mem_incSEdges_iff, Finset.mem_union]
      constructor
      · intro h
        rcases e with ⟨c', i'⟩ | ⟨c', i', r'⟩ | ⟨c', j', ⟨k', s'⟩⟩ | ⟨j', s'⟩
        · rcases h with h0 | h0 <;> simp [sEdgeEnd0, sEdgeEnd1] at h0
        · rcases h with h0 | h1
          · simp [sEdgeEnd0] at h0
          · left; dsimp only [InE]
            have hp := Sum.inr.inj (Sum.inr.inj h1)
            have hc : c' = c := congrArg Prod.fst hp
            have hk0 : k.1 = 0 := (congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.1.1) hp).symm
            have hj_eq : i'.1 * (d - 1) + r'.1 = j.1 :=
              congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2.1) hp
            subst hc; simp only [hk0, ↓reduceDIte, Finset.mem_singleton]
            have hi' : i' = ⟨j.1 / (d - 1),
                Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.2 (mul_comm d (d - 1)))⟩ := Fin.ext (by
              change i'.1 = j.1 / (d - 1)
              rw [← hj_eq, mul_comm i'.1, Nat.mul_add_div (by omega : 0 < d - 1), Nat.div_eq_of_lt r'.2, add_zero])
            have hr' : r' = ⟨j.1 % (d - 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
              change r'.1 = j.1 % (d - 1)
              rw [← hj_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r'.2])
            rw [hi', hr']
        · rcases h with h0 | h1
          · right; dsimp only [OutE]
            have hp := Sum.inr.inj (Sum.inr.inj h0)
            have hc : c' = c := congrArg Prod.fst hp
            have hk_eq : k'.1 = k.1 := congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.1.1) hp
            have hj_eq : j' = j := congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2) hp
            have hkl : k.1 < ℓ - 2 := hk_eq ▸ k'.2
            subst hc; subst hj_eq
            simp only [hkl, ↓reduceDIte]
            refine Finset.mem_image.mpr ⟨⟨s'.1, lt_of_lt_of_eq s'.2 (by rw [hk_eq])⟩, Finset.mem_univ _, ?_⟩
            exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inl (c', j', x))))
              (step_sigma_eq (Fin.ext hk_eq.symm) rfl)
          · left; dsimp only [InE]
            have hp := Sum.inr.inj (Sum.inr.inj h1)
            have hc : c' = c := congrArg Prod.fst hp
            have hk_eq : k'.1 + 1 = k.1 := congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.1.1) hp
            have hmod : (j'.1 + s'.1) % (d * (d - 1)) = j.1 :=
              congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2.1) hp
            have hk0 : k.1 ≠ 0 := by omega
            have hkp : k'.1 = k.1 - 1 := by omega
            subst hc
            have hs_lt : s'.1 < d * (d - 1) := by have := s'.2; split_ifs at this <;> omega
            have hj' : j' = ⟨(j.1 + d * (d - 1) - s'.1) % (d * (d - 1)), Nat.mod_lt _ hw_pos⟩ :=
              Fin.ext (eq_mod_sub_of_mod_add j.2 j'.2 hs_lt hmod)
            simp only [hk0, ↓reduceDIte]
            refine Finset.mem_image.mpr ⟨⟨s'.1, lt_of_lt_of_eq s'.2 (by rw [hkp])⟩, Finset.mem_univ _, ?_⟩
            exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inl x)))
              (Prod.ext rfl (Prod.ext hj'.symm (step_sigma_eq (Fin.ext hkp.symm) rfl)))
        · right; dsimp only [OutE]
          rcases h with h0 | h1
          · have hp := Sum.inr.inj (Sum.inr.inj h0)
            have hc0 : c = 0 := (congrArg Prod.fst hp).symm
            have hkeq : k.1 = ℓ - 2 := (congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.1.1) hp).symm
            have hjeq : j' = j := congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2) hp
            have hnot : ¬ k.1 < ℓ - 2 := by omega
            subst hjeq; simp only [hnot, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨s', Finset.mem_univ _, by simp [hc0]⟩
          · have hp := Sum.inr.inj (Sum.inr.inj h1)
            have hc1 : c = 1 := (congrArg Prod.fst hp).symm
            have hcne : c ≠ 0 := by rw [hc1]; decide
            have hkeq : k.1 = ℓ - 2 := (congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.1.1) hp).symm
            have hmod : (j'.1 + s'.1) % (d * (d - 1)) = j.1 :=
              congrArg (fun p : Fin 2 × Fin (ℓ - 1) × Fin (d * (d - 1)) => p.2.2.1) hp
            have hnot : ¬ k.1 < ℓ - 2 := by omega
            have hs_lt : s'.1 < d * (d - 1) := by have := s'.2; split_ifs at this <;> omega
            have hj' : j' = ⟨(j.1 + d * (d - 1) - s'.1) % (d * (d - 1)), Nat.mod_lt _ hw_pos⟩ :=
              Fin.ext (eq_mod_sub_of_mod_add j.2 j'.2 hs_lt hmod)
            subst hj'; simp only [hnot, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨s', Finset.mem_univ _, by simp [hcne]⟩
      · rintro (hIn | hOut)
        · dsimp only [InE] at hIn
          by_cases hk0 : k.1 = 0
          · simp only [hk0, ↓reduceDIte, Finset.mem_singleton] at hIn; subst hIn
            right; dsimp only [sEdgeEnd1]
            congr 2; refine Prod.ext rfl (Prod.ext (Fin.ext hk0.symm) (Fin.ext ?_))
            dsimp only; rw [mul_comm]; exact Nat.div_add_mod j.1 (d - 1)
          · simp only [hk0, ↓reduceDIte] at hIn
            rcases Finset.mem_image.mp hIn with ⟨s, _, rfl⟩
            right; dsimp only [sEdgeEnd1]
            have hs_lt : s.1 < d * (d - 1) := by have := s.2; split_ifs at this <;> omega
            congr 2; refine Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only; omega))
              (Fin.ext (mod_sub_add_cancel j.2 hs_lt)))
        · dsimp only [OutE] at hOut
          by_cases hkl : k.1 < ℓ - 2
          · simp only [hkl, ↓reduceDIte] at hOut
            rcases Finset.mem_image.mp hOut with ⟨s, _, rfl⟩
            left; rfl
          · simp only [hkl, ↓reduceDIte] at hOut
            have hkeq : k.1 = ℓ - 2 := by omega
            rcases Finset.mem_image.mp hOut with ⟨s, _, rfl⟩
            by_cases hc0 : c = 0
            · left; simp only [hc0, ↓reduceIte, sEdgeEnd0]
              congr 2; exact Prod.ext rfl (Prod.ext (Fin.ext hkeq.symm) rfl)
            · right; simp only [hc0, ↓reduceIte, sEdgeEnd1]
              have hc1 : (1 : Fin 2) = c := by fin_cases c <;> simp_all
              have hs_lt : s.1 < d * (d - 1) := by have := s.2; split_ifs at this <;> omega
              congr 2; exact Prod.ext hc1 (Prod.ext (Fin.ext hkeq.symm) (Fin.ext (mod_sub_add_cancel j.2 hs_lt)))
    rw [hbij, Finset.card_union_of_disjoint hDisj, hIn_card, hOut_card]
    split_ifs <;> omega

/-- **Linear Edge Count of `S(d, ℓ)`:** `|E(S(d, ℓ))| ≤ 2 * (d + 1)^3 * ℓ`! -/
lemma card_sEdge_le {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 2 ≤ ℓ) :
    Fintype.card (SEdge d ℓ) ≤ 2 * (d + 1) * (d + 1) * (d + 1) * ℓ := by
  have h1 : Fintype.card (SEdge d ℓ) =
      2 * d + 2 * (d * (d - 1)) +
      2 * (d * (d - 1)) * (∑ k : Fin (ℓ - 2), (if k.1 % 2 = 0 then d - 1 else 1)) +
      (d * (d - 1)) * (if ℓ % 2 = 0 then d - 1 else 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    ring
  have hstep_le : (∑ k : Fin (ℓ - 2), (if k.1 % 2 = 0 then d - 1 else 1)) ≤ (ℓ - 2) * (d - 1) := by
    calc _ ≤ ∑ _k : Fin (ℓ - 2), (d - 1) := Finset.sum_le_sum fun k _ => by split_ifs <;> omega
      _ = (ℓ - 2) * (d - 1) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hstep_mul : 2 * (d * (d - 1)) * (∑ k : Fin (ℓ - 2), (if k.1 % 2 = 0 then d - 1 else 1)) ≤
      2 * (ℓ - 2) * (d * (d - 1)) * (d - 1) := by
    have := Nat.mul_le_mul_left (2 * (d * (d - 1))) hstep_le
    linarith
  have hcr_le : (d * (d - 1)) * (if ℓ % 2 = 0 then d - 1 else 1) ≤ (d * (d - 1)) * (d - 1) :=
    Nat.mul_le_mul_left _ (by split_ifs <;> omega)
  have hsum_le : Fintype.card (SEdge d ℓ) ≤ 2 * d + 2 * (d * (d - 1)) +
      (2 * ℓ) * (d * (d - 1)) * (d - 1) := by
    have hmul : 2 * (ℓ - 2) * (d * (d - 1)) * (d - 1) + (d * (d - 1)) * (d - 1) ≤
        (2 * ℓ) * (d * (d - 1)) * (d - 1) := by
      have : 2 * (ℓ - 2) + 1 ≤ 2 * ℓ := by omega
      have h' := Nat.mul_le_mul_right ((d * (d - 1)) * (d - 1)) this
      linarith
    omega
  have hw_le : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
  have h3_le : (d * (d - 1)) * (d - 1) ≤ d * d * d :=
    (Nat.mul_le_mul_right (d - 1) hw_le).trans (Nat.mul_le_mul_left (d * d) (Nat.sub_le d 1))
  have h2l : (2 * ℓ) * (d * (d - 1)) * (d - 1) ≤ 2 * ℓ * (d * d * d) := by
    have := Nat.mul_le_mul_left (2 * ℓ) h3_le
    linarith
  have hpoly : 2 * d + 2 * (d * d) + 2 * ℓ * (d * d * d) ≤ 2 * (d + 1) * (d + 1) * (d + 1) * ℓ := by
    have hdiff : 2 * (d + 1) * (d + 1) * (d + 1) * ℓ =
        2 * ℓ * (d * d * d) + (6 * d * d + 6 * d + 2) * ℓ := by ring
    rw [hdiff]
    have h1' : 2 * d + 2 * (d * d) ≤ (6 * d * d + 6 * d + 2) * ℓ := by nlinarith
    omega
  omega

/-- The `d` root-leaf edge-vertices `R_0` (edges incident to `Sum.inl 0`). -/
noncomputable def stripLeafVerts (q ℓ : ℕ) : Finset (StripVert q ℓ) :=
  (Finset.univ : Finset (Fin (q - 1))).image (fun i => Sum.inr (Sum.inl (0, i)))

/-- The root set `R = {x, x'} ∪ R_0` of the linear-strip star transformer. -/
noncomputable def stripRoots (q ℓ : ℕ) : Finset (StripVert q ℓ) :=
  {Sum.inl 0, Sum.inl 1} ∪ stripLeafVerts q ℓ

/-- The `q`-clique in `StripVert q ℓ` for node `z` and star center `c`. -/
noncomputable def stripNodeClique {q ℓ : ℕ} (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) (c : Fin 2)
    (z : SNode (q - 1) ℓ) : Finset (StripVert q ℓ) :=
  insert (Sum.inl c) ((incSEdges (by omega) hℓ z).image Sum.inr)

/-- The two `K_q`-decompositions (`b = 0` covers `star(1)`, `b = 1` covers `star(0)`). -/
noncomputable def stripDecomp (q ℓ : ℕ) (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) (b : Fin 2) :
    Finset (Finset (StripVert q ℓ)) :=
  ((Finset.univ : Finset (SNode (q - 1) ℓ)).erase (Sum.inl 0)).image
    (fun z => stripNodeClique hq hℓ (sNodeColor z + b) z)

/-- The star edges at center `c : Fin 2` to the `d` root-leaves `R_0`. -/
noncomputable def stripCenterStar (q ℓ : ℕ) (c : Fin 2) : Finset (Finset (StripVert q ℓ)) :=
  (stripLeafVerts q ℓ).image (fun v => ({Sum.inl c, v} : Finset (StripVert q ℓ)))

/-- The edge set `E_T` of the linear-strip star transformer. -/
noncomputable def stripEdges (q ℓ : ℕ) (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) :
    Finset (Finset (StripVert q ℓ)) :=
  ((stripDecomp q ℓ hq hℓ 0).biUnion cliqueEdges) \ stripCenterStar q ℓ 1

private lemma mem_stripLeafVerts_iff {q ℓ : ℕ} (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) (e : SEdge (q - 1) ℓ) :
    (Sum.inr e : StripVert q ℓ) ∈ stripLeafVerts q ℓ ↔
      e ∈ incSEdges (by omega) hℓ (Sum.inl 0) := by
  simp only [stripLeafVerts, Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq,
    mem_incSEdges_iff]
  constructor
  · rintro ⟨i, rfl⟩; left; rfl
  · intro h
    rcases e with ⟨c, i⟩ | ⟨c, i, r⟩ | ⟨c, j, ⟨k, s⟩⟩ | ⟨j, s⟩
    · rcases h with h0 | h1
      · exact ⟨i, by rw [Sum.inl.inj h0]⟩
      · simp [sEdgeEnd1] at h1
    · rcases h with h0 | h0 <;> simp [sEdgeEnd0, sEdgeEnd1] at h0
    · rcases h with h0 | h0 <;> simp [sEdgeEnd0, sEdgeEnd1] at h0
    · rcases h with h0 | h0 <;> simp [sEdgeEnd0, sEdgeEnd1] at h0

set_option maxHeartbeats 1200000 in
/-- **Complete Verification of the Linear-Strip Star Transformer (`RANDOM.md` §1, Referee #1 §5):**
Simplicity, root independence, both `K_q`-decompositions, and
`HasRooted2Density ≤ (2 * q * (ℓ - 1) + 1) / (2 * (ℓ - 1))` via the `d(d - 1)` pairwise
vertex-disjoint length-`(ℓ - 1)` identity-matching paths! -/
theorem strip_star_transformer_properties {q ℓ : ℕ} (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ) :
    IsSimpleEdgeSet (stripEdges q ℓ hq hℓ) ∧
    (∀ e ∈ stripEdges q ℓ hq hℓ, ¬ (e ⊆ stripRoots q ℓ)) ∧
    Disjoint (stripEdges q ℓ hq hℓ) (stripCenterStar q ℓ 0) ∧
    Disjoint (stripEdges q ℓ hq hℓ) (stripCenterStar q ℓ 1) ∧
    IsKqDecomp q (stripEdges q ℓ hq hℓ ∪ stripCenterStar q ℓ 1) (stripDecomp q ℓ hq hℓ 0) ∧
    IsKqDecomp q (stripEdges q ℓ hq hℓ ∪ stripCenterStar q ℓ 0) (stripDecomp q ℓ hq hℓ 1) ∧
    HasRooted2Density (stripEdges q ℓ hq hℓ) (stripRoots q ℓ)
      (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) := by
  have hd : 3 ≤ q - 1 := by omega
  have hDecomp_gen : ∀ b : Fin 2,
      IsKqDecomp q ((stripDecomp q ℓ hq hℓ b).biUnion cliqueEdges) (stripDecomp q ℓ hq hℓ b) := by
    intro b
    refine ⟨?_, rfl, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨z, _, rfl⟩
      dsimp only [stripNodeClique]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ Sum.inr_injective,
        card_incSEdges hd hℓ z]
      omega
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_image.mp hQ₁ with ⟨z₁, _, rfl⟩
      rcases Finset.mem_image.mp hQ₂ with ⟨z₂, _, rfl⟩
      have hz_ne : z₁ ≠ z₂ := fun h => hne (h ▸ rfl)
      rw [Finset.disjoint_left]; intro e he1 he2
      obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp he1).2
      have hx1 : x ∈ stripNodeClique hq hℓ (sNodeColor z₁ + b) z₁ := (mem_cliqueEdges_iff.mp he1).1 (by simp)
      have hy1 : y ∈ stripNodeClique hq hℓ (sNodeColor z₁ + b) z₁ := (mem_cliqueEdges_iff.mp he1).1 (by simp)
      have hx2 : x ∈ stripNodeClique hq hℓ (sNodeColor z₂ + b) z₂ := (mem_cliqueEdges_iff.mp he2).1 (by simp)
      have hy2 : y ∈ stripNodeClique hq hℓ (sNodeColor z₂ + b) z₂ := (mem_cliqueEdges_iff.mp he2).1 (by simp)
      cases x with
      | inl c₁ =>
        cases y with
        | inl c₂ =>
          simp only [stripNodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, Sum.inl.injEq] at hx1 hy1
          exact hxy (by rw [hx1, hy1])
        | inr e_d =>
          simp only [stripNodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right] at hx1 hy1 hx2 hy2
          have hopp : sNodeColor z₁ ≠ sNodeColor z₂ := by
            rcases (mem_incSEdges_iff hd hℓ z₁ e_d).mp hy1 with rfl | rfl <;>
            rcases (mem_incSEdges_iff hd hℓ z₂ e_d).mp hy2 with h2 | h2
            · exact absurd h2 hz_ne
            · rw [← h2]; exact sEdgeEnds_opp_color hd hℓ e_d
            · rw [← h2]; exact (sEdgeEnds_opp_color hd hℓ e_d).symm
            · exact absurd h2 hz_ne
          exact hopp (add_right_cancel (hx1.symm.trans hx2))
      | inr e_d1 =>
        cases y with
        | inl c₂ =>
          simp only [stripNodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right] at hx1 hy1 hx2 hy2
          have hopp : sNodeColor z₁ ≠ sNodeColor z₂ := by
            rcases (mem_incSEdges_iff hd hℓ z₁ e_d1).mp hx1 with rfl | rfl <;>
            rcases (mem_incSEdges_iff hd hℓ z₂ e_d1).mp hx2 with h2 | h2
            · exact absurd h2 hz_ne
            · rw [← h2]; exact sEdgeEnds_opp_color hd hℓ e_d1
            · rw [← h2]; exact (sEdgeEnds_opp_color hd hℓ e_d1).symm
            · exact absurd h2 hz_ne
          exact hopp (add_right_cancel (hy1.symm.trans hy2))
        | inr e_d2 =>
          simp only [stripNodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or,
            Sum.inr.injEq, exists_eq_right] at hx1 hy1 hx2 hy2
          have heq1 : ({sEdgeEnd0 hd hℓ e_d1, sEdgeEnd1 hd hℓ e_d1} : Finset (SNode (q - 1) ℓ)) = {z₁, z₂} := by
            rcases (mem_incSEdges_iff hd hℓ z₁ e_d1).mp hx1 with h1 | h1 <;>
            rcases (mem_incSEdges_iff hd hℓ z₂ e_d1).mp hx2 with h2 | h2
            · exact absurd (h1.symm.trans h2) hz_ne
            · rw [h1, h2]
            · rw [h1, h2, Finset.pair_comm]
            · exact absurd (h1.symm.trans h2) hz_ne
          have heq2 : ({sEdgeEnd0 hd hℓ e_d2, sEdgeEnd1 hd hℓ e_d2} : Finset (SNode (q - 1) ℓ)) = {z₁, z₂} := by
            rcases (mem_incSEdges_iff hd hℓ z₁ e_d2).mp hy1 with h1 | h1 <;>
            rcases (mem_incSEdges_iff hd hℓ z₂ e_d2).mp hy2 with h2 | h2
            · exact absurd (h1.symm.trans h2) hz_ne
            · rw [h1, h2]
            · rw [h1, h2, Finset.pair_comm]
            · exact absurd (h1.symm.trans h2) hz_ne
          exact hxy (congrArg Sum.inr (sEdges_simple hd hℓ (heq1.trans heq2.symm)))
  have hbiUnion_mem : ∀ (b : Fin 2) (f : Finset (StripVert q ℓ)),
      f ∈ (stripDecomp q ℓ hq hℓ b).biUnion cliqueEdges ↔
      (∃ e₁ e₂ : SEdge (q - 1) ℓ, e₁ ≠ e₂ ∧ f = {Sum.inr e₁, Sum.inr e₂} ∧
        ∃ z : SNode (q - 1) ℓ, z ≠ Sum.inl 0 ∧ e₁ ∈ incSEdges hd hℓ z ∧ e₂ ∈ incSEdges hd hℓ z) ∨
      (∃ (c : Fin 2) (e : SEdge (q - 1) ℓ), f = {Sum.inl c, Sum.inr e} ∧
        (Sum.inr e : StripVert q ℓ) ∉ stripLeafVerts q ℓ) ∨
      f ∈ stripCenterStar q ℓ (1 + b) := by
    intro b f
    have hroot_color : sNodeColor (Sum.inl 0 : SNode (q - 1) ℓ) = 0 := rfl
    constructor
    · intro hf
      rcases Finset.mem_biUnion.mp hf with ⟨Q, hQ, hfQ⟩
      rcases Finset.mem_image.mp hQ with ⟨z, hz, rfl⟩
      have hzne : z ≠ Sum.inl 0 := (Finset.mem_erase.mp hz).1
      obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (mem_cliqueEdges_iff.mp hfQ).2
      have hx := (mem_cliqueEdges_iff.mp hfQ).1 (by simp : x ∈ ({x, y} : Finset _))
      have hy := (mem_cliqueEdges_iff.mp hfQ).1 (by simp : y ∈ ({x, y} : Finset _))
      cases x with
      | inl c₁ =>
        cases y with
        | inl c₂ =>
          simp only [stripNodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, Sum.inl.injEq] at hx hy
          exact absurd (by rw [hx, hy]) hxy
        | inr e =>
          simp only [stripNodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right] at hx hy
          by_cases heL : (Sum.inr e : StripVert q ℓ) ∈ stripLeafVerts q ℓ
          · right; right
            have hincR := (mem_stripLeafVerts_iff hq hℓ e).mp heL
            have hcol_z : sNodeColor z = 1 := by
              have hne_col : sNodeColor z ≠ sNodeColor (Sum.inl 0 : SNode (q - 1) ℓ) := by
                rcases (mem_incSEdges_iff hd hℓ z e).mp hy with hz0 | hz1 <;>
                rcases (mem_incSEdges_iff hd hℓ (Sum.inl 0) e).mp hincR with hr0 | hr1
                · exact absurd (hz0.symm.trans hr0) hzne
                · rw [← hz0, ← hr1]; exact sEdgeEnds_opp_color hd hℓ e
                · rw [← hz1, ← hr0]; exact (sEdgeEnds_opp_color hd hℓ e).symm
                · exact absurd (hz1.symm.trans hr1) hzne
              rw [hroot_color] at hne_col
              generalize sNodeColor z = cz at hne_col; fin_cases cz <;> simp_all
            rw [hx, hcol_z]
            exact Finset.mem_image.mpr ⟨Sum.inr e, heL, rfl⟩
          · right; left; exact ⟨c₁, e, rfl, heL⟩
      | inr e₁ =>
        cases y with
        | inl c₂ =>
          simp only [stripNodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, and_false,
            exists_false, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right] at hx hy
          rw [Finset.pair_comm]
          by_cases heL : (Sum.inr e₁ : StripVert q ℓ) ∈ stripLeafVerts q ℓ
          · right; right
            have hincR := (mem_stripLeafVerts_iff hq hℓ e₁).mp heL
            have hcol_z : sNodeColor z = 1 := by
              have hne_col : sNodeColor z ≠ sNodeColor (Sum.inl 0 : SNode (q - 1) ℓ) := by
                rcases (mem_incSEdges_iff hd hℓ z e₁).mp hx with hz0 | hz1 <;>
                rcases (mem_incSEdges_iff hd hℓ (Sum.inl 0) e₁).mp hincR with hr0 | hr1
                · exact absurd (hz0.symm.trans hr0) hzne
                · rw [← hz0, ← hr1]; exact sEdgeEnds_opp_color hd hℓ e₁
                · rw [← hz1, ← hr0]; exact (sEdgeEnds_opp_color hd hℓ e₁).symm
                · exact absurd (hz1.symm.trans hr1) hzne
              rw [hroot_color] at hne_col
              generalize sNodeColor z = cz at hne_col; fin_cases cz <;> simp_all
            rw [hy, hcol_z]
            exact Finset.mem_image.mpr ⟨Sum.inr e₁, heL, rfl⟩
          · right; left; exact ⟨c₂, e₁, rfl, heL⟩
        | inr e₂ =>
          simp only [stripNodeClique, Finset.mem_insert, Finset.mem_image, reduceCtorEq, false_or,
            Sum.inr.injEq, exists_eq_right] at hx hy
          left; exact ⟨e₁, e₂, fun h => hxy (congrArg Sum.inr h), rfl, z, hzne, hx, hy⟩
    · rintro (⟨e₁, e₂, hne, rfl, z, hzne, h1, h2⟩ | ⟨c, e, rfl, hnotL⟩ | hstar)
      · refine Finset.mem_biUnion.mpr ⟨stripNodeClique hq hℓ (sNodeColor z + b) z,
          Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ _⟩, rfl⟩, ?_⟩
        exact pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h1),
           Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h2),
           fun h => hne (Sum.inr.inj h)⟩
      · have hnotR : e ∉ incSEdges hd hℓ (Sum.inl 0) := fun h => hnotL ((mem_stripLeafVerts_iff hq hℓ e).mpr h)
        have hne0 : sEdgeEnd0 hd hℓ e ≠ Sum.inl 0 := fun h => hnotR ((mem_incSEdges_iff hd hℓ _ e).mpr (Or.inl h))
        have hne1 : sEdgeEnd1 hd hℓ e ≠ Sum.inl 0 := fun h => hnotR ((mem_incSEdges_iff hd hℓ _ e).mpr (Or.inr h))
        have hopp := sEdgeEnds_opp_color hd hℓ e
        have hex : ∃ z : SNode (q - 1) ℓ, z ≠ Sum.inl 0 ∧ e ∈ incSEdges hd hℓ z ∧ sNodeColor z + b = c := by
          by_cases hc0 : sNodeColor (sEdgeEnd0 hd hℓ e) + b = c
          · exact ⟨sEdgeEnd0 hd hℓ e, hne0, (mem_incSEdges_iff hd hℓ _ e).mpr (Or.inl rfl), hc0⟩
          · refine ⟨sEdgeEnd1 hd hℓ e, hne1, (mem_incSEdges_iff hd hℓ _ e).mpr (Or.inr rfl), ?_⟩
            generalize sNodeColor (sEdgeEnd0 hd hℓ e) = c0 at hopp hc0
            generalize sNodeColor (sEdgeEnd1 hd hℓ e) = c1 at hopp
            fin_cases c0 <;> fin_cases c1 <;> fin_cases b <;> fin_cases c <;> simp_all
        obtain ⟨z, hzne, hinc, hcol⟩ := hex
        refine Finset.mem_biUnion.mpr ⟨stripNodeClique hq hℓ (sNodeColor z + b) z,
          Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ _⟩, rfl⟩, ?_⟩
        rw [hcol]
        exact pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hinc), by simp⟩
      · rcases Finset.mem_image.mp hstar with ⟨v, hvL, rfl⟩
        rcases Finset.mem_image.mp hvL with ⟨i, _, rfl⟩
        let e : SEdge (q - 1) ℓ := Sum.inl (0, i)
        let z : SNode (q - 1) ℓ := Sum.inr (Sum.inl (0, i))
        have hzne : z ≠ Sum.inl 0 := by simp [z]
        have hcol : sNodeColor z = 1 := rfl
        refine Finset.mem_biUnion.mpr ⟨stripNodeClique hq hℓ (sNodeColor z + b) z,
          Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzne, Finset.mem_univ _⟩, rfl⟩, ?_⟩
        rw [hcol]
        exact pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_insert_self _ _,
           Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ((mem_incSEdges_iff hd hℓ z e).mpr (Or.inr rfl))),
           by simp⟩
  have hstripEdges_iff : ∀ f, f ∈ stripEdges q ℓ hq hℓ ↔
      (∃ e₁ e₂ : SEdge (q - 1) ℓ, e₁ ≠ e₂ ∧ f = {Sum.inr e₁, Sum.inr e₂} ∧
        ∃ z : SNode (q - 1) ℓ, z ≠ Sum.inl 0 ∧ e₁ ∈ incSEdges hd hℓ z ∧ e₂ ∈ incSEdges hd hℓ z) ∨
      (∃ (c : Fin 2) (e : SEdge (q - 1) ℓ), f = {Sum.inl c, Sum.inr e} ∧
        (Sum.inr e : StripVert q ℓ) ∉ stripLeafVerts q ℓ) := by
    intro f
    simp only [stripEdges, Finset.mem_sdiff, hbiUnion_mem 0 f, add_zero]
    constructor
    · rintro ⟨h1 | h2 | h3, hnot⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exact absurd h3 hnot
    · intro h
      refine ⟨h.elim Or.inl (Or.inr ∘ Or.inl), fun hstar => ?_⟩
      rcases Finset.mem_image.mp hstar with ⟨v, hvL, rfl⟩
      rcases Finset.mem_image.mp hvL with ⟨i, _, rfl⟩
      rcases h with ⟨_, _, _, heq, _⟩ | ⟨_, _, heq, hnotL⟩
      · rw [pair_eq_pair_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      · rw [pair_eq_pair_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hnotL (h ▸ hvL)
        · simp at h
  have hSim : IsSimpleEdgeSet (stripEdges q ℓ hq hℓ) := fun f hf =>
    isSimpleEdgeSet_of_decomp (hDecomp_gen 0) f (Finset.mem_sdiff.mp hf).1
  have hInd : ∀ f ∈ stripEdges q ℓ hq hℓ, ¬ (f ⊆ stripRoots q ℓ) := by
    intro f hf hsub
    rcases (hstripEdges_iff f).mp hf with ⟨e₁, e₂, hne, rfl, z, hzne, h1, h2⟩ | ⟨c, e, rfl, hnotL⟩
    · have h1L : (Sum.inr e₁ : StripVert q ℓ) ∈ stripLeafVerts q ℓ :=
        (Finset.mem_union.mp (hsub (by simp))).resolve_left (by simp)
      have h2L : (Sum.inr e₂ : StripVert q ℓ) ∈ stripLeafVerts q ℓ :=
        (Finset.mem_union.mp (hsub (by simp))).resolve_left (by simp)
      have hr1 := (mem_stripLeafVerts_iff hq hℓ e₁).mp h1L
      have hr2 := (mem_stripLeafVerts_iff hq hℓ e₂).mp h2L
      have heq1 : ({sEdgeEnd0 hd hℓ e₁, sEdgeEnd1 hd hℓ e₁} : Finset (SNode (q - 1) ℓ)) = {Sum.inl 0, z} := by
        rcases (mem_incSEdges_iff hd hℓ _ e₁).mp hr1 with a | a <;>
        rcases (mem_incSEdges_iff hd hℓ _ e₁).mp h1 with b | b
        · exact absurd (b.symm.trans a) hzne
        · rw [a, b]
        · rw [a, b, Finset.pair_comm]
        · exact absurd (b.symm.trans a) hzne
      have heq2 : ({sEdgeEnd0 hd hℓ e₂, sEdgeEnd1 hd hℓ e₂} : Finset (SNode (q - 1) ℓ)) = {Sum.inl 0, z} := by
        rcases (mem_incSEdges_iff hd hℓ _ e₂).mp hr2 with a | a <;>
        rcases (mem_incSEdges_iff hd hℓ _ e₂).mp h2 with b | b
        · exact absurd (b.symm.trans a) hzne
        · rw [a, b]
        · rw [a, b, Finset.pair_comm]
        · exact absurd (b.symm.trans a) hzne
      exact hne (sEdges_simple hd hℓ (heq1.trans heq2.symm))
    · exact hnotL ((Finset.mem_union.mp (hsub (by simp))).resolve_left (by simp))
  have hDisj1 : Disjoint (stripEdges q ℓ hq hℓ) (stripCenterStar q ℓ 1) := Finset.sdiff_disjoint
  have hDisj0 : Disjoint (stripEdges q ℓ hq hℓ) (stripCenterStar q ℓ 0) := by
    rw [Finset.disjoint_left]; intro f hf h0
    rcases Finset.mem_image.mp h0 with ⟨v, hvL, rfl⟩
    exact hInd _ hf fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_union_left _ (by simp)
      · exact Finset.mem_union_right _ hvL
  have hEq0 : (stripDecomp q ℓ hq hℓ 0).biUnion cliqueEdges = stripEdges q ℓ hq hℓ ∪ stripCenterStar q ℓ 1 := by
    ext f; simp only [Finset.mem_union, hbiUnion_mem 0 f, hstripEdges_iff f, add_zero]; exact or_assoc.symm
  have hEq1 : (stripDecomp q ℓ hq hℓ 1).biUnion cliqueEdges = stripEdges q ℓ hq hℓ ∪ stripCenterStar q ℓ 0 := by
    ext f
    have h11 : (1 : Fin 2) + 1 = 0 := by decide
    simp only [Finset.mem_union, hbiUnion_mem 1 f, hstripEdges_iff f, h11]; exact or_assoc.symm
  have hB0 : IsKqDecomp q (stripEdges q ℓ hq hℓ ∪ stripCenterStar q ℓ 1) (stripDecomp q ℓ hq hℓ 0) := by
    have h := hDecomp_gen 0; rwa [hEq0] at h
  have hB1 : IsKqDecomp q (stripEdges q ℓ hq hℓ ∪ stripCenterStar q ℓ 0) (stripDecomp q ℓ hq hℓ 1) := by
    have h := hDecomp_gen 1; rwa [hEq1] at h
  -- Line-graph degree of every nonroot `Sum.inr e` is `2 * (q - 2)`:
  have hdeg_nonroot_line : ∀ e : SEdge (q - 1) ℓ,
      (Sum.inr e : StripVert q ℓ) ∉ stripLeafVerts q ℓ →
      ((stripEdges q ℓ hq hℓ).filter (fun f => Sum.inr e ∈ f ∧ ¬ (∃ c, Sum.inl c ∈ f))).card = 2 * (q - 2) := by
    intro e hnotL
    have hnotR : e ∉ incSEdges hd hℓ (Sum.inl 0) := fun h => hnotL ((mem_stripLeafVerts_iff hq hℓ e).mpr h)
    let z₀ := sEdgeEnd0 hd hℓ e
    let z₁ := sEdgeEnd1 hd hℓ e
    have hz0ne : z₀ ≠ Sum.inl 0 := fun h => hnotR ((mem_incSEdges_iff hd hℓ _ e).mpr (Or.inl h))
    have hz1ne : z₁ ≠ Sum.inl 0 := fun h => hnotR ((mem_incSEdges_iff hd hℓ _ e).mpr (Or.inr h))
    have hz01 : z₀ ≠ z₁ := fun h => sEdgeEnds_opp_color hd hℓ e (congrArg sNodeColor h)
    let nbrs := ((incSEdges hd hℓ z₀).erase e) ∪ ((incSEdges hd hℓ z₁).erase e)
    have hdisj_z : Disjoint ((incSEdges hd hℓ z₀).erase e) ((incSEdges hd hℓ z₁).erase e) := by
      rw [Finset.disjoint_left]; intro e' h0 h1
      rcases Finset.mem_erase.mp h0 with ⟨hne, h0'⟩
      rcases Finset.mem_erase.mp h1 with ⟨_, h1'⟩
      have heq_e : ({sEdgeEnd0 hd hℓ e, sEdgeEnd1 hd hℓ e} : Finset (SNode (q - 1) ℓ)) = {z₀, z₁} := rfl
      have heq_e' : ({sEdgeEnd0 hd hℓ e', sEdgeEnd1 hd hℓ e'} : Finset (SNode (q - 1) ℓ)) = {z₀, z₁} := by
        rcases (mem_incSEdges_iff hd hℓ _ e').mp h0' with a | a <;>
        rcases (mem_incSEdges_iff hd hℓ _ e').mp h1' with b | b
        · exact absurd (a.symm.trans b) hz01
        · rw [a, b]
        · rw [a, b, Finset.pair_comm]
        · exact absurd (a.symm.trans b) hz01
      exact hne (sEdges_simple hd hℓ (heq_e'.trans heq_e.symm))
    have hnbrs_card : nbrs.card = 2 * (q - 2) := by
      rw [Finset.card_union_of_disjoint hdisj_z,
        Finset.card_erase_of_mem ((mem_incSEdges_iff hd hℓ _ e).mpr (Or.inl rfl)),
        Finset.card_erase_of_mem ((mem_incSEdges_iff hd hℓ _ e).mpr (Or.inr rfl)),
        card_incSEdges hd hℓ z₀, card_incSEdges hd hℓ z₁]
      omega
    have hbij : nbrs.image (fun e' => ({Sum.inr e, Sum.inr e'} : Finset (StripVert q ℓ))) =
        (stripEdges q ℓ hq hℓ).filter (fun f => Sum.inr e ∈ f ∧ ¬ (∃ c, Sum.inl c ∈ f)) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_filter, hstripEdges_iff f]
      constructor
      · rintro ⟨e', he', rfl⟩
        refine ⟨Or.inl ⟨e, e', ?_, rfl, ?_⟩, by simp, ?_⟩
        · rcases Finset.mem_union.mp he' with h | h <;> exact (Finset.mem_erase.mp h).1.symm
        · rcases Finset.mem_union.mp he' with h | h
          · exact ⟨z₀, hz0ne, (mem_incSEdges_iff hd hℓ _ e).mpr (Or.inl rfl), (Finset.mem_erase.mp h).2⟩
          · exact ⟨z₁, hz1ne, (mem_incSEdges_iff hd hℓ _ e).mpr (Or.inr rfl), (Finset.mem_erase.mp h).2⟩
        · rintro ⟨c, hc⟩; simp at hc
      · rintro ⟨(⟨e₁, e₂, hne, rfl, z, _, h1, h2⟩ | ⟨c, _, rfl, _⟩), hmem, hnoinl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hmem
          rcases hmem with rfl | rfl
          · refine ⟨e₂, ?_, rfl⟩
            rcases (mem_incSEdges_iff hd hℓ z e).mp h1 with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne.symm, h2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne.symm, h2⟩)
          · refine ⟨e₁, ?_, Finset.pair_comm _ _⟩
            rcases (mem_incSEdges_iff hd hℓ z e).mp h2 with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, h1⟩)
        · exfalso; exact hnoinl ⟨c, by simp⟩
    rw [← hbij, Finset.card_image_of_injOn]
    · exact hnbrs_card
    · intro a ha b hb heq
      rw [Finset.mem_coe] at ha hb
      have hne_a : a ≠ e := by rcases Finset.mem_union.mp ha with h | h <;> exact (Finset.mem_erase.mp h).1
      rw [pair_eq_pair_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Sum.inr.inj h2
      · exact absurd (Sum.inr.inj h2) hne_a
  -- Density bound `HasRooted2Density (stripEdges q ℓ) (stripRoots q ℓ) (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1))`:
  have hDens : HasRooted2Density (stripEdges q ℓ hq hℓ) (stripRoots q ℓ)
      (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) := by
    let nonroots : Finset (StripVert q ℓ) := Finset.univ \ stripRoots q ℓ
    let lineEdges : Finset (Finset (StripVert q ℓ)) :=
      (stripEdges q ℓ hq hℓ).filter (fun f => ¬ (∃ c, Sum.inl c ∈ f))
    have hnonroot_iff : ∀ v : StripVert q ℓ, v ∈ nonroots ↔
        ∃ e : SEdge (q - 1) ℓ, v = Sum.inr e ∧ (Sum.inr e : StripVert q ℓ) ∉ stripLeafVerts q ℓ := by
      intro v
      simp only [nonroots, stripRoots, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      cases v with
      | inl c => fin_cases c <;> simp
      | inr e => simp
    have hrooted_S : ∀ S ⊆ nonroots,
        let H := (stripEdges q ℓ hq hℓ).filter (fun f => f ⊆ S ∪ stripRoots q ℓ)
        (2 * (ℓ - 1)) * H.card ≤ (2 * q * (ℓ - 1) + 1) * S.card := by
      intro S hS H
      let H_sp := H.filter (fun f => ∃ c, Sum.inl c ∈ f)
      let H_in := lineEdges.filter (fun f => f ⊆ S)
      let H_h := lineEdges.filter (fun f => (f ∩ S).card = 1 ∧ (f ∩ stripLeafVerts q ℓ).card = 1)
      let H_t := lineEdges.filter (fun f => (f ∩ S).card = 1 ∧ (f ∩ (nonroots \ S)).card = 1)
      have hH_sp : H_sp.card ≤ 2 * S.card := by
        have hsub : H_sp ⊆ ((Finset.univ : Finset (Fin 2)) ×ˢ S).image
            (fun p => ({Sum.inl p.1, p.2} : Finset (StripVert q ℓ))) := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfH, c, hc⟩
          rcases Finset.mem_filter.mp hfH with ⟨hfE, hfSub⟩
          rcases (hstripEdges_iff f).mp hfE with ⟨_, _, _, rfl, _⟩ | ⟨c', e, rfl, hnotL⟩
          · simp at hc
          · have heS : (Sum.inr e : StripVert q ℓ) ∈ S := by
              rcases Finset.mem_union.mp (hfSub (by simp : (Sum.inr e : StripVert q ℓ) ∈ _)) with h | h
              · exact h
              · rcases Finset.mem_union.mp h with h' | h'
                · simp at h'
                · exact absurd h' hnotL
            exact Finset.mem_image.mpr ⟨(c', Sum.inr e), Finset.mem_product.mpr ⟨Finset.mem_univ _, heS⟩, rfl⟩
        calc H_sp.card ≤ (((Finset.univ : Finset (Fin 2)) ×ˢ S).image _).card := Finset.card_le_card hsub
          _ ≤ ((Finset.univ : Finset (Fin 2)) ×ˢ S).card := Finset.card_image_le
          _ = 2 * S.card := by simp [Finset.card_product]
      have hH_cov : H ⊆ H_sp ∪ H_in ∪ H_h := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfE, hfSub⟩
        by_cases hsp : ∃ c, Sum.inl c ∈ f
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, hsp⟩))
        · have hfL : f ∈ lineEdges := Finset.mem_filter.mpr ⟨hfE, hsp⟩
          obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (hSim f hfE)
          have haU := hfSub (by simp : a ∈ ({a, b} : Finset _))
          have hbU := hfSub (by simp : b ∈ ({a, b} : Finset _))
          have hdisjSR : Disjoint S (stripRoots q ℓ) := Disjoint.mono_left hS Finset.sdiff_disjoint
          by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfL, fun x hx => ?_⟩))
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · have hbR : b ∈ stripRoots q ℓ := (Finset.mem_union.mp hbU).resolve_left hbS
            have hbL : b ∈ stripLeafVerts q ℓ := by
              rcases Finset.mem_union.mp hbR with h | h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl
                · exact absurd ⟨0, by simp⟩ hsp
                · exact absurd ⟨1, by simp⟩ hsp
              · exact h
            have haNotL : a ∉ stripLeafVerts q ℓ := fun h =>
              Finset.disjoint_left.mp hdisjSR haS (Finset.mem_union_right _ h)
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfL, ?_, ?_⟩)
            · have : ({a, b} : Finset _) ∩ S = {a} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor; · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hbS
                · rintro rfl; exact ⟨Or.inl rfl, haS⟩
              rw [this]; simp
            · have : ({a, b} : Finset _) ∩ stripLeafVerts q ℓ = {b} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor; · rintro ⟨rfl | rfl, hx⟩; exact absurd hx haNotL; rfl
                · rintro rfl; exact ⟨Or.inr rfl, hbL⟩
              rw [this]; simp
          · have haR : a ∈ stripRoots q ℓ := (Finset.mem_union.mp haU).resolve_left haS
            have haL : a ∈ stripLeafVerts q ℓ := by
              rcases Finset.mem_union.mp haR with h | h
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with rfl | rfl
                · exact absurd ⟨0, by simp⟩ hsp
                · exact absurd ⟨1, by simp⟩ hsp
              · exact h
            have hbNotL : b ∉ stripLeafVerts q ℓ := fun h =>
              Finset.disjoint_left.mp hdisjSR hbS (Finset.mem_union_right _ h)
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfL, ?_, ?_⟩)
            · have : ({a, b} : Finset _) ∩ S = {b} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor; · rintro ⟨rfl | rfl, hx⟩; exact absurd hx haS; rfl
                · rintro rfl; exact ⟨Or.inr rfl, hbS⟩
              rw [this]; simp
            · have : ({a, b} : Finset _) ∩ stripLeafVerts q ℓ = {a} := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor; · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hbNotL
                · rintro rfl; exact ⟨Or.inl rfl, haL⟩
              rw [this]; simp
          · exfalso
            have haR := (Finset.mem_union.mp haU).resolve_left haS
            have hbR := (Finset.mem_union.mp hbU).resolve_left hbS
            exact hInd {a, b} hfE fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
      have hH_le : H.card ≤ 2 * S.card + H_in.card + H_h.card := by
        have := (Finset.card_le_card hH_cov).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        omega
      have hhs_line : 2 * H_in.card + H_h.card + H_t.card ≤ 2 * (q - 2) * S.card := by
        have hsum_deg : (∑ v ∈ S, (lineEdges.filter (fun f => v ∈ f)).card) =
            ∑ f ∈ lineEdges, (f ∩ S).card := by
          calc (∑ v ∈ S, (lineEdges.filter (fun f => v ∈ f)).card)
              = ∑ v ∈ S, ∑ f ∈ lineEdges, if v ∈ f then 1 else 0 := by
                  refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.card_filter]
            _ = ∑ f ∈ lineEdges, ∑ v ∈ S, if v ∈ f then 1 else 0 := Finset.sum_comm
            _ = ∑ f ∈ lineEdges, (f ∩ S).card := by
                  refine Finset.sum_congr rfl fun f _ => ?_
                  rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
        have hsum_eq : (∑ v ∈ S, (lineEdges.filter (fun f => v ∈ f)).card) = 2 * (q - 2) * S.card := by
          calc (∑ v ∈ S, (lineEdges.filter (fun f => v ∈ f)).card)
              = ∑ _v ∈ S, 2 * (q - 2) := Finset.sum_congr rfl fun v hv => by
                  obtain ⟨e, rfl, hnotL⟩ := (hnonroot_iff v).mp (hS hv)
                  have heq : lineEdges.filter (fun f => Sum.inr e ∈ f) =
                      (stripEdges q ℓ hq hℓ).filter (fun f => Sum.inr e ∈ f ∧ ¬ (∃ c, Sum.inl c ∈ f)) := by
                    ext f; simp only [lineEdges, Finset.mem_filter]; tauto
                  rw [heq]; exact hdeg_nonroot_line e hnotL
            _ = 2 * (q - 2) * S.card := by simp; ring
        have hd1 : Disjoint H_in H_h := by
          rw [Finset.disjoint_left]; intro f h1 h2
          have h1' := Finset.mem_filter.mp h1; have h2' := Finset.mem_filter.mp h2
          have : (f ∩ S).card = 2 := by
            rw [Finset.inter_eq_left.mpr h1'.2]; exact hSim f (Finset.mem_filter.mp h1'.1).1
          omega
        have hd2 : Disjoint (H_in ∪ H_h) H_t := by
          rw [Finset.disjoint_left]; intro f h1 h2
          have h2' := Finset.mem_filter.mp h2
          rcases Finset.mem_union.mp h1 with h1a | h1b
          · have h1a' := Finset.mem_filter.mp h1a
            have : (f ∩ S).card = 2 := by
              rw [Finset.inter_eq_left.mpr h1a'.2]; exact hSim f (Finset.mem_filter.mp h1a'.1).1
            omega
          · have h1b' := Finset.mem_filter.mp h1b
            have hdisj_all : Disjoint (f ∩ S) (f ∩ stripLeafVerts q ℓ) := by
              rw [Finset.disjoint_left]; intro v hv1 hv2
              exact Finset.disjoint_left.mp (Disjoint.mono_left hS Finset.sdiff_disjoint)
                (Finset.mem_inter.mp hv1).2 (Finset.mem_union_right _ (Finset.mem_inter.mp hv2).2)
            have hdisj_3 : Disjoint (f ∩ S ∪ f ∩ stripLeafVerts q ℓ) (f ∩ (nonroots \ S)) := by
              rw [Finset.disjoint_left]; intro v hv1 hv2
              have hvNS := (Finset.mem_inter.mp hv2).2
              rcases Finset.mem_union.mp hv1 with ha | hb
              · exact (Finset.mem_sdiff.mp hvNS).2 (Finset.mem_inter.mp ha).2
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvNS).1).2
                  (Finset.mem_union_right _ (Finset.mem_inter.mp hb).2)
            have hsub_f : (f ∩ S) ∪ (f ∩ stripLeafVerts q ℓ) ∪ (f ∩ (nonroots \ S)) ⊆ f :=
              Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
                Finset.inter_subset_left
            have hcard3 := Finset.card_le_card hsub_f
            rw [Finset.card_union_of_disjoint hdisj_3, Finset.card_union_of_disjoint hdisj_all,
              hSim f (Finset.mem_filter.mp h2'.1).1, h1b'.2.1, h1b'.2.2, h2'.2.2] at hcard3
            omega
        have hsub_tot : H_in ∪ H_h ∪ H_t ⊆ lineEdges :=
          Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            (Finset.filter_subset _ _)
        have hsum_ge : 2 * H_in.card + H_h.card + H_t.card ≤ ∑ f ∈ lineEdges, (f ∩ S).card := by
          calc 2 * H_in.card + H_h.card + H_t.card
              = (∑ f ∈ H_in, (f ∩ S).card) + (∑ f ∈ H_h, (f ∩ S).card) + (∑ f ∈ H_t, (f ∩ S).card) := by
                  have s1 : ∑ f ∈ H_in, (f ∩ S).card = 2 * H_in.card := by
                    calc ∑ f ∈ H_in, (f ∩ S).card = ∑ _f ∈ H_in, 2 := Finset.sum_congr rfl fun f hf => by
                          have h' := Finset.mem_filter.mp hf
                          rw [Finset.inter_eq_left.mpr h'.2]; exact hSim f (Finset.mem_filter.mp h'.1).1
                      _ = 2 * H_in.card := by simp; ring
                  have s2 : ∑ f ∈ H_h, (f ∩ S).card = H_h.card := by
                    calc ∑ f ∈ H_h, (f ∩ S).card = ∑ _f ∈ H_h, 1 := Finset.sum_congr rfl fun f hf =>
                          (Finset.mem_filter.mp hf).2.1
                      _ = H_h.card := by simp
                  have s3 : ∑ f ∈ H_t, (f ∩ S).card = H_t.card := by
                    calc ∑ f ∈ H_t, (f ∩ S).card = ∑ _f ∈ H_t, 1 := Finset.sum_congr rfl fun f hf =>
                          (Finset.mem_filter.mp hf).2.1
                      _ = H_t.card := by simp
                  rw [s1, s2, s3]
            _ = ∑ f ∈ H_in ∪ H_h ∪ H_t, (f ∩ S).card := by
                  rw [Finset.sum_union hd2, Finset.sum_union hd1]
            _ ≤ ∑ f ∈ lineEdges, (f ∩ S).card := Finset.sum_le_sum_of_subset hsub_tot
        omega
      -- `d * (d - 1)` pairwise vertex-disjoint downward paths in half `0` along the `s = 0` identity matchings!
      let mkJ (i : Fin (q - 1)) (r : Fin (q - 1 - 1)) : Fin ((q - 1) * (q - 1 - 1)) :=
        ⟨i.1 * (q - 1 - 1) + r.1, by
          have hi : i.1 + 1 ≤ q - 1 := i.2
          have h1 : i.1 * (q - 1 - 1) + (q - 1 - 1) ≤ (q - 1) * (q - 1 - 1) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (q - 1 - 1) hi
          omega⟩
      have hmkJ_inj : ∀ i₁ r₁ i₂ r₂, mkJ i₁ r₁ = mkJ i₂ r₂ → i₁ = i₂ ∧ r₁ = r₂ := fun i₁ r₁ i₂ r₂ hEq => by
        have hv : i₁.1 * (q - 1 - 1) + r₁.1 = i₂.1 * (q - 1 - 1) + r₂.1 := congrArg Fin.val hEq
        have hi : i₁.1 = i₂.1 := by
          have h1 := congrArg (· / (q - 1 - 1)) hv
          rw [mul_comm i₁.1, mul_comm i₂.1,
              Nat.mul_add_div (by omega : 0 < q - 1 - 1), Nat.div_eq_of_lt r₁.2, add_zero,
              Nat.mul_add_div (by omega : 0 < q - 1 - 1), Nat.div_eq_of_lt r₂.2, add_zero] at h1
          exact h1
        exact ⟨Fin.ext hi, Fin.ext (by rw [hi] at hv; omega)⟩
      let pathEdge (i : Fin (q - 1)) (r : Fin (q - 1 - 1)) (t : Fin (ℓ - 1)) : SEdge (q - 1) ℓ :=
        if ht0 : t.1 = 0 then Sum.inr (Sum.inl (0, i, r))
        else Sum.inr (Sum.inr (Sum.inl (0, mkJ i r, ⟨⟨t.1 - 1, by omega⟩, ⟨0, by split_ifs <;> omega⟩⟩)))
      let pathVert (i : Fin (q - 1)) (r : Fin (q - 1 - 1)) (t : Fin (ℓ - 1)) : StripVert q ℓ :=
        Sum.inr (pathEdge i r t)
      have hpath_nonroot : ∀ i r t, pathVert i r t ∈ nonroots := by
        intro i r t
        rw [hnonroot_iff]
        refine ⟨pathEdge i r t, rfl, fun hL => ?_⟩
        rcases Finset.mem_image.mp hL with ⟨i', _, hEq⟩
        have hEq' := Sum.inr.inj hEq
        dsimp only [pathEdge] at hEq'
        by_cases ht0 : t.1 = 0 <;> simp only [ht0, ↓reduceDIte] at hEq' <;> simp at hEq'
      have hpath_inj : ∀ i₁ r₁ t₁ i₂ r₂ t₂, pathEdge i₁ r₁ t₁ = pathEdge i₂ r₂ t₂ →
          i₁ = i₂ ∧ r₁ = r₂ ∧ t₁ = t₂ := by
        intro i₁ r₁ t₁ i₂ r₂ t₂ hEq
        dsimp only [pathEdge] at hEq
        by_cases h1 : t₁.1 = 0 <;> by_cases h2 : t₂.1 = 0
        · simp only [h1, h2, ↓reduceDIte] at hEq
          have hp := Sum.inl.inj (Sum.inr.inj hEq)
          exact ⟨congrArg (fun p => p.2.1) hp, congrArg (fun p => p.2.2) hp, Fin.ext (h1.trans h2.symm)⟩
        · simp only [h1, h2, ↓reduceDIte] at hEq; exact absurd hEq (by simp)
        · simp only [h1, h2, ↓reduceDIte] at hEq; exact absurd hEq (by simp)
        · simp only [h1, h2, ↓reduceDIte] at hEq
          have hp := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hEq))
          have hJeq : mkJ i₁ r₁ = mkJ i₂ r₂ := congrArg (fun p => p.2.1) hp
          have hks := congrArg (fun p => p.2.2) hp
          have htEq : t₁ = t₂ := Fin.ext (by
            have := congrArg Fin.val (Sigma.mk.inj_iff.mp hks).1; dsimp only at this; omega)
          obtain ⟨hi, hr⟩ := hmkJ_inj _ _ _ _ hJeq
          exact ⟨hi, hr, htEq⟩
      let t0 : Fin (ℓ - 1) := ⟨0, by omega⟩
      let pStart : Finset (Fin (q - 1) × Fin (q - 1 - 1)) :=
        Finset.univ.filter (fun p => pathVert p.1 p.2 t0 ∈ S)
      have hHh_le : H_h.card ≤ pStart.card := by
        let mkH (p : Fin (q - 1) × Fin (q - 1 - 1)) : Finset (StripVert q ℓ) :=
          {Sum.inr (Sum.inl (0, p.1)), pathVert p.1 p.2 t0}
        have hsub : H_h ⊆ pStart.image mkH := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfL, hS1, hL1⟩
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hS1
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hL1
          have hxS : x ∈ S := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).2
          have hxf : x ∈ f := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x)).1
          have hyL : y ∈ stripLeafVerts q ℓ := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).2
          have hyf : y ∈ f := (Finset.mem_inter.mp (hy ▸ Finset.mem_singleton_self y)).1
          rcases Finset.mem_image.mp hyL with ⟨i, _, rfl⟩
          obtain ⟨e, rfl, hnotL⟩ := (hnonroot_iff x).mp (hS hxS)
          let rootE : SEdge (q - 1) ℓ := Sum.inl (0, i)
          have hne_yx : (Sum.inr rootE : StripVert q ℓ) ≠ Sum.inr e := fun h => hnotL (h ▸ hyL)
          have hf_eq : f = {Sum.inr rootE, Sum.inr e} := by
            refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_)
              (by rw [hSim f (Finset.mem_filter.mp hfL).1, Finset.card_pair hne_yx])).symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hfE := (Finset.mem_filter.mp hfL).1
          rcases (hstripEdges_iff f).mp hfE with ⟨e₁, e₂, _, heq_f, z, hzne, h1, h2⟩ | ⟨c_sp, _, heq_f, _⟩
          · have hinc_both : rootE ∈ incSEdges hd hℓ z ∧ e ∈ incSEdges hd hℓ z := by
              rw [hf_eq, pair_eq_pair_iff] at heq_f
              rcases heq_f with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [Sum.inr.inj ha, Sum.inr.inj hb]; exact ⟨h1, h2⟩
              · rw [Sum.inr.inj ha, Sum.inr.inj hb]; exact ⟨h2, h1⟩
            have hz_eq : z = Sum.inr (Sum.inl (0, i)) := by
              rcases (mem_incSEdges_iff hd hℓ z rootE).mp hinc_both.1 with h0 | h1'
              · exact absurd h0.symm hzne
              · exact h1'.symm
            have hex_r : ∃ r : Fin (q - 1 - 1), e = pathEdge i r t0 := by
              rcases e with ⟨c', i'⟩ | ⟨c', i', r'⟩ | ⟨c', j', ⟨k', s'⟩⟩ | ⟨j', s'⟩
              · exfalso; rcases (mem_incSEdges_iff hd hℓ z _).mp hinc_both.2 with h0 | h1'
                · rw [hz_eq] at h0; simp [sEdgeEnd0] at h0
                · rw [hz_eq] at h1'; have hci := Sum.inl.inj (Sum.inr.inj h1')
                  exact hne_yx (by rw [show c' = 0 from congrArg Prod.fst hci, show i' = i from congrArg Prod.snd hci])
              · rcases (mem_incSEdges_iff hd hℓ z _).mp hinc_both.2 with h0 | h1'
                · rw [hz_eq] at h0; have hci := Sum.inl.inj (Sum.inr.inj h0)
                  have hc : c' = 0 := congrArg Prod.fst hci
                  have hi : i' = i := congrArg Prod.snd hci
                  subst hc; subst hi; exact ⟨r', by simp [pathEdge, t0]⟩
                · rw [hz_eq] at h1'; simp [sEdgeEnd1] at h1'
              · exfalso; rcases (mem_incSEdges_iff hd hℓ z _).mp hinc_both.2 with h0 | h0 <;>
                  (rw [hz_eq] at h0; simp [sEdgeEnd0, sEdgeEnd1] at h0)
              · exfalso; rcases (mem_incSEdges_iff hd hℓ z _).mp hinc_both.2 with h0 | h0 <;>
                  (rw [hz_eq] at h0; simp [sEdgeEnd0, sEdgeEnd1] at h0)
            obtain ⟨r, rfl⟩ := hex_r
            exact Finset.mem_image.mpr ⟨(i, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, by dsimp [mkH]; rw [hf_eq]⟩
          · exfalso; exact (Finset.mem_filter.mp hfL).2 ⟨c_sp, by rw [heq_f]; simp⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      let pSet (p : Fin (q - 1) × Fin (q - 1 - 1)) : Finset (StripVert q ℓ) :=
        (Finset.univ : Finset (Fin (ℓ - 1))).image (pathVert p.1 p.2)
      let pFull := pStart.filter (fun p => pSet p ⊆ S)
      let pExit := pStart.filter (fun p => ¬ (pSet p ⊆ S))
      have hpFull_bound : (ℓ - 1) * pFull.card ≤ S.card := by
        have hdisj : Set.PairwiseDisjoint (↑pFull : Set (Fin (q - 1) × Fin (q - 1 - 1))) pSet := by
          intro p₁ _ p₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv1 hv2
          rcases Finset.mem_image.mp hv1 with ⟨t₁, _, rfl⟩
          rcases Finset.mem_image.mp hv2 with ⟨t₂, _, heq⟩
          obtain ⟨hi, hr, _⟩ := hpath_inj _ _ _ _ _ _ (Sum.inr.inj heq)
          exact hne (Prod.ext hi.symm hr.symm)
        have hsub : pFull.biUnion pSet ⊆ S := Finset.biUnion_subset.mpr fun p hp => (Finset.mem_filter.mp hp).2
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_biUnion hdisj] at hcard
        have hsum : (∑ p ∈ pFull, (pSet p).card) = (ℓ - 1) * pFull.card := by
          calc (∑ p ∈ pFull, (pSet p).card)
              = ∑ _p ∈ pFull, (ℓ - 1) := Finset.sum_congr rfl fun p _ => by
                  dsimp only [pSet]
                  rw [Finset.card_image_of_injective _ (fun t₁ t₂ heq =>
                    (hpath_inj _ _ _ _ _ _ (Sum.inr.inj heq)).2.2)]
                  simp
            _ = (ℓ - 1) * pFull.card := by simp; ring
        omega
      have hpExit_bound : pExit.card ≤ H_t.card := by
        have hex : ∀ p ∈ pExit, ∃ t : Fin (ℓ - 1), 0 < t.1 ∧
            pathVert p.1 p.2 ⟨t.1 - 1, by omega⟩ ∈ S ∧ pathVert p.1 p.2 t ∉ S := by
          intro p hp
          have hp0 : pathVert p.1 p.2 t0 ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hnot := (Finset.mem_filter.mp hp).2
          have hne : (Finset.univ.filter (fun t : Fin (ℓ - 1) => pathVert p.1 p.2 t ∉ S)).Nonempty := by
            obtain ⟨v, hvP, hvnot⟩ := Finset.not_subset.mp hnot
            rcases Finset.mem_image.mp hvP with ⟨t, _, rfl⟩
            exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvnot⟩⟩
          let k := (Finset.univ.filter (fun t : Fin (ℓ - 1) => pathVert p.1 p.2 t ∉ S)).min' hne
          have hk_not : pathVert p.1 p.2 k ∉ S := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          have hk_pos : 0 < k.1 := by
            by_contra h0
            have hk0 : k = t0 := Fin.ext (by simp [t0]; omega)
            exact hk_not (hk0 ▸ hp0)
          have hprev : pathVert p.1 p.2 ⟨k.1 - 1, by omega⟩ ∈ S := by
            by_contra hnotp
            have hle := Finset.min'_le (Finset.univ.filter (fun t : Fin (ℓ - 1) => pathVert p.1 p.2 t ∉ S))
              (⟨k.1 - 1, by omega⟩ : Fin (ℓ - 1)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotp⟩)
            change k.1 ≤ k.1 - 1 at hle; omega
          exact ⟨k, hk_pos, hprev, hk_not⟩
        let pickF (p : Fin (q - 1) × Fin (q - 1 - 1)) : Finset (StripVert q ℓ) :=
          if hp : p ∈ pExit then
            let t := Classical.choose (hex p hp)
            {pathVert p.1 p.2 ⟨t.1 - 1, by omega⟩, pathVert p.1 p.2 t}
          else ∅
        have hspec : ∀ p ∈ pExit, pickF p ∈ H_t := by
          intro p hp
          simp only [pickF, hp, ↓reduceDIte]
          set t := Classical.choose (hex p hp)
          obtain ⟨htpos, hin, hout⟩ := Classical.choose_spec (hex p hp)
          let tPrev : Fin (ℓ - 1) := ⟨t.1 - 1, by omega⟩
          have hne_t : tPrev ≠ t := fun h => by have := congrArg Fin.val h; simp [tPrev] at this; omega
          have hne_e : pathEdge p.1 p.2 tPrev ≠ pathEdge p.1 p.2 t := fun h =>
            hne_t (hpath_inj _ _ _ _ _ _ h).2.2
          let z : SNode (q - 1) ℓ := Sum.inr (Sum.inr (0, tPrev, mkJ p.1 p.2))
          have hzne : z ≠ Sum.inl 0 := by simp [z]
          have hinc_prev : sEdgeEnd1 hd hℓ (pathEdge p.1 p.2 tPrev) = z := by
            dsimp only [pathEdge, tPrev, z]
            by_cases h0 : t.1 - 1 = 0
            · simp only [h0, ↓reduceDIte, sEdgeEnd1]; rfl
            · simp only [h0, ↓reduceDIte, sEdgeEnd1]
              congr 2; refine Prod.ext rfl (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext ?_))
              dsimp only; rw [add_zero, Nat.mod_eq_of_lt (mkJ p.1 p.2).2]
          have hinc_cur : sEdgeEnd0 hd hℓ (pathEdge p.1 p.2 t) = z := by
            dsimp only [pathEdge, z]
            have hne0 : t.1 ≠ 0 := by omega
            simp only [hne0, ↓reduceDIte, sEdgeEnd0]; rfl
          have hfE : ({pathVert p.1 p.2 tPrev, pathVert p.1 p.2 t} : Finset (StripVert q ℓ)) ∈ stripEdges q ℓ hq hℓ := by
            rw [hstripEdges_iff]
            left
            exact ⟨pathEdge p.1 p.2 tPrev, pathEdge p.1 p.2 t, hne_e, rfl, z, hzne,
              (mem_incSEdges_iff hd hℓ z _).mpr (Or.inr hinc_prev),
              (mem_incSEdges_iff hd hℓ z _).mpr (Or.inl hinc_cur)⟩
          have hfL : ({pathVert p.1 p.2 tPrev, pathVert p.1 p.2 t} : Finset (StripVert q ℓ)) ∈ lineEdges := by
            refine Finset.mem_filter.mpr ⟨hfE, ?_⟩
            rintro ⟨c, hc⟩; simp [pathVert] at hc
          refine Finset.mem_filter.mpr ⟨hfL, ?_, ?_⟩
          · have : ({pathVert p.1 p.2 tPrev, pathVert p.1 p.2 t} : Finset _) ∩ S = {pathVert p.1 p.2 tPrev} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor; · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hout
              · rintro rfl; exact ⟨Or.inl rfl, hin⟩
            rw [this]; simp
          · have : ({pathVert p.1 p.2 tPrev, pathVert p.1 p.2 t} : Finset _) ∩ (nonroots \ S) = {pathVert p.1 p.2 t} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
              constructor; · rintro ⟨rfl | rfl, _, hxnot⟩; exact absurd hin hxnot; rfl
              · rintro rfl; exact ⟨Or.inr rfl, hpath_nonroot p.1 p.2 t, hout⟩
            rw [this]; simp
        have hinj : Set.InjOn pickF ↑pExit := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe] at hp₁ hp₂
          simp only [pickF, hp₁, hp₂, ↓reduceDIte, pair_eq_pair_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            (obtain ⟨hi, hr, _⟩ := hpath_inj _ _ _ _ _ _ (Sum.inr.inj h1); exact Prod.ext hi hr)
        calc pExit.card = (pExit.image pickF).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ H_t.card := Finset.card_le_card (Finset.image_subset_iff.mpr hspec)
      have hpSplit : pFull.card + pExit.card = pStart.card :=
        card_filter_add_not pStart (fun p => pSet p ⊆ S)
      have hpath : (ℓ - 1) * H_h.card ≤ (ℓ - 1) * H_t.card + S.card := by
        have h1 : (ℓ - 1) * H_h.card ≤ (ℓ - 1) * pStart.card := Nat.mul_le_mul_left (ℓ - 1) hHh_le
        have h2 : (ℓ - 1) * pExit.card ≤ (ℓ - 1) * H_t.card := Nat.mul_le_mul_left (ℓ - 1) hpExit_bound
        nlinarith
      have h2e : 2 * H.card + H_t.card ≤ 2 * q * S.card + H_h.card := by
        have hq_id : 2 * (q - 2) * S.card + 4 * S.card = 2 * q * S.card := by
          zify [show 2 ≤ q by omega]; ring
        omega
      exact star_transformer_rooted_bound q ℓ S.card H.card H_h.card H_t.card hℓ h2e hpath
    constructor
    · intro H hH
      let S := vertsOf H \ stripRoots q ℓ
      have hS : S ⊆ nonroots := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
      have hH_sub : H ⊆ (stripEdges q ℓ hq hℓ).filter (fun f => f ⊆ S ∪ stripRoots q ℓ) := fun f hf =>
        Finset.mem_filter.mpr ⟨hH hf, fun v hv => by
          by_cases hvR : v ∈ stripRoots q ℓ
          · exact Finset.mem_union_right _ hvR
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hvR⟩)⟩
      exact (Nat.mul_le_mul_left (2 * (ℓ - 1)) (Finset.card_le_card hH_sub)).trans (hrooted_S S hS)
    · intro H hH hV3
      let R0 := vertsOf H ∩ stripRoots q ℓ
      let S := vertsOf H \ stripRoots q ℓ
      have hS : S ⊆ nonroots := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
      have hVsplit : R0.card + S.card = (vertsOf H).card := by
        rw [Nat.add_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
          Finset.sdiff_union_inter]
      by_cases hR2 : 2 ≤ R0.card
      · have hH_sub : H ⊆ (stripEdges q ℓ hq hℓ).filter (fun f => f ⊆ S ∪ stripRoots q ℓ) := fun f hf =>
          Finset.mem_filter.mpr ⟨hH hf, fun v hv => by
            by_cases hvR : v ∈ stripRoots q ℓ
            · exact Finset.mem_union_right _ hvR
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hvR⟩)⟩
        have hrb := (Nat.mul_le_mul_left (2 * (ℓ - 1)) (Finset.card_le_card hH_sub)).trans (hrooted_S S hS)
        have hSle : S.card ≤ (vertsOf H).card - 2 := by omega
        have h1 := Nat.mul_le_mul_left (2 * q * (ℓ - 1) + 1) hSle
        omega
      · have hSimple_H : 2 * H.card ≤ (R0.card + S.card) * (R0.card + S.card - 1) := by
          rw [hVsplit]
          have hsub : H ⊆ (vertsOf H).powersetCard 2 := fun f hf =>
            Finset.mem_powersetCard.mpr ⟨fun v hv => mem_vertsOf_iff.mpr ⟨f, hf, hv⟩, hSim f (hH hf)⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_powersetCard, Nat.choose_two_right] at hle
          have heven : 2 ∣ (vertsOf H).card * ((vertsOf H).card - 1) :=
            Nat.even_mul_pred_self (vertsOf H).card |>.two_dvd
          omega
        have hDeg_H : H.card ≤ (q - 2) * S.card + R0.card * S.card := by
          let H_in := H.filter (fun f => f ⊆ S)
          let H_cr := H.filter (fun f => ¬ (f ⊆ S))
          have hsplit : H.card = H_in.card + H_cr.card :=
            (card_filter_add_not H (fun f => f ⊆ S)).symm
          have hHin_le : H_in.card ≤ (q - 2) * S.card := by
            have hhs : ∑ v ∈ S, degOf H_in v = 2 * H_in.card :=
              handshaking_simple (fun f hf => hSim f (hH (Finset.mem_filter.mp hf).1))
                (fun v hv => by rcases mem_vertsOf_iff.mp hv with ⟨f, hf, hvf⟩; exact (Finset.mem_filter.mp hf).2 hvf)
            have hsum_le : ∑ v ∈ S, degOf H_in v ≤ 2 * (q - 2) * S.card := by
              calc ∑ v ∈ S, degOf H_in v
                  ≤ ∑ _v ∈ S, 2 * (q - 2) := Finset.sum_le_sum fun v hv => by
                      obtain ⟨e, rfl, hnotL⟩ := (hnonroot_iff v).mp (hS hv)
                      have hsub : H_in.filter (fun f => Sum.inr e ∈ f) ⊆
                          (stripEdges q ℓ hq hℓ).filter (fun f => Sum.inr e ∈ f ∧ ¬ (∃ c, Sum.inl c ∈ f)) := by
                        intro f hf
                        rcases Finset.mem_filter.mp hf with ⟨hfIn, hmem⟩
                        rcases Finset.mem_filter.mp hfIn with ⟨hfH, hfS⟩
                        refine Finset.mem_filter.mpr ⟨hH hfH, hmem, fun ⟨c, hc⟩ => ?_⟩
                        exact (Finset.mem_sdiff.mp (hS (hfS hc))).2 (Finset.mem_union_left _ (by fin_cases c <;> simp))
                      exact (Finset.card_le_card hsub).trans (hdeg_nonroot_line e hnotL).le
                _ = 2 * (q - 2) * S.card := by simp; ring
            have hmul2 : 2 * (q - 2) * S.card = 2 * ((q - 2) * S.card) := by ring
            omega
          have hHcr_le : H_cr.card ≤ R0.card * S.card := by
            have hsub : H_cr ⊆ (R0 ×ˢ S).image (fun p => ({p.1, p.2} : Finset (StripVert q ℓ))) := by
              intro f hf
              rcases Finset.mem_filter.mp hf with ⟨hfH, hnotS⟩
              obtain ⟨a, b, _, rfl⟩ := edge_eq_pair (hSim f (hH hfH))
              have haV : a ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨{a, b}, hfH, by simp⟩
              have hbV : b ∈ vertsOf H := mem_vertsOf_iff.mpr ⟨{a, b}, hfH, by simp⟩
              have hnotR := hInd {a, b} (hH hfH)
              by_cases haS : a ∈ S
              · have hbR : b ∈ stripRoots q ℓ := by
                  by_contra hnotR_b
                  exact hnotS fun x hx => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact haS
                    · exact Finset.mem_sdiff.mpr ⟨hbV, hnotR_b⟩
                exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hbV, hbR⟩, haS⟩,
                  Finset.pair_comm b a⟩
              · have haR : a ∈ stripRoots q ℓ := by
                  by_contra hnotR_a
                  exact haS (Finset.mem_sdiff.mpr ⟨haV, hnotR_a⟩)
                have hbS : b ∈ S := by
                  by_contra hnotS_b
                  have hbR : b ∈ stripRoots q ℓ := by
                    by_contra hnotR_b
                    exact hnotS_b (Finset.mem_sdiff.mpr ⟨hbV, hnotR_b⟩)
                  exact hnotR fun x hx => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> assumption
                exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨haV, haR⟩, hbS⟩, rfl⟩
            calc H_cr.card ≤ ((R0 ×ˢ S).image _).card := Finset.card_le_card hsub
              _ ≤ (R0 ×ˢ S).card := Finset.card_image_le
              _ = R0.card * S.card := Finset.card_product _ _
          omega
        have hord := star_transformer_ordinary_bound_le_one_root q R0.card S.card H.card
          (by omega) (by omega) (by omega) hSimple_H hDeg_H
        rw [hVsplit] at hord
        have hmul := Nat.mul_le_mul_left (2 * (ℓ - 1)) hord
        nlinarith
  exact ⟨hSim, hInd, hDisj0, hDisj1, hB0, hB1, hDens⟩

/-- **Linear-Order Strip Star Transformer on `ℕ` (`RANDOM.md` §1, Referee #1 §5):**
Instantiates `T_strip(q, ℓ)` on `ℕ` for any `q ≥ 4`, `ℓ ≥ 2`, centers `u ≠ v`, and `d`-leaf set
`L_leaves`, with the EXACT same density `(2 * q * (ℓ - 1) + 1) / (2 * (ℓ - 1))` as
`StarTransformer.exists_star_transformer_nat` PLUS the explicit **linear** non-root vertex bound
`(vertsOf E_T \ R).card ≤ 2 * q * q * q * ℓ`! -/
theorem exists_linear_strip_star_transformer_nat {q ℓ : ℕ} (hq : 4 ≤ q) (hℓ : 2 ≤ ℓ)
    {u v : ℕ} (huv : u ≠ v) (L_leaves used : Finset ℕ)
    (hLcard : L_leaves.card = q - 1)
    (huNotL : u ∉ L_leaves) (hvNotL : v ∉ L_leaves)
    (hSubUsed : ({u, v} ∪ L_leaves) ⊆ used) :
    let E_star_u : Finset (Finset ℕ) := L_leaves.image (fun w => ({u, w} : Finset ℕ))
    let E_star_v : Finset (Finset ℕ) := L_leaves.image (fun w => ({v, w} : Finset ℕ))
    let R : Finset ℕ := {u, v} ∪ L_leaves
    ∃ (E_T B_u B_v : Finset (Finset ℕ)),
      IsSimpleEdgeSet E_T ∧
      (∀ e ∈ E_T, ¬ (e ⊆ R)) ∧
      Disjoint E_T E_star_u ∧
      Disjoint E_T E_star_v ∧
      Disjoint (vertsOf E_T \ R) used ∧
      IsKqDecomp q (E_T ∪ E_star_u) B_u ∧
      IsKqDecomp q (E_T ∪ E_star_v) B_v ∧
      HasRooted2Density E_T R (2 * q * (ℓ - 1) + 1) (2 * (ℓ - 1)) ∧
      (vertsOf E_T \ R).card ≤ 2 * q * q * q * ℓ := by
  classical
  intro E_star_u E_star_v R
  have hd : 3 ≤ q - 1 := by omega
  let eL : Fin (q - 1) ≃ L_leaves :=
    (Fin.castOrderIso hLcard.symm).toEquiv.trans L_leaves.equivFin.symm
  let g : StripVert q ℓ → ℕ := fun x =>
    match x with
    | Sum.inl 0 => u
    | Sum.inl 1 => v
    | Sum.inr (Sum.inl (_, i)) => (eL i).1
    | Sum.inr (Sum.inr _) => 0
  have hg_inj : Set.InjOn g ↑(stripRoots q ℓ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, stripRoots] at hx hy
    rcases Finset.mem_union.mp hx with hx0 | hxL <;> rcases Finset.mem_union.mp hy with hy0 | hyL
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hy0
      rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
      · rfl
      · exact absurd hxy huv
      · exact absurd hxy huv.symm
      · rfl
    · rcases Finset.mem_image.mp hyL with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases hx0 with rfl | rfl
      · dsimp only [g] at hxy; exact absurd (hxy ▸ (eL i).2) huNotL
      · dsimp only [g] at hxy; exact absurd (hxy ▸ (eL i).2) hvNotL
    · rcases Finset.mem_image.mp hxL with ⟨i, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy0
      rcases hy0 with rfl | rfl
      · dsimp only [g] at hxy; exact absurd (hxy.symm ▸ (eL i).2) huNotL
      · dsimp only [g] at hxy; exact absurd (hxy.symm ▸ (eL i).2) hvNotL
    · rcases Finset.mem_image.mp hxL with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hyL with ⟨i₂, _, rfl⟩
      have hi : i₁ = i₂ := eL.injective (Subtype.ext hxy)
      subst hi; rfl
  have hg_mem : ∀ x ∈ stripRoots q ℓ, g x ∈ used := by
    intro x hx
    rw [stripRoots] at hx
    refine hSubUsed ?_
    rcases Finset.mem_union.mp hx with h0 | hL
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl <;> simp [g]
    · rcases Finset.mem_image.mp hL with ⟨i, _, rfl⟩
      exact Finset.mem_union_right _ (eL i).2
  obtain ⟨f, hfinj, hfR, hdisj⟩ := exists_fresh_embedding (stripRoots q ℓ) used g hg_inj hg_mem
  have hf0 : f (Sum.inl 0) = u := hfR (Sum.inl 0) (Finset.mem_union_left _ (by simp))
  have hf1 : f (Sum.inl 1) = v := hfR (Sum.inl 1) (Finset.mem_union_left _ (by simp))
  have hfL_img : (stripLeafVerts q ℓ).image f = L_leaves := by
    ext w
    simp only [stripLeafVerts, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : (Sum.inr (Sum.inl (0, i)) : StripVert q ℓ) ∈ stripRoots q ℓ :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [hfR _ hmem]; exact (eL i).2
    · intro hw
      refine ⟨eL.symm ⟨w, hw⟩, ?_⟩
      have hmem : (Sum.inr (Sum.inl (0, eL.symm ⟨w, hw⟩)) : StripVert q ℓ) ∈ stripRoots q ℓ :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [hfR _ hmem]; simp [g]
  have hR_img : (stripRoots q ℓ).image f = R := by
    dsimp only [stripRoots, R]
    rw [Finset.image_union, hfL_img]
    simp [hf0, hf1]
  have hSu_img : mapEdges f (stripCenterStar q ℓ 0) = E_star_u := by
    dsimp only [mapEdges, stripCenterStar, E_star_u]
    rw [← hfL_img, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ => by simp [hf0]
  have hSv_img : mapEdges f (stripCenterStar q ℓ 1) = E_star_v := by
    dsimp only [mapEdges, stripCenterStar, E_star_v]
    rw [← hfL_img, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ => by simp [hf1]
  obtain ⟨hSim, hInd, hD0, hD1, hB0, hB1, hDens⟩ := strip_star_transformer_properties hq hℓ
  refine ⟨mapEdges f (stripEdges q ℓ hq hℓ), mapEdges f (stripDecomp q ℓ hq hℓ 1),
    mapEdges f (stripDecomp q ℓ hq hℓ 0),
    mapEdges_simple f hfinj hSim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hsub
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    refine hInd e' he' fun x hx => ?_
    have hfx : f x ∈ R := hsub (Finset.mem_image_of_mem f hx)
    rw [← hR_img] at hfx
    rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
    exact (hfinj hfy) ▸ hy
  · rw [← hSu_img, Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, heq⟩
    exact Finset.disjoint_left.mp hD0 he₁ ((Finset.image_injective hfinj heq) ▸ he₂)
  · rw [← hSv_img, Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e₂, he₂, heq⟩
    exact Finset.disjoint_left.mp hD1 he₁ ((Finset.image_injective hfinj heq) ▸ he₂)
  · rw [mapEdges_vertsOf, ← hR_img, ← image_sdiff_inj f hfinj]
    exact Disjoint.mono_left (Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl)) hdisj
  · have h := mapEdges_isKqDecomp f hfinj hB1
    rwa [mapEdges_union, hSu_img] at h
  · have h := mapEdges_isKqDecomp f hfinj hB0
    rwa [mapEdges_union, hSv_img] at h
  · have h := mapEdges_hasRooted2Density f hfinj hDens
    rwa [hR_img] at h
  · -- Linear non-root vertex count: `(vertsOf E_T \ R).card ≤ Fintype.card (SEdge (q - 1) ℓ) ≤ 2 * q^3 * ℓ`!
    rw [mapEdges_vertsOf, ← hR_img, ← image_sdiff_inj f hfinj, Finset.card_image_of_injective _ hfinj]
    have hsub : vertsOf (stripEdges q ℓ hq hℓ) \ stripRoots q ℓ ⊆
        (Finset.univ : Finset (SEdge (q - 1) ℓ)).image Sum.inr := by
      intro x hx
      have hnotR := (Finset.mem_sdiff.mp hx).2
      cases x with
      | inl c => exfalso; exact hnotR (Finset.mem_union_left _ (by fin_cases c <;> simp))
      | inr e => exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
    calc (vertsOf (stripEdges q ℓ hq hℓ) \ stripRoots q ℓ).card
        ≤ ((Finset.univ : Finset (SEdge (q - 1) ℓ)).image Sum.inr).card := Finset.card_le_card hsub
      _ ≤ Fintype.card (SEdge (q - 1) ℓ) := Finset.card_image_le.trans (by simp)
      _ ≤ 2 * ((q - 1) + 1) * ((q - 1) + 1) * ((q - 1) + 1) * ℓ := card_sEdge_le hd hℓ
      _ = 2 * q * q * q * ℓ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]

end LinearStripStar

/-! ### Part 2: Linear-Order Anti-Clique Absorbers for All `q ≥ 3` -/

section LinearAntiClique

open CylinderQ3 AntiCliqueGe4 UpperBoundAllQ

/-- Linear-order `q = 3` anti-clique absorber on `CylVert h = Fin (h + 1) × Fin 6` with explicit
non-root vertex bound `(vertsOf E_A \ V_S1).card ≤ 12 * h`. -/
lemma exists_linear_anticlique_absorber_q3 {h : ℕ} (hh : 1 ≤ h)
    {a b c wab wbc wca : ℕ}
    (hDistinct : ([a, wab, b, wbc, c, wca] : List ℕ).Nodup)
    (used : Finset ℕ)
    (hUsed : ({a, wab, b, wbc, c, wca} : Finset ℕ) ⊆ used) :
    let E_S1 : Finset (Finset ℕ) := {{a, wab}, {wab, b}, {b, wbc}, {wbc, c}, {c, wca}, {wca, a}}
    let V_S1 : Finset ℕ := {a, wab, b, wbc, c, wca}
    ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
      IsKqAbsorber 3 E_S1 E_A V_S1 B₁ B₂ ∧
      Disjoint (vertsOf E_A \ V_S1) used ∧
      HasRooted2Density E_A V_S1 (3 * h + 1) h ∧
      (vertsOf E_A \ V_S1).card ≤ 12 * h := by
  intro E_S1 V_S1
  let ringMap : Fin 6 → ℕ := fun j =>
    match j.1 with
    | 0 => a
    | 1 => wab
    | 2 => b
    | 3 => wbc
    | 4 => c
    | _ => wca
  have hring_inj : Function.Injective ringMap := by
    have hnd := List.nodup_iff_injective_getElem.mp hDistinct
    intro j₁ j₂ heq
    have h1 : ([a, wab, b, wbc, c, wca] : List ℕ)[j₁.1]'(by simp) = ringMap j₁ := by
      fin_cases j₁ <;> rfl
    have h2 : ([a, wab, b, wbc, c, wca] : List ℕ)[j₂.1]'(by simp) = ringMap j₂ := by
      fin_cases j₂ <;> rfl
    have hget := @hnd ⟨j₁.1, by simp⟩ ⟨j₂.1, by simp⟩ (by simpa [h1, h2] using heq)
    exact Fin.ext (congrArg Fin.val hget)
  let g : CylVert h → ℕ := fun v => ringMap v.2
  have hg_inj : Set.InjOn g ↑(cylRoots h) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    rcases Finset.mem_image.mp hx with ⟨jx, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨jy, _, rfl⟩
    exact Prod.ext rfl (hring_inj hxy)
  have hg_mem : ∀ x ∈ cylRoots h, g x ∈ used := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    refine hUsed ?_
    fin_cases j <;> simp [g, ringMap]
  obtain ⟨f, hfinj, hfR, hdisj⟩ := exists_fresh_embedding (cylRoots h) used g hg_inj hg_mem
  have hf_root : ∀ j : Fin 6, f (0, j) = ringMap j := fun j =>
    hfR (0, j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hR_img : (cylRoots h).image f = V_S1 := by
    ext x
    simp only [cylRoots, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, hf_root, V_S1, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp [ringMap]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  have hL_img : mapEdges f (cylLeave h) = E_S1 := by
    ext e
    simp only [mapEdges, cylLeave, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, Finset.image_insert, Finset.image_singleton, hf_root, E_S1,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp [ringMap]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  refine ⟨mapEdges f (cylEdges h), mapEdges f (cylB1 h), mapEdges f (cylB2 h), ?_, ?_, ?_, ?_⟩
  · have hAbs := mapEdges_isKqAbsorber f hfinj (cyl_isKqAbsorber hh)
    rwa [hL_img, hR_img] at hAbs
  · rw [mapEdges_vertsOf, ← hR_img, ← image_sdiff_inj f hfinj]
    exact Disjoint.mono_left (Finset.image_subset_image (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl)) hdisj
  · have hDens := mapEdges_hasRooted2Density f hfinj (cyl_density hh)
    rwa [hR_img] at hDens
  · rw [mapEdges_vertsOf, ← hR_img, ← image_sdiff_inj f hfinj, Finset.card_image_of_injective _ hfinj]
    calc (vertsOf (cylEdges h) \ cylRoots h).card
        ≤ (Finset.univ : Finset (CylVert h)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = (h + 1) * 6 := by simp [CylVert]
      _ ≤ 12 * h := by omega

/-- **Unified Linear-Order Anti-Clique Absorber for All `q ≥ 3`:**
Uses the constant-width strip star transformer for `q ≥ 4` and the height-`k` cylinder for `q = 3`,
achieving BOTH `HasRooted2Density E_A V_S1 (q * k + 1) k` AND `(vertsOf E_A \ V_S1).card ≤ C_ac * k`! -/
theorem exists_linear_anticlique_absorber_all_q {q : ℕ} (hq : 3 ≤ q) :
    ∃ C_ac : ℕ, ∀ {k : ℕ} (_hk : 1 ≤ k)
      (Q₀ : Finset ℕ) (W₁ : Finset ℕ → Finset ℕ) (used : Finset ℕ),
      Q₀.card = q →
      (∀ e ∈ cliqueEdges Q₀, (W₁ e).card = q - 2 ∧ Disjoint (W₁ e) Q₀) →
      (∀ e₁ ∈ cliqueEdges Q₀, ∀ e₂ ∈ cliqueEdges Q₀, e₁ ≠ e₂ → Disjoint (W₁ e₁) (W₁ e₂)) →
      Q₀ ∪ (cliqueEdges Q₀).biUnion W₁ ⊆ used →
      let E_S1 : Finset (Finset ℕ) := (cliqueEdges Q₀).biUnion (fun e => (cliqueEdges (e ∪ W₁ e)).erase e)
      let V_S1 : Finset ℕ := Q₀ ∪ (cliqueEdges Q₀).biUnion W₁
      ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
        IsKqAbsorber q E_S1 E_A V_S1 B₁ B₂ ∧
        Disjoint (vertsOf E_A \ V_S1) used ∧
        HasRooted2Density E_A V_S1 (q * k + 1) k ∧
        (vertsOf E_A \ V_S1).card ≤ C_ac * k := by
  classical
  refine ⟨10 * q ^ 8 + 40 * q ^ 16 + 12,
    fun {k} hk Q₀ W₁ used hQ₀card hW₁spec hW₁disj hUsed => ?_⟩
  intro E_S1 V_S1
  by_cases hq4 : 4 ≤ q
  · obtain ⟨E_A, B₁, B₂, hAbs, hFresh, hDens, hCard⟩ :=
      exists_anticlique_absorber_ge4_with_oracle hq4 (by omega : 2 ≤ k + 1) True (2 * q * q * q * (k + 1))
        (fun u v huv L used' hLc hu hv hR => by
          obtain ⟨E_T, Bu, Bv, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
            exists_linear_strip_star_transformer_nat hq4 (by omega : 2 ≤ k + 1) huv L used' hLc hu hv hR
          exact ⟨E_T, Bu, Bv, a1, a2, a3, a4, a5, a6, a7, a8, fun _ => a9⟩)
        Q₀ W₁ used hQ₀card hW₁spec hW₁disj hUsed
    have hEq : k + 1 - 1 = k := by omega
    rw [hEq] at hDens
    refine ⟨E_A, B₁, B₂, hAbs, hFresh, hasRooted2Density_mono_rate (by omega : 0 < 2 * k) (by nlinarith) hDens, ?_⟩
    have h1 := hCard trivial
    have hk2 : k + 1 ≤ 2 * k := by omega
    have h2 : 10 * q ^ 13 * (2 * q * q * q * (k + 1)) ≤ 40 * q ^ 16 * k := by
      have hmul : 2 * q * q * q * (k + 1) ≤ 2 * q * q * q * (2 * k) := Nat.mul_le_mul_left _ hk2
      calc 10 * q ^ 13 * (2 * q * q * q * (k + 1))
          ≤ 10 * q ^ 13 * (2 * q * q * q * (2 * k)) := Nat.mul_le_mul_left _ hmul
        _ = 40 * q ^ 16 * k := by ring
    have h3 : 10 * q ^ 8 ≤ 10 * q ^ 8 * k := Nat.le_mul_of_pos_right _ (by omega)
    calc (vertsOf E_A \ V_S1).card
        ≤ 10 * q ^ 8 + 10 * q ^ 13 * (2 * q * q * q * (k + 1)) := h1
      _ ≤ 10 * q ^ 8 * k + 40 * q ^ 16 * k := Nat.add_le_add h3 h2
      _ ≤ (10 * q ^ 8 + 40 * q ^ 16 + 12) * k := by nlinarith
  · have hq3 : q = 3 := by omega
    subst hq3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hQ₀card
    have heab : ({a, b} : Finset ℕ) ∈ cliqueEdges {a, b, c} :=
      pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, hab⟩
    have hebc : ({b, c} : Finset ℕ) ∈ cliqueEdges {a, b, c} :=
      pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, hbc⟩
    have heca : ({c, a} : Finset ℕ) ∈ cliqueEdges {a, b, c} :=
      pair_mem_cliqueEdges_iff.mpr ⟨by simp, by simp, hac.symm⟩
    have hcl_eq : cliqueEdges ({a, b, c} : Finset ℕ) = {{a, b}, {b, c}, {c, a}} := by
      ext e; simp only [mem_cliqueEdges_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hsub, hcard⟩
        obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair hcard
        have hx := hsub (by simp : x ∈ ({x, y} : Finset ℕ))
        have hy := hsub (by simp : y ∈ ({x, y} : Finset ℕ))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · left; rfl
        · right; right; exact Finset.pair_comm _ _
        · left; exact Finset.pair_comm _ _
        · exact absurd rfl hxy
        · right; left; rfl
        · right; right; rfl
        · right; left; exact Finset.pair_comm _ _
        · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl)
        · exact mem_cliqueEdges_iff.mp heab
        · exact mem_cliqueEdges_iff.mp hebc
        · exact mem_cliqueEdges_iff.mp heca
    obtain ⟨wab, hwab⟩ := Finset.card_eq_one.mp (hW₁spec _ heab).1
    obtain ⟨wbc, hwbc⟩ := Finset.card_eq_one.mp (hW₁spec _ hebc).1
    obtain ⟨wca, hwca⟩ := Finset.card_eq_one.mp (hW₁spec _ heca).1
    have hab_ne_bc : ({a, b} : Finset ℕ) ≠ {b, c} := fun h => by
      have : a ∈ ({b, c} : Finset ℕ) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    have hab_ne_ca : ({a, b} : Finset ℕ) ≠ {c, a} := fun h => by
      have : b ∈ ({c, a} : Finset ℕ) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    have hbc_ne_ca : ({b, c} : Finset ℕ) ≠ {c, a} := fun h => by
      have : b ∈ ({c, a} : Finset ℕ) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    have hdisj_ab_Q := (hW₁spec _ heab).2
    have hdisj_bc_Q := (hW₁spec _ hebc).2
    have hdisj_ca_Q := (hW₁spec _ heca).2
    have hdisj_ab_bc := hW₁disj _ heab _ hebc hab_ne_bc
    have hdisj_ab_ca := hW₁disj _ heab _ heca hab_ne_ca
    have hdisj_bc_ca := hW₁disj _ hebc _ heca hbc_ne_ca
    rw [hwab] at hdisj_ab_Q hdisj_ab_bc hdisj_ab_ca
    rw [hwbc] at hdisj_bc_Q hdisj_ab_bc hdisj_bc_ca
    rw [hwca] at hdisj_ca_Q hdisj_ab_ca hdisj_bc_ca
    have hDistinct : ([a, wab, b, wbc, c, wca] : List ℕ).Nodup := by
      simp only [Finset.disjoint_singleton_left, Finset.disjoint_singleton_right,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hdisj_ab_Q hdisj_bc_Q hdisj_ca_Q hdisj_ab_bc hdisj_ab_ca hdisj_bc_ca
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨Ne.symm hdisj_ab_Q.1, hab, Ne.symm hdisj_bc_Q.1, hac, Ne.symm hdisj_ca_Q.1⟩,
              ⟨hdisj_ab_Q.2.1, Ne.symm hdisj_ab_bc, hdisj_ab_Q.2.2, Ne.symm hdisj_ab_ca⟩,
              ⟨Ne.symm hdisj_bc_Q.2.1, hbc, Ne.symm hdisj_ca_Q.2.1⟩,
              ⟨hdisj_bc_Q.2.2, Ne.symm hdisj_bc_ca⟩,
              ⟨Ne.symm hdisj_ca_Q.2.2, not_false⟩⟩
    have hVS1_eq : V_S1 = {a, wab, b, wbc, c, wca} := by
      dsimp only [V_S1]
      rw [hcl_eq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, hwab, hwbc, hwca]
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    have hES1_eq : E_S1 = {{a, wab}, {wab, b}, {b, wbc}, {wbc, c}, {c, wca}, {wca, a}} := by
      have htri : ∀ x y w : ℕ, x ≠ y → w ≠ x → w ≠ y →
          (cliqueEdges ({x, y} ∪ {w})).erase {x, y} = {{x, w}, {w, y}} := by
        intro x y w hxy hwx hwy
        ext f; simp only [Finset.mem_erase, mem_cliqueEdges_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hne, hsub, hcard⟩
          obtain ⟨p, q', hpq, rfl⟩ := edge_eq_pair hcard
          have hp := hsub (by simp : p ∈ ({p, q'} : Finset ℕ))
          have hq' := hsub (by simp : q' ∈ ({p, q'} : Finset ℕ))
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp hq'
          rcases hp with (rfl | rfl) | rfl <;> rcases hq' with (rfl | rfl) | rfl
          · exact absurd rfl hpq
          · exact absurd rfl hne
          · left; rfl
          · exact absurd (Finset.pair_comm _ _) hne
          · exact absurd rfl hpq
          · right; exact Finset.pair_comm _ _
          · left; exact Finset.pair_comm _ _
          · right; rfl
          · exact absurd rfl hpq
        · rintro (rfl | rfl)
          · refine ⟨fun h => hwx ?_, fun z hz => ?_, Finset.card_pair hwx.symm⟩
            · have : w ∈ ({x, y} : Finset ℕ) := h ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.resolve_right hwy
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> simp
          · refine ⟨fun h => hwy ?_, fun z hz => ?_, Finset.card_pair hwy⟩
            · have : w ∈ ({x, y} : Finset ℕ) := h ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact this.resolve_left hwx
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> simp
      simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton, not_or] at hdisj_ab_Q hdisj_bc_Q hdisj_ca_Q
      have h1 := htri a b wab hab hdisj_ab_Q.1 hdisj_ab_Q.2.1
      have h2 := htri b c wbc hbc hdisj_bc_Q.2.1 hdisj_bc_Q.2.2
      have h3 := htri c a wca hac.symm hdisj_ca_Q.2.2 hdisj_ca_Q.1
      dsimp only [E_S1]
      rw [hcl_eq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, hwab, hwbc, hwca, h1, h2, h3]
      ext f; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    rw [hVS1_eq, hES1_eq]
    obtain ⟨E_A, B₁, B₂, hAbs, hFresh, hDens, hCard⟩ :=
      exists_linear_anticlique_absorber_q3 hk hDistinct used (hVS1_eq ▸ hUsed)
    refine ⟨E_A, B₁, B₂, hAbs, hFresh, hDens, hCard.trans (Nat.mul_le_mul_right k (by omega))⟩

/-- Batch-attach linear-order anti-clique absorbers over `B`, tracking exact linear vertex count
`(vertsOf E_new \ (R ∪ vertsOf E_base)).card ≤ B.card * (C_ac * k)`. -/
lemma attach_linear_anticlique_absorbers {q k C_ac : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
    (hAC : ∀ (Q₀ : Finset ℕ) (W₁ : Finset ℕ → Finset ℕ) (used : Finset ℕ),
      Q₀.card = q →
      (∀ e ∈ cliqueEdges Q₀, (W₁ e).card = q - 2 ∧ Disjoint (W₁ e) Q₀) →
      (∀ e₁ ∈ cliqueEdges Q₀, ∀ e₂ ∈ cliqueEdges Q₀, e₁ ≠ e₂ → Disjoint (W₁ e₁) (W₁ e₂)) →
      Q₀ ∪ (cliqueEdges Q₀).biUnion W₁ ⊆ used →
      let E_S1 : Finset (Finset ℕ) := (cliqueEdges Q₀).biUnion (fun e => (cliqueEdges (e ∪ W₁ e)).erase e)
      let V_S1 : Finset ℕ := Q₀ ∪ (cliqueEdges Q₀).biUnion W₁
      ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
        IsKqAbsorber q E_S1 E_A V_S1 B₁ B₂ ∧
        Disjoint (vertsOf E_A \ V_S1) used ∧
        HasRooted2Density E_A V_S1 (q * k + 1) k ∧
        (vertsOf E_A \ V_S1).card ≤ C_ac * k)
    (B : Finset (Finset ℕ)) (V₀ : Finset ℕ) (W : Finset ℕ → Finset ℕ)
    (E_base : Finset (Finset ℕ)) (R used : Finset ℕ)
    (hSimBase : IsSimpleEdgeSet E_base)
    (hDensBase : HasRooted2Density E_base R (q * k + 1) k)
    (hB_card : ∀ Q ∈ B, Q.card = q ∧ Q ⊆ V₀)
    (hB_disj : ∀ Q₁ ∈ B, ∀ Q₂ ∈ B, Q₁ ≠ Q₂ → Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂))
    (hW_spec : ∀ e ∈ B.biUnion cliqueEdges, (W e).card = q - 2 ∧ Disjoint (W e) V₀)
    (hW_disj : ∀ e₁ ∈ B.biUnion cliqueEdges, ∀ e₂ ∈ B.biUnion cliqueEdges, e₁ ≠ e₂ → Disjoint (W e₁) (W e₂))
    (hBase_used : R ∪ vertsOf E_base ⊆ used)
    (hVS1_in_base : ∀ Q ∈ B, Q ∪ (cliqueEdges Q).biUnion W ⊆ R ∪ vertsOf E_base) :
    let E_nabla : Finset (Finset ℕ) :=
      (B.biUnion cliqueEdges).biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
    ∃ (E_new B_off B_on : Finset (Finset ℕ)),
      IsSimpleEdgeSet E_new ∧
      Disjoint (vertsOf E_new \ (R ∪ vertsOf E_base)) used ∧
      (∀ f ∈ E_new, ¬ (f ⊆ used)) ∧
      Disjoint E_new E_base ∧
      Disjoint E_new E_nabla ∧
      IsKqDecomp q E_new B_off ∧
      IsKqDecomp q (E_new ∪ E_nabla) B_on ∧
      HasRooted2Density (E_base ∪ E_new) R (q * k + 1) k ∧
      (vertsOf E_new \ (R ∪ vertsOf E_base)).card ≤ B.card * (C_ac * k) := by
  classical
  have _ := hq; have _ := hk
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, ∅, fun _ h => absurd h (by simp), by simp [vertsOf],
      fun _ h => absurd h (by simp), Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
      ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩, by simpa using hDensBase,
      by simp [vertsOf]⟩
  | @insert Q₀ B' hQ₀ ih =>
    have hsubB : B' ⊆ insert Q₀ B' := Finset.subset_insert Q₀ B'
    have hsubE : B'.biUnion cliqueEdges ⊆ (insert Q₀ B').biUnion cliqueEdges :=
      Finset.biUnion_subset_biUnion_of_subset_left _ hsubB
    obtain ⟨E_prev, B_off', B_on', hSimPrev, hFreshPrev, hNoUsedPrev, hDisjBasePrev,
        hDisjNabPrev, hDecOff', hDecOn', hDensPrev, hCardPrev⟩ :=
      ih (fun Q hQ => hB_card Q (hsubB hQ))
        (fun Q₁ h1 Q₂ h2 => hB_disj Q₁ (hsubB h1) Q₂ (hsubB h2))
        (fun e he => hW_spec e (hsubE he))
        (fun e₁ h1 e₂ h2 => hW_disj e₁ (hsubE h1) e₂ (hsubE h2))
        (fun Q hQ => hVS1_in_base Q (hsubB hQ))
    have hQ₀_mem : Q₀ ∈ insert Q₀ B' := Finset.mem_insert_self Q₀ B'
    have hQ₀_spec := hB_card Q₀ hQ₀_mem
    have hclQ₀_sub : cliqueEdges Q₀ ⊆ (insert Q₀ B').biUnion cliqueEdges :=
      Finset.subset_biUnion_of_mem cliqueEdges hQ₀_mem
    let E_S1 := (cliqueEdges Q₀).biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
    let V_S1 := Q₀ ∪ (cliqueEdges Q₀).biUnion W
    have hVS1_sub_used : V_S1 ⊆ used ∪ vertsOf E_prev :=
      (hVS1_in_base Q₀ hQ₀_mem).trans (hBase_used.trans Finset.subset_union_left)
    obtain ⟨E_Q, B₁Q, B₂Q, hAbsQ, hFreshQ, hDensQ, hCardQ⟩ :=
      hAC Q₀ W (used ∪ vertsOf E_prev) hQ₀_spec.1
        (fun e he => ⟨(hW_spec e (hclQ₀_sub he)).1, Disjoint.mono_right hQ₀_spec.2 (hW_spec e (hclQ₀_sub he)).2⟩)
        (fun e₁ h1 e₂ h2 => hW_disj e₁ (hclQ₀_sub h1) e₂ (hclQ₀_sub h2))
        hVS1_sub_used
    let E_new := E_prev ∪ E_Q
    have hNoUsedQ : ∀ f ∈ E_Q, ¬ (f ⊆ used ∪ vertsOf E_prev) := by
      intro f hf hsub
      obtain ⟨x, hxf, hxnot⟩ := Finset.not_subset.mp (hAbsQ.2.2.2.1 f hf)
      exact Finset.disjoint_left.mp hFreshQ
        (Finset.mem_sdiff.mpr ⟨mem_vertsOf_iff.mpr ⟨f, hf, hxf⟩, hxnot⟩) (hsub hxf)
    have hDisj_prev_Q : Disjoint E_prev E_Q := by
      rw [Finset.disjoint_right]; intro f hfQ hfP
      exact hNoUsedQ f hfQ fun x hx => Finset.mem_union_right _ (mem_vertsOf_iff.mpr ⟨f, hfP, hx⟩)
    have hSimNew : IsSimpleEdgeSet E_new := fun f hf => by
      rcases Finset.mem_union.mp hf with h | h; exact hSimPrev f h; exact hAbsQ.2.1 f h
    have hFreshNew : Disjoint (vertsOf E_new \ (R ∪ vertsOf E_base)) used := by
      rw [vertsOf_union, Finset.union_sdiff_distrib, Finset.disjoint_union_left]
      refine ⟨hFreshPrev, ?_⟩
      rw [Finset.disjoint_left]; intro x hx hxU
      rcases Finset.mem_sdiff.mp hx with ⟨hxQ, hxnotRB⟩
      have hxnotS1 : x ∉ V_S1 := fun h => hxnotRB (hVS1_in_base Q₀ hQ₀_mem h)
      exact Finset.disjoint_left.mp hFreshQ (Finset.mem_sdiff.mpr ⟨hxQ, hxnotS1⟩) (Finset.mem_union_left _ hxU)
    have hNoUsedNew : ∀ f ∈ E_new, ¬ (f ⊆ used) := fun f hf hsub => by
      rcases Finset.mem_union.mp hf with h | h
      · exact hNoUsedPrev f h hsub
      · exact hNoUsedQ f h (hsub.trans Finset.subset_union_left)
    have hDisjBaseNew : Disjoint E_new E_base := by
      rw [Finset.disjoint_left]; intro f hfN hfB
      exact hNoUsedNew f hfN fun x hx => hBase_used (Finset.mem_union_right _ (mem_vertsOf_iff.mpr ⟨f, hfB, hx⟩))
    let E_nab' := (B'.biUnion cliqueEdges).biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
    let E_nab := ((insert Q₀ B').biUnion cliqueEdges).biUnion (fun e => (cliqueEdges (e ∪ W e)).erase e)
    have hEnab_eq : E_nab = E_S1 ∪ E_nab' := by
      dsimp only [E_nab, E_S1, E_nab']
      rw [Finset.biUnion_insert, Finset.union_biUnion]
    have hEnab_verts : vertsOf E_nab ⊆ used := by
      intro x hx
      rcases mem_vertsOf_iff.mp hx with ⟨f, hf, hxf⟩
      rcases Finset.mem_biUnion.mp hf with ⟨e, he, hfe⟩
      rcases Finset.mem_biUnion.mp he with ⟨Q, hQ, heQ⟩
      have hxVS1 : x ∈ Q ∪ (cliqueEdges Q).biUnion W := by
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp (Finset.mem_of_mem_erase hfe)).1 hxf) with h1 | h2
        · exact Finset.mem_union_left _ ((mem_cliqueEdges_iff.mp heQ).1 h1)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heQ, h2⟩)
      exact hBase_used (hVS1_in_base Q hQ hxVS1)
    have hDisjNabNew : Disjoint E_new E_nab := by
      rw [Finset.disjoint_left]; intro f hfN hfNab
      exact hNoUsedNew f hfN fun x hx => hEnab_verts (mem_vertsOf_iff.mpr ⟨f, hfNab, hx⟩)
    have hDisj_S1_nab' : Disjoint E_S1 E_nab' := by
      rw [Finset.disjoint_left]; intro f hf1 hf2
      rcases Finset.mem_biUnion.mp hf1 with ⟨e₁, he₁, hf1'⟩
      rcases Finset.mem_biUnion.mp hf2 with ⟨e₂, he₂, hf2'⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨Q₂, hQ₂, he₂Q⟩
      have hneQ : Q₀ ≠ Q₂ := fun h => hQ₀ (h ▸ hQ₂)
      have hne_e : e₁ ≠ e₂ := fun h =>
        Finset.disjoint_left.mp (hB_disj Q₀ hQ₀_mem Q₂ (hsubB hQ₂) hneQ) he₁ (h ▸ he₂Q)
      rcases Finset.mem_erase.mp hf1' with ⟨_, hcl1⟩
      rcases Finset.mem_erase.mp hf2' with ⟨_, hcl2⟩
      have he₁_in : e₁ ∈ (insert Q₀ B').biUnion cliqueEdges := hclQ₀_sub he₁
      have he₂_in : e₂ ∈ (insert Q₀ B').biUnion cliqueEdges := hsubE (Finset.mem_biUnion.mpr ⟨Q₂, hQ₂, he₂Q⟩)
      have hsub : f ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl1).1 hx) with a | a <;>
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl2).1 hx) with b | b
        · exact Finset.mem_inter.mpr ⟨a, b⟩
        · exact absurd (hQ₀_spec.2 ((mem_cliqueEdges_iff.mp he₁).1 a)) (Finset.disjoint_left.mp (hW_spec e₂ he₂_in).2 b)
        · exact absurd ((hB_card Q₂ (hsubB hQ₂)).2 ((mem_cliqueEdges_iff.mp he₂Q).1 b))
            (Finset.disjoint_left.mp (hW_spec e₁ he₁_in).2 a)
        · exact absurd b (Finset.disjoint_left.mp (hW_disj e₁ he₁_in e₂ he₂_in hne_e) a)
      have hle := Finset.card_le_card hsub; rw [(mem_cliqueEdges_iff.mp hcl1).2] at hle
      have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [(mem_cliqueEdges_iff.mp he₁).2]; exact hle)
      have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [(mem_cliqueEdges_iff.mp he₂Q).2]; exact hle)
      exact hne_e (h1.symm.trans h2)
    have hDecOff : IsKqDecomp q E_new (B_off' ∪ B₁Q) :=
      isKqDecomp_union hDecOff' hAbsQ.2.2.2.2.2.1 hDisj_prev_Q
    have hDecOn : IsKqDecomp q (E_new ∪ E_nab) (B_on' ∪ B₂Q) := by
      have hEq : E_new ∪ E_nab = (E_prev ∪ E_nab') ∪ (E_Q ∪ E_S1) := by
        dsimp only [E_new]; rw [hEnab_eq]; ext f; simp only [Finset.mem_union]; tauto
      rw [hEq]
      refine isKqDecomp_union hDecOn' hAbsQ.2.2.2.2.2.2 ?_
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨hDisj_prev_Q, ?_⟩, ⟨?_, hDisj_S1_nab'.symm⟩⟩
      · exact Disjoint.mono_right (by rw [hEnab_eq]; exact Finset.subset_union_left)
          (Disjoint.mono_left Finset.subset_union_left hDisjNabNew)
      · exact (Disjoint.mono_right (by rw [hEnab_eq]; exact Finset.subset_union_right)
          (Disjoint.mono_left Finset.subset_union_right hDisjNabNew)).symm
    have hDensNew : HasRooted2Density (E_base ∪ E_new) R (q * k + 1) k := by
      have hSim_bp : IsSimpleEdgeSet (E_base ∪ E_prev) := fun f hf => by
        rcases Finset.mem_union.mp hf with h | h; exact hSimBase f h; exact hSimPrev f h
      have hdisjQ : Disjoint (vertsOf E_Q \ V_S1) (R ∪ vertsOf (E_base ∪ E_prev)) := by
        refine Disjoint.mono_right ?_ hFreshQ
        rw [vertsOf_union, ← Finset.union_assoc]
        exact Finset.union_subset_union_left hBase_used
      have hExt := hasRooted2Density_extend_root_disj hdisjQ hDensQ
      have hVS1_sub_bp : V_S1 ⊆ R ∪ vertsOf (E_base ∪ E_prev) := by
        rw [vertsOf_union, ← Finset.union_assoc]
        exact (hVS1_in_base Q₀ hQ₀_mem).trans Finset.subset_union_left
      rw [Finset.union_eq_right.mpr hVS1_sub_bp] at hExt
      have hCat := concatenation_preserves_density hSim_bp hDensPrev hExt
      rwa [Finset.union_assoc] at hCat
    have hCardNew : (vertsOf E_new \ (R ∪ vertsOf E_base)).card ≤ (insert Q₀ B').card * (C_ac * k) := by
      have hsubV : vertsOf E_new \ (R ∪ vertsOf E_base) ⊆
          (vertsOf E_prev \ (R ∪ vertsOf E_base)) ∪ (vertsOf E_Q \ V_S1) := by
        dsimp only [E_new]; rw [vertsOf_union, Finset.union_sdiff_distrib]
        exact Finset.union_subset_union Subset.rfl (Finset.sdiff_subset_sdiff Subset.rfl (hVS1_in_base Q₀ hQ₀_mem))
      calc (vertsOf E_new \ (R ∪ vertsOf E_base)).card
          ≤ ((vertsOf E_prev \ (R ∪ vertsOf E_base)) ∪ (vertsOf E_Q \ V_S1)).card := Finset.card_le_card hsubV
        _ ≤ (vertsOf E_prev \ (R ∪ vertsOf E_base)).card + (vertsOf E_Q \ V_S1).card := Finset.card_union_le _ _
        _ ≤ B'.card * (C_ac * k) + C_ac * k := Nat.add_le_add hCardPrev hCardQ
        _ = (insert Q₀ B').card * (C_ac * k) := by rw [Finset.card_insert_of_notMem hQ₀]; ring
    exact ⟨E_new, B_off' ∪ B₁Q, B_on' ∪ B₂Q, hSimNew, hFreshNew, hNoUsedNew, hDisjBaseNew,
      hDisjNabNew, hDecOff, hDecOn, hDensNew, hCardNew⟩

end LinearAntiClique

/-! ### Part 3: Linear-Order Integral `K_q`-Decomposition & Main `O_q((m + 1) * k)` Absorber Theorem -/

section LinearIntegralAndMain

open IntegralDecomp InitialAbsorber UpperBoundAllQ

/-- `L¹`-bounded membership in the `ℤ`-span of `q`-clique indicators on `Fin n`. -/
def InSpanBdd (q n : ℕ) (f : Finset (Fin n) → ℤ) (M : ℕ) : Prop :=
  ∃ w : Finset (Fin n) → ℤ,
    (∀ e ∈ pairsFin n, (∑ Q ∈ cliquesFin q n, w Q * cliqueInd Q e) = f e) ∧
    (∑ Q ∈ cliquesFin q n, (w Q).natAbs) ≤ M

lemma inSpanBdd_zero (q n : ℕ) : InSpanBdd q n (fun _ => 0) 0 :=
  ⟨fun _ => 0, fun _ _ => by simp, by simp⟩

lemma inSpanBdd_mono {q n M₁ M₂ : ℕ} {f : Finset (Fin n) → ℤ} (hM : M₁ ≤ M₂)
    (h : InSpanBdd q n f M₁) : InSpanBdd q n f M₂ := by
  rcases h with ⟨w, hw, hb⟩
  exact ⟨w, hw, hb.trans hM⟩

lemma inSpanBdd_congr {q n M : ℕ} {f g : Finset (Fin n) → ℤ}
    (hfg : ∀ e ∈ pairsFin n, f e = g e) (hf : InSpanBdd q n f M) : InSpanBdd q n g M := by
  rcases hf with ⟨w, hw, hb⟩
  exact ⟨w, fun e he => (hw e he).trans (hfg e he), hb⟩

lemma inSpanBdd_add {q n M₁ M₂ : ℕ} {f g : Finset (Fin n) → ℤ}
    (hf : InSpanBdd q n f M₁) (hg : InSpanBdd q n g M₂) :
    InSpanBdd q n (fun e => f e + g e) (M₁ + M₂) := by
  rcases hf with ⟨w₁, hw₁, hb₁⟩
  rcases hg with ⟨w₂, hw₂, hb₂⟩
  refine ⟨fun Q => w₁ Q + w₂ Q, fun e he => by simp only [add_mul, Finset.sum_add_distrib, hw₁ e he, hw₂ e he], ?_⟩
  calc ∑ Q ∈ cliquesFin q n, (w₁ Q + w₂ Q).natAbs
      ≤ ∑ Q ∈ cliquesFin q n, ((w₁ Q).natAbs + (w₂ Q).natAbs) :=
        Finset.sum_le_sum fun Q _ => Int.natAbs_add_le _ _
    _ = (∑ Q ∈ cliquesFin q n, (w₁ Q).natAbs) + ∑ Q ∈ cliquesFin q n, (w₂ Q).natAbs := Finset.sum_add_distrib
    _ ≤ M₁ + M₂ := Nat.add_le_add hb₁ hb₂

lemma inSpanBdd_neg {q n M : ℕ} {f : Finset (Fin n) → ℤ}
    (hf : InSpanBdd q n f M) : InSpanBdd q n (fun e => -f e) M := by
  rcases hf with ⟨w, hw, hb⟩
  refine ⟨fun Q => -w Q, fun e he => by simp only [neg_mul, Finset.sum_neg_distrib, hw e he], ?_⟩
  simpa [Int.natAbs_neg] using hb

lemma inSpanBdd_sub {q n M₁ M₂ : ℕ} {f g : Finset (Fin n) → ℤ}
    (hf : InSpanBdd q n f M₁) (hg : InSpanBdd q n g M₂) :
    InSpanBdd q n (fun e => f e - g e) (M₁ + M₂) := by
  simpa [sub_eq_add_neg] using inSpanBdd_add hf (inSpanBdd_neg hg)

lemma inSpanBdd_smul {q n M : ℕ} (c : ℤ) {f : Finset (Fin n) → ℤ}
    (hf : InSpanBdd q n f M) : InSpanBdd q n (fun e => c * f e) (c.natAbs * M) := by
  rcases hf with ⟨w, hw, hb⟩
  refine ⟨fun Q => c * w Q, fun e he => by simp only [mul_assoc, ← Finset.mul_sum, hw e he], ?_⟩
  calc ∑ Q ∈ cliquesFin q n, (c * w Q).natAbs
      = ∑ Q ∈ cliquesFin q n, c.natAbs * (w Q).natAbs := Finset.sum_congr rfl fun Q _ => Int.natAbs_mul _ _
    _ = c.natAbs * ∑ Q ∈ cliquesFin q n, (w Q).natAbs := (Finset.mul_sum _ _ _).symm
    _ ≤ c.natAbs * M := Nat.mul_le_mul_left _ hb

lemma inSpanBdd_finset_sum {q n : ℕ} {α : Type*} (s : Finset α) (F : α → Finset (Fin n) → ℤ)
    (M : α → ℕ) (hF : ∀ a ∈ s, InSpanBdd q n (F a) (M a)) :
    InSpanBdd q n (fun e => ∑ a ∈ s, F a e) (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inSpanBdd_zero q n
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    rw [Finset.sum_insert ha]
    exact inSpanBdd_congr (fun e _ => (Finset.sum_insert ha).symm) (inSpanBdd_add h1 h2)

lemma inSpanBdd_of_inSpan {q n : ℕ} {f : Finset (Fin n) → ℤ} (hf : InSpan q n f) :
    ∃ M : ℕ, InSpanBdd q n f M := by
  rcases hf with ⟨w, hw⟩
  exact ⟨∑ Q ∈ cliquesFin q n, (w Q).natAbs, w, hw, le_rfl⟩

/-- `L¹` norm of an integer-weighted edge function on `Fin n`. -/
def edgeL1 (n : ℕ) (f : Finset (Fin n) → ℤ) : ℕ :=
  ∑ e ∈ pairsFin n, (f e).natAbs

lemma natAbs_sum_le_sum_natAbs {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma edgeL1_sub_le (n : ℕ) (f g : Finset (Fin n) → ℤ) :
    edgeL1 n (fun e => f e - g e) ≤ edgeL1 n f + edgeL1 n g := by
  unfold edgeL1
  calc ∑ e ∈ pairsFin n, (f e - g e).natAbs
      ≤ ∑ e ∈ pairsFin n, ((f e).natAbs + (g e).natAbs) :=
        Finset.sum_le_sum fun e _ => by
          simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le (f e) (-g e)
    _ = (∑ e ∈ pairsFin n, (f e).natAbs) + ∑ e ∈ pairsFin n, (g e).natAbs := Finset.sum_add_distrib

lemma edgeL1_edgeInd_le (n : ℕ) (e₀ : Finset (Fin n)) :
    edgeL1 n (edgeInd e₀) ≤ 1 := by
  unfold edgeL1
  by_cases h : e₀ ∈ pairsFin n
  · rw [Finset.sum_eq_single e₀]
    · simp [edgeInd]
    · intro e _ hne; simp [edgeInd, hne]
    · intro hnot; exact absurd h hnot
  · have h0 : ∀ e ∈ pairsFin n, (edgeInd e₀ e).natAbs = 0 := fun e he => by
      have hne : e ≠ e₀ := fun heq => h (heq ▸ he)
      simp [edgeInd, hne]
    rw [Finset.sum_eq_zero h0]; omega

set_option maxHeartbeats 1200000 in
/-- **Bounded-Norm Anchor Integral `K_q`-Decomposition on `Fin (q + 2)`:**
For every `q ≥ 3`, there exists a constant `K` depending ONLY on `q` such that every `K_q`-divisible
`ℤ`-weighted graph `f` on `Fin (q + 2)` admits an integral `K_q`-decomposition `w` with
`∑ Q, |w Q| ≤ K * ∑ e, |f e|`. -/
lemma exists_bounded_integral_decomp_anchor {q : ℕ} (hq : 3 ≤ q) :
    ∃ K : ℕ, ∀ f : Finset (Fin (q + 2)) → ℤ,
      IsDivisible q (q + 2) f →
      InSpanBdd q (q + 2) f (K * edgeL1 (q + 2) f) := by
  classical
  let n : ℕ := q + 2
  have hn : q + 2 ≤ n := le_rfl
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := by simp [v0, v1]
  have h02 : v0 ≠ v2 := by simp [v0, v2]
  have h12 : v1 ≠ v2 := by simp [v1, v2]
  have hne01_02 : ({v0, v1} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
    have : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ by simp
    simp [h01.symm, h12] at this
  have hne01_12 : ({v0, v1} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
    have : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
    simp [h01, h02] at this
  have hne02_12 : ({v0, v2} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
    have : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
    simp [h01, h02] at this
  have he01 : ({v0, v1} : Finset (Fin n)) ∈ pairsFin n := mem_pairsFin_iff.mpr (Finset.card_pair h01)
  have he02 : ({v0, v2} : Finset (Fin n)) ∈ pairsFin n := mem_pairsFin_iff.mpr (Finset.card_pair h02)
  have he12 : ({v1, v2} : Finset (Fin n)) ∈ pairsFin n := mem_pairsFin_iff.mpr (Finset.card_pair h12)
  -- Fixed generator tables on `Fin (q + 2)`:
  let E_disj := (pairsFin n).filter (fun e => v0 ∉ e ∧ v1 ∉ e)
  let pickPair (e' : Finset (Fin n)) : Fin n × Fin n :=
    if h : e'.card = 2 then
      ((edge_eq_pair h).choose, (edge_eq_pair h).choose_spec.choose)
    else (v0, v1)
  have hpick_spec : ∀ e' ∈ E_disj,
      let p := pickPair e'
      p.1 ≠ p.2 ∧ e' = {p.1, p.2} ∧ p.1 ≠ v0 ∧ p.1 ≠ v1 ∧ p.2 ≠ v0 ∧ p.2 ≠ v1 := by
    intro e' he'
    have h2 : e'.card = 2 := mem_pairsFin_iff.mp (Finset.mem_filter.mp he').1
    have hnot := (Finset.mem_filter.mp he').2
    have hspec := (edge_eq_pair h2).choose_spec.choose_spec
    have hpeq : pickPair e' = ((edge_eq_pair h2).choose, (edge_eq_pair h2).choose_spec.choose) := by
      simp [pickPair, h2]
    rw [hpeq]
    refine ⟨hspec.1, hspec.2,
      fun h => hnot.1 (hspec.2 ▸ by dsimp only at h; rw [← h]; simp),
      fun h => hnot.2 (hspec.2 ▸ by dsimp only at h; rw [← h]; simp),
      fun h => hnot.1 (hspec.2 ▸ by dsimp only at h; rw [← h]; simp),
      fun h => hnot.2 (hspec.2 ▸ by dsimp only at h; rw [← h]; simp)⟩
  let fc1 (e' : Finset (Fin n)) : Finset (Fin n) → ℤ := fun e =>
    let p := pickPair e'
    edgeInd {p.1, p.2} e + edgeInd {v0, v1} e - edgeInd {p.1, v1} e - edgeInd {v0, p.2} e
  have hfc1_ex : ∀ e' ∈ E_disj, ∃ M : ℕ, InSpanBdd q n (fc1 e') M := fun e' he' => by
    obtain ⟨hxy, _, hx0, hx1, hy0, hy1⟩ := hpick_spec e' he'
    exact inSpanBdd_of_inSpan (four_cycle_inSpan hq hn hx0 hxy hx1 hy0.symm h01 hy1)
  let M1 : ℕ := E_disj.sup (fun e' => if h : e' ∈ E_disj then Classical.choose (hfc1_ex e' h) else 0)
  have hfc1_bdd : ∀ e' ∈ E_disj, InSpanBdd q n (fc1 e') M1 := fun e' he' => by
    have hle : (if h : e' ∈ E_disj then Classical.choose (hfc1_ex e' h) else 0) ≤ M1 :=
      Finset.le_sup (f := fun e' => if h : e' ∈ E_disj then Classical.choose (hfc1_ex e' h) else 0) he'
    simp only [he', ↓reduceDIte] at hle
    exact inSpanBdd_mono hle (Classical.choose_spec (hfc1_ex e' he'))
  let X3 : Finset (Fin n) := Finset.univ.filter (fun x => x ≠ v0 ∧ x ≠ v1 ∧ x ≠ v2)
  let fc2 (x : Fin n) : Finset (Fin n) → ℤ := fun e =>
    edgeInd {v1, x} e + edgeInd {v0, v2} e - edgeInd {v1, v2} e - edgeInd {v0, x} e
  have hfc2_ex : ∀ x ∈ X3, ∃ M : ℕ, InSpanBdd q n (fc2 x) M := fun x hx => by
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1, hx2⟩
    exact inSpanBdd_of_inSpan (four_cycle_inSpan hq hn h01.symm hx1.symm h12 hx0.symm h02 hx2)
  let M2 : ℕ := X3.sup (fun x => if h : x ∈ X3 then Classical.choose (hfc2_ex x h) else 0)
  have hfc2_bdd : ∀ x ∈ X3, InSpanBdd q n (fc2 x) M2 := fun x hx => by
    have hle : (if h : x ∈ X3 then Classical.choose (hfc2_ex x h) else 0) ≤ M2 :=
      Finset.le_sup (f := fun x => if h : x ∈ X3 then Classical.choose (hfc2_ex x h) else 0) hx
    simp only [hx, ↓reduceDIte] at hle
    exact inSpanBdd_mono hle (Classical.choose_spec (hfc2_ex x hx))
  let adj3 (x : Fin n) : Finset (Fin n) → ℤ := fun e =>
    ((q - 1 : ℕ) : ℤ) * (edgeInd {v0, x} e - edgeInd {v0, v1} e)
  have hadj3_ex : ∀ x ∈ X3, ∃ M : ℕ, InSpanBdd q n (adj3 x) M := fun x hx => by
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1, _⟩
    exact inSpanBdd_of_inSpan (adj_edge_diff_mul_inSpan hq hn hx0.symm h01 hx1)
  let M3 : ℕ := X3.sup (fun x => if h : x ∈ X3 then Classical.choose (hadj3_ex x h) else 0)
  have hadj3_bdd : ∀ x ∈ X3, InSpanBdd q n (adj3 x) M3 := fun x hx => by
    have hle : (if h : x ∈ X3 then Classical.choose (hadj3_ex x h) else 0) ≤ M3 :=
      Finset.le_sup (f := fun x => if h : x ∈ X3 then Classical.choose (hadj3_ex x h) else 0) hx
    simp only [hx, ↓reduceDIte] at hle
    exact inSpanBdd_mono hle (Classical.choose_spec (hadj3_ex x hx))
  obtain ⟨M02, hM02⟩ := inSpanBdd_of_inSpan (any_edge_diff_mul_inSpan hq hn he02 he01)
  obtain ⟨M12, hM12⟩ := inSpanBdd_of_inSpan (any_edge_diff_mul_inSpan hq hn he12 he01)
  -- Reference `tri A₀ B₀ C₀` and base generator for `(q.choose 2)` (even `q`) or `(2 * q.choose 2)` (odd `q`)!
  let tri (A B C : ℤ) : Finset (Fin n) → ℤ := fun e =>
    A * edgeInd {v0, v1} e + B * edgeInd {v0, v2} e + C * edgeInd {v1, v2} e
  have htri_sum : ∀ A B C : ℤ, (∑ e ∈ pairsFin n, tri A B C e) = A + B + C := by
    intro A B C
    have hsub : ({({v0, v1} : Finset (Fin n)), {v0, v2}, {v1, v2}} : Finset (Finset (Fin n))) ⊆ pairsFin n := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne01_02, hne01_12]), Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton]
      simp [tri, edgeInd, hne01_02, hne01_12, hne02_12, hne01_02.symm, hne01_12.symm, hne02_12.symm]; ring
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [tri, edgeInd, hnot.1, hnot.2.1, hnot.2.2]
  have htri_deg0 : ∀ A B C : ℤ, (∑ e ∈ pairsFin n, if v0 ∈ e then tri A B C e else 0) = A + B := by
    intro A B C
    have hsub : ({({v0, v1} : Finset (Fin n)), {v0, v2}} : Finset (Finset (Fin n))) ⊆ pairsFin n := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne01_02]), Finset.sum_singleton]
      simp [tri, edgeInd, hne01_02, hne01_12, hne02_12, hne01_02.symm]
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hv0 : v0 ∈ e
      · have hne : e ≠ {v1, v2} := fun h => by
          have : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ hv0; simp [h01, h02] at this
        simp [hv0, tri, edgeInd, hnot.1, hnot.2, hne]
      · simp [hv0]
  have htri_deg1 : ∀ A B C : ℤ, (∑ e ∈ pairsFin n, if v1 ∈ e then tri A B C e else 0) = A + C := by
    intro A B C
    have hsub : ({({v0, v1} : Finset (Fin n)), {v1, v2}} : Finset (Finset (Fin n))) ⊆ pairsFin n := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne01_12]), Finset.sum_singleton]
      simp [tri, edgeInd, hne01_02, hne01_12, hne01_12.symm, hne02_12.symm]
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hv1 : v1 ∈ e
      · have hne : e ≠ {v0, v2} := fun h => by
          have : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ hv1; simp [h01.symm, h12] at this
        simp [hv1, tri, edgeInd, hnot.1, hnot.2, hne]
      · simp [hv1]
  have htri_deg2 : ∀ A B C : ℤ, (∑ e ∈ pairsFin n, if v2 ∈ e then tri A B C e else 0) = B + C := by
    intro A B C
    have hsub : ({({v0, v2} : Finset (Fin n)), {v1, v2}} : Finset (Finset (Fin n))) ⊆ pairsFin n := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne02_12]), Finset.sum_singleton]
      simp [tri, edgeInd, hne02_12, hne01_02.symm, hne01_12.symm, hne02_12.symm]
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hv2 : v2 ∈ e
      · have hne : e ≠ {v0, v1} := fun h => by
          have : v2 ∈ ({v0, v1} : Finset (Fin n)) := h ▸ hv2; simp [h02.symm, h12.symm] at this
        simp [hv2, tri, edgeInd, hnot.1, hnot.2, hne]
      · simp [hv2]
  obtain ⟨Q₀, _, hQ₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simp [n] : q ≤ (Finset.univ : Finset (Fin n)).card)
  obtain ⟨A₀, B₀, C₀, hsum0_eq, hQ₀_red⟩ := reduce_to_triangle hq hn (cliqueInd Q₀) (isDivisible_cliqueInd hQ₀)
  have htri0_span : InSpan q n (tri A₀ B₀ C₀) :=
    inSpan_congr (fun e _ => by dsimp only [tri]; ring) (inSpan_sub (inSpan_cliqueInd hQ₀) hQ₀_red)
  obtain ⟨M_tri0, hM_tri0⟩ := inSpanBdd_of_inSpan htri0_span
  have htri0_div : IsDivisible q n (tri A₀ B₀ C₀) := isDivisible_of_inSpan htri0_span
  have hsum0 : A₀ + B₀ + C₀ = (q.choose 2 : ℤ) := by
    have h1 : (∑ e ∈ pairsFin n, cliqueInd Q₀ e) = (q.choose 2 : ℤ) := by
      have hsub : cliqueEdges Q₀ ⊆ pairsFin n := fun e he => mem_pairsFin_iff.mpr (mem_cliqueEdges_iff.mp he).2
      rw [← Finset.sum_subset hsub]
      · trans ∑ _e ∈ cliqueEdges Q₀, (1 : ℤ)
        · exact Finset.sum_congr rfl fun e he => by simp [cliqueInd, he]
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_cliqueEdges, hQ₀]
      · intro e _ hnot; simp [cliqueInd, hnot]
    exact hsum0_eq.trans h1
  have h2c : (2 : ℤ) * (q.choose 2 : ℤ) = (q : ℤ) * ((q - 1 : ℕ) : ℤ) := by
    have hnat : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    exact_mod_cast hnat
  -- Fixed base norm `M_base` for `tri X Y Z` when `(q - 1) ∣ X`:
  have hbase_ex : ∃ M_base : ℕ, ∀ X Y Z : ℤ, IsDivisible q n (tri X Y Z) →
      ((q - 1 : ℕ) : ℤ) ∣ X →
      InSpanBdd q n (tri X Y Z) (M_base * (X.natAbs + Y.natAbs + Z.natAbs)) := by
    have hbase_e0 : ∃ M_e0 : ℕ, ∀ X Y Z : ℤ, IsDivisible q n (tri X Y Z) →
        ((q - 1 : ℕ) : ℤ) ∣ X →
        InSpanBdd q n (fun e => (X + Y + Z) * edgeInd {v0, v1} e) (M_e0 * (X.natAbs + Y.natAbs + Z.natAbs)) := by
      rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hdiv_e0 : IsDivisible q n (fun e => (q.choose 2 : ℤ) * edgeInd {v0, v1} e) := by
          have hc_div : ((q - 1 : ℕ) : ℤ) ∣ (q.choose 2 : ℤ) := ⟨(k : ℤ), by
            have hqk : (q : ℤ) = 2 * (k : ℤ) := by omega
            have h2' : (2 : ℤ) * (q.choose 2 : ℤ) = 2 * (((q - 1 : ℕ) : ℤ) * (k : ℤ)) := by
              rw [h2c, hqk]; ring
            omega⟩
          refine ⟨fun v => ?_, ?_⟩
          · have h1 : (∑ e ∈ pairsFin n, if v ∈ e then (q.choose 2 : ℤ) * edgeInd {v0, v1} e else 0) =
                if v ∈ ({v0, v1} : Finset (Fin n)) then (q.choose 2 : ℤ) else 0 := by
              rw [Finset.sum_eq_single {v0, v1}]
              · by_cases hv : v ∈ ({v0, v1} : Finset (Fin n)) <;> simp [hv, edgeInd]
              · intro e _ hne; by_cases hv : v ∈ e <;> simp [hv, edgeInd, hne]
              · intro h; exact absurd he01 h
            rw [h1]; split_ifs; exact hc_div; exact dvd_zero _
          · have h1 : (∑ e ∈ pairsFin n, (q.choose 2 : ℤ) * edgeInd {v0, v1} e) = (q.choose 2 : ℤ) := by
              rw [Finset.sum_eq_single {v0, v1}]
              · simp [edgeInd]
              · intro e _ hne; simp [edgeInd, hne]
              · intro h; exact absurd he01 h
            rw [h1]
        obtain ⟨M0, hM0⟩ := inSpanBdd_of_inSpan (isDivisible_imp_inSpan hq hn _ hdiv_e0)
        refine ⟨M0, fun X Y Z hdiv _ => ?_⟩
        have hS_c : ((q.choose 2 : ℕ) : ℤ) ∣ (X + Y + Z) := by rw [← htri_sum X Y Z]; exact hdiv.2
        rcases hS_c with ⟨m, hm⟩
        have hm_le : m.natAbs ≤ X.natAbs + Y.natAbs + Z.natAbs := by
          have hc_pos : 1 ≤ (q.choose 2 : ℕ) := by
            have : Nat.choose 3 2 ≤ q.choose 2 := Nat.choose_le_choose 2 hq
            have : Nat.choose 3 2 = 3 := by decide
            omega
          have habs : (q.choose 2) * m.natAbs = (X + Y + Z).natAbs := by
            have := congrArg Int.natAbs hm
            simpa [Int.natAbs_mul] using this.symm
          have htri_abs : (X + Y + Z).natAbs ≤ X.natAbs + Y.natAbs + Z.natAbs :=
            (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
          have hmul : m.natAbs ≤ (q.choose 2) * m.natAbs := Nat.le_mul_of_pos_left _ (by omega)
          omega
        refine inSpanBdd_mono ?_ (inSpanBdd_congr (f := fun e => m * ((q.choose 2 : ℤ) * edgeInd {v0, v1} e))
          (g := fun e => (X + Y + Z) * edgeInd {v0, v1} e) (fun e _ => by rw [hm]; ring) (inSpanBdd_smul m hM0))
        rw [mul_comm]; exact Nat.mul_le_mul_left M0 hm_le
      · have hdiv_e0 : IsDivisible q n (fun e => (2 * (q.choose 2 : ℤ)) * edgeInd {v0, v1} e) := by
          have hc_div : ((q - 1 : ℕ) : ℤ) ∣ (2 * (q.choose 2 : ℤ)) := ⟨(q : ℤ), by linarith⟩
          refine ⟨fun v => ?_, ?_⟩
          · have h1 : (∑ e ∈ pairsFin n, if v ∈ e then (2 * (q.choose 2 : ℤ)) * edgeInd {v0, v1} e else 0) =
                if v ∈ ({v0, v1} : Finset (Fin n)) then (2 * (q.choose 2 : ℤ)) else 0 := by
              rw [Finset.sum_eq_single {v0, v1}]
              · by_cases hv : v ∈ ({v0, v1} : Finset (Fin n)) <;> simp [hv, edgeInd]
              · intro e _ hne; by_cases hv : v ∈ e <;> simp [hv, edgeInd, hne]
              · intro h; exact absurd he01 h
            rw [h1]; split_ifs; exact hc_div; exact dvd_zero _
          · have h1 : (∑ e ∈ pairsFin n, (2 * (q.choose 2 : ℤ)) * edgeInd {v0, v1} e) = 2 * (q.choose 2 : ℤ) := by
              rw [Finset.sum_eq_single {v0, v1}]
              · simp [edgeInd]
              · intro e _ hne; simp [edgeInd, hne]
              · intro h; exact absurd he01 h
            rw [h1]; exact dvd_mul_left _ _
        obtain ⟨M0, hM0⟩ := inSpanBdd_of_inSpan (isDivisible_imp_inSpan hq hn _ hdiv_e0)
        refine ⟨M0, fun X Y Z hdiv hX => ?_⟩
        have hXY : ((q - 1 : ℕ) : ℤ) ∣ (X + Y) := by rw [← htri_deg0]; exact hdiv.1 v0
        have hXZ : ((q - 1 : ℕ) : ℤ) ∣ (X + Z) := by rw [← htri_deg1]; exact hdiv.1 v1
        have hY : ((q - 1 : ℕ) : ℤ) ∣ Y := by simpa using dvd_sub hXY hX
        have hZ : ((q - 1 : ℕ) : ℤ) ∣ Z := by simpa using dvd_sub hXZ hX
        have hS_d : ((q - 1 : ℕ) : ℤ) ∣ (X + Y + Z) := dvd_add (dvd_add hX hY) hZ
        have hS_c : ((q.choose 2 : ℕ) : ℤ) ∣ (X + Y + Z) := by rw [← htri_sum]; exact hdiv.2
        rcases hS_c with ⟨m, hm⟩
        rcases hS_d with ⟨t, ht⟩
        have hq1_ne : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
        have hmq : m * (q : ℤ) = 2 * t := by
          have h1 : (q.choose 2 : ℤ) * m = ((q - 1 : ℕ) : ℤ) * t := by linarith
          have h2 : (m * (q : ℤ) - 2 * t) * ((q - 1 : ℕ) : ℤ) = 0 := by linear_combination m * h2c.symm + 2 * h1
          linarith [(mul_eq_zero.mp h2).resolve_right hq1_ne]
        have hmeven : (2 : ℤ) ∣ m := by
          have hq_odd : (q : ℤ) = 2 * (k : ℤ) + 1 := by omega
          exact ⟨t - m * (k : ℤ), by linear_combination hmq - m * hq_odd⟩
        rcases hmeven with ⟨m', rfl⟩
        have hm'_le : m'.natAbs ≤ X.natAbs + Y.natAbs + Z.natAbs := by
          have hc_pos : 1 ≤ (q.choose 2 : ℕ) := by
            have : Nat.choose 3 2 ≤ q.choose 2 := Nat.choose_le_choose 2 hq
            have : Nat.choose 3 2 = 3 := by decide
            omega
          have habs : (q.choose 2) * (2 * m'.natAbs) = (X + Y + Z).natAbs := by
            have := congrArg Int.natAbs hm
            simpa [Int.natAbs_mul] using this.symm
          have htri_abs : (X + Y + Z).natAbs ≤ X.natAbs + Y.natAbs + Z.natAbs :=
            (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
          have hmul : m'.natAbs ≤ (q.choose 2) * (2 * m'.natAbs) :=
            (Nat.le_mul_of_pos_left m'.natAbs (by omega : 0 < 2)).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < q.choose 2))
          omega
        refine inSpanBdd_mono ?_ (inSpanBdd_congr (f := fun e => m' * ((2 * (q.choose 2 : ℤ)) * edgeInd {v0, v1} e))
          (g := fun e => (X + Y + Z) * edgeInd {v0, v1} e) (fun e _ => by rw [hm]; ring) (inSpanBdd_smul m' hM0))
        rw [mul_comm]; exact Nat.mul_le_mul_left M0 hm'_le
    obtain ⟨M_e0, hMe0⟩ := hbase_e0
    refine ⟨M02 + M12 + M_e0, fun X Y Z hdiv hX => ?_⟩
    have hXY : ((q - 1 : ℕ) : ℤ) ∣ (X + Y) := by rw [← htri_deg0]; exact hdiv.1 v0
    have hXZ : ((q - 1 : ℕ) : ℤ) ∣ (X + Z) := by rw [← htri_deg1]; exact hdiv.1 v1
    have hY : ((q - 1 : ℕ) : ℤ) ∣ Y := by simpa using dvd_sub hXY hX
    have hZ : ((q - 1 : ℕ) : ℤ) ∣ Z := by simpa using dvd_sub hXZ hX
    rcases hY with ⟨kB, rfl⟩
    rcases hZ with ⟨kC, rfl⟩
    have hB_le : kB.natAbs ≤ (((q - 1 : ℕ) : ℤ) * kB).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hC_le : kC.natAbs ≤ (((q - 1 : ℕ) : ℤ) * kC).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hBsp := inSpanBdd_smul kB hM02
    have hCsp := inSpanBdd_smul kC hM12
    have hmain := hMe0 X _ _ hdiv hX
    have htot : InSpanBdd q n (tri X (((q - 1 : ℕ) : ℤ) * kB) (((q - 1 : ℕ) : ℤ) * kC))
        (kB.natAbs * M02 + kC.natAbs * M12 +
          M_e0 * (X.natAbs + (((q - 1 : ℕ) : ℤ) * kB).natAbs + (((q - 1 : ℕ) : ℤ) * kC).natAbs)) :=
      inSpanBdd_congr (fun e _ => by dsimp only [tri]; ring) (inSpanBdd_add (inSpanBdd_add hBsp hCsp) hmain)
    refine inSpanBdd_mono ?_ htot
    have h1 : kB.natAbs * M02 ≤ M02 * (X.natAbs + (((q - 1 : ℕ) : ℤ) * kB).natAbs + (((q - 1 : ℕ) : ℤ) * kC).natAbs) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left M02 (by omega)
    have h2 : kC.natAbs * M12 ≤ M12 * (X.natAbs + (((q - 1 : ℕ) : ℤ) * kB).natAbs + (((q - 1 : ℕ) : ℤ) * kC).natAbs) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left M12 (by omega)
    have h3 : (M02 + M12 + M_e0) * (X.natAbs + (((q - 1 : ℕ) : ℤ) * kB).natAbs + (((q - 1 : ℕ) : ℤ) * kC).natAbs) =
        M02 * (X.natAbs + (((q - 1 : ℕ) : ℤ) * kB).natAbs + (((q - 1 : ℕ) : ℤ) * kC).natAbs) +
        M12 * (X.natAbs + (((q - 1 : ℕ) : ℤ) * kB).natAbs + (((q - 1 : ℕ) : ℤ) * kC).natAbs) +
        M_e0 * (X.natAbs + (((q - 1 : ℕ) : ℤ) * kB).natAbs + (((q - 1 : ℕ) : ℤ) * kC).natAbs) := by ring
    omega
  obtain ⟨M_base, hM_base⟩ := hbase_ex
  let K0 : ℕ := M1 + 5 * M2 + 25 * M3 + M_base * (75 + A₀.natAbs + B₀.natAbs + C₀.natAbs) + M_tri0
  refine ⟨K0, fun f hf => ?_⟩
  by_cases hL0 : edgeL1 n f = 0
  · have hf0 : ∀ e ∈ pairsFin n, f e = 0 := fun e he => by
      have hle : (f e).natAbs ≤ edgeL1 n f :=
        Finset.single_le_sum (f := fun e => (f e).natAbs) (fun _ _ => Nat.zero_le _) he
      exact Int.natAbs_eq_zero.mp (by omega)
    exact inSpanBdd_congr (fun e he => (hf0 e he).symm) (inSpanBdd_mono (Nat.zero_le _) (inSpanBdd_zero q n))
  have hLpos : 1 ≤ edgeL1 n f := by omega
  -- Step 1: `g1` eliminates `E_disj`, with `InSpanBdd` norm `≤ edgeL1 n f * M1` and `edgeL1 n f1 ≤ 5 * edgeL1 n f`!
  let g1 : Finset (Fin n) → ℤ := fun e => ∑ e' ∈ E_disj, f e' * fc1 e' e
  have hg1_bdd : InSpanBdd q n g1 (edgeL1 n f * M1) := by
    have h1 := inSpanBdd_finset_sum E_disj (fun e' e => f e' * fc1 e' e) (fun e' => (f e').natAbs * M1)
      (fun e' he' => inSpanBdd_smul (f e') (hfc1_bdd e' he'))
    refine inSpanBdd_mono ?_ h1
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right M1 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _)
  have hg1_L1 : edgeL1 n g1 ≤ 4 * edgeL1 n f := by
    unfold edgeL1
    have hfc1_L1 : ∀ e' ∈ E_disj, edgeL1 n (fc1 e') ≤ 4 := fun e' _ => by
      dsimp only [fc1]
      have h1 := edgeL1_sub_le n (fun e => edgeInd {(pickPair e').1, (pickPair e').2} e + edgeInd {v0, v1} e - edgeInd {(pickPair e').1, v1} e) (edgeInd {v0, (pickPair e').2})
      have h2 := edgeL1_sub_le n (fun e => edgeInd {(pickPair e').1, (pickPair e').2} e + edgeInd {v0, v1} e) (edgeInd {(pickPair e').1, v1})
      have h3 : edgeL1 n (fun e => edgeInd {(pickPair e').1, (pickPair e').2} e + edgeInd {v0, v1} e) ≤
          edgeL1 n (edgeInd {(pickPair e').1, (pickPair e').2}) + edgeL1 n (edgeInd {v0, v1}) := by
        unfold edgeL1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun e _ => Int.natAbs_add_le _ _
      have a1 := edgeL1_edgeInd_le n {(pickPair e').1, (pickPair e').2}
      have a2 := edgeL1_edgeInd_le n {v0, v1}
      have a3 := edgeL1_edgeInd_le n {(pickPair e').1, v1}
      have a4 := edgeL1_edgeInd_le n {v0, (pickPair e').2}
      omega
    calc ∑ e ∈ pairsFin n, (g1 e).natAbs
        ≤ ∑ e ∈ pairsFin n, ∑ e' ∈ E_disj, (f e' * fc1 e' e).natAbs :=
          Finset.sum_le_sum fun e _ => natAbs_sum_le_sum_natAbs _ _
      _ = ∑ e' ∈ E_disj, ∑ e ∈ pairsFin n, (f e').natAbs * (fc1 e' e).natAbs := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e _ => Int.natAbs_mul _ _
      _ = ∑ e' ∈ E_disj, (f e').natAbs * edgeL1 n (fc1 e') :=
          Finset.sum_congr rfl fun e' _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ e' ∈ E_disj, (f e').natAbs * 4 := Finset.sum_le_sum fun e' he' => Nat.mul_le_mul_left _ (hfc1_L1 e' he')
      _ = 4 * ∑ e' ∈ E_disj, (f e').natAbs := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 4 * edgeL1 n f := Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _)
  let f1 : Finset (Fin n) → ℤ := fun e => f e - g1 e
  have hf1_L1 : edgeL1 n f1 ≤ 5 * edgeL1 n f := by
    have := edgeL1_sub_le n f g1; dsimp only [f1]; omega
  have hf1_disj : ∀ e ∈ pairsFin n, v0 ∉ e → v1 ∉ e → f1 e = 0 := by
    intro e he h0 h1
    have heE : e ∈ E_disj := Finset.mem_filter.mpr ⟨he, h0, h1⟩
    have hg1e : g1 e = f e := by
      dsimp only [g1]
      rw [Finset.sum_eq_single e]
      · obtain ⟨_, he_eq, _, _, _, _⟩ := hpick_spec e heE
        have hne1 : e ≠ {v0, v1} := fun h => h0 (by rw [h]; simp)
        have hne2 : e ≠ {(pickPair e).1, v1} := fun h => h1 (by rw [h]; simp)
        have hne3 : e ≠ {v0, (pickPair e).2} := fun h => h0 (by rw [h]; simp)
        simp only [fc1, edgeInd, he_eq.symm, hne1, hne2, hne3, ↓reduceIte]; ring
      · intro e' he' hne
        obtain ⟨_, he'_eq, _, _, _, _⟩ := hpick_spec e' he'
        have hne0 : e ≠ {(pickPair e').1, (pickPair e').2} := he'_eq ▸ hne.symm
        have hne1 : e ≠ {v0, v1} := fun h => h0 (by rw [h]; simp)
        have hne2 : e ≠ {(pickPair e').1, v1} := fun h => h1 (by rw [h]; simp)
        have hne3 : e ≠ {v0, (pickPair e').2} := fun h => h0 (by rw [h]; simp)
        simp only [fc1, edgeInd, hne0, hne1, hne2, hne3, ↓reduceIte]; ring
      · intro h; exact absurd heE h
    simp [f1, hg1e]
  -- Step 2: `g2` eliminates `{v1, x}` for `x ∈ X3`, norm `≤ 5 * edgeL1 n f * M2`, `edgeL1 n f2 ≤ 25 * edgeL1 n f`!
  let g2 : Finset (Fin n) → ℤ := fun e => ∑ x ∈ X3, f1 {v1, x} * fc2 x e
  have hX3_v1_sum : (∑ x ∈ X3, (f1 {v1, x}).natAbs) ≤ edgeL1 n f1 := by
    have hinj : Set.InjOn (fun x : Fin n => ({v1, x} : Finset (Fin n))) ↑X3 := fun x hx y hy heq => by
      dsimp only at heq
      have hx1 : x ≠ v1 := (Finset.mem_filter.mp hx).2.2.1
      have hm : x ∈ ({v1, y} : Finset (Fin n)) := heq ▸ (by simp : x ∈ ({v1, x} : Finset (Fin n)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hx1
    have hsub : X3.image (fun x => ({v1, x} : Finset (Fin n))) ⊆ pairsFin n := fun e he => by
      rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
      exact mem_pairsFin_iff.mpr (Finset.card_pair (Finset.mem_filter.mp hx).2.2.1.symm)
    rw [← Finset.sum_image (f := fun e => (f1 e).natAbs) (fun x hx y hy h => hinj hx hy h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hg2_bdd : InSpanBdd q n g2 (5 * edgeL1 n f * M2) := by
    have h1 := inSpanBdd_finset_sum X3 (fun x e => f1 {v1, x} * fc2 x e) (fun x => (f1 {v1, x}).natAbs * M2)
      (fun x hx => inSpanBdd_smul (f1 {v1, x}) (hfc2_bdd x hx))
    refine inSpanBdd_mono ?_ h1
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right M2 (hX3_v1_sum.trans hf1_L1)
  have hg2_L1 : edgeL1 n g2 ≤ 20 * edgeL1 n f := by
    unfold edgeL1
    have hfc2_L1 : ∀ x ∈ X3, edgeL1 n (fc2 x) ≤ 4 := fun x _ => by
      dsimp only [fc2]
      have h1 := edgeL1_sub_le n (fun e => edgeInd {v1, x} e + edgeInd {v0, v2} e - edgeInd {v1, v2} e) (edgeInd {v0, x})
      have h2 := edgeL1_sub_le n (fun e => edgeInd {v1, x} e + edgeInd {v0, v2} e) (edgeInd {v1, v2})
      have h3 : edgeL1 n (fun e => edgeInd {v1, x} e + edgeInd {v0, v2} e) ≤
          edgeL1 n (edgeInd {v1, x}) + edgeL1 n (edgeInd {v0, v2}) := by
        unfold edgeL1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun e _ => Int.natAbs_add_le _ _
      have a1 := edgeL1_edgeInd_le n {v1, x}; have a2 := edgeL1_edgeInd_le n {v0, v2}
      have a3 := edgeL1_edgeInd_le n {v1, v2}; have a4 := edgeL1_edgeInd_le n {v0, x}
      omega
    calc ∑ e ∈ pairsFin n, (g2 e).natAbs
        ≤ ∑ e ∈ pairsFin n, ∑ x ∈ X3, (f1 {v1, x} * fc2 x e).natAbs :=
          Finset.sum_le_sum fun e _ => natAbs_sum_le_sum_natAbs _ _
      _ = ∑ x ∈ X3, ∑ e ∈ pairsFin n, (f1 {v1, x}).natAbs * (fc2 x e).natAbs := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => Int.natAbs_mul _ _
      _ = ∑ x ∈ X3, (f1 {v1, x}).natAbs * edgeL1 n (fc2 x) :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x ∈ X3, (f1 {v1, x}).natAbs * 4 := Finset.sum_le_sum fun x hx => Nat.mul_le_mul_left _ (hfc2_L1 x hx)
      _ = 4 * ∑ x ∈ X3, (f1 {v1, x}).natAbs := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 4 * (5 * edgeL1 n f) := Nat.mul_le_mul_left 4 (hX3_v1_sum.trans hf1_L1)
      _ = 20 * edgeL1 n f := by ring
  let f2 : Finset (Fin n) → ℤ := fun e => f1 e - g2 e
  have hf2_L1 : edgeL1 n f2 ≤ 25 * edgeL1 n f := by
    have := edgeL1_sub_le n f1 g2; dsimp only [f2]; omega
  have hf2_zero : ∀ e ∈ pairsFin n, (v0 ∉ e ∧ v1 ∉ e) ∨ (∃ x ∈ X3, e = {v1, x}) → f2 e = 0 := by
    intro e he hcase
    rcases hcase with ⟨h0, h1⟩ | ⟨x₀, hx₀, rfl⟩
    · have hg2e : g2 e = 0 := Finset.sum_eq_zero fun x _ => by
        have hne1 : e ≠ {v1, x} := fun h => h1 (by rw [h]; simp)
        have hne2 : e ≠ {v0, v2} := fun h => h0 (by rw [h]; simp)
        have hne3 : e ≠ {v1, v2} := fun h => h1 (by rw [h]; simp)
        have hne4 : e ≠ {v0, x} := fun h => h0 (by rw [h]; simp)
        simp [fc2, edgeInd, hne1, hne2, hne3, hne4]
      simp [f2, hf1_disj e he h0 h1, hg2e]
    · have hg2e : g2 {v1, x₀} = f1 {v1, x₀} := by
        dsimp only [g2]; rw [Finset.sum_eq_single x₀]
        · rcases (Finset.mem_filter.mp hx₀).2 with ⟨_, hx1, hx2⟩
          have hne2 : ({v1, x₀} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
            have hm : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ (by simp : v1 ∈ ({v1, x₀} : Finset (Fin n)))
            simp [h01.symm, h12] at hm
          have hne3 : ({v1, x₀} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
            have hm : x₀ ∈ ({v1, v2} : Finset (Fin n)) := h ▸ (by simp : x₀ ∈ ({v1, x₀} : Finset (Fin n)))
            simp [hx1, hx2] at hm
          have hne4 : ({v1, x₀} : Finset (Fin n)) ≠ {v0, x₀} := fun h => by
            have hm : v1 ∈ ({v0, x₀} : Finset (Fin n)) := h ▸ (by simp : v1 ∈ ({v1, x₀} : Finset (Fin n)))
            simp [h01.symm, hx1.symm] at hm
          simp [fc2, edgeInd, hne2, hne3, hne4]
        · intro x hx hne
          rcases (Finset.mem_filter.mp hx₀).2 with ⟨_, hx₀1, hx₀2⟩
          rcases (Finset.mem_filter.mp hx).2 with ⟨_, hx1, _⟩
          have hne1 : ({v1, x₀} : Finset (Fin n)) ≠ {v1, x} := fun h => by
            have hm : x₀ ∈ ({v1, x} : Finset (Fin n)) := h ▸ (by simp : x₀ ∈ ({v1, x₀} : Finset (Fin n)))
            simp [hx₀1, hne.symm] at hm
          have hne2 : ({v1, x₀} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
            have hm : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ (by simp : v1 ∈ ({v1, x₀} : Finset (Fin n)))
            simp [h01.symm, h12] at hm
          have hne3 : ({v1, x₀} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
            have hm : x₀ ∈ ({v1, v2} : Finset (Fin n)) := h ▸ (by simp : x₀ ∈ ({v1, x₀} : Finset (Fin n)))
            simp [hx₀1, hx₀2] at hm
          have hne4 : ({v1, x₀} : Finset (Fin n)) ≠ {v0, x} := fun h => by
            have hm : v1 ∈ ({v0, x} : Finset (Fin n)) := h ▸ (by simp : v1 ∈ ({v1, x₀} : Finset (Fin n)))
            simp [h01.symm, hx1.symm] at hm
          simp [fc2, edgeInd, hne1, hne2, hne3, hne4]
        · intro h; exact absurd hx₀ h
      simp [f2, hg2e]
  have hg1_span : InSpan q n g1 := by rcases hg1_bdd with ⟨w, hw, _⟩; exact ⟨w, hw⟩
  have hg2_span : InSpan q n g2 := by rcases hg2_bdd with ⟨w, hw, _⟩; exact ⟨w, hw⟩
  have hf2_div : IsDivisible q n f2 :=
    isDivisible_sub (isDivisible_sub hf (isDivisible_of_inSpan hg1_span)) (isDivisible_of_inSpan hg2_span)
  have hdiv_x : ∀ x ∈ X3, ((q - 1 : ℕ) : ℤ) ∣ f2 {v0, x} := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1, _⟩
    have hdeg : (∑ e ∈ pairsFin n, if x ∈ e then f2 e else 0) = f2 {v0, x} := by
      have hmem : ({v0, x} : Finset (Fin n)) ∈ pairsFin n := mem_pairsFin_iff.mpr (Finset.card_pair hx0.symm)
      rw [Finset.sum_eq_single {v0, x}]
      · simp
      · intro e he hne
        by_cases hxe : x ∈ e
        · simp only [hxe, ↓reduceIte]
          by_cases h0 : v0 ∈ e
          · exfalso; obtain ⟨u, v, _, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxe h0
            rcases h0 with rfl | rfl <;> rcases hxe with rfl | rfl
            · exact hx0 rfl
            · exact hne rfl
            · exact hne (Finset.pair_comm x v0)
            · exact hx0 rfl
          · by_cases h1 : v1 ∈ e
            · refine hf2_zero e he (Or.inr ⟨x, hx, ?_⟩)
              obtain ⟨u, v, _, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxe h1
              rcases h1 with rfl | rfl <;> rcases hxe with rfl | rfl
              · exact absurd rfl hx1
              · rfl
              · exact Finset.pair_comm x v1
              · exact absurd rfl hx1
            · exact hf2_zero e he (Or.inl ⟨h0, h1⟩)
        · simp [hxe]
      · intro h; exact absurd hmem h
    rw [← hdeg]; exact hf2_div.1 x
  -- Step 3: `g3` eliminates `{v0, x}` for `x ∈ X3`, norm `≤ 25 * edgeL1 n f * M3`, `edgeL1 n f3 ≤ 75 * edgeL1 n f`!
  let g3 : Finset (Fin n) → ℤ := fun e => ∑ x ∈ X3, (f2 {v0, x} / ((q - 1 : ℕ) : ℤ)) * adj3 x e
  have hX3_v0_sum : (∑ x ∈ X3, (f2 {v0, x}).natAbs) ≤ edgeL1 n f2 := by
    have hinj : Set.InjOn (fun x : Fin n => ({v0, x} : Finset (Fin n))) ↑X3 := fun x hx y hy heq => by
      dsimp only at heq
      have hx0 : x ≠ v0 := (Finset.mem_filter.mp hx).2.1
      have hm : x ∈ ({v0, y} : Finset (Fin n)) := heq ▸ (by simp : x ∈ ({v0, x} : Finset (Fin n)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left hx0
    have hsub : X3.image (fun x => ({v0, x} : Finset (Fin n))) ⊆ pairsFin n := fun e he => by
      rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
      exact mem_pairsFin_iff.mpr (Finset.card_pair (Finset.mem_filter.mp hx).2.1.symm)
    rw [← Finset.sum_image (f := fun e => (f2 e).natAbs) (fun x hx y hy h => hinj hx hy h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hdiv_le : ∀ x ∈ X3, (f2 {v0, x} / ((q - 1 : ℕ) : ℤ)).natAbs ≤ (f2 {v0, x}).natAbs := fun x hx => by
    have hmul := Int.mul_ediv_cancel' (hdiv_x x hx)
    have habs : (q - 1) * (f2 {v0, x} / ((q - 1 : ℕ) : ℤ)).natAbs = (f2 {v0, x}).natAbs := by
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    rw [← habs]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hg3_bdd : InSpanBdd q n g3 (25 * edgeL1 n f * M3) := by
    have h1 := inSpanBdd_finset_sum X3 (fun x e => (f2 {v0, x} / ((q - 1 : ℕ) : ℤ)) * adj3 x e)
      (fun x => (f2 {v0, x} / ((q - 1 : ℕ) : ℤ)).natAbs * M3)
      (fun x hx => inSpanBdd_smul _ (hadj3_bdd x hx))
    refine inSpanBdd_mono ?_ h1
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right M3 ((Finset.sum_le_sum hdiv_le).trans (hX3_v0_sum.trans hf2_L1))
  have hg3_L1 : edgeL1 n g3 ≤ 50 * edgeL1 n f := by
    unfold edgeL1
    have hterm : ∀ x ∈ X3, ∀ e : Finset (Fin n),
        ((f2 {v0, x} / ((q - 1 : ℕ) : ℤ)) * adj3 x e).natAbs =
        (f2 {v0, x}).natAbs * (edgeInd {v0, x} e - edgeInd {v0, v1} e).natAbs := fun x hx e => by
      have hmul := Int.mul_ediv_cancel' (hdiv_x x hx)
      have heq : (f2 {v0, x} / ((q - 1 : ℕ) : ℤ)) * adj3 x e =
          f2 {v0, x} * (edgeInd {v0, x} e - edgeInd {v0, v1} e) := by
        dsimp only [adj3]; rw [← mul_assoc, mul_comm (f2 {v0, x} / _), hmul]
      rw [heq, Int.natAbs_mul]
    have hdiff_L1 : ∀ x ∈ X3, edgeL1 n (fun e => edgeInd {v0, x} e - edgeInd {v0, v1} e) ≤ 2 := fun x _ => by
      have := edgeL1_sub_le n (edgeInd {v0, x}) (edgeInd {v0, v1})
      have a1 := edgeL1_edgeInd_le n {v0, x}; have a2 := edgeL1_edgeInd_le n {v0, v1}; omega
    calc ∑ e ∈ pairsFin n, (g3 e).natAbs
        ≤ ∑ e ∈ pairsFin n, ∑ x ∈ X3, ((f2 {v0, x} / ((q - 1 : ℕ) : ℤ)) * adj3 x e).natAbs :=
          Finset.sum_le_sum fun e _ => natAbs_sum_le_sum_natAbs _ _
      _ = ∑ x ∈ X3, ∑ e ∈ pairsFin n, (f2 {v0, x}).natAbs * (edgeInd {v0, x} e - edgeInd {v0, v1} e).natAbs := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun e _ => hterm x hx e
      _ = ∑ x ∈ X3, (f2 {v0, x}).natAbs * edgeL1 n (fun e => edgeInd {v0, x} e - edgeInd {v0, v1} e) :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x ∈ X3, (f2 {v0, x}).natAbs * 2 := Finset.sum_le_sum fun x hx => Nat.mul_le_mul_left _ (hdiff_L1 x hx)
      _ = 2 * ∑ x ∈ X3, (f2 {v0, x}).natAbs := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 2 * (25 * edgeL1 n f) := Nat.mul_le_mul_left 2 (hX3_v0_sum.trans hf2_L1)
      _ = 50 * edgeL1 n f := by ring
  let f3 : Finset (Fin n) → ℤ := fun e => f2 e - g3 e
  have hf3_L1 : edgeL1 n f3 ≤ 75 * edgeL1 n f := by
    have := edgeL1_sub_le n f2 g3; dsimp only [f3]; omega
  have hf3_eq_all : ∀ e ∈ pairsFin n, f3 e = tri (f3 {v0, v1}) (f3 {v0, v2}) (f3 {v1, v2}) e := by
    intro e he
    by_cases he01' : e = {v0, v1}
    · subst he01'; simp [tri, edgeInd, hne01_02, hne01_12]
    · by_cases he02' : e = {v0, v2}
      · subst he02'; simp [tri, edgeInd, hne01_02.symm, hne02_12]
      · by_cases he12' : e = {v1, v2}
        · subst he12'; simp [tri, edgeInd, hne01_12.symm, hne02_12.symm]
        · simp only [tri, edgeInd, he01', he02', he12', ↓reduceIte, mul_zero, add_zero]
          obtain ⟨u, v, huv, rfl⟩ := edge_eq_pair (mem_pairsFin_iff.mp he)
          by_cases h0 : v0 ∈ ({u, v} : Finset (Fin n))
          · have hex : ∃ x ∈ X3, ({u, v} : Finset (Fin n)) = {v0, x} := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at h0
              rcases h0 with rfl | rfl
              · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, ?_, ?_⟩, rfl⟩
                · intro h; subst h; exact he01' rfl
                · intro h; subst h; exact he02' rfl
              · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ?_, ?_⟩, Finset.pair_comm u v0⟩
                · intro h; subst h; exact he01' (Finset.pair_comm v1 v0)
                · intro h; subst h; exact he02' (Finset.pair_comm v2 v0)
            rcases hex with ⟨x₀, hx₀, hpair⟩
            rw [hpair]
            have hg3e : g3 {v0, x₀} = f2 {v0, x₀} := by
              dsimp only [g3]; rw [Finset.sum_eq_single x₀]
              · have hne0 : ({v0, x₀} : Finset (Fin n)) ≠ {v0, v1} := hpair ▸ he01'
                simp only [adj3, edgeInd, ↓reduceIte, hne0, sub_zero]
                linarith [Int.mul_ediv_cancel' (hdiv_x x₀ hx₀)]
              · intro x _ hne
                have hne0 : ({v0, x₀} : Finset (Fin n)) ≠ {v0, v1} := hpair ▸ he01'
                have hne1 : ({v0, x₀} : Finset (Fin n)) ≠ {v0, x} := fun h => by
                  have hx₀_ne0 : x₀ ≠ v0 := (Finset.mem_filter.mp hx₀).2.1
                  have : x₀ ∈ ({v0, x} : Finset (Fin n)) := h ▸ by simp
                  simp [hx₀_ne0, hne.symm] at this
                simp [adj3, edgeInd, hne0, hne1]
              · intro h; exact absurd hx₀ h
            simp [f3, hg3e]
          · have hg3e : g3 {u, v} = 0 := Finset.sum_eq_zero fun x _ => by
              have hne1 : ({u, v} : Finset (Fin n)) ≠ {v0, x} := fun h => h0 (by rw [h]; simp)
              simp [adj3, edgeInd, hne1, he01']
            have hf2e : f2 {u, v} = 0 := by
              by_cases h1 : v1 ∈ ({u, v} : Finset (Fin n))
              · refine hf2_zero {u, v} he (Or.inr ?_)
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                rcases h1 with rfl | rfl
                · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, huv.symm, ?_⟩, rfl⟩
                  · intro h; subst h; exact h0 (by simp)
                  · intro h; subst h; exact he12' rfl
                · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, huv, ?_⟩, Finset.pair_comm u v1⟩
                  · intro h; subst h; exact h0 (by simp)
                  · intro h; subst h; exact he12' (Finset.pair_comm v2 v1)
              · exact hf2_zero {u, v} he (Or.inl ⟨h0, h1⟩)
            simp [f3, hf2e, hg3e]
  -- Step 4: Bound `tri A B C`!
  let A := f3 {v0, v1}; let B := f3 {v0, v2}; let C := f3 {v1, v2}
  have hABC_le : A.natAbs + B.natAbs + C.natAbs ≤ 75 * edgeL1 n f := by
    have hsub3 : ({({v0, v1} : Finset (Fin n)), {v0, v2}, {v1, v2}} : Finset (Finset (Fin n))) ⊆ pairsFin n := by
      intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hsum3 : A.natAbs + B.natAbs + C.natAbs ≤ edgeL1 n f3 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub3 (f := fun e => (f3 e).natAbs) fun _ _ _ => Nat.zero_le _
      rw [Finset.sum_insert (by simp [hne01_02, hne01_12]), Finset.sum_insert (by simp [hne02_12]),
          Finset.sum_singleton] at h1
      dsimp only [A, B, C, edgeL1]; omega
    exact hsum3.trans hf3_L1
  have hg3_span : InSpan q n g3 := by rcases hg3_bdd with ⟨w, hw, _⟩; exact ⟨w, hw⟩
  have htri_div : IsDivisible q n (tri A B C) := by
    have h := isDivisible_sub hf2_div (isDivisible_of_inSpan hg3_span)
    constructor
    · intro v
      have heq : (∑ e ∈ pairsFin n, if v ∈ e then tri A B C e else 0) =
          ∑ e ∈ pairsFin n, if v ∈ e then f3 e else 0 :=
        Finset.sum_congr rfl fun e he => by
          by_cases hv : v ∈ e
          · simp only [hv, ↓reduceIte]; exact (hf3_eq_all e he).symm
          · simp [hv]
      rw [heq]; exact h.1 v
    · have heq : (∑ e ∈ pairsFin n, tri A B C e) = ∑ e ∈ pairsFin n, f3 e :=
        Finset.sum_congr rfl fun e he => (hf3_eq_all e he).symm
      rw [heq]; exact h.2
  have htri_bdd : InSpanBdd q n (tri A B C)
      ((M_base * (75 + A₀.natAbs + B₀.natAbs + C₀.natAbs) + M_tri0) * edgeL1 n f) := by
    by_cases hA : ((q - 1 : ℕ) : ℤ) ∣ A
    · refine inSpanBdd_mono ?_ (hM_base A B C htri_div hA)
      calc M_base * (A.natAbs + B.natAbs + C.natAbs)
          ≤ M_base * (75 * edgeL1 n f) := Nat.mul_le_mul_left M_base hABC_le
        _ = (M_base * 75) * edgeL1 n f := by ring
        _ ≤ (M_base * (75 + A₀.natAbs + B₀.natAbs + C₀.natAbs) + M_tri0) * edgeL1 n f :=
            Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left M_base (by omega : 75 ≤ 75 + A₀.natAbs + B₀.natAbs + C₀.natAbs)).trans (Nat.le_add_right _ _))
    · have hAB : ((q - 1 : ℕ) : ℤ) ∣ (A + B) := by rw [← htri_deg0]; exact htri_div.1 v0
      have hAC : ((q - 1 : ℕ) : ℤ) ∣ (A + C) := by rw [← htri_deg1]; exact htri_div.1 v1
      have hBC : ((q - 1 : ℕ) : ℤ) ∣ (B + C) := by rw [← htri_deg2]; exact htri_div.1 v2
      have h2A : ((q - 1 : ℕ) : ℤ) ∣ (2 * A) := by
        have : 2 * A = (A + B) + (A + C) - (B + C) := by ring
        rw [this]; exact dvd_sub (dvd_add hAB hAC) hBC
      rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso; rcases h2A with ⟨t, ht⟩
        have hq1_odd : ((q - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        rw [hq1_odd] at ht
        have hteven : (2 : ℤ) ∣ t := ⟨(k : ℤ) * t - A, by linear_combination ht⟩
        rcases hteven with ⟨t', rfl⟩
        exact hA ⟨t', by rw [hq1_odd]; linarith⟩
      · have hq1_eq : ((q - 1 : ℕ) : ℤ) = 2 * (k : ℤ) := by omega
        rcases h2A with ⟨t, ht⟩; rw [hq1_eq] at ht
        have hA_eq : A = (k : ℤ) * t := by linarith
        have ht_odd : ¬ ((2 : ℤ) ∣ t) := fun ⟨u, hu⟩ => hA ⟨u, by rw [hq1_eq, hA_eq, hu]; ring⟩
        have h0_deg2 : ((q - 1 : ℕ) : ℤ) ∣ (B₀ + C₀) := by rw [← htri_deg2]; exact htri0_div.1 v2
        rcases h0_deg2 with ⟨s, hs⟩; rw [hq1_eq] at hs
        have hc_eq : (q.choose 2 : ℤ) = (2 * (k : ℤ) + 1) * (k : ℤ) := by
          have hq_odd : (q : ℤ) = 2 * (k : ℤ) + 1 := by omega
          rw [hq_odd, hq1_eq] at h2c; linarith
        have hA0_eq : A₀ = (k : ℤ) * (2 * (k : ℤ) + 1 - 2 * s) := by linear_combination hsum0 + hc_eq - hs
        have hdiff_even : (2 : ℤ) ∣ (t - (2 * (k : ℤ) + 1 - 2 * s)) := by
          have hmod : t % 2 = 1 := by by_contra hne; exact ht_odd ⟨t / 2, by omega⟩
          exact ⟨(t - 1) / 2 - (k : ℤ) + s, by omega⟩
        rcases hdiff_even with ⟨u, hu⟩
        have hAA0 : ((q - 1 : ℕ) : ℤ) ∣ (A - A₀) :=
          ⟨u, by rw [hq1_eq, hA_eq, hA0_eq]; linear_combination (k : ℤ) * hu⟩
        have hdiff_div : IsDivisible q n (tri (A - A₀) (B - B₀) (C - C₀)) := by
          have h := isDivisible_sub htri_div htri0_div
          convert h using 1; ext e; dsimp only [tri]; ring
        have hdiff_bdd := hM_base (A - A₀) (B - B₀) (C - C₀) hdiff_div hAA0
        have hadd : InSpanBdd q n (tri A B C)
            (M_base * ((A - A₀).natAbs + (B - B₀).natAbs + (C - C₀).natAbs) + M_tri0) :=
          inSpanBdd_congr (fun e _ => by dsimp only [tri]; ring) (inSpanBdd_add hdiff_bdd hM_tri0)
        refine inSpanBdd_mono ?_ hadd
        have hda : (A - A₀).natAbs ≤ A.natAbs + A₀.natAbs := by
          simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le A (-A₀)
        have hdb : (B - B₀).natAbs ≤ B.natAbs + B₀.natAbs := by
          simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le B (-B₀)
        have hdc : (C - C₀).natAbs ≤ C.natAbs + C₀.natAbs := by
          simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le C (-C₀)
        have h1 : (A - A₀).natAbs + (B - B₀).natAbs + (C - C₀).natAbs ≤
            (75 + A₀.natAbs + B₀.natAbs + C₀.natAbs) * edgeL1 n f := by
          have hmul : (A₀.natAbs + B₀.natAbs + C₀.natAbs) ≤ (A₀.natAbs + B₀.natAbs + C₀.natAbs) * edgeL1 n f :=
            Nat.le_mul_of_pos_right _ hLpos
          nlinarith
        have h2 : M_tri0 ≤ M_tri0 * edgeL1 n f := Nat.le_mul_of_pos_right _ hLpos
        have h3 : M_base * ((A - A₀).natAbs + (B - B₀).natAbs + (C - C₀).natAbs) ≤
            M_base * ((75 + A₀.natAbs + B₀.natAbs + C₀.natAbs) * edgeL1 n f) :=
          Nat.mul_le_mul_left M_base h1
        nlinarith
  have hsum_all := inSpanBdd_add (inSpanBdd_add (inSpanBdd_add hg1_bdd hg2_bdd) hg3_bdd) htri_bdd
  have hcongr : ∀ e ∈ pairsFin n, g1 e + g2 e + g3 e + tri A B C e = f e := fun e he => by
    have h := hf3_eq_all e he
    dsimp only [f3, f2, f1, A, B, C] at h ⊢; linarith
  refine inSpanBdd_mono ?_ (inSpanBdd_congr hcongr hsum_all)
  exact le_of_eq (by dsimp only [K0]; ring)

/-- Elementary star-edge gadget on a finite set `V_pad ⊆ ℕ`:
for `R ⊆ V_pad` (`R.card = q - 1`), `v, a ∈ V_pad` with `v ≠ a, v ∉ R, a ∉ R`,
the clique-weight function `w_gad` supported on `U = insert v (insert a R)` has `L¹` norm `≤ 3 * q`
and produces edge weight `(q - 1) * 1_{e = {v, a}} - (q - 1) * 1_{e ∈ cliqueEdges R}`. -/
lemma star_gadget_nat {q : ℕ} (hq : 3 ≤ q) {V_pad R : Finset ℕ} {v a : ℕ}
    (hRsub : R ⊆ V_pad) (hRcard : R.card = q - 1)
    (hv : v ∈ V_pad) (ha : a ∈ V_pad) (hva : v ≠ a) (hvR : v ∉ R) (haR : a ∉ R) :
    ∃ w : Finset ℕ → ℤ,
      (∀ e ∈ V_pad.powersetCard 2,
        (∑ Q ∈ V_pad.powersetCard q, if e ∈ cliqueEdges Q then w Q else 0) =
          ((q - 1 : ℕ) : ℤ) * (if e = {v, a} then 1 else 0) -
          ((q - 1 : ℕ) : ℤ) * (if e ∈ cliqueEdges R then 1 else 0)) ∧
      (∑ Q ∈ V_pad.powersetCard q, (w Q).natAbs) ≤ 3 * q := by
  classical
  let U : Finset ℕ := insert v (insert a R)
  have hUsub : U ⊆ V_pad := Finset.insert_subset hv (Finset.insert_subset ha hRsub)
  have hUcard : U.card = q + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hva, hvR]), Finset.card_insert_of_notMem haR, hRcard]; omega
  let w : Finset ℕ → ℤ := fun Q =>
    (∑ r ∈ R, if Q = U.erase r then (1 : ℤ) else 0) -
    ((q - 2 : ℕ) : ℤ) * (if Q = U.erase v then 1 else 0) -
    ((q - 2 : ℕ) : ℤ) * (if Q = U.erase a then 1 else 0)
  have hmemQ : ∀ x ∈ U, U.erase x ∈ V_pad.powersetCard q := fun x hx =>
    Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hUsub, by rw [Finset.card_erase_of_mem hx, hUcard]; omega⟩
  have hsum_single : ∀ (Q₀ : Finset ℕ) (e : Finset ℕ), Q₀ ∈ V_pad.powersetCard q →
      (∑ Q ∈ V_pad.powersetCard q, if e ∈ cliqueEdges Q then (if Q = Q₀ then (1 : ℤ) else 0) else 0) =
      if e ∈ cliqueEdges Q₀ then 1 else 0 := fun Q₀ e hQ₀ => by
    rw [Finset.sum_eq_single Q₀]
    · simp
    · intro Q _ hne; simp [hne]
    · intro h; exact absurd hQ₀ h
  refine ⟨w, fun e he => ?_, ?_⟩
  · have hstep1 : (∑ Q ∈ V_pad.powersetCard q, if e ∈ cliqueEdges Q then w Q else 0) =
        (∑ r ∈ R, if e ∈ cliqueEdges (U.erase r) then (1 : ℤ) else 0) -
        ((q - 2 : ℕ) : ℤ) * (if e ∈ cliqueEdges (U.erase v) then 1 else 0) -
        ((q - 2 : ℕ) : ℤ) * (if e ∈ cliqueEdges (U.erase a) then 1 else 0) := by
      have hsplit : ∀ Q : Finset ℕ, (if e ∈ cliqueEdges Q then w Q else 0) =
          (∑ r ∈ R, if e ∈ cliqueEdges Q then (if Q = U.erase r then (1 : ℤ) else 0) else 0) -
          ((q - 2 : ℕ) : ℤ) * (if e ∈ cliqueEdges Q then (if Q = U.erase v then (1 : ℤ) else 0) else 0) -
          ((q - 2 : ℕ) : ℤ) * (if e ∈ cliqueEdges Q then (if Q = U.erase a then (1 : ℤ) else 0) else 0) := fun Q => by
        by_cases heQ : e ∈ cliqueEdges Q <;> simp [w, heQ]
      rw [Finset.sum_congr rfl fun Q _ => hsplit Q, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      have hvU : v ∈ U := Finset.mem_insert_self v _
      have haU : a ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self a _)
      rw [hsum_single (U.erase v) e (hmemQ v hvU), hsum_single (U.erase a) e (hmemQ a haU)]
      congr 2
      exact Finset.sum_congr rfl fun r hr =>
        hsum_single (U.erase r) e (hmemQ r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)))
    rw [hstep1]
    obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (Finset.mem_powersetCard.mp he).2
    let iv (z : ℕ) : ℤ := if z = v then 1 else 0
    let ia (z : ℕ) : ℤ := if z = a then 1 else 0
    let iR (z : ℕ) : ℤ := if z ∈ R then 1 else 0
    have hsum_er : (∑ r ∈ R, if ({x, y} : Finset ℕ) ∈ cliqueEdges (U.erase r) then (1 : ℤ) else 0) =
        (if x ∈ U ∧ y ∈ U then ((q - 1 : ℕ) : ℤ) - iR x - iR y else 0) := by
      by_cases hxyU : x ∈ U ∧ y ∈ U
      · simp only [hxyU.1, hxyU.2, and_self, ↓reduceIte]
        have hterm : ∀ r ∈ R, (if ({x, y} : Finset ℕ) ∈ cliqueEdges (U.erase r) then (1 : ℤ) else 0) =
            1 - (if r = x then 1 else 0) - (if r = y then 1 else 0) := fun r _ => by
          simp only [pair_mem_cliqueEdges_iff, Finset.mem_erase]
          by_cases hrx : r = x
          · subst hrx; simp [hxy]
          · by_cases hry : r = y
            · subst hry; simp [hrx]
            · simp [hxyU.1, hxyU.2, hxy, hrx, hry, Ne.symm hrx, Ne.symm hry]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        simp [hRcard, iR]
      · simp only [hxyU, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        simp only [pair_mem_cliqueEdges_iff, Finset.mem_erase, ite_eq_right_iff]
        intro h; exact absurd ⟨h.1.2, h.2.1.2⟩ hxyU
    have hmemU : ∀ z, (if z ∈ U then (1 : ℤ) else 0) = iv z + ia z + iR z := fun z => by
      by_cases hzv : z = v
      · subst hzv; simp [U, iv, ia, iR, hva, hvR]
      · by_cases hza : z = a
        · subst hza; simp [U, iv, ia, iR, hzv, haR]
        · by_cases hzR : z ∈ R <;> simp [U, iv, ia, iR, hzv, hza, hzR]
    have hUv : (if ({x, y} : Finset ℕ) ∈ cliqueEdges (U.erase v) then (1 : ℤ) else 0) = (ia x + iR x) * (ia y + iR y) := by
      have hm : ∀ z, (if z ∈ U.erase v then (1 : ℤ) else 0) = ia z + iR z := fun z => by
        by_cases hzv : z = v
        · subst hzv; simp [ia, iR, hva, hvR]
        · by_cases hza : z = a
          · subst hza; simp [U, ia, iR, hzv, haR]
          · by_cases hzR : z ∈ R <;> simp [U, ia, iR, hzv, hza, hzR]
      rw [← hm x, ← hm y]; simp only [pair_mem_cliqueEdges_iff]
      by_cases hx : x ∈ U.erase v <;> by_cases hy : y ∈ U.erase v <;> simp [hx, hy, hxy]
    have hUa : (if ({x, y} : Finset ℕ) ∈ cliqueEdges (U.erase a) then (1 : ℤ) else 0) = (iv x + iR x) * (iv y + iR y) := by
      have hm : ∀ z, (if z ∈ U.erase a then (1 : ℤ) else 0) = iv z + iR z := fun z => by
        by_cases hza : z = a
        · subst hza; simp [iv, iR, hva.symm, haR]
        · by_cases hzv : z = v
          · subst hzv; simp [U, iv, iR, hza, hvR]
          · by_cases hzR : z ∈ R <;> simp [U, iv, iR, hzv, hza, hzR]
      rw [← hm x, ← hm y]; simp only [pair_mem_cliqueEdges_iff]
      by_cases hx : x ∈ U.erase a <;> by_cases hy : y ∈ U.erase a <;> simp [hx, hy, hxy]
    have hR_ind : (if ({x, y} : Finset ℕ) ∈ cliqueEdges R then (1 : ℤ) else 0) = iR x * iR y := by
      simp only [pair_mem_cliqueEdges_iff, iR]
      by_cases hx : x ∈ R <;> by_cases hy : y ∈ R <;> simp [hx, hy, hxy]
    have hE_ind : (if ({x, y} : Finset ℕ) = {v, a} then (1 : ℤ) else 0) = iv x * ia y + ia x * iv y := by
      simp only [pair_eq_pair_iff]; dsimp only [iv, ia]
      by_cases hxv : x = v <;> by_cases hya : y = a <;> by_cases hxa : x = a <;> by_cases hyv : y = v <;>
        simp [hxv, hya, hxa, hyv] <;> omega
    have hsum_er' : (∑ r ∈ R, if ({x, y} : Finset ℕ) ∈ cliqueEdges (U.erase r) then (1 : ℤ) else 0) =
        (iv x + ia x + iR x) * (iv y + ia y + iR y) * (((q - 1 : ℕ) : ℤ) - iR x - iR y) := by
      rw [hsum_er, ← hmemU x, ← hmemU y]
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy]
    have hq2 : ((q - 2 : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) - 1 := by omega
    have hcases : ∀ z, (iv z = 1 ∧ ia z = 0 ∧ iR z = 0) ∨ (iv z = 0 ∧ ia z = 1 ∧ iR z = 0) ∨
        (iv z = 0 ∧ ia z = 0 ∧ iR z = 1) ∨ (iv z = 0 ∧ ia z = 0 ∧ iR z = 0) := fun z => by
      by_cases hzv : z = v
      · subst hzv; exact Or.inl ⟨by simp [iv], by simp [ia, hva], by simp [iR, hvR]⟩
      · by_cases hza : z = a
        · subst hza; exact Or.inr (Or.inl ⟨by simp [iv, hzv], by simp [ia], by simp [iR, haR]⟩)
        · by_cases hzR : z ∈ R
          · exact Or.inr (Or.inr (Or.inl ⟨by simp [iv, hzv], by simp [ia, hza], by simp [iR, hzR]⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by simp [iv, hzv], by simp [ia, hza], by simp [iR, hzR]⟩))
    have hiv_xy : iv x * iv y = 0 := by
      by_cases h1 : x = v <;> by_cases h2 : y = v
      · exact absurd (h1.trans h2.symm) hxy
      · simp [iv, h1, h2]
      · simp [iv, h1, h2]
      · simp [iv, h1, h2]
    have hia_xy : ia x * ia y = 0 := by
      by_cases h1 : x = a <;> by_cases h2 : y = a
      · exact absurd (h1.trans h2.symm) hxy
      · simp [ia, h1, h2]
      · simp [ia, h1, h2]
      · simp [ia, h1, h2]
    rw [hsum_er', hUv, hUa, hR_ind, hE_ind, hq2]
    rcases hcases x with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hcases y with ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ <;>
    simp only [h1, h2, h3, g1, g2, g3] at hiv_xy hia_xy ⊢ <;>
    first | (exfalso; norm_num at hiv_xy; done) | (exfalso; norm_num at hia_xy; done) | ring
  · -- `L¹` norm bound `≤ (q - 1) + (q - 2) + (q - 2) ≤ 3 * q`!
    have hle_Q : ∀ Q : Finset ℕ, (w Q).natAbs ≤
        (∑ r ∈ R, if Q = U.erase r then 1 else 0) +
        (q - 2) * (if Q = U.erase v then 1 else 0) +
        (q - 2) * (if Q = U.erase a then 1 else 0) := fun Q => by
      dsimp only [w]
      have h1 := Int.natAbs_add_le
        ((∑ r ∈ R, if Q = U.erase r then (1 : ℤ) else 0) - ((q - 2 : ℕ) : ℤ) * (if Q = U.erase v then 1 else 0))
        (-(((q - 2 : ℕ) : ℤ) * (if Q = U.erase a then 1 else 0)))
      have h2 := Int.natAbs_add_le
        (∑ r ∈ R, if Q = U.erase r then (1 : ℤ) else 0)
        (-(((q - 2 : ℕ) : ℤ) * (if Q = U.erase v then 1 else 0)))
      have h3 : (∑ r ∈ R, if Q = U.erase r then (1 : ℤ) else 0).natAbs ≤ ∑ r ∈ R, if Q = U.erase r then 1 else 0 :=
        (natAbs_sum_le_sum_natAbs _ _).trans (Finset.sum_le_sum fun r _ => by split_ifs <;> simp)
      have h4 : (-(((q - 2 : ℕ) : ℤ) * (if Q = U.erase v then 1 else 0))).natAbs =
          (q - 2) * (if Q = U.erase v then 1 else 0) := by split_ifs <;> simp
      have h5 : (-(((q - 2 : ℕ) : ℤ) * (if Q = U.erase a then 1 else 0))).natAbs =
          (q - 2) * (if Q = U.erase a then 1 else 0) := by split_ifs <;> simp
      rw [← sub_eq_add_neg] at h1 h2; omega
    have hsum_ind : ∀ Q₀ : Finset ℕ, (∑ Q ∈ V_pad.powersetCard q, if Q = Q₀ then 1 else 0) ≤ 1 := fun Q₀ => by
      by_cases hQ₀ : Q₀ ∈ V_pad.powersetCard q
      · rw [Finset.sum_eq_single Q₀]; simp; intro Q _ hne; simp [hne]; intro h; exact absurd hQ₀ h
      · rw [Finset.sum_eq_zero fun Q hQ => by have : Q ≠ Q₀ := fun h => hQ₀ (h ▸ hQ); simp [this]]; omega
    calc ∑ Q ∈ V_pad.powersetCard q, (w Q).natAbs
        ≤ ∑ Q ∈ V_pad.powersetCard q,
            ((∑ r ∈ R, if Q = U.erase r then 1 else 0) +
             (q - 2) * (if Q = U.erase v then 1 else 0) +
             (q - 2) * (if Q = U.erase a then 1 else 0)) := Finset.sum_le_sum fun Q _ => hle_Q Q
      _ = (∑ r ∈ R, ∑ Q ∈ V_pad.powersetCard q, if Q = U.erase r then 1 else 0) +
          (q - 2) * (∑ Q ∈ V_pad.powersetCard q, if Q = U.erase v then 1 else 0) +
          (q - 2) * (∑ Q ∈ V_pad.powersetCard q, if Q = U.erase a then 1 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (∑ _r ∈ R, 1) + (q - 2) * 1 + (q - 2) * 1 :=
            Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum fun r _ => hsum_ind _)
              (Nat.mul_le_mul_left _ (hsum_ind _))) (Nat.mul_le_mul_left _ (hsum_ind _))
      _ = R.card + (q - 2) + (q - 2) := by simp
      _ ≤ 3 * q := by omega

set_option maxHeartbeats 1200000 in
/-- **Linear-Norm Integral `K_q`-Decomposition for Any `K_q`-Divisible Graph:**
For every `q ≥ 3`, there exists `C_int` depending ONLY on `q` such that every `K_q`-divisible
simple graph `(E_L, V_L)` admits a padded set `V_pad ⊇ V_L` with `(V_pad \ V_L).card = q + 2`
and an integral `K_q`-decomposition `w` with `∑ Q ∈ V_pad.powersetCard q, |w Q| ≤ C_int * E_L.card`! -/
theorem exists_linear_integral_kq_decomp {q : ℕ} (hq : 3 ≤ q) :
    ∃ C_int : ℕ, ∀ {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ},
      IsSimpleEdgeSet E_L → vertsOf E_L ⊆ V_L →
      (q.choose 2 ∣ E_L.card) → (∀ v ∈ V_L, (q - 1) ∣ degOf E_L v) →
      ∃ (V_pad : Finset ℕ) (w : Finset ℕ → ℤ),
        V_L ⊆ V_pad ∧ (V_pad \ V_L).card = q + 2 ∧
        IsIntegralKqDecomp q V_pad E_L w ∧
        (∑ Q ∈ V_pad.powersetCard q, (w Q).natAbs) ≤ C_int * E_L.card := by
  classical
  obtain ⟨K_anc, hAnc⟩ := exists_bounded_integral_decomp_anchor hq
  refine ⟨1 + 6 * q * q + K_anc * (3 * q ^ 4),
    fun {E_L V_L} hSimple hSub hEdgeDiv hDegDiv => ?_⟩
  let M : ℕ := V_L.sup id + 1
  have hM : ∀ n ∈ V_L, n < M := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  let A : Finset ℕ := (Finset.range (q + 2)).image (fun i => M + i)
  have hA_disj : Disjoint A V_L := by
    rw [Finset.disjoint_left]; intro x hx hxL
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have := hM _ hxL; omega
  have hA_card : A.card = q + 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  let V_pad : Finset ℕ := V_L ∪ A
  have hVpad_sdiff : (V_pad \ V_L).card = q + 2 := by
    have : V_pad \ V_L = A := by
      dsimp only [V_pad]; rw [Finset.union_sdiff_cancel_left hA_disj.symm]
    rw [this, hA_card]
  let V_act : Finset ℕ := vertsOf E_L
  let A₀ : Finset ℕ := (Finset.range (q - 2)).image (fun i => M + i)
  have hA₀_sub : A₀ ⊆ A := Finset.image_subset_image (Finset.range_mono (by omega))
  have hA₀_card : A₀.card = q - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hA₀_disj_VL : Disjoint A₀ V_L := Disjoint.mono_left hA₀_sub hA_disj
  -- Step 1: `w₁` clears all `E_L` edges using `Q_e = e ∪ A₀` (`L¹(w₁) ≤ E_L.card`)!
  let w₁ : Finset ℕ → ℤ := fun Q => ∑ e ∈ E_L, if Q = e ∪ A₀ then (1 : ℤ) else 0
  have hQe_mem : ∀ e ∈ E_L, e ∪ A₀ ∈ V_pad.powersetCard q := fun e he => by
    have hdisj : Disjoint e A₀ := Disjoint.mono_left (fun x hx => hSub (mem_vertsOf_iff.mpr ⟨e, he, hx⟩)) hA₀_disj_VL.symm
    exact Finset.mem_powersetCard.mpr ⟨Finset.union_subset (fun x hx => Finset.mem_union_left _ (hSub (mem_vertsOf_iff.mpr ⟨e, he, hx⟩)))
      (hA₀_sub.trans Finset.subset_union_right), by rw [Finset.card_union_of_disjoint hdisj, hSimple e he, hA₀_card]; omega⟩
  have hw₁_sum : ∀ f ∈ V_pad.powersetCard 2,
      (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then w₁ Q else 0) =
      ∑ e ∈ E_L, if f ∈ cliqueEdges (e ∪ A₀) then (1 : ℤ) else 0 := fun f _ => by
    have h1 : ∀ Q : Finset ℕ, (if f ∈ cliqueEdges Q then w₁ Q else 0) =
        ∑ e ∈ E_L, if f ∈ cliqueEdges Q then (if Q = e ∪ A₀ then (1 : ℤ) else 0) else 0 := fun Q => by
      by_cases hfQ : f ∈ cliqueEdges Q <;> simp [w₁, hfQ]
    rw [Finset.sum_congr rfl fun Q _ => h1 Q, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_eq_single (e ∪ A₀)]
    · simp
    · intro Q _ hne; simp [hne]
    · intro h; exact absurd (hQe_mem e he) h
  have hw₁_L1 : (∑ Q ∈ V_pad.powersetCard q, (w₁ Q).natAbs) ≤ E_L.card := by
    calc ∑ Q ∈ V_pad.powersetCard q, (w₁ Q).natAbs
        ≤ ∑ Q ∈ V_pad.powersetCard q, ∑ e ∈ E_L, if Q = e ∪ A₀ then 1 else 0 :=
          Finset.sum_le_sum fun Q _ => (natAbs_sum_le_sum_natAbs _ _).trans (Finset.sum_le_sum fun e _ => by split_ifs <;> simp)
      _ = ∑ e ∈ E_L, ∑ Q ∈ V_pad.powersetCard q, if Q = e ∪ A₀ then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _e ∈ E_L, 1 := Finset.sum_le_sum fun e he => by
          rw [Finset.sum_eq_single (e ∪ A₀)]; simp; intro Q _ hne; simp [hne]; intro h; exact absurd (hQe_mem e he) h
      _ = E_L.card := by simp
  -- Step 2: `w₂` clears all cross-edges `{v, a}` (`v ∈ V_act, a ∈ A₀`) using `star_gadget_nat`!
  let R_of (a : ℕ) : Finset ℕ := ((Finset.range q).image (fun i => M + i)).erase a
  have hR_spec : ∀ a ∈ A₀, R_of a ⊆ A ∧ (R_of a).card = q - 1 ∧ a ∉ R_of a := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hiq : i < q := by have := Finset.mem_range.mp hi; omega
    have hamem : M + i ∈ (Finset.range q).image (fun j => M + j) :=
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hiq, rfl⟩
    refine ⟨(Finset.erase_subset _ _).trans (Finset.image_subset_image (Finset.range_mono (by omega))), ?_, Finset.notMem_erase _ _⟩
    rw [Finset.card_erase_of_mem hamem, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
  have hgad_ex : ∀ v ∈ V_act, ∀ a ∈ A₀, ∃ wg : Finset ℕ → ℤ,
      (∀ f ∈ V_pad.powersetCard 2,
        (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then wg Q else 0) =
          ((q - 1 : ℕ) : ℤ) * (if f = {v, a} then 1 else 0) -
          ((q - 1 : ℕ) : ℤ) * (if f ∈ cliqueEdges (R_of a) then 1 else 0)) ∧
      (∑ Q ∈ V_pad.powersetCard q, (wg Q).natAbs) ≤ 3 * q := fun v hv a ha => by
    obtain ⟨hRsub, hRcard, haR⟩ := hR_spec a ha
    have hvVL : v ∈ V_L := hSub hv
    have hva : v ≠ a := fun h => Finset.disjoint_left.mp hA₀_disj_VL ha (h ▸ hvVL)
    have hvR : v ∉ R_of a := fun h => Finset.disjoint_left.mp hA_disj (hRsub h) hvVL
    exact star_gadget_nat hq (hRsub.trans Finset.subset_union_right) hRcard
      (Finset.mem_union_left _ hvVL) (Finset.mem_union_right _ (hA₀_sub ha)) hva hvR haR
  let wg (v a : ℕ) : Finset ℕ → ℤ :=
    if h : v ∈ V_act ∧ a ∈ A₀ then Classical.choose (hgad_ex v h.1 a h.2) else fun _ => 0
  have hwg_spec : ∀ v (hv : v ∈ V_act) a (ha : a ∈ A₀),
      (∀ f ∈ V_pad.powersetCard 2,
        (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then wg v a Q else 0) =
          ((q - 1 : ℕ) : ℤ) * (if f = {v, a} then 1 else 0) -
          ((q - 1 : ℕ) : ℤ) * (if f ∈ cliqueEdges (R_of a) then 1 else 0)) ∧
      (∑ Q ∈ V_pad.powersetCard q, (wg v a Q).natAbs) ≤ 3 * q := fun v hv a ha => by
    simp only [wg, hv, ha, and_self, ↓reduceDIte]; exact Classical.choose_spec (hgad_ex v hv a ha)
  let w₂ : Finset ℕ → ℤ := fun Q =>
    ∑ v ∈ V_act, ∑ a ∈ A₀, ((degOf E_L v / (q - 1) : ℕ) : ℤ) * wg v a Q
  have hhand : (∑ v ∈ V_act, degOf E_L v) = 2 * E_L.card := by
    unfold degOf
    have h1 : (∑ v ∈ V_act, (E_L.filter (fun e => v ∈ e)).card) =
        ∑ e ∈ E_L, (V_act.filter (fun v => v ∈ e)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1]
    trans ∑ e ∈ E_L, 2
    · refine Finset.sum_congr rfl fun e he => ?_
      have hfilt : V_act.filter (fun v => v ∈ e) = e := by
        ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hve => mem_vertsOf_iff.mpr ⟨e, he, hve⟩
      rw [hfilt, hSimple e he]
    · simp [mul_comm]
  have hkv_sum : (∑ v ∈ V_act, degOf E_L v / (q - 1)) ≤ 2 * E_L.card := by
    calc ∑ v ∈ V_act, degOf E_L v / (q - 1)
        ≤ ∑ v ∈ V_act, degOf E_L v := Finset.sum_le_sum fun v _ => Nat.div_le_self _ _
      _ = 2 * E_L.card := hhand
  have hw₂_sum : ∀ f ∈ V_pad.powersetCard 2,
      (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then w₂ Q else 0) =
      ∑ v ∈ V_act, ∑ a ∈ A₀,
        ((degOf E_L v : ℤ) * (if f = {v, a} then 1 else 0) -
         (degOf E_L v : ℤ) * (if f ∈ cliqueEdges (R_of a) then 1 else 0)) := fun f hf => by
    have h1 : ∀ Q : Finset ℕ, (if f ∈ cliqueEdges Q then w₂ Q else 0) =
        ∑ v ∈ V_act, ∑ a ∈ A₀, ((degOf E_L v / (q - 1) : ℕ) : ℤ) * (if f ∈ cliqueEdges Q then wg v a Q else 0) := fun Q => by
      by_cases hfQ : f ∈ cliqueEdges Q <;> simp [w₂, hfQ]
    rw [Finset.sum_congr rfl fun Q _ => h1 Q, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.mul_sum, (hwg_spec v hv a ha).1 f hf]
    have hdv : ((degOf E_L v / (q - 1) : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) = (degOf E_L v : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (hDegDiv v (hSub hv))
    linear_combination (if f = {v, a} then (1 : ℤ) else 0) * hdv - (if f ∈ cliqueEdges (R_of a) then (1 : ℤ) else 0) * hdv
  have hw₂_L1 : (∑ Q ∈ V_pad.powersetCard q, (w₂ Q).natAbs) ≤ 6 * q * q * E_L.card := by
    calc ∑ Q ∈ V_pad.powersetCard q, (w₂ Q).natAbs
        ≤ ∑ Q ∈ V_pad.powersetCard q, ∑ v ∈ V_act, ∑ a ∈ A₀, (degOf E_L v / (q - 1)) * (wg v a Q).natAbs :=
          Finset.sum_le_sum fun Q _ => (natAbs_sum_le_sum_natAbs _ _).trans (Finset.sum_le_sum fun v _ =>
            (natAbs_sum_le_sum_natAbs _ _).trans (Finset.sum_le_sum fun a _ => by rw [Int.natAbs_mul, Int.natAbs_natCast]))
      _ = ∑ v ∈ V_act, ∑ a ∈ A₀, (degOf E_L v / (q - 1)) * ∑ Q ∈ V_pad.powersetCard q, (wg v a Q).natAbs := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ v ∈ V_act, ∑ _a ∈ A₀, (degOf E_L v / (q - 1)) * (3 * q) :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun a ha => Nat.mul_le_mul_left _ (hwg_spec v hv a ha).2
      _ = (q - 2) * (3 * q) * ∑ v ∈ V_act, degOf E_L v / (q - 1) := by
          simp only [Finset.sum_const, smul_eq_mul, hA₀_card, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ (q * (3 * q)) * (2 * E_L.card) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le q 2)) hkv_sum
      _ = 6 * q * q * E_L.card := by ring
  -- Step 3: Residual `res f = 1_{f ∈ E_L} - edgeSum w₁ f + edgeSum w₂ f` vanishes outside `A`!
  let res : Finset ℕ → ℤ := fun f =>
    (if f ∈ E_L then 1 else 0) -
    (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then w₁ Q else 0) +
    (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then w₂ Q else 0)
  have hres_vanish : ∀ f ∈ V_pad.powersetCard 2, ¬ (f ⊆ A) → res f = 0 := by
    intro f hf hnotA
    have hfsub : f ⊆ V_pad := (Finset.mem_powersetCard.mp hf).1
    obtain ⟨x, y, hxy, rfl⟩ := edge_eq_pair (Finset.mem_powersetCard.mp hf).2
    have hnot_both_A : ¬ (x ∈ A ∧ y ∈ A) := fun ⟨hx, hy⟩ => hnotA (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
    dsimp only [res]
    rw [hw₁_sum _ hf, hw₂_sum _ hf]
    by_cases hxVL : x ∈ V_L <;> by_cases hyVL : y ∈ V_L
    · -- Both `x, y ∈ V_L`: `w₁` hits `f` iff `f ∈ E_L`, and `w₂` hits `f` zero times!
      have h1 : (∑ e ∈ E_L, if ({x, y} : Finset ℕ) ∈ cliqueEdges (e ∪ A₀) then (1 : ℤ) else 0) =
          if ({x, y} : Finset ℕ) ∈ E_L then 1 else 0 := by
        have hiff : ∀ e ∈ E_L, ({x, y} : Finset ℕ) ∈ cliqueEdges (e ∪ A₀) ↔ e = {x, y} := fun e he => by
          rw [mem_cliqueEdges_iff]; constructor
          · rintro ⟨hsub', _⟩
            have hsube : ({x, y} : Finset ℕ) ⊆ e := fun z hz =>
              (Finset.mem_union.mp (hsub' hz)).resolve_right fun hzA => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.disjoint_left.mp hA₀_disj_VL hzA hxVL
                · exact Finset.disjoint_left.mp hA₀_disj_VL hzA hyVL
            exact (Finset.eq_of_subset_of_card_le hsube (by rw [hSimple e he, Finset.card_pair hxy])).symm
          · rintro rfl; exact ⟨Finset.subset_union_left, Finset.card_pair hxy⟩
        rw [Finset.sum_congr rfl fun e he => by rw [if_congr (hiff e he) rfl rfl]]
        by_cases hm : ({x, y} : Finset ℕ) ∈ E_L
        · rw [Finset.sum_eq_single {x, y}]; simp [hm]; intro e _ hne; simp [hne]; intro h; exact absurd hm h
        · rw [Finset.sum_eq_zero fun e he => by have : e ≠ {x, y} := fun h => hm (h ▸ he); simp [this]]; simp [hm]
      have h2 : (∑ v ∈ V_act, ∑ a ∈ A₀, ((degOf E_L v : ℤ) * (if ({x, y} : Finset ℕ) = {v, a} then 1 else 0) -
          (degOf E_L v : ℤ) * (if ({x, y} : Finset ℕ) ∈ cliqueEdges (R_of a) then 1 else 0))) = 0 := by
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a ha => ?_
        have hne1 : ({x, y} : Finset ℕ) ≠ {v, a} := fun h => by
          have ha_in : a ∈ ({x, y} : Finset ℕ) := h ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
          rcases ha_in with rfl | rfl
          · exact Finset.disjoint_left.mp hA₀_disj_VL ha hxVL
          · exact Finset.disjoint_left.mp hA₀_disj_VL ha hyVL
        have hnotR : ({x, y} : Finset ℕ) ∉ cliqueEdges (R_of a) := fun h =>
          Finset.disjoint_left.mp hA_disj ((hR_spec a ha).1 ((mem_cliqueEdges_iff.mp h).1 (by simp))) hxVL
        simp [hne1, hnotR]
      rw [h1, h2]; ring
    · -- `x ∈ V_L`, `y ∈ A`!
      have hyA : y ∈ A := (Finset.mem_union.mp (hfsub (by simp))).resolve_left hyVL
      have hnotEL : ({x, y} : Finset ℕ) ∉ E_L := fun h =>
        hyVL (hSub (mem_vertsOf_iff.mpr ⟨{x, y}, h, by simp⟩))
      have h1 : (∑ e ∈ E_L, if ({x, y} : Finset ℕ) ∈ cliqueEdges (e ∪ A₀) then (1 : ℤ) else 0) =
          if y ∈ A₀ then (degOf E_L x : ℤ) else 0 := by
        have hiff : ∀ e ∈ E_L, ({x, y} : Finset ℕ) ∈ cliqueEdges (e ∪ A₀) ↔ x ∈ e ∧ y ∈ A₀ := fun e he => by
          rw [pair_mem_cliqueEdges_iff]; constructor
          · rintro ⟨hx', hy', _⟩
            exact ⟨(Finset.mem_union.mp hx').resolve_right (fun h => Finset.disjoint_left.mp hA₀_disj_VL h hxVL),
                   (Finset.mem_union.mp hy').resolve_left (fun h => hyVL (hSub (mem_vertsOf_iff.mpr ⟨e, he, h⟩)))⟩
          · rintro ⟨hxe, hyA0⟩; exact ⟨Finset.mem_union_left _ hxe, Finset.mem_union_right _ hyA0, hxy⟩
        rw [Finset.sum_congr rfl fun e he => by rw [if_congr (hiff e he) rfl rfl]]
        by_cases hy0 : y ∈ A₀
        · simp only [hy0, and_true, ↓reduceIte, Finset.sum_boole, degOf]
        · simp [hy0]
      have h2 : (∑ v ∈ V_act, ∑ a ∈ A₀, ((degOf E_L v : ℤ) * (if ({x, y} : Finset ℕ) = {v, a} then 1 else 0) -
          (degOf E_L v : ℤ) * (if ({x, y} : Finset ℕ) ∈ cliqueEdges (R_of a) then 1 else 0))) =
          if y ∈ A₀ then (degOf E_L x : ℤ) else 0 := by
        have hnotR : ∀ a ∈ A₀, ({x, y} : Finset ℕ) ∉ cliqueEdges (R_of a) := fun a ha h =>
          Finset.disjoint_left.mp hA_disj ((hR_spec a ha).1 ((mem_cliqueEdges_iff.mp h).1 (by simp))) hxVL
        have hpeq : ∀ v ∈ V_act, ∀ a ∈ A₀, ({x, y} : Finset ℕ) = {v, a} ↔ v = x ∧ a = y := fun v hv a ha => by
          rw [pair_eq_pair_iff]; constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨rfl, rfl⟩
            · exact absurd hxVL (Finset.disjoint_left.mp hA₀_disj_VL ha)
          · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
        trans ∑ v ∈ V_act, ∑ a ∈ A₀, if v = x ∧ a = y then (degOf E_L v : ℤ) else 0
        · refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun a ha => ?_
          simp only [hnotR a ha, ↓reduceIte, mul_zero, sub_zero, hpeq v hv a ha]
          split_ifs <;> ring
        · by_cases hy0 : y ∈ A₀
          · by_cases hxA : x ∈ V_act
            · rw [Finset.sum_eq_single x]
              · rw [Finset.sum_eq_single y]; simp [hy0]; intro a _ hne; simp [hne]; intro h; exact absurd hy0 h
              · intro v _ hne; exact Finset.sum_eq_zero fun a _ => by simp [hne]
              · intro h; exact absurd hxA h
            · have hdeg0 : degOf E_L x = 0 := by
                unfold degOf; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e he hxe; exact hxA (mem_vertsOf_iff.mpr ⟨e, he, hxe⟩)
              rw [Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun a _ => by
                have : v ≠ x := fun h => hxA (h ▸ hv); simp [this]]
              simp [hy0, hdeg0]
          · rw [Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a ha => by
              have : a ≠ y := fun h => hy0 (h ▸ ha); simp [this]]
            simp [hy0]
      rw [h1, h2]; simp [hnotEL]
    · -- `x ∈ A`, `y ∈ V_L` (symmetric via `Finset.pair_comm`)!
      have hxA : x ∈ A := (Finset.mem_union.mp (hfsub (by simp))).resolve_left hxVL
      have hnotEL : ({x, y} : Finset ℕ) ∉ E_L := fun h =>
        hxVL (hSub (mem_vertsOf_iff.mpr ⟨{x, y}, h, by simp⟩))
      have h1 : (∑ e ∈ E_L, if ({x, y} : Finset ℕ) ∈ cliqueEdges (e ∪ A₀) then (1 : ℤ) else 0) =
          if x ∈ A₀ then (degOf E_L y : ℤ) else 0 := by
        have hiff : ∀ e ∈ E_L, ({x, y} : Finset ℕ) ∈ cliqueEdges (e ∪ A₀) ↔ y ∈ e ∧ x ∈ A₀ := fun e he => by
          rw [pair_mem_cliqueEdges_iff]; constructor
          · rintro ⟨hx', hy', _⟩
            exact ⟨(Finset.mem_union.mp hy').resolve_right (fun h => Finset.disjoint_left.mp hA₀_disj_VL h hyVL),
                   (Finset.mem_union.mp hx').resolve_left (fun h => hxVL (hSub (mem_vertsOf_iff.mpr ⟨e, he, h⟩)))⟩
          · rintro ⟨hye, hxA0⟩; exact ⟨Finset.mem_union_right _ hxA0, Finset.mem_union_left _ hye, hxy⟩
        rw [Finset.sum_congr rfl fun e he => by rw [if_congr (hiff e he) rfl rfl]]
        by_cases hx0 : x ∈ A₀
        · simp only [hx0, and_true, ↓reduceIte, Finset.sum_boole, degOf]
        · simp [hx0]
      have h2 : (∑ v ∈ V_act, ∑ a ∈ A₀, ((degOf E_L v : ℤ) * (if ({x, y} : Finset ℕ) = {v, a} then 1 else 0) -
          (degOf E_L v : ℤ) * (if ({x, y} : Finset ℕ) ∈ cliqueEdges (R_of a) then 1 else 0))) =
          if x ∈ A₀ then (degOf E_L y : ℤ) else 0 := by
        have hnotR : ∀ a ∈ A₀, ({x, y} : Finset ℕ) ∉ cliqueEdges (R_of a) := fun a ha h =>
          Finset.disjoint_left.mp hA_disj ((hR_spec a ha).1 ((mem_cliqueEdges_iff.mp h).1 (by simp))) hyVL
        have hpeq : ∀ v ∈ V_act, ∀ a ∈ A₀, ({x, y} : Finset ℕ) = {v, a} ↔ v = y ∧ a = x := fun v hv a ha => by
          rw [pair_eq_pair_iff]; constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact absurd (hSub hv) (Finset.disjoint_left.mp hA_disj hxA)
            · exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
        trans ∑ v ∈ V_act, ∑ a ∈ A₀, if v = y ∧ a = x then (degOf E_L v : ℤ) else 0
        · refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun a ha => ?_
          simp only [hnotR a ha, ↓reduceIte, mul_zero, sub_zero, hpeq v hv a ha]
          split_ifs <;> ring
        · by_cases hx0 : x ∈ A₀
          · by_cases hyA : y ∈ V_act
            · rw [Finset.sum_eq_single y]
              · rw [Finset.sum_eq_single x]; simp [hx0]; intro a _ hne; simp [hne]; intro h; exact absurd hx0 h
              · intro v _ hne; exact Finset.sum_eq_zero fun a _ => by simp [hne]
              · intro h; exact absurd hyA h
            · have hdeg0 : degOf E_L y = 0 := by
                unfold degOf; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e he hye; exact hyA (mem_vertsOf_iff.mpr ⟨e, he, hye⟩)
              rw [Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun a _ => by
                have : v ≠ y := fun h => hyA (h ▸ hv); simp [this]]
              simp [hx0, hdeg0]
          · rw [Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun a ha => by
              have : a ≠ x := fun h => hx0 (h ▸ ha); simp [this]]
            simp [hx0]
      rw [h1, h2]; simp [hnotEL]
    · exfalso
      exact hnot_both_A ⟨(Finset.mem_union.mp (hfsub (by simp))).resolve_left hxVL,
        (Finset.mem_union.mp (hfsub (by simp))).resolve_left hyVL⟩
  -- Pull `res` back to `Fin (q + 2)` via `toA i := M + i`!
  let toA (i : Fin (q + 2)) : ℕ := M + i.1
  have htoA_inj : Function.Injective toA := fun i j h => Fin.ext (by dsimp only [toA] at h; omega)
  have htoA_mem : ∀ i : Fin (q + 2), toA i ∈ A := fun i => Finset.mem_image.mpr ⟨i.1, Finset.mem_range.mpr i.2, rfl⟩
  let pullE (e : Finset (Fin (q + 2))) : Finset ℕ := e.image toA
  have hpullE_inj : Function.Injective pullE := Finset.image_injective htoA_inj
  have hpullE_mem : ∀ e ∈ pairsFin (q + 2), pullE e ∈ V_pad.powersetCard 2 := fun e he =>
    Finset.mem_powersetCard.mpr ⟨fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.mem_union_right _ (htoA_mem i),
      by rw [Finset.card_image_of_injective _ htoA_inj, mem_pairsFin_iff.mp he]⟩
  have hpullE_bij : (pairsFin (q + 2)).image pullE = A.powersetCard 2 := by
    ext f; simp only [Finset.mem_image, mem_pairsFin_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact htoA_mem i,
             by rw [Finset.card_image_of_injective _ htoA_inj, he]⟩
    · rintro ⟨hfA, hfc⟩
      let e' : Finset (Fin (q + 2)) := Finset.univ.filter (fun i => toA i ∈ f)
      have he'img : pullE e' = f := by
        ext x; simp only [pullE, e', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; rcases Finset.mem_image.mp (hfA hx) with ⟨k, hk, rfl⟩
          exact ⟨⟨k, Finset.mem_range.mp hk⟩, hx, rfl⟩
      refine ⟨e', ?_, he'img⟩
      rw [← Finset.card_image_of_injective e' htoA_inj]; change (pullE e').card = 2; rw [he'img, hfc]
  let fA : Finset (Fin (q + 2)) → ℤ := fun e => res (pullE e)
  -- Verify `IsDivisible q (q + 2) fA` (by summing `res` over all `V_pad.powersetCard 2` since `res` vanishes outside `A`)!
  have hfA_div : IsDivisible q (q + 2) fA := by
    have hEL_sub : E_L ⊆ V_pad.powersetCard 2 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_union_left _ (hSub (mem_vertsOf_iff.mpr ⟨e, he, hx⟩)), hSimple e he⟩
    have hQ_deg : ∀ (Q : Finset ℕ) (v : ℕ), Q ∈ V_pad.powersetCard q →
        ((q - 1 : ℕ) : ℤ) ∣ ∑ f ∈ V_pad.powersetCard 2, if v ∈ f then (if f ∈ cliqueEdges Q then (1 : ℤ) else 0) else 0 := fun Q v hQ => by
      have hsubQ : (cliqueEdges Q).filter (fun f => v ∈ f) ⊆ V_pad.powersetCard 2 := fun f hf =>
        Finset.mem_powersetCard.mpr ⟨(mem_cliqueEdges_iff.mp (Finset.mem_filter.mp hf).1).1.trans (Finset.mem_powersetCard.mp hQ).1,
          (mem_cliqueEdges_iff.mp (Finset.mem_filter.mp hf).1).2⟩
      have hsum : (∑ f ∈ V_pad.powersetCard 2, if v ∈ f then (if f ∈ cliqueEdges Q then (1 : ℤ) else 0) else 0) =
          (((cliqueEdges Q).filter (fun f => v ∈ f)).card : ℤ) := by
        rw [← Finset.sum_subset hsubQ]
        · trans ∑ _f ∈ (cliqueEdges Q).filter (fun f => v ∈ f), (1 : ℤ)
          · exact Finset.sum_congr rfl fun f hf => by rcases Finset.mem_filter.mp hf with ⟨h1, h2⟩; simp [h1, h2]
          · simp
        · intro f _ hnot; simp only [Finset.mem_filter, not_and] at hnot
          by_cases hvf : v ∈ f
          · simp [hvf, show f ∉ cliqueEdges Q from fun h => hnot h hvf]
          · simp [hvf]
      rw [hsum]
      by_cases hvQ : v ∈ Q
      · rw [cliqueEdges_filter_mem_card hvQ, (Finset.mem_powersetCard.mp hQ).2]
      · have hemp : (cliqueEdges Q).filter (fun f => v ∈ f) = ∅ := by
          ext f; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          exact fun hf hvf => hvQ ((mem_cliqueEdges_iff.mp hf).1 hvf)
        rw [hemp]; simp
    have hQ_tot : ∀ Q ∈ V_pad.powersetCard q,
        ((q.choose 2 : ℕ) : ℤ) ∣ ∑ f ∈ V_pad.powersetCard 2, if f ∈ cliqueEdges Q then (1 : ℤ) else 0 := fun Q hQ => by
      have hsubQ : cliqueEdges Q ⊆ V_pad.powersetCard 2 := fun f hf =>
        Finset.mem_powersetCard.mpr ⟨(mem_cliqueEdges_iff.mp hf).1.trans (Finset.mem_powersetCard.mp hQ).1,
          (mem_cliqueEdges_iff.mp hf).2⟩
      rw [← Finset.sum_subset hsubQ]
      · simp [card_cliqueEdges, (Finset.mem_powersetCard.mp hQ).2]
      · intro f _ hnot; simp [hnot]
    have hres_sum_eq : ∀ (g : Finset ℕ → ℤ) (P : Finset ℕ → Prop) [DecidablePred P],
        (∀ f ∈ V_pad.powersetCard 2, ¬ (f ⊆ A) → g f = 0) →
        (∑ f ∈ A.powersetCard 2, if P f then g f else 0) = ∑ f ∈ V_pad.powersetCard 2, if P f then g f else 0 := by
      intro g P _ hvan
      refine Finset.sum_subset (Finset.powersetCard_mono Finset.subset_union_right) fun f hf hnotA => ?_
      have hnot : ¬ (f ⊆ A) := fun hsub => hnotA (Finset.mem_powersetCard.mpr ⟨hsub, (Finset.mem_powersetCard.mp hf).2⟩)
      simp [hvan f hf hnot]
    constructor
    · intro i
      have hsum_i : (∑ e ∈ pairsFin (q + 2), if i ∈ e then fA e else 0) =
          ∑ f ∈ V_pad.powersetCard 2, if toA i ∈ f then res f else 0 := by
        rw [← hres_sum_eq res (fun f => toA i ∈ f) hres_vanish, ← hpullE_bij,
            Finset.sum_image (fun a _ b _ h => hpullE_inj h)]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hiff : toA i ∈ pullE e ↔ i ∈ e := by simp [pullE, htoA_inj.eq_iff]
        simp [fA, hiff]
      rw [hsum_i]
      have hsplit : (∑ f ∈ V_pad.powersetCard 2, if toA i ∈ f then res f else 0) =
          (∑ f ∈ V_pad.powersetCard 2, if toA i ∈ f then (if f ∈ E_L then (1 : ℤ) else 0) else 0) -
          (∑ Q ∈ V_pad.powersetCard q, w₁ Q * ∑ f ∈ V_pad.powersetCard 2, if toA i ∈ f then (if f ∈ cliqueEdges Q then 1 else 0) else 0) +
          (∑ Q ∈ V_pad.powersetCard q, w₂ Q * ∑ f ∈ V_pad.powersetCard 2, if toA i ∈ f then (if f ∈ cliqueEdges Q then 1 else 0) else 0) := by
        dsimp only [res]
        trans (∑ f ∈ V_pad.powersetCard 2, if toA i ∈ f then (if f ∈ E_L then (1 : ℤ) else 0) else 0) -
              (∑ f ∈ V_pad.powersetCard 2, ∑ Q ∈ V_pad.powersetCard q, if toA i ∈ f then (if f ∈ cliqueEdges Q then w₁ Q else 0) else 0) +
              (∑ f ∈ V_pad.powersetCard 2, ∑ Q ∈ V_pad.powersetCard q, if toA i ∈ f then (if f ∈ cliqueEdges Q then w₂ Q else 0) else 0)
        · rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ => by
            by_cases h : toA i ∈ f <;> simp [h]
        · congr 1
          · congr 1
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Q _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Q _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      rw [hsplit]
      have hdEL : (∑ f ∈ V_pad.powersetCard 2, if toA i ∈ f then (if f ∈ E_L then (1 : ℤ) else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun f _ => by
          split_ifs with h1 h2
          · exact absurd (hSub (mem_vertsOf_iff.mpr ⟨f, h2, h1⟩)) (Finset.disjoint_left.mp hA_disj (htoA_mem i))
          · rfl
          · rfl
      rw [hdEL]
      exact dvd_add (dvd_sub (dvd_zero _) (Finset.dvd_sum fun Q hQ => dvd_mul_of_dvd_right (hQ_deg Q (toA i) hQ) _))
        (Finset.dvd_sum fun Q hQ => dvd_mul_of_dvd_right (hQ_deg Q (toA i) hQ) _)
    · have hsum_all : (∑ e ∈ pairsFin (q + 2), fA e) = ∑ f ∈ V_pad.powersetCard 2, res f := by
        have h := hres_sum_eq res (fun _ => True) hres_vanish
        simp only [↓reduceIte] at h
        rw [← h, ← hpullE_bij, Finset.sum_image (fun a _ b _ h' => hpullE_inj h')]
      rw [hsum_all]
      have hsplit : (∑ f ∈ V_pad.powersetCard 2, res f) =
          (∑ f ∈ V_pad.powersetCard 2, if f ∈ E_L then (1 : ℤ) else 0) -
          (∑ Q ∈ V_pad.powersetCard q, w₁ Q * ∑ f ∈ V_pad.powersetCard 2, if f ∈ cliqueEdges Q then 1 else 0) +
          (∑ Q ∈ V_pad.powersetCard q, w₂ Q * ∑ f ∈ V_pad.powersetCard 2, if f ∈ cliqueEdges Q then 1 else 0) := by
        dsimp only [res]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        · congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Q _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      rw [hsplit]
      have hEL_cnt : (∑ f ∈ V_pad.powersetCard 2, if f ∈ E_L then (1 : ℤ) else 0) = (E_L.card : ℤ) := by
        rw [← Finset.sum_subset hEL_sub]; simp; intro f _ hnot; simp [hnot]
      rw [hEL_cnt]
      exact dvd_add (dvd_sub (by exact_mod_cast hEdgeDiv) (Finset.dvd_sum fun Q hQ => dvd_mul_of_dvd_right (hQ_tot Q hQ) _))
        (Finset.dvd_sum fun Q hQ => dvd_mul_of_dvd_right (hQ_tot Q hQ) _)
  -- Bound `edgeL1 (q + 2) fA ≤ 3 * q ^ 4 * E_L.card`!
  have hfA_L1 : edgeL1 (q + 2) fA ≤ 3 * q ^ 4 * E_L.card := by
    have hch2 : ∀ n : ℕ, n.choose 2 ≤ n * n := fun n => by
      rw [Nat.choose_two_right]; exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have hnotEL : ∀ e ∈ pairsFin (q + 2), pullE e ∉ E_L := fun e he hmem => by
      obtain ⟨x, y, _, heq⟩ := edge_eq_pair (mem_pairsFin_iff.mp he)
      have hxA : toA x ∈ A := htoA_mem x
      have hxVL : toA x ∈ V_L := hSub (mem_vertsOf_iff.mpr ⟨pullE e, hmem, Finset.mem_image_of_mem toA (heq ▸ by simp)⟩)
      exact Finset.disjoint_left.mp hA_disj hxA hxVL
    have hres_le : ∀ e ∈ pairsFin (q + 2), (fA e).natAbs ≤
        (∑ e' ∈ E_L, if pullE e ∈ cliqueEdges (e' ∪ A₀) then 1 else 0) +
        (∑ v ∈ V_act, ∑ a ∈ A₀, degOf E_L v * (if pullE e ∈ cliqueEdges (R_of a) then 1 else 0)) := fun e he => by
      have hf_mem := hpullE_mem e he
      dsimp only [fA, res]
      simp only [hnotEL e he, ↓reduceIte]
      rw [hw₁_sum _ hf_mem, hw₂_sum _ hf_mem, zero_sub]
      have hnotva : ∀ v ∈ V_act, ∀ a ∈ A₀, pullE e ≠ {v, a} := fun v hv a _ h => by
        have hv_in : v ∈ pullE e := h ▸ by simp
        rcases Finset.mem_image.mp hv_in with ⟨i, _, hi⟩
        exact Finset.disjoint_left.mp hA_disj (hi ▸ htoA_mem i) (hSub hv)
      have h1 := Int.natAbs_add_le
        (-(∑ e' ∈ E_L, if pullE e ∈ cliqueEdges (e' ∪ A₀) then (1 : ℤ) else 0))
        (∑ v ∈ V_act, ∑ a ∈ A₀, ((degOf E_L v : ℤ) * (if pullE e = {v, a} then 1 else 0) -
          (degOf E_L v : ℤ) * (if pullE e ∈ cliqueEdges (R_of a) then 1 else 0)))
      have ha : (-(∑ e' ∈ E_L, if pullE e ∈ cliqueEdges (e' ∪ A₀) then (1 : ℤ) else 0)).natAbs ≤
          ∑ e' ∈ E_L, if pullE e ∈ cliqueEdges (e' ∪ A₀) then 1 else 0 := by
        rw [Int.natAbs_neg]; exact (natAbs_sum_le_sum_natAbs _ _).trans (Finset.sum_le_sum fun _ _ => by split_ifs <;> simp)
      have hb : (∑ v ∈ V_act, ∑ a ∈ A₀, ((degOf E_L v : ℤ) * (if pullE e = {v, a} then 1 else 0) -
          (degOf E_L v : ℤ) * (if pullE e ∈ cliqueEdges (R_of a) then 1 else 0))).natAbs ≤
          ∑ v ∈ V_act, ∑ a ∈ A₀, degOf E_L v * (if pullE e ∈ cliqueEdges (R_of a) then 1 else 0) :=
        (natAbs_sum_le_sum_natAbs _ _).trans (Finset.sum_le_sum fun v hv =>
          (natAbs_sum_le_sum_natAbs _ _).trans (Finset.sum_le_sum fun a ha => by
            simp only [hnotva v hv a ha, ↓reduceIte, mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
            split_ifs <;> simp))
      exact h1.trans (Nat.add_le_add ha hb)
    have hcnt_cl : ∀ S : Finset ℕ, S.card ≤ q →
        (∑ e ∈ pairsFin (q + 2), if pullE e ∈ cliqueEdges S then 1 else 0) ≤ q * q := fun S hS => by
      have h1 : (∑ e ∈ pairsFin (q + 2), if pullE e ∈ cliqueEdges S then 1 else 0) =
          ((pairsFin (q + 2)).filter (fun e => pullE e ∈ cliqueEdges S)).card := by simp [Finset.sum_boole]
      rw [h1]
      have h2 : (((pairsFin (q + 2)).filter (fun e => pullE e ∈ cliqueEdges S)).image pullE) ⊆ cliqueEdges S := fun f hf => by
        rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2
      rw [← Finset.card_image_of_injective _ hpullE_inj]
      exact (Finset.card_le_card h2).trans (by rw [card_cliqueEdges]; exact (hch2 S.card).trans (Nat.mul_le_mul hS hS))
    have hsum1 : (∑ e ∈ pairsFin (q + 2), ∑ e' ∈ E_L, if pullE e ∈ cliqueEdges (e' ∪ A₀) then 1 else 0) ≤
        q * q * E_L.card := by
      rw [Finset.sum_comm]
      calc (∑ e' ∈ E_L, ∑ e ∈ pairsFin (q + 2), if pullE e ∈ cliqueEdges (e' ∪ A₀) then 1 else 0)
          ≤ ∑ _e' ∈ E_L, (q * q) := Finset.sum_le_sum fun e' he' => hcnt_cl (e' ∪ A₀) (by
            exact (Finset.card_union_le _ _).trans (by rw [hSimple e' he', hA₀_card]; omega))
        _ = q * q * E_L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum2 : (∑ e ∈ pairsFin (q + 2), ∑ v ∈ V_act, ∑ a ∈ A₀, degOf E_L v * (if pullE e ∈ cliqueEdges (R_of a) then 1 else 0)) ≤
        2 * q ^ 3 * E_L.card := by
      rw [Finset.sum_comm]
      calc ∑ v ∈ V_act, ∑ e ∈ pairsFin (q + 2), ∑ a ∈ A₀, degOf E_L v * (if pullE e ∈ cliqueEdges (R_of a) then 1 else 0)
          = ∑ v ∈ V_act, ∑ a ∈ A₀, degOf E_L v * ∑ e ∈ pairsFin (q + 2), if pullE e ∈ cliqueEdges (R_of a) then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ v ∈ V_act, ∑ _a ∈ A₀, degOf E_L v * (q * q) :=
              Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun a ha =>
                Nat.mul_le_mul_left _ (hcnt_cl (R_of a) (by rw [(hR_spec a ha).2.1]; omega))
        _ = (q - 2) * (q * q) * ∑ v ∈ V_act, degOf E_L v := by
              simp only [Finset.sum_const, smul_eq_mul, hA₀_card, ← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ = (q - 2) * (q * q) * (2 * E_L.card) := by rw [hhand]
        _ ≤ q * (q * q) * (2 * E_L.card) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le q 2))
        _ = 2 * q ^ 3 * E_L.card := by ring
    unfold edgeL1
    have hq24 : q * q ≤ q ^ 4 := by
      have : q * q = q ^ 2 := by ring
      rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hq34 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    calc ∑ e ∈ pairsFin (q + 2), (fA e).natAbs
        ≤ ∑ e ∈ pairsFin (q + 2), ((∑ e' ∈ E_L, if pullE e ∈ cliqueEdges (e' ∪ A₀) then 1 else 0) +
            (∑ v ∈ V_act, ∑ a ∈ A₀, degOf E_L v * (if pullE e ∈ cliqueEdges (R_of a) then 1 else 0))) :=
          Finset.sum_le_sum hres_le
      _ = (∑ e ∈ pairsFin (q + 2), ∑ e' ∈ E_L, if pullE e ∈ cliqueEdges (e' ∪ A₀) then 1 else 0) +
          (∑ e ∈ pairsFin (q + 2), ∑ v ∈ V_act, ∑ a ∈ A₀, degOf E_L v * (if pullE e ∈ cliqueEdges (R_of a) then 1 else 0)) :=
          Finset.sum_add_distrib
      _ ≤ q * q * E_L.card + 2 * q ^ 3 * E_L.card := Nat.add_le_add hsum1 hsum2
      _ ≤ q ^ 4 * E_L.card + 2 * q ^ 4 * E_L.card :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hq24) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq34))
      _ = 3 * q ^ 4 * E_L.card := by ring
  -- Apply `hAnc` to `fA` and push `wA` onto `A ⊆ V_pad`!
  obtain ⟨wA, hwA_eq, hwA_L1⟩ := hAnc fA hfA_div
  let w₃ : Finset ℕ → ℤ := fun Q =>
    if Q ⊆ A then wA (Finset.univ.filter (fun i : Fin (q + 2) => toA i ∈ Q)) else 0
  have hQA_bij : (cliquesFin q (q + 2)).image pullE = A.powersetCard q := by
    ext Q; simp only [Finset.mem_image, mem_cliquesFin_iff, Finset.mem_powersetCard]
    constructor
    · rintro ⟨Q', hQ'c, rfl⟩
      exact ⟨fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact htoA_mem i,
             by rw [Finset.card_image_of_injective _ htoA_inj, hQ'c]⟩
    · rintro ⟨hQA, hQc⟩
      let Q' : Finset (Fin (q + 2)) := Finset.univ.filter (fun i => toA i ∈ Q)
      have hQ'img : pullE Q' = Q := by
        ext x; simp only [pullE, Q', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; rcases Finset.mem_image.mp (hQA hx) with ⟨k, hk, rfl⟩
          exact ⟨⟨k, Finset.mem_range.mp hk⟩, hx, rfl⟩
      refine ⟨Q', ?_, hQ'img⟩
      rw [← Finset.card_image_of_injective Q' htoA_inj]; change (pullE Q').card = q; rw [hQ'img, hQc]
  have hw₃_sum : ∀ f ∈ V_pad.powersetCard 2,
      (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then w₃ Q else 0) = res f := fun f hf => by
    have hsub : A.powersetCard q ⊆ V_pad.powersetCard q := Finset.powersetCard_mono Finset.subset_union_right
    rw [← Finset.sum_subset hsub (fun Q hQ hnotA => by
      have : ¬ (Q ⊆ A) := fun h => hnotA (Finset.mem_powersetCard.mpr ⟨h, (Finset.mem_powersetCard.mp hQ).2⟩)
      simp [w₃, this])]
    by_cases hfA : f ⊆ A
    · have hfA_mem : f ∈ A.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hfA, (Finset.mem_powersetCard.mp hf).2⟩
      rw [← hpullE_bij] at hfA_mem
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hfA_mem
      rw [← hQA_bij, Finset.sum_image (fun a _ b _ h => hpullE_inj h)]
      have hcongr : ∀ Q' ∈ cliquesFin q (q + 2),
          (if pullE e' ∈ cliqueEdges (pullE Q') then w₃ (pullE Q') else 0) = wA Q' * cliqueInd Q' e' := fun Q' _ => by
        have hQA : pullE Q' ⊆ A := fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact htoA_mem i
        have hfilt : Finset.univ.filter (fun i : Fin (q + 2) => toA i ∈ pullE Q') = Q' := by
          ext i; simp [pullE, htoA_inj.eq_iff]
        have hiff : pullE e' ∈ cliqueEdges (pullE Q') ↔ e' ∈ cliqueEdges Q' := by
          rw [mem_cliqueEdges_iff, mem_cliqueEdges_iff]
          simp only [pullE, Finset.card_image_of_injective _ htoA_inj]
          constructor
          · rintro ⟨h1, hc⟩; refine ⟨fun i hi => ?_, hc⟩
            rcases Finset.mem_image.mp (h1 (Finset.mem_image_of_mem toA hi)) with ⟨j, hj, hji⟩
            exact htoA_inj hji ▸ hj
          · rintro ⟨h1, hc⟩; exact ⟨Finset.image_subset_image h1, hc⟩
        simp only [w₃, hQA, ↓reduceIte, hfilt, cliqueInd]
        by_cases h : e' ∈ cliqueEdges Q' <;> simp [h, hiff]
      rw [Finset.sum_congr rfl hcongr, hwA_eq e' he']
    · rw [hres_vanish f hf hfA]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      have hnot : f ∉ cliqueEdges Q := fun h => hfA ((mem_cliqueEdges_iff.mp h).1.trans (Finset.mem_powersetCard.mp hQ).1)
      simp [hnot]
  have hw₃_L1 : (∑ Q ∈ V_pad.powersetCard q, (w₃ Q).natAbs) ≤ K_anc * (3 * q ^ 4) * E_L.card := by
    have hsub : A.powersetCard q ⊆ V_pad.powersetCard q := Finset.powersetCard_mono Finset.subset_union_right
    rw [← Finset.sum_subset hsub (fun Q hQ hnotA => by
      have : ¬ (Q ⊆ A) := fun h => hnotA (Finset.mem_powersetCard.mpr ⟨h, (Finset.mem_powersetCard.mp hQ).2⟩)
      simp [w₃, this]), ← hQA_bij, Finset.sum_image (fun a _ b _ h => hpullE_inj h)]
    have hcongr : ∀ Q' ∈ cliquesFin q (q + 2), (w₃ (pullE Q')).natAbs = (wA Q').natAbs := fun Q' _ => by
      have hQA : pullE Q' ⊆ A := fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact htoA_mem i
      have hfilt : Finset.univ.filter (fun i : Fin (q + 2) => toA i ∈ pullE Q') = Q' := by
        ext i; simp [pullE, htoA_inj.eq_iff]
      simp [w₃, hQA, hfilt]
    rw [Finset.sum_congr rfl hcongr]
    exact hwA_L1.trans ((Nat.mul_le_mul_left K_anc hfA_L1).trans (le_of_eq (by ring)))
  -- Final assembly `w := w₁ - w₂ + w₃`!
  let w : Finset ℕ → ℤ := fun Q => w₁ Q - w₂ Q + w₃ Q
  refine ⟨V_pad, w, Finset.subset_union_left, hVpad_sdiff, fun f hf => ?_, ?_⟩
  · have hsplit : (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then w Q else 0) =
        (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then w₁ Q else 0) -
        (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then w₂ Q else 0) +
        (∑ Q ∈ V_pad.powersetCard q, if f ∈ cliqueEdges Q then w₃ Q else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun Q _ => by by_cases h : f ∈ cliqueEdges Q <;> simp [w, h]
    rw [hsplit, hw₃_sum f hf]; dsimp only [res]; ring
  · have htri : ∀ Q : Finset ℕ, (w Q).natAbs ≤ (w₁ Q).natAbs + (w₂ Q).natAbs + (w₃ Q).natAbs := fun Q => by
      dsimp only [w]
      have h1 := Int.natAbs_add_le (w₁ Q - w₂ Q) (w₃ Q)
      have h2 : (w₁ Q - w₂ Q).natAbs ≤ (w₁ Q).natAbs + (w₂ Q).natAbs := by
        simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le (w₁ Q) (-w₂ Q)
      omega
    calc ∑ Q ∈ V_pad.powersetCard q, (w Q).natAbs
        ≤ ∑ Q ∈ V_pad.powersetCard q, ((w₁ Q).natAbs + (w₂ Q).natAbs + (w₃ Q).natAbs) :=
          Finset.sum_le_sum fun Q _ => htri Q
      _ = (∑ Q ∈ V_pad.powersetCard q, (w₁ Q).natAbs) +
          (∑ Q ∈ V_pad.powersetCard q, (w₂ Q).natAbs) +
          (∑ Q ∈ V_pad.powersetCard q, (w₃ Q).natAbs) := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ E_L.card + 6 * q * q * E_L.card + K_anc * (3 * q ^ 4) * E_L.card :=
          Nat.add_le_add (Nat.add_le_add hw₁_L1 hw₂_L1) hw₃_L1
      _ = (1 + 6 * q * q + K_anc * (3 * q ^ 4)) * E_L.card := by ring

set_option maxHeartbeats 1200000 in
/-- **Flagship Theorem (`RANDOM.md` §1, Linear-Order `O_q((m + 1) / ε)` `K_q`-Absorber):**
For every `q ≥ 3`, there exists a constant `C_q` depending ONLY on `q` such that for every
precision parameter `k ≥ 1` (density `q + 1/k`) and every `K_q`-divisible `m`-edge simple graph
`(E_L, V_L)` on `ℕ`, there exists a `K_q`-absorber `(E_A, B₁, B₂)` with:
1. `IsKqAbsorber q E_L E_A V_L B₁ B₂`,
2. `HasRooted2Density E_A V_L (q * k + 1) k`, and
3. **Linear non-root vertex count** `(vertsOf E_A \ V_L).card ≤ C_q * (E_L.card + 1) * k`
   (simultaneously linear in `m = E_L.card` AND linear in `k ≈ 1 / ε`, eliminating the
   exponential `(q - 2)^{1/ε}` tree blowup of `StarTransformer.lean`)! -/
theorem exists_linear_dense_kq_absorber {q : ℕ} (hq : 3 ≤ q) :
    ∃ C_q : ℕ, ∀ {k : ℕ} (_hk : 1 ≤ k) {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ},
      IsSimpleEdgeSet E_L → vertsOf E_L ⊆ V_L →
      (q.choose 2 ∣ E_L.card) → (∀ v ∈ V_L, (q - 1) ∣ degOf E_L v) →
      ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
        IsKqAbsorber q E_L E_A V_L B₁ B₂ ∧
        HasRooted2Density E_A V_L (q * k + 1) k ∧
        (vertsOf E_A \ V_L).card ≤ C_q * (E_L.card + 1) * k := by
  classical
  obtain ⟨C_int, hInt⟩ := exists_linear_integral_kq_decomp hq
  obtain ⟨C_v, C_b, hInit⟩ := exists_initial_kq_absorber_from_decomp hq
  obtain ⟨C_ac, hAC⟩ := exists_linear_anticlique_absorber_all_q hq
  let C_0 : ℕ := (q + 2) + C_v * C_int + (q * q * C_b * C_int + 1) * q
  let C_q : ℕ := C_0 + C_b * C_int * C_ac
  refine ⟨C_q, fun {k} hk {E_L V_L} hSimple hSub hEdgeDiv hDegDiv => ?_⟩
  -- Step 1: Linear-norm integral decomposition + linear initial `K_q`-absorber!
  obtain ⟨V_pad, w, hVLsub, hVpad_diff, hw, hW_le⟩ := hInt hSimple hSub hEdgeDiv hDegDiv
  obtain ⟨E_A0, B₁₀, B₂₀, hAbs0, hVA0_le, hB0_le⟩ := hInit hSimple hSub hVLsub hw
  set W : ℕ := ∑ Q ∈ V_pad.powersetCard q, (w Q).natAbs
  have hVA0_VL : (vertsOf E_A0 \ V_L).card ≤ (q + 2) + C_v * C_int * E_L.card := by
    have hsub : vertsOf E_A0 \ V_L ⊆ (V_pad \ V_L) ∪ (vertsOf E_A0 \ V_pad) := fun x hx => by
      rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxnotL⟩
      by_cases hxP : x ∈ V_pad
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxP, hxnotL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxA, hxP⟩)
    calc (vertsOf E_A0 \ V_L).card
        ≤ (V_pad \ V_L).card + (vertsOf E_A0 \ V_pad).card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ (q + 2) + C_v * W := Nat.add_le_add (by rw [hVpad_diff]) hVA0_le
      _ ≤ (q + 2) + C_v * (C_int * E_L.card) := Nat.add_le_add_left (Nat.mul_le_mul_left C_v hW_le) _
      _ = (q + 2) + C_v * C_int * E_L.card := by ring
  have hB0_sum : B₁₀.card + B₂₀.card ≤ C_b * C_int * E_L.card :=
    hB0_le.trans ((Nat.mul_le_mul_left C_b hW_le).trans (by ring_nf; rfl))
  have hEA0_card : E_A0.card ≤ q * q * C_b * C_int * E_L.card := by
    have hch2 : q.choose 2 ≤ q * q := by
      rw [Nat.choose_two_right]; exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left q (Nat.sub_le q 1))
    rw [← hAbs0.2.2.2.2.2.1.2.1]
    calc (B₁₀.biUnion cliqueEdges).card
        ≤ ∑ Q ∈ B₁₀, (cliqueEdges Q).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ B₁₀, (q * q) := Finset.sum_le_sum fun Q hQ => by
          rw [card_cliqueEdges, hAbs0.2.2.2.2.2.1.1 Q hQ]; exact hch2
      _ = B₁₀.card * (q * q) := by simp
      _ ≤ (C_b * C_int * E_L.card) * (q * q) := Nat.mul_le_mul_right _ (by omega)
      _ = q * q * C_b * C_int * E_L.card := by ring
  -- Step 2: Apply `∇_q` to `E_A0 ∪ E_L` on `V₀ = V_L ∪ vertsOf E_A0`!
  let V₀ : Finset ℕ := V_L ∪ vertsOf E_A0
  have hSim_all0 : IsSimpleEdgeSet (E_A0 ∪ E_L) := fun f hf => by
    rcases Finset.mem_union.mp hf with h | h; exact hAbs0.2.1 f h; exact hSimple f h
  have hVerts_all0 : vertsOf (E_A0 ∪ E_L) ⊆ V₀ := by
    rw [vertsOf_union]
    exact Finset.union_subset Finset.subset_union_right (hSub.trans Finset.subset_union_left)
  obtain ⟨E_N, Wf, hSimN, hW_spec, hW_disj, hEN_eq, hVN, hN_noV0, hDisj_N_0, _, hDensN_V0⟩ :=
    exists_nabla_nat hq (E_A0 ∪ E_L) V₀ V₀ hSim_all0 hVerts_all0 Subset.rfl
  have hDensN_VL : HasRooted2Density E_N V_L (q * k + 1) k :=
    hasRooted2Density_mono_rate Nat.one_pos (by nlinarith)
      (hasRooted2Density_anti_root Finset.subset_union_left hDensN_V0)
  have hVS1_in_EN : ∀ Q : Finset ℕ, Q.card = q → cliqueEdges Q ⊆ E_A0 ∪ E_L →
      Q ∪ (cliqueEdges Q).biUnion Wf ⊆ V_L ∪ vertsOf E_N := by
    intro Q hQc hclSub x hx
    refine Finset.mem_union_right _ ?_
    rcases Finset.mem_union.mp hx with hxQ | hxW
    · obtain ⟨y, hyQ, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) x
      have he : ({x, y} : Finset ℕ) ∈ cliqueEdges Q := pair_mem_cliqueEdges_iff.mpr ⟨hxQ, hyQ, hxy.symm⟩
      have he0 : ({x, y} : Finset ℕ) ∈ E_A0 ∪ E_L := hclSub he
      obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by rw [(hW_spec _ he0).1]; omega : 0 < (Wf {x, y}).card)
      have hxV0 : x ∈ V₀ := hVerts_all0 (mem_vertsOf_iff.mpr ⟨{x, y}, he0, by simp⟩)
      have hxw : x ≠ w0 := fun h => Finset.disjoint_left.mp (hW_spec _ he0).2 hw0 (h ▸ hxV0)
      have hf_in : ({x, w0} : Finset ℕ) ∈ E_N := by
        rw [hEN_eq]
        refine Finset.mem_biUnion.mpr ⟨{x, y}, he0, Finset.mem_erase.mpr ⟨?_, pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_union_left _ (by simp), Finset.mem_union_right _ hw0, hxw⟩⟩⟩
        intro hfeq
        exact Finset.disjoint_left.mp (hW_spec _ he0).2 hw0 (hVerts_all0 (mem_vertsOf_iff.mpr ⟨{x, y}, he0, hfeq ▸ by simp⟩))
      exact mem_vertsOf_iff.mpr ⟨{x, w0}, hf_in, by simp⟩
    · rcases Finset.mem_biUnion.mp hxW with ⟨e, heQ, hxWe⟩
      have he0 : e ∈ E_A0 ∪ E_L := hclSub heQ
      obtain ⟨u, _, _, heq⟩ := edge_eq_pair (hSim_all0 e he0)
      have huV0 : u ∈ V₀ := hVerts_all0 (mem_vertsOf_iff.mpr ⟨e, he0, heq ▸ by simp⟩)
      have hux : u ≠ x := fun h => Finset.disjoint_left.mp (hW_spec e he0).2 hxWe (h ▸ huV0)
      have hf_in : ({u, x} : Finset ℕ) ∈ E_N := by
        rw [hEN_eq]
        refine Finset.mem_biUnion.mpr ⟨e, he0, Finset.mem_erase.mpr ⟨?_, pair_mem_cliqueEdges_iff.mpr
          ⟨Finset.mem_union_left _ (heq ▸ by simp), Finset.mem_union_right _ hxWe, hux⟩⟩⟩
        intro hfeq
        exact Finset.disjoint_left.mp (hW_spec e he0).2 hxWe (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e, he0, hfeq ▸ by simp⟩))
      exact mem_vertsOf_iff.mpr ⟨{u, x}, hf_in, by simp⟩
  have hQ_sub_V0 : ∀ Q : Finset ℕ, Q.card = q → cliqueEdges Q ⊆ E_A0 ∪ E_L → Q ⊆ V₀ := fun Q hQc hclSub x hx => by
    obtain ⟨y, hyQ, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) x
    exact hVerts_all0 (mem_vertsOf_iff.mpr ⟨{x, y}, hclSub (pair_mem_cliqueEdges_iff.mpr ⟨hx, hyQ, hxy.symm⟩), by simp⟩)
  -- Step 3 & 4: Attach linear anti-clique absorbers over `B₁₀` and `B₂₀`!
  have hB10_biU : B₁₀.biUnion cliqueEdges = E_A0 := hAbs0.2.2.2.2.2.1.2.1
  have hB20_biU : B₂₀.biUnion cliqueEdges = E_A0 ∪ E_L := hAbs0.2.2.2.2.2.2.2.1
  have hB10_sub : B₁₀.biUnion cliqueEdges ⊆ E_A0 ∪ E_L := hB10_biU ▸ Finset.subset_union_left
  let used₁ : Finset ℕ := V₀ ∪ vertsOf E_N
  obtain ⟨E_1, B1_off, B1_on, hSim1, _, hNoUsed1, hDisj1_N, _, hDec1_off, hDec1_on, hDens_N1, hCard1⟩ :=
    attach_linear_anticlique_absorbers hq hk (fun Q₀ W₁ used => hAC hk Q₀ W₁ used) B₁₀ V₀ Wf E_N V_L used₁ hSimN hDensN_VL
      (fun Q hQ => ⟨hAbs0.2.2.2.2.2.1.1 Q hQ,
        hQ_sub_V0 Q (hAbs0.2.2.2.2.2.1.1 Q hQ) ((Finset.subset_biUnion_of_mem cliqueEdges hQ).trans hB10_sub)⟩)
      hAbs0.2.2.2.2.2.1.2.2
      (fun e he => hW_spec e (hB10_sub he))
      (fun e₁ h1 e₂ h2 => hW_disj e₁ (hB10_sub h1) e₂ (hB10_sub h2))
      (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right)
      (fun Q hQ => hVS1_in_EN Q (hAbs0.2.2.2.2.2.1.1 Q hQ)
        ((Finset.subset_biUnion_of_mem cliqueEdges hQ).trans hB10_sub))
  let used₂ : Finset ℕ := used₁ ∪ vertsOf E_1
  have hSim_N1 : IsSimpleEdgeSet (E_N ∪ E_1) := fun f hf => by
    rcases Finset.mem_union.mp hf with h | h; exact hSimN f h; exact hSim1 f h
  obtain ⟨E_2, B2_off, B2_on, hSim2, _, hNoUsed2, hDisj2_N1, _, hDec2_off, hDec2_on, hDens_all, hCard2⟩ :=
    attach_linear_anticlique_absorbers hq hk (fun Q₀ W₁ used => hAC hk Q₀ W₁ used) B₂₀ V₀ Wf (E_N ∪ E_1) V_L used₂ hSim_N1 hDens_N1
      (fun Q hQ => ⟨hAbs0.2.2.2.2.2.2.1 Q hQ,
        hQ_sub_V0 Q (hAbs0.2.2.2.2.2.2.1 Q hQ) (hB20_biU ▸ Finset.subset_biUnion_of_mem cliqueEdges hQ)⟩)
      hAbs0.2.2.2.2.2.2.2.2
      (fun e he => hW_spec e (hB20_biU ▸ he))
      (fun e₁ h1 e₂ h2 => hW_disj e₁ (hB20_biU ▸ h1) e₂ (hB20_biU ▸ h2))
      (by rw [vertsOf_union]; exact Finset.union_subset
            (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
            (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right))
      (fun Q hQ => by
        rw [vertsOf_union, ← Finset.union_assoc]
        exact (hVS1_in_EN Q (hAbs0.2.2.2.2.2.2.1 Q hQ)
          (hB20_biU ▸ Finset.subset_biUnion_of_mem cliqueEdges hQ)).trans Finset.subset_union_left)
  -- Assemble `E_A := (E_N ∪ E_1) ∪ E_2`!
  let E_A := (E_N ∪ E_1) ∪ E_2
  have hEA_sim : IsSimpleEdgeSet E_A := fun f hf => by
    rcases Finset.mem_union.mp hf with h | h; exact hSim_N1 f h; exact hSim2 f h
  have hEA_noV0 : ∀ f ∈ E_A, ¬ (f ⊆ V₀) := fun f hf hsub => by
    rcases Finset.mem_union.mp hf with hN1 | h2
    · rcases Finset.mem_union.mp hN1 with hN | h1
      · exact hN_noV0 f hN hsub
      · exact hNoUsed1 f h1 (hsub.trans Finset.subset_union_left)
    · exact hNoUsed2 f h2 (hsub.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hEA_ind : ∀ f ∈ E_A, ¬ (f ⊆ V_L) := fun f hf hsub => hEA_noV0 f hf (hsub.trans Finset.subset_union_left)
  have hEA_disj_L : Disjoint E_L E_A := by
    rw [Finset.disjoint_right]; intro f hfA hfL
    exact hEA_ind f hfA fun x hx => hSub (mem_vertsOf_iff.mpr ⟨f, hfL, hx⟩)
  have hB₁_decomp : IsKqDecomp q E_A (B2_on ∪ B1_off) := by
    have hNab2_eq : (B₂₀.biUnion cliqueEdges).biUnion (fun e => (cliqueEdges (e ∪ Wf e)).erase e) = E_N := by
      rw [hB20_biU, ← hEN_eq]
    rw [hNab2_eq] at hDec2_on
    have hEq : E_A = (E_2 ∪ E_N) ∪ E_1 := by dsimp only [E_A]; ext f; simp only [Finset.mem_union]; tauto
    rw [hEq]
    refine isKqDecomp_union hDec2_on hDec1_off ?_
    rw [Finset.disjoint_union_left]
    exact ⟨Disjoint.mono_right Finset.subset_union_right hDisj2_N1, hDisj1_N.symm⟩
  let E_N_A0 := E_A0.biUnion (fun e => (cliqueEdges (e ∪ Wf e)).erase e)
  let E_N_L := E_L.biUnion (fun e => (cliqueEdges (e ∪ Wf e)).erase e)
  have hEN_split : E_N = E_N_A0 ∪ E_N_L := by rw [hEN_eq, Finset.union_biUnion]
  have hDec_NL : IsKqDecomp q (E_N_L ∪ E_L) (E_L.image (fun e => e ∪ Wf e)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_image.mp hQ with ⟨e, he, rfl⟩
      have he0 : e ∈ E_A0 ∪ E_L := Finset.mem_union_right _ he
      have hd : Disjoint e (Wf e) := by
        rw [Finset.disjoint_right]; intro w0 hw0 hwe
        exact Finset.disjoint_left.mp (hW_spec e he0).2 hw0 (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e, he0, hwe⟩))
      rw [Finset.card_union_of_disjoint hd, hSimple e he, (hW_spec e he0).1]; omega
    · ext f
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_union, E_N_L, Finset.mem_erase]
      constructor
      · rintro ⟨Q, ⟨e, he, rfl⟩, hfQ⟩
        by_cases hfe : f = e
        · exact Or.inr (hfe ▸ he)
        · exact Or.inl ⟨e, he, hfe, hfQ⟩
      · rintro (⟨e, he, _, hfQ⟩ | hfL)
        · exact ⟨e ∪ Wf e, ⟨e, he, rfl⟩, hfQ⟩
        · exact ⟨f ∪ Wf f, ⟨f, hfL, rfl⟩, mem_cliqueEdges_iff.mpr ⟨Finset.subset_union_left, hSimple f hfL⟩⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ hne
      rcases Finset.mem_image.mp hQ₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hQ₂ with ⟨e₂, he₂, rfl⟩
      have hne_e : e₁ ≠ e₂ := fun h => hne (h ▸ rfl)
      have h10 : e₁ ∈ E_A0 ∪ E_L := Finset.mem_union_right _ he₁
      have h20 : e₂ ∈ E_A0 ∪ E_L := Finset.mem_union_right _ he₂
      rw [Finset.disjoint_left]; intro f hf1 hf2
      have hsub : f ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hf1).1 hx) with a | a <;>
        rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hf2).1 hx) with b | b
        · exact Finset.mem_inter.mpr ⟨a, b⟩
        · exact absurd (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e₁, h10, a⟩)) (Finset.disjoint_left.mp (hW_spec e₂ h20).2 b)
        · exact absurd (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e₂, h20, b⟩)) (Finset.disjoint_left.mp (hW_spec e₁ h10).2 a)
        · exact absurd b (Finset.disjoint_left.mp (hW_disj e₁ h10 e₂ h20 hne_e) a)
      have hle := Finset.card_le_card hsub; rw [(mem_cliqueEdges_iff.mp hf1).2] at hle
      have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hSimple e₁ he₁]; exact hle)
      have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hSimple e₂ he₂]; exact hle)
      exact hne_e (h1.symm.trans h2)
  have hDisj_NA0_NL : Disjoint E_N_A0 E_N_L := by
    rw [Finset.disjoint_left]; intro f h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨e₁, he₁, hf1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨e₂, he₂, hf2⟩
    have hne_e : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hAbs0.2.2.2.2.1 (h ▸ he₂) he₁
    have h10 : e₁ ∈ E_A0 ∪ E_L := Finset.mem_union_left _ he₁
    have h20 : e₂ ∈ E_A0 ∪ E_L := Finset.mem_union_right _ he₂
    rcases Finset.mem_erase.mp hf1 with ⟨_, hcl1⟩
    rcases Finset.mem_erase.mp hf2 with ⟨_, hcl2⟩
    have hsub : f ⊆ e₁ ∩ e₂ := fun x hx => by
      rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl1).1 hx) with a | a <;>
      rcases Finset.mem_union.mp ((mem_cliqueEdges_iff.mp hcl2).1 hx) with b | b
      · exact Finset.mem_inter.mpr ⟨a, b⟩
      · exact absurd (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e₁, h10, a⟩)) (Finset.disjoint_left.mp (hW_spec e₂ h20).2 b)
      · exact absurd (hVerts_all0 (mem_vertsOf_iff.mpr ⟨e₂, h20, b⟩)) (Finset.disjoint_left.mp (hW_spec e₁ h10).2 a)
      · exact absurd b (Finset.disjoint_left.mp (hW_disj e₁ h10 e₂ h20 hne_e) a)
    have hle := Finset.card_le_card hsub; rw [(mem_cliqueEdges_iff.mp hcl1).2] at hle
    have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hAbs0.2.1 e₁ he₁]; exact hle)
    have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hSimple e₂ he₂]; exact hle)
    exact hne_e (h1.symm.trans h2)
  have hB₂_decomp : IsKqDecomp q (E_A ∪ E_L) ((E_L.image (fun e => e ∪ Wf e) ∪ B1_on) ∪ B2_off) := by
    rw [hB10_biU] at hDec1_on
    have hEq : E_A ∪ E_L = ((E_N_L ∪ E_L) ∪ (E_1 ∪ E_N_A0)) ∪ E_2 := by
      dsimp only [E_A]; rw [hEN_split]; ext f; simp only [Finset.mem_union]; tauto
    rw [hEq]
    have hd1 : Disjoint (E_N_L ∪ E_L) (E_1 ∪ E_N_A0) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨(Disjoint.mono_right (by rw [hEN_split]; exact Finset.subset_union_right) hDisj1_N).symm,
        hDisj_NA0_NL.symm⟩, ⟨?_, ?_⟩⟩
      · exact Disjoint.mono_right (Finset.subset_union_right.trans Finset.subset_union_left) hEA_disj_L
      · exact Disjoint.mono_right (by rw [hEN_split]; exact Finset.subset_union_left)
          (Disjoint.mono_left Finset.subset_union_right hDisj_N_0.symm)
    have hd2 : Disjoint ((E_N_L ∪ E_L) ∪ (E_1 ∪ E_N_A0)) E_2 := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨Disjoint.mono_left ((by rw [hEN_split]; exact Finset.subset_union_right : E_N_L ⊆ E_N).trans
          Finset.subset_union_left) hDisj2_N1.symm,
        Disjoint.mono_right Finset.subset_union_right hEA_disj_L⟩,
        ⟨Disjoint.mono_left Finset.subset_union_right hDisj2_N1.symm,
         Disjoint.mono_left ((by rw [hEN_split]; exact Finset.subset_union_left : E_N_A0 ⊆ E_N).trans
          Finset.subset_union_left) hDisj2_N1.symm⟩⟩
    exact isKqDecomp_union (isKqDecomp_union hDec_NL hDec1_on hd1) hDec2_off hd2
  -- Step 5: Exact linear non-root vertex count `(vertsOf E_A \ V_L).card ≤ C_q * (E_L.card + 1) * k`!
  have hEN_VL : (vertsOf E_N \ V_L).card ≤ C_0 * (E_L.card + 1) := by
    have hsubN : vertsOf E_N \ V_L ⊆ (vertsOf E_A0 \ V_L) ∪ ((E_A0 ∪ E_L).biUnion Wf) := fun x hx => by
      rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxnotL⟩
      rcases Finset.mem_union.mp (hVN hxN) with hxV0 | hxW
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hxV0).resolve_left hxnotL, hxnotL⟩)
      · exact Finset.mem_union_right _ hxW
    have hWbi : ((E_A0 ∪ E_L).biUnion Wf).card ≤ (E_A0.card + E_L.card) * q := by
      calc ((E_A0 ∪ E_L).biUnion Wf).card
          ≤ ∑ e ∈ E_A0 ∪ E_L, (Wf e).card := Finset.card_biUnion_le
        _ = (E_A0 ∪ E_L).card * (q - 2) := by
            rw [Finset.sum_congr rfl fun e he => (hW_spec e he).1]; simp
        _ ≤ (E_A0.card + E_L.card) * q := Nat.mul_le_mul (Finset.card_union_le _ _) (Nat.sub_le q 2)
    have hsum_e : (E_A0.card + E_L.card) * q ≤ (q * q * C_b * C_int + 1) * q * E_L.card := by
      have : E_A0.card + E_L.card ≤ (q * q * C_b * C_int + 1) * E_L.card := by
        have := hEA0_card; nlinarith
      calc (E_A0.card + E_L.card) * q ≤ (q * q * C_b * C_int + 1) * E_L.card * q := Nat.mul_le_mul_right q this
        _ = (q * q * C_b * C_int + 1) * q * E_L.card := by ring
    calc (vertsOf E_N \ V_L).card
        ≤ (vertsOf E_A0 \ V_L).card + ((E_A0 ∪ E_L).biUnion Wf).card :=
          (Finset.card_le_card hsubN).trans (Finset.card_union_le _ _)
      _ ≤ ((q + 2) + C_v * C_int * E_L.card) + (q * q * C_b * C_int + 1) * q * E_L.card :=
          Nat.add_le_add hVA0_VL hWbi |>.trans (Nat.add_le_add_left hsum_e _)
      _ ≤ C_0 * (E_L.card + 1) := by
          have h := Nat.le_add_right
            (((q + 2) + C_v * C_int * E_L.card) + (q * q * C_b * C_int + 1) * q * E_L.card)
            ((q + 2) * E_L.card + C_v * C_int + (q * q * C_b * C_int + 1) * q)
          exact h.trans_eq (by dsimp only [C_0]; ring)
  have hEA_card : (vertsOf E_A \ V_L).card ≤ C_q * (E_L.card + 1) * k := by
    have hsubA : vertsOf E_A \ V_L ⊆
        (vertsOf E_N \ V_L) ∪ (vertsOf E_1 \ (V_L ∪ vertsOf E_N)) ∪ (vertsOf E_2 \ (V_L ∪ vertsOf (E_N ∪ E_1))) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxnotL⟩
      dsimp only [E_A] at hxA
      rw [vertsOf_union, vertsOf_union] at hxA
      by_cases hxN : x ∈ vertsOf E_N
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxN, hxnotL⟩))
      · by_cases hx1 : x ∈ vertsOf E_1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hx1, fun h => (Finset.mem_union.mp h).elim hxnotL hxN⟩))
        · have hx2 : x ∈ vertsOf E_2 := ((Finset.mem_union.mp hxA).resolve_left
            (fun h => (Finset.mem_union.mp h).elim hxN hx1))
          exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx2, fun h => by
            rcases Finset.mem_union.mp h with hL | hN1
            · exact hxnotL hL
            · rw [vertsOf_union] at hN1; exact (Finset.mem_union.mp hN1).elim hxN hx1⟩)
    have h1 : (vertsOf E_A \ V_L).card ≤
        (vertsOf E_N \ V_L).card + (vertsOf E_1 \ (V_L ∪ vertsOf E_N)).card +
        (vertsOf E_2 \ (V_L ∪ vertsOf (E_N ∪ E_1))).card :=
      (Finset.card_le_card hsubA).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 : B₁₀.card * (C_ac * k) + B₂₀.card * (C_ac * k) ≤ C_b * C_int * C_ac * (E_L.card + 1) * k := by
      calc B₁₀.card * (C_ac * k) + B₂₀.card * (C_ac * k)
          = (B₁₀.card + B₂₀.card) * (C_ac * k) := (add_mul _ _ _).symm
        _ ≤ (C_b * C_int * E_L.card) * (C_ac * k) := Nat.mul_le_mul_right _ hB0_sum
        _ = C_b * C_int * C_ac * E_L.card * k := by ring
        _ ≤ C_b * C_int * C_ac * (E_L.card + 1) * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have h3 : C_0 * (E_L.card + 1) ≤ C_0 * (E_L.card + 1) * k := Nat.le_mul_of_pos_right _ (by omega)
    calc (vertsOf E_A \ V_L).card
        ≤ C_0 * (E_L.card + 1) + B₁₀.card * (C_ac * k) + B₂₀.card * (C_ac * k) := by omega
      _ ≤ C_0 * (E_L.card + 1) * k + C_b * C_int * C_ac * (E_L.card + 1) * k := by omega
      _ = C_q * (E_L.card + 1) * k := by dsimp only [C_q]; ring
  exact ⟨E_A, B2_on ∪ B1_off, (E_L.image (fun e => e ∪ Wf e) ∪ B1_on) ∪ B2_off,
    ⟨hSimple, hEA_sim, hSub, hEA_ind, hEA_disj_L, hB₁_decomp, hB₂_decomp⟩, hDens_all, hEA_card⟩

end LinearIntegralAndMain

end DKPAbsorberBarrier.LinearStripAbsorber

end
