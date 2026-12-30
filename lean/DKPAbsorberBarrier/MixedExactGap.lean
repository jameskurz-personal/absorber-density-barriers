module

public import DKPAbsorberBarrier.DAbsAllQ
public import DKPAbsorberBarrier.MixedTradeWitnesses

/-!
# Exact Mixed-Trade Gap `2e - 2qv ≥ q(q - 7)` and Extremal Purity for All `q ≥ 4`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Establishes the exact universal mixed-trade gap across EVERY clique size `q ≥ 4`:
1. **Large Cliques (`q ≥ 9`, `closed_kq_trade_mixed_exact_ge_nine`):**
   Using the reciprocal-credit discharging function `g = 1 - 2 / max(1, h) + u / 2` (and the exact
   concave identity `(q - 2 - j)(q - 7 + j) ≥ 0` at `b = 1`), proves
   `2 * q * |V(E)| + q^2 ≤ 2 * |E| + 7 * q` whenever `b > 0` and `q ≥ 9`.
2. **Small Cliques (`q = 4, 5`, `tight_every_block_has_twin` & `closed_kq_trade_mixed_exact_q4_q5`):**
   Closes the `q = 4, 5` purity gap via the 3-step tight-merge induction on multiset signed families
   (equality analysis in twin merges, two-symbol separation from two-block parts, and the four-case
   lift table), proving that every tight minimal closed family (`4|V| = (q-1)|F| + 8`) is squarefree
   and pure (every block has an opposite twin). Parity (at `q = 4`) and divisibility by `5` (at `q = 5`)
   then force `4|V| ≤ |E| + 6` and `5|V| ≤ |E| + 5` for every mixed trade.
3. **Unified All-`q ≥ 4` Theorem (`closed_kq_trade_mixed_exact_all_q`):**
   Combining `q = 4, 5` with the `q = 6, 7, 8` bounds and the `q ≥ 9` bound yields
   `b > 0 → 2 * q * |V(E)| + q * q ≤ 2 * |E| + 7 * q` for ALL `q ≥ 4`, purity of every equality case
   of `q * |V(E)| = |E| + 2 * q` (`closed_kq_trade_pure_of_eq_sharp_all_q`), and exact sharpness for
   every `q ≥ 4` (`mixed_trade_exact_gap_sharp_all_q`).
-/

@[expose] public section

open Finset

/-! ### Part 1: Exact Mixed-Trade Gap for All `q ≥ 9` via Reciprocal Credits -/

namespace DKPAbsorberBarrier.TradeTrailsAndRank.TradeData

section ExactMixedLarge

variable {V : Type*} [DecidableEq V]
variable {q : ℕ} {E T₁ T₂ : Finset (Finset V)} (td : TradeData q E T₁ T₂)

set_option maxHeartbeats 800000 in
/-- Exact residual discharging inequality for all `q ≥ 9` (`b > 0`):
`4 * |X| + 2 * (q - 7) ≤ 2 * (d * b + P) + |Bstar1| + |Bstar2|`. -/
theorem residual_discharging_exact_ge_nine (hq9 : 9 ≤ q) (hb : 0 < td.b) :
    4 * td.X.card + 2 * (q - 7) ≤ 2 * (td.d * td.b + td.P) + td.Bstar1.card + td.Bstar2.card := by
  classical
  have hd_eq : td.d = q - 1 := rfl
  by_cases hb1 : td.b = 1
  · -- Case `b = 1`: exact concave identity `(q - 2 - j)(q - 7 + j) ≥ 0`.
    have hR1c : td.R₁.card = 1 := hb1
    have hR2c : td.R₂.card = 1 := td.card_R₂_eq_b.trans hb1
    obtain ⟨A, hR1eq⟩ := Finset.card_eq_one.mp hR1c
    obtain ⟨B, hR2eq⟩ := Finset.card_eq_one.mp hR2c
    have hAR1 : A ∈ td.R₁ := by rw [hR1eq]; simp
    have hBR2 : B ∈ td.R₂ := by rw [hR2eq]; simp
    have hAc : A.card = q := td.sideBlocks_card_q (side := true) hAR1
    have hBc : B.card = q := td.sideBlocks_card_q (side := false) hBR2
    have hj_le : (A ∩ B).card ≤ q - 2 := td.residual_inter_le (side := true) hAR1 hBR2
    have hXeq : td.X = A ∪ B := by
      unfold TradeData.X
      rw [hR1eq, hR2eq]
      ext x; simp
    have hXcard : td.X.card + (A ∩ B).card = 2 * q := by
      rw [hXeq, Finset.card_union_add_card_inter, hAc, hBc]; omega
    -- `Epos = cliqueEdges A`, `Eneg = cliqueEdges B`, `Eend = cliqueEdges A \ cliqueEdges B`
    have hEpos : td.Epos = cliqueEdges A := by unfold TradeData.Epos; rw [hR1eq]; simp
    have hEneg : td.Eneg = cliqueEdges B := by unfold TradeData.Eneg; rw [hR2eq]; simp
    have hInterEdges : cliqueEdges A ∩ cliqueEdges B = cliqueEdges (A ∩ B) := by
      ext e; simp only [Finset.mem_inter, mem_cliqueEdges_iff, Finset.subset_inter_iff]; tauto
    have hPcard : td.P + (A ∩ B).card.choose 2 = q.choose 2 := by
      rw [← td.card_Eend_eq_P]
      unfold TradeData.Eend
      rw [hEpos, hEneg]
      have hsub : cliqueEdges (A ∩ B) ⊆ cliqueEdges A := by
        intro e he; rw [mem_cliqueEdges_iff] at he ⊢
        exact ⟨he.1.trans Finset.inter_subset_left, he.2⟩
      have hsd : cliqueEdges A \ cliqueEdges B = cliqueEdges A \ cliqueEdges (A ∩ B) := by
        ext e; simp only [Finset.mem_sdiff, ← hInterEdges, Finset.mem_inter]; tauto
      rw [hsd, ← card_cliqueEdges (A ∩ B), Finset.card_sdiff_add_card_eq_card hsub, card_cliqueEdges, hAc]
    -- Every `x ∈ A \ B` is a singleton, and `|A \ B| = q - j ≥ 2`, so `A ∈ Bstar1`; symmetrically `B ∈ Bstar2`.
    have hAB_sub_sing : A \ B ⊆ A ∩ td.singletons := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxNotB⟩
      refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_filter.mpr ⟨td.sideBlocks_sub_X (side := true) hAR1 hxA, ?_⟩⟩
      rw [hR1eq, hR2eq]
      simp [Finset.filter_singleton, hxA, hxNotB]
    have hBA_sub_sing : B \ A ⊆ B ∩ td.singletons := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxNotA⟩
      refine Finset.mem_inter.mpr ⟨hxB, Finset.mem_filter.mpr ⟨td.sideBlocks_sub_X (side := false) hBR2 hxB, ?_⟩⟩
      rw [hR1eq, hR2eq]
      simp [Finset.filter_singleton, hxB, hxNotA]
    have hAB_card : (A \ B).card + (A ∩ B).card = q := by
      rw [Finset.card_sdiff_add_card_inter, hAc]
    have hBA_card : (B \ A).card + (A ∩ B).card = q := by
      rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hBc]
    have hB1 : 1 ≤ td.Bstar1.card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAR1, by
      have := Finset.card_le_card hAB_sub_sing; omega⟩⟩
    have hB2 : 1 ≤ td.Bstar2.card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBR2, by
      have := Finset.card_le_card hBA_sub_sing; omega⟩⟩
    -- Exact arithmetic via `2 * n.choose 2 = n * (n - 1)`
    have hch_q : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    have hch_j : 2 * (A ∩ B).card.choose 2 = (A ∩ B).card * ((A ∩ B).card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (A ∩ B).card).two_dvd
    set j := (A ∩ B).card
    have hZ : ((4 * td.X.card + 2 * (q - 7) : ℕ) : ℤ) ≤
        ((2 * (td.d * td.b + td.P) + td.Bstar1.card + td.Bstar2.card : ℕ) : ℤ) := by
      push_cast
      have h1 : (td.X.card : ℤ) = 2 * (q : ℤ) - (j : ℤ) := by omega
      have h2 : (2 * td.P : ℤ) = (q : ℤ) * ((q : ℤ) - 1) - (j : ℤ) * ((j : ℤ) - 1) := by
        by_cases hj0 : j = 0
        · rw [hj0] at hPcard hch_j ⊢
          have hP2 : 2 * td.P = q * (q - 1) := by omega
          have : (q : ℤ) * ((q : ℤ) - 1) = ((q * (q - 1) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          omega
        · have hj1 : 1 ≤ j := by omega
          have hP2 : 2 * td.P + j * (j - 1) = q * (q - 1) := by omega
          have hqZ : ((q * (q - 1) : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          have hjZ : ((j * (j - 1) : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub hj1, Nat.cast_one]
          omega
      have hfac : ((q : ℤ) - 2 - (j : ℤ)) * ((q : ℤ) - 7 + (j : ℤ)) ≥ 0 := by
        have ha : (0 : ℤ) ≤ (q : ℤ) - 2 - (j : ℤ) := by omega
        have hb' : (0 : ℤ) ≤ (q : ℤ) - 7 + (j : ℤ) := by omega
        exact mul_nonneg ha hb'
      have hdZ : (td.d : ℤ) = (q : ℤ) - 1 := by omega
      have hbZ : (td.b : ℤ) = 1 := by omega
      have hq7Z : ((q - 7 : ℕ) : ℤ) = (q : ℤ) - 7 := by omega
      have hB1Z : (1 : ℤ) ≤ td.Bstar1.card := by exact_mod_cast hB1
      have hB2Z : (1 : ℤ) ≤ td.Bstar2.card := by exact_mod_cast hB2
      nlinarith
    exact_mod_cast hZ
  · -- Case `b ≥ 2`: reciprocal credit discharging without needing `Bstar`.
    have hb2 : 2 ≤ td.b := by omega
    have hb_posQ : (0 : ℚ) < (td.b : ℚ) := by exact_mod_cast (by omega : 0 < td.b)
    let cInit (x : V) (side : Bool) (A : Finset V) : ℚ :=
      1 - 4 / (td.sTot x : ℚ) + (td.uCount x side A : ℚ) / 2
    let cFin (x : V) (side : Bool) (A : Finset V) : ℚ :=
      if td.sTot x = 1 then ((q : ℚ) - 7) / 2
      else 1 - 2 / ((max 1 (td.hCount x side A) : ℕ) : ℚ) + (td.uCount x side A : ℚ) / 2
    -- Helper: swap double sum between `resBlocks` and `X`.
    have hswap : ∀ f : V → Bool → Finset V → ℚ,
        (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, f x p.1 p.2) =
        ∑ x ∈ td.X, ((∑ A ∈ td.R₁.filter (x ∈ ·), f x true A) +
                     (∑ B ∈ td.R₂.filter (x ∈ ·), f x false B)) := by
      intro f
      have hd : Disjoint (td.R₁.image (fun A => (true, A))) (td.R₂.image (fun B => (false, B))) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      rw [resBlocks, Finset.sum_union hd,
        Finset.sum_image (fun _ _ _ _ h => by injection h),
        Finset.sum_image (fun _ _ _ _ h => by injection h), Finset.sum_add_distrib]
      congr 1
      · calc ∑ A ∈ td.R₁, ∑ x ∈ A, f x true A
            = ∑ A ∈ td.R₁, ∑ x ∈ td.X, if x ∈ A then f x true A else 0 :=
              Finset.sum_congr rfl fun A hA => by
                rw [← Finset.sum_filter]
                have hfeq : td.X.filter (· ∈ A) = A := by
                  ext x; simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨td.sideBlocks_sub_X (side := true) hA h, h⟩⟩
                rw [hfeq]
          _ = ∑ x ∈ td.X, ∑ A ∈ td.R₁, if x ∈ A then f x true A else 0 := Finset.sum_comm
          _ = ∑ x ∈ td.X, ∑ A ∈ td.R₁.filter (x ∈ ·), f x true A :=
              Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter]
      · calc ∑ B ∈ td.R₂, ∑ x ∈ B, f x false B
            = ∑ B ∈ td.R₂, ∑ x ∈ td.X, if x ∈ B then f x false B else 0 :=
              Finset.sum_congr rfl fun B hB => by
                rw [← Finset.sum_filter]
                have hfeq : td.X.filter (· ∈ B) = B := by
                  ext x; simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨td.sideBlocks_sub_X (side := false) hB h, h⟩⟩
                rw [hfeq]
          _ = ∑ x ∈ td.X, ∑ B ∈ td.R₂, if x ∈ B then f x false B else 0 := Finset.sum_comm
          _ = ∑ x ∈ td.X, ∑ B ∈ td.R₂.filter (x ∈ ·), f x false B :=
              Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_filter]
    -- Step 1: Total initial credit equals `2qb - 4|X| + 2P`.
    have hinit_val :
        (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) =
        2 * (q : ℚ) * (td.b : ℚ) - 4 * (td.X.card : ℚ) + 2 * (td.P : ℚ) := by
      have h1 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (1 : ℚ)) = 2 * (q : ℚ) * (td.b : ℚ) := by
        have hper : ∀ p ∈ td.resBlocks, (∑ _x ∈ p.2, (1 : ℚ)) = (q : ℚ) := fun p hp => by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast td.sideBlocks_card_q (td.mem_resBlocks_iff.mp hp)
        rw [Finset.sum_congr rfl hper, Finset.sum_const, td.resBlocks_card, nsmul_eq_mul]
        push_cast; ring
      have h2 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (4 / (td.sTot x : ℚ))) = 4 * (td.X.card : ℚ) := by
        rw [hswap (fun x _ _ => 4 / (td.sTot x : ℚ))]
        have hper : ∀ x ∈ td.X,
            ((∑ _A ∈ td.R₁.filter (x ∈ ·), (4 / (td.sTot x : ℚ))) +
             (∑ _B ∈ td.R₂.filter (x ∈ ·), (4 / (td.sTot x : ℚ)))) = 4 := fun x hx => by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hpos : (td.sTot x : ℚ) ≠ 0 := by
            have := td.sTot_pos_of_mem_X hx; exact_mod_cast (by omega : td.sTot x ≠ 0)
          have hadd : ((td.R₁.filter (x ∈ ·)).card : ℚ) + ((td.R₂.filter (x ∈ ·)).card : ℚ) =
              (td.sTot x : ℚ) := by unfold sTot s1 s2; push_cast; rfl
          calc ((td.R₁.filter (x ∈ ·)).card : ℚ) * (4 / (td.sTot x : ℚ)) +
                ((td.R₂.filter (x ∈ ·)).card : ℚ) * (4 / (td.sTot x : ℚ))
              = (((td.R₁.filter (x ∈ ·)).card : ℚ) + ((td.R₂.filter (x ∈ ·)).card : ℚ)) *
                  (4 / (td.sTot x : ℚ)) := by ring
            _ = (td.sTot x : ℚ) * (4 / (td.sTot x : ℚ)) := by rw [hadd]
            _ = 4 := mul_div_cancel₀ 4 hpos
        rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]; ring
      have h3 : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, ((td.uCount x p.1 p.2 : ℚ) / 2)) = 2 * (td.P : ℚ) := by
        have hsum_nat := td.sum_all_uCount_eq_four_P
        have hsum_Q : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (td.uCount x p.1 p.2 : ℚ)) = 4 * (td.P : ℚ) := by
          exact_mod_cast hsum_nat
        calc (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, ((td.uCount x p.1 p.2 : ℚ) / 2))
            = (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (td.uCount x p.1 p.2 : ℚ)) / 2 := by
              simp only [← Finset.sum_div]
          _ = (4 * (td.P : ℚ)) / 2 := by rw [hsum_Q]
          _ = 2 * (td.P : ℚ) := by ring
      have hsplit : (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) =
          (∑ p ∈ td.resBlocks, ∑ _x ∈ p.2, (1 : ℚ)) -
          (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, (4 / (td.sTot x : ℚ))) +
          (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, ((td.uCount x p.1 p.2 : ℚ) / 2)) := by
        simp only [cInit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsplit, h1, h2, h3]
    -- Step 2: At every `x ∈ X`, `∑_{(side,A) at x} cFin ≤ ∑_{(side,A) at x} cInit`.
    have hvertex_le : ∀ x ∈ td.X,
        ((∑ A ∈ td.R₁.filter (x ∈ ·), cFin x true A) +
         (∑ B ∈ td.R₂.filter (x ∈ ·), cFin x false B)) ≤
        ((∑ A ∈ td.R₁.filter (x ∈ ·), cInit x true A) +
         (∑ B ∈ td.R₂.filter (x ∈ ·), cInit x false B)) := by
      intro x hx
      by_cases hs1 : td.sTot x = 1
      · -- At a singleton, `uCount = d = q - 1`, so `cFin = cInit = (q - 7) / 2`.
        have hEq_side : ∀ (side : Bool) (A : Finset V), A ∈ td.sideBlocks side → x ∈ A →
            cFin x side A = cInit x side A := by
          intro side A hA hxA
          have hopp0 : ∀ B ∈ td.oppBlocks side, x ∉ B := by
            intro B hB hxB
            have h1 : 1 ≤ td.s1 x := by
              cases side
              · exact Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hxB⟩⟩
              · exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
            have h2 : 1 ≤ td.s2 x := by
              cases side
              · exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
              · exact Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hxB⟩⟩
            unfold sTot at hs1; omega
          have hu_eq : td.uCount x side A = td.d := by
            have hm := td.matched_deg_eq_sum hA hxA
            have hemp : (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun B hB h => hopp0 B hB h.1
            rw [hemp, Finset.sum_empty] at hm
            have hle := td.uCount_le_d hA hxA; omega
          have hdQ : (td.d : ℚ) = (q : ℚ) - 1 := by
            have : td.d + 1 = q := by omega
            have : (td.d : ℚ) + 1 = (q : ℚ) := by exact_mod_cast this
            linarith
          simp only [cFin, cInit, hs1, ↓reduceIte, Nat.cast_one, div_one, hu_eq, hdQ]
          ring
        have h1 : (∑ A ∈ td.R₁.filter (x ∈ ·), cFin x true A) =
            ∑ A ∈ td.R₁.filter (x ∈ ·), cInit x true A :=
          Finset.sum_congr rfl fun A hA =>
            hEq_side true A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
        have h2 : (∑ B ∈ td.R₂.filter (x ∈ ·), cFin x false B) =
            ∑ B ∈ td.R₂.filter (x ∈ ·), cInit x false B :=
          Finset.sum_congr rfl fun B hB =>
            hEq_side false B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2
        rw [h1, h2]
      · -- `sTot x ≥ 2`: it suffices to show `4 ≤ ∑_{(side,A) at x} 2 / max(1, h)`.
        have hs_ge2 : 2 ≤ td.sTot x := by have := td.sTot_pos_of_mem_X hx; omega
        have hded : (4 : ℚ) ≤
            (∑ A ∈ td.R₁.filter (x ∈ ·), (2 / ((max 1 (td.hCount x true A) : ℕ) : ℚ))) +
            (∑ B ∈ td.R₂.filter (x ∈ ·), (2 / ((max 1 (td.hCount x false B) : ℕ) : ℚ))) := by
          have hh_le_s2 : ∀ A ∈ td.R₁.filter (x ∈ ·), td.hCount x true A ≤ td.s2 x := fun A _ => by
            unfold hCount oppBlocks s2
            exact Finset.card_le_card fun B hB =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2.1⟩
          have hh_le_s1 : ∀ B ∈ td.R₂.filter (x ∈ ·), td.hCount x false B ≤ td.s1 x := fun B _ => by
            unfold hCount oppBlocks s1
            exact Finset.card_le_card fun A hA =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2.1⟩
          by_cases hi0 : td.s1 x = 0
          · have hj2 : 2 ≤ td.s2 x := by unfold sTot at hs_ge2; omega
            have hsumB : (∑ B ∈ td.R₂.filter (x ∈ ·), (2 / ((max 1 (td.hCount x false B) : ℕ) : ℚ))) =
                2 * (td.s2 x : ℚ) := by
              have hper : ∀ B ∈ td.R₂.filter (x ∈ ·),
                  (2 / ((max 1 (td.hCount x false B) : ℕ) : ℚ)) = 2 := fun B hB => by
                have h0 : td.hCount x false B = 0 := by have := hh_le_s1 B hB; omega
                simp [h0]
              rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]; unfold s2; ring
            have hsumA_nn : (0 : ℚ) ≤ ∑ A ∈ td.R₁.filter (x ∈ ·), (2 / ((max 1 (td.hCount x true A) : ℕ) : ℚ)) :=
              Finset.sum_nonneg fun A _ => by positivity
            have hj2Q : (2 : ℚ) ≤ (td.s2 x : ℚ) := by exact_mod_cast hj2
            linarith
          · by_cases hj0 : td.s2 x = 0
            · have hi2 : 2 ≤ td.s1 x := by unfold sTot at hs_ge2; omega
              have hsumA : (∑ A ∈ td.R₁.filter (x ∈ ·), (2 / ((max 1 (td.hCount x true A) : ℕ) : ℚ))) =
                  2 * (td.s1 x : ℚ) := by
                have hper : ∀ A ∈ td.R₁.filter (x ∈ ·),
                    (2 / ((max 1 (td.hCount x true A) : ℕ) : ℚ)) = 2 := fun A hA => by
                  have h0 : td.hCount x true A = 0 := by have := hh_le_s2 A hA; omega
                  simp [h0]
                rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]; unfold s1; ring
              have hsumB_nn : (0 : ℚ) ≤ ∑ B ∈ td.R₂.filter (x ∈ ·), (2 / ((max 1 (td.hCount x false B) : ℕ) : ℚ)) :=
                Finset.sum_nonneg fun B _ => by positivity
              have hi2Q : (2 : ℚ) ≤ (td.s1 x : ℚ) := by exact_mod_cast hi2
              linarith
            · have hi1 : (0 : ℚ) < (td.s1 x : ℚ) := by exact_mod_cast (by omega : 0 < td.s1 x)
              have hj1 : (0 : ℚ) < (td.s2 x : ℚ) := by exact_mod_cast (by omega : 0 < td.s2 x)
              have hA_ge : (td.s1 x : ℚ) * (2 / (td.s2 x : ℚ)) ≤
                  ∑ A ∈ td.R₁.filter (x ∈ ·), (2 / ((max 1 (td.hCount x true A) : ℕ) : ℚ)) := by
                calc (td.s1 x : ℚ) * (2 / (td.s2 x : ℚ))
                    = ∑ _A ∈ td.R₁.filter (x ∈ ·), (2 / (td.s2 x : ℚ)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]; rfl
                  _ ≤ ∑ A ∈ td.R₁.filter (x ∈ ·), (2 / ((max 1 (td.hCount x true A) : ℕ) : ℚ)) :=
                      Finset.sum_le_sum fun A hA => by
                        have hpos : (0 : ℚ) < ((max 1 (td.hCount x true A) : ℕ) : ℚ) := by
                          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
                        have hle : ((max 1 (td.hCount x true A) : ℕ) : ℚ) ≤ (td.s2 x : ℚ) := by
                          have := hh_le_s2 A hA; exact_mod_cast (by omega : max 1 (td.hCount x true A) ≤ td.s2 x)
                        exact div_le_div_of_nonneg_left (by norm_num) hpos hle
              have hB_ge : (td.s2 x : ℚ) * (2 / (td.s1 x : ℚ)) ≤
                  ∑ B ∈ td.R₂.filter (x ∈ ·), (2 / ((max 1 (td.hCount x false B) : ℕ) : ℚ)) := by
                calc (td.s2 x : ℚ) * (2 / (td.s1 x : ℚ))
                    = ∑ _B ∈ td.R₂.filter (x ∈ ·), (2 / (td.s1 x : ℚ)) := by
                      rw [Finset.sum_const, nsmul_eq_mul]; rfl
                  _ ≤ ∑ B ∈ td.R₂.filter (x ∈ ·), (2 / ((max 1 (td.hCount x false B) : ℕ) : ℚ)) :=
                      Finset.sum_le_sum fun B hB => by
                        have hpos : (0 : ℚ) < ((max 1 (td.hCount x false B) : ℕ) : ℚ) := by
                          exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
                        have hle : ((max 1 (td.hCount x false B) : ℕ) : ℚ) ≤ (td.s1 x : ℚ) := by
                          have := hh_le_s1 B hB; exact_mod_cast (by omega : max 1 (td.hCount x false B) ≤ td.s1 x)
                        exact div_le_div_of_nonneg_left (by norm_num) hpos hle
              have hamgm : (4 : ℚ) ≤ (td.s1 x : ℚ) * (2 / (td.s2 x : ℚ)) + (td.s2 x : ℚ) * (2 / (td.s1 x : ℚ)) := by
                have hsq : (0 : ℚ) ≤ ((td.s1 x : ℚ) - (td.s2 x : ℚ)) ^ 2 := sq_nonneg _
                have hne1 : (td.s1 x : ℚ) ≠ 0 := ne_of_gt hi1
                have hne2 : (td.s2 x : ℚ) ≠ 0 := ne_of_gt hj1
                have hid : (td.s1 x : ℚ) * (2 / (td.s2 x : ℚ)) + (td.s2 x : ℚ) * (2 / (td.s1 x : ℚ)) - 4 =
                    2 * ((td.s1 x : ℚ) - (td.s2 x : ℚ)) ^ 2 / ((td.s1 x : ℚ) * (td.s2 x : ℚ)) := by
                  field_simp; ring
                have hnn : (0 : ℚ) ≤ 2 * ((td.s1 x : ℚ) - (td.s2 x : ℚ)) ^ 2 / ((td.s1 x : ℚ) * (td.s2 x : ℚ)) :=
                  div_nonneg (by linarith) (le_of_lt (mul_pos hi1 hj1))
                linarith
              linarith
        -- Now relate `cFin` sum to `cInit` sum via `∑ 4 / sTot x = 4`.
        have h4eq :
            (∑ _A ∈ td.R₁.filter (x ∈ ·), (4 / (td.sTot x : ℚ))) +
            (∑ _B ∈ td.R₂.filter (x ∈ ·), (4 / (td.sTot x : ℚ))) = 4 := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hpos : (td.sTot x : ℚ) ≠ 0 := by exact_mod_cast (by omega : td.sTot x ≠ 0)
          have hadd : ((td.R₁.filter (x ∈ ·)).card : ℚ) + ((td.R₂.filter (x ∈ ·)).card : ℚ) =
              (td.sTot x : ℚ) := by unfold sTot s1 s2; push_cast; rfl
          calc ((td.R₁.filter (x ∈ ·)).card : ℚ) * (4 / (td.sTot x : ℚ)) +
                ((td.R₂.filter (x ∈ ·)).card : ℚ) * (4 / (td.sTot x : ℚ))
              = (((td.R₁.filter (x ∈ ·)).card : ℚ) + ((td.R₂.filter (x ∈ ·)).card : ℚ)) *
                  (4 / (td.sTot x : ℚ)) := by ring
            _ = (td.sTot x : ℚ) * (4 / (td.sTot x : ℚ)) := by rw [hadd]
            _ = 4 := mul_div_cancel₀ 4 hpos
        simp only [cFin, cInit, hs1, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        linarith
    -- Step 3: Nonnegativity `0 ≤ cFin x side A` for every residual incidence.
    have hcFin_nonneg : ∀ (side : Bool) (A : Finset V), A ∈ td.sideBlocks side → ∀ x ∈ A,
        (0 : ℚ) ≤ cFin x side A := by
      intro side A hA x hx
      dsimp only [cFin]
      split_ifs with hs1
      · have : (9 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq9
        linarith
      · have hm := td.matched_deg_eq_sum hA hx
        have hle_sum : td.d - td.uCount x side A ≤ td.hCount x side A * (q - 3) := by
          rw [hm]
          calc ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1)
              ≤ ∑ _B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), (q - 3) :=
                Finset.sum_le_sum fun B hB => by
                  have := td.residual_inter_le hA (Finset.mem_filter.mp hB).1; omega
            _ = td.hCount x side A * (q - 3) := by rw [Finset.sum_const, smul_eq_mul]; rfl
        have hu_le : td.uCount x side A ≤ q - 1 := td.uCount_le_d hA hx
        have hle_sum' : q - 1 - td.uCount x side A ≤ td.hCount x side A * (q - 3) := hle_sum
        by_cases hh0 : td.hCount x side A = 0
        · have hu_eq : td.uCount x side A = q - 1 := by rw [hh0, zero_mul] at hle_sum'; omega
          rw [hh0, hu_eq]
          have : (9 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq9
          have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          have hm1 : ((max 1 0 : ℕ) : ℚ) = 1 := by norm_num
          rw [hm1, div_one, hq1]; linarith
        · by_cases hh1 : td.hCount x side A = 1
          · have hu2 : 2 ≤ td.uCount x side A := by rw [hh1, one_mul] at hle_sum'; omega
            rw [hh1]
            have hu2Q : (2 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu2
            have hm1 : ((max 1 1 : ℕ) : ℚ) = 1 := by norm_num
            rw [hm1, div_one]; linarith
          · have hh2 : 2 ≤ td.hCount x side A := by omega
            have hh2Q : (2 : ℚ) ≤ (td.hCount x side A : ℚ) := by exact_mod_cast hh2
            have hmax : ((max 1 (td.hCount x side A) : ℕ) : ℚ) = (td.hCount x side A : ℚ) := by
              rw [Nat.max_eq_right (by omega : 1 ≤ td.hCount x side A)]
            rw [hmax]
            have hdiv : (2 : ℚ) / (td.hCount x side A : ℚ) ≤ 1 := by
              rw [div_le_one (by linarith)]; exact hh2Q
            have hunn : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
            linarith
    -- Step 4: Every block `(side, A) ∈ resBlocks` collects at least `1 + (q - 7) / b`.
    have hblock_ge : ∀ p ∈ td.resBlocks,
        1 + ((q : ℚ) - 7) / (td.b : ℚ) ≤ ∑ x ∈ p.2, cFin x p.1 p.2 := by
      intro ⟨side, A⟩ hp
      have hA : A ∈ td.sideBlocks side := td.mem_resBlocks_iff.mp hp
      have hAc : A.card = q := td.sideBlocks_card_q hA
      have hopp_ne : (td.oppBlocks side).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hc : (td.oppBlocks side).card = td.b := by
          cases side
          · exact rfl
          · exact td.card_R₂_eq_b
        rw [hemp, Finset.card_empty] at hc; omega
      obtain ⟨B₀, hB₀, hB₀_max⟩ := Finset.exists_max_image (td.oppBlocks side) (fun B => (A ∩ B).card) hopp_ne
      set r := (A ∩ B₀).card
      have hr_le : r ≤ q - 2 := td.residual_inter_le hA hB₀
      have hq9Q : (9 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq9
      by_cases hr3 : r ≤ 3
      · -- Case A: `r ≤ 3`, so `2 * h + u ≥ q - 1` at every `x ∈ A`.
        have h2hu : ∀ x ∈ A, q - 1 ≤ 2 * td.hCount x side A + td.uCount x side A := by
          intro x hx
          have hm := td.matched_deg_eq_sum hA hx
          have hle : td.d - td.uCount x side A ≤ 2 * td.hCount x side A := by
            rw [hm]
            calc ∑ B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), ((A ∩ B).card - 1)
                ≤ ∑ _B ∈ (td.oppBlocks side).filter (fun B => x ∈ B ∧ 2 ≤ (A ∩ B).card), 2 :=
                  Finset.sum_le_sum fun B hB => by
                    have := hB₀_max B (Finset.mem_filter.mp hB).1; omega
              _ = 2 * td.hCount x side A := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
          have hu_le := td.uCount_le_d hA hx; omega
        by_cases hb2eq : td.b = 2
        · -- `b = 2`: `h ≤ 2`, so every `x ∈ A` has `cFin ≥ 1`.
          have hper1 : ∀ x ∈ A, (1 : ℚ) ≤ cFin x side A := by
            intro x hx
            dsimp only [cFin]
            split_ifs with hs1
            · linarith
            · have hh_le_b : td.hCount x side A ≤ td.b := by
                have hc : (td.oppBlocks side).card = td.b := by
                  cases side
                  · exact rfl
                  · exact td.card_R₂_eq_b
                exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hc.le
              have h2 := h2hu x hx
              have hu4 : 4 ≤ td.uCount x side A := by omega
              have hmax1 : (1 : ℚ) ≤ ((max 1 (td.hCount x side A) : ℕ) : ℚ) := by
                exact_mod_cast Nat.le_max_left 1 _
              have hdiv2 : (2 : ℚ) / ((max 1 (td.hCount x side A) : ℕ) : ℚ) ≤ 2 := by
                rw [div_le_iff₀ (by linarith)]; linarith
              have hu4Q : (4 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu4
              linarith
          have hsum : (q : ℚ) ≤ ∑ x ∈ A, cFin x side A := by
            calc (q : ℚ) = ∑ _x ∈ A, (1 : ℚ) := by rw [Finset.sum_const, hAc, nsmul_eq_mul, mul_one]
              _ ≤ ∑ x ∈ A, cFin x side A := Finset.sum_le_sum hper1
          have hbQ : (td.b : ℚ) = 2 := by exact_mod_cast hb2eq
          rw [hbQ]; linarith
        · -- `b ≥ 3`: every `x ∈ A` has `cFin ≥ 1 / 3`.
          have hb3 : 3 ≤ td.b := by omega
          have hper13 : ∀ x ∈ A, (1 / 3 : ℚ) ≤ cFin x side A := by
            intro x hx
            dsimp only [cFin]
            split_ifs with hs1
            · linarith
            · by_cases hh3 : 3 ≤ td.hCount x side A
              · have hmax : ((max 1 (td.hCount x side A) : ℕ) : ℚ) = (td.hCount x side A : ℚ) := by
                  rw [Nat.max_eq_right (by omega : 1 ≤ td.hCount x side A)]
                rw [hmax]
                have hh3Q : (3 : ℚ) ≤ (td.hCount x side A : ℚ) := by exact_mod_cast hh3
                have hdiv : (2 : ℚ) / (td.hCount x side A : ℚ) ≤ 2 / 3 :=
                  div_le_div_of_nonneg_left (by norm_num) (by norm_num) hh3Q
                have hunn : (0 : ℚ) ≤ (td.uCount x side A : ℚ) / 2 := by positivity
                linarith
              · have h2 := h2hu x hx
                have hu4 : 4 ≤ td.uCount x side A := by omega
                have hmax1 : (1 : ℚ) ≤ ((max 1 (td.hCount x side A) : ℕ) : ℚ) := by
                  exact_mod_cast Nat.le_max_left 1 _
                have hdiv2 : (2 : ℚ) / ((max 1 (td.hCount x side A) : ℕ) : ℚ) ≤ 2 := by
                  rw [div_le_iff₀ (by linarith)]; linarith
                have hu4Q : (4 : ℚ) ≤ (td.uCount x side A : ℚ) := by exact_mod_cast hu4
                linarith
          have hsum : (q : ℚ) / 3 ≤ ∑ x ∈ A, cFin x side A := by
            calc (q : ℚ) / 3 = ∑ _x ∈ A, (1 / 3 : ℚ) := by rw [Finset.sum_const, hAc, nsmul_eq_mul]; ring
              _ ≤ ∑ x ∈ A, cFin x side A := Finset.sum_le_sum hper13
          have hb3Q : (3 : ℚ) ≤ (td.b : ℚ) := by exact_mod_cast hb3
          have hdiv_le : ((q : ℚ) - 7) / (td.b : ℚ) ≤ ((q : ℚ) - 7) / 3 :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) hb3Q
          linarith
      · -- Case B: `4 ≤ r ≤ q - 2`. Use only the `n = q - r ≥ 2` points in `S = A \ B₀`.
        have hr4 : 4 ≤ r := by omega
        let S := A \ B₀
        have hScard_add : S.card + r = q := by
          dsimp only [S, r]; rw [Finset.card_sdiff_add_card_inter, hAc]
        set n := S.card
        have hn2 : 2 ≤ n := by omega
        have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
        have hrQ : (4 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr4
        have hnrq : (n : ℚ) + (r : ℚ) = (q : ℚ) := by exact_mod_cast hScard_add
        have hperS : ∀ y ∈ S, (1 + ((q : ℚ) - 7) / (td.b : ℚ)) / (n : ℚ) ≤ cFin y side A := by
          intro y hy
          rcases Finset.mem_sdiff.mp hy with ⟨hyA, hyNotB0⟩
          rw [div_le_iff₀ (by linarith : (0 : ℚ) < (n : ℚ))]
          -- `y ∉ B₀` gives `h + 1 ≤ b` and `r ≤ h + u`.
          have hh_lt_b : td.hCount y side A + 1 ≤ td.b := by
            have hsub : (td.oppBlocks side).filter (fun B => y ∈ B ∧ 2 ≤ (A ∩ B).card) ⊆
                (td.oppBlocks side).erase B₀ := by
              intro B hB
              rcases Finset.mem_filter.mp hB with ⟨hBopp, hyB, _⟩
              exact Finset.mem_erase.mpr ⟨fun heq => hyNotB0 (heq ▸ hyB), hBopp⟩
            have hc : (td.oppBlocks side).card = td.b := by
              cases side
              · exact rfl
              · exact td.card_R₂_eq_b
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hB₀, hc] at hle
            change td.hCount y side A ≤ td.b - 1 at hle; omega
          have hr_le_hu : r ≤ td.hCount y side A + td.uCount y side A :=
            td.inter_le_hCount_add_uCount hA hB₀ hyA hyNotB0
          dsimp only [cFin]
          split_ifs with hs1
          · -- Singleton: `n * (q - 7) / 2 ≥ q - 7 ≥ 1 + (q - 7) / 2 ≥ 1 + (q - 7) / b`.
            have hb2Q : (2 : ℚ) ≤ (td.b : ℚ) := by exact_mod_cast hb2
            have hdiv : ((q : ℚ) - 7) / (td.b : ℚ) ≤ ((q : ℚ) - 7) / 2 :=
              div_le_div_of_nonneg_left (by linarith) (by norm_num) hb2Q
            nlinarith
          · by_cases hh0 : td.hCount y side A = 0
            · -- `h = 0`: `u = q - 1`, `cFin = (q - 3) / 2`.
              have hm := td.matched_deg_eq_sum hA hyA
              have hemp : (td.oppBlocks side).filter (fun B => y ∈ B ∧ 2 ≤ (A ∩ B).card) = ∅ :=
                Finset.card_eq_zero.mp hh0
              rw [hemp, Finset.sum_empty] at hm
              have hu_le := td.uCount_le_d hA hyA
              rw [hd_eq] at hm hu_le
              have hu_eq : td.uCount y side A = q - 1 := by omega
              have hq1Q : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
              rw [hh0, hu_eq]
              have hm1 : ((max 1 0 : ℕ) : ℚ) = 1 := by norm_num
              rw [hm1, div_one, hq1Q]
              have hb2Q : (2 : ℚ) ≤ (td.b : ℚ) := by exact_mod_cast hb2
              have hdiv : ((q : ℚ) - 7) / (td.b : ℚ) ≤ ((q : ℚ) - 7) / 2 :=
                div_le_div_of_nonneg_left (by linarith) (by norm_num) hb2Q
              nlinarith
            · by_cases hh1 : td.hCount y side A = 1
              · -- `h = 1`: `u ≥ r - 1`, so `cFin ≥ (r - 3) / 2`, and `n(r - 3) - (n + r - 5) = (n - 1)(r - 4) + 1 ≥ 1`.
                rw [hh1]
                simp only [max_self, Nat.cast_one, div_one]
                have huQ : (r : ℚ) - 1 ≤ (td.uCount y side A : ℚ) := by
                  have : r - 1 ≤ td.uCount y side A := by omega
                  have h1 : ((r - 1 : ℕ) : ℚ) ≤ (td.uCount y side A : ℚ) := by exact_mod_cast this
                  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h1; exact h1
                have hb2Q : (2 : ℚ) ≤ (td.b : ℚ) := by exact_mod_cast hb2
                have hdiv : ((q : ℚ) - 7) / (td.b : ℚ) ≤ ((q : ℚ) - 7) / 2 :=
                  div_le_div_of_nonneg_left (by linarith) (by norm_num) hb2Q
                nlinarith
              · -- `h ≥ 2`: use `b ≥ h + 1`, split `r ≤ h` vs `h < r`.
                set h := td.hCount y side A
                set u := td.uCount y side A
                have hh2 : 2 ≤ h := by omega
                have hhQ : (2 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh2
                have hmax : ((max 1 h : ℕ) : ℚ) = (h : ℚ) := by
                  rw [Nat.max_eq_right (by omega : 1 ≤ h)]
                rw [hmax]
                have hb_ge_h1 : (h : ℚ) + 1 ≤ (td.b : ℚ) := by exact_mod_cast hh_lt_b
                have hdiv_b : ((q : ℚ) - 7) / (td.b : ℚ) ≤ ((q : ℚ) - 7) / ((h : ℚ) + 1) :=
                  div_le_div_of_nonneg_left (by linarith) (by linarith) hb_ge_h1
                have hpos_h : (0 : ℚ) < (h : ℚ) := by linarith
                have hpos_h1 : (0 : ℚ) < (h : ℚ) + 1 := by linarith
                have hgoal_h : 1 + ((q : ℚ) - 7) / ((h : ℚ) + 1) ≤
                    (1 - 2 / (h : ℚ) + (u : ℚ) / 2) * (n : ℚ) := by
                  have hmul_iff : (1 + ((q : ℚ) - 7) / ((h : ℚ) + 1)) * (2 * (h : ℚ) * ((h : ℚ) + 1)) ≤
                      (1 - 2 / (h : ℚ) + (u : ℚ) / 2) * (n : ℚ) *
                        (2 * (h : ℚ) * ((h : ℚ) + 1)) →
                      1 + ((q : ℚ) - 7) / ((h : ℚ) + 1) ≤
                        (1 - 2 / (h : ℚ) + (u : ℚ) / 2) * (n : ℚ) :=
                    fun hle => le_of_mul_le_mul_right hle (by positivity)
                  apply hmul_iff
                  have hL : (1 + ((q : ℚ) - 7) / ((h : ℚ) + 1)) * (2 * (h : ℚ) * ((h : ℚ) + 1)) =
                      2 * (h : ℚ) * ((h : ℚ) + (q : ℚ) - 6) := by
                    field_simp; ring
                  have hR : (1 - 2 / (h : ℚ) + (u : ℚ) / 2) * (n : ℚ) *
                        (2 * (h : ℚ) * ((h : ℚ) + 1)) =
                      ((2 * (h : ℚ) - 4 + (h : ℚ) * (u : ℚ)) * ((h : ℚ) + 1)) * (n : ℚ) := by
                    field_simp; ring
                  rw [hL, hR]
                  have hR_mono : ∀ u₀ : ℚ, u₀ ≤ (u : ℚ) →
                      ((2 * (h : ℚ) - 4 + (h : ℚ) * u₀) * ((h : ℚ) + 1)) * (n : ℚ) ≤
                      ((2 * (h : ℚ) - 4 + (h : ℚ) * (u : ℚ)) * ((h : ℚ) + 1)) * (n : ℚ) := by
                    intro u₀ hu₀
                    have : (0 : ℚ) ≤ (h : ℚ) * ((u : ℚ) - u₀) * ((h : ℚ) + 1) * (n : ℚ) :=
                      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hpos_h) (by linarith)) (le_of_lt hpos_h1)) (by linarith)
                    linarith
                  by_cases hrh : r ≤ h
                  · have hh4Q : (4 : ℚ) ≤ (h : ℚ) := by exact_mod_cast (by omega : 4 ≤ h)
                    have hunn : (0 : ℚ) ≤ (u : ℚ) := by positivity
                    have hrQ_le : (r : ℚ) ≤ (h : ℚ) := by exact_mod_cast hrh
                    have hcore : 2 * (h : ℚ) * ((h : ℚ) + (q : ℚ) - 6) ≤
                        ((2 * (h : ℚ) - 4 + (h : ℚ) * 0) * ((h : ℚ) + 1)) * (n : ℚ) := by
                      have hdiff : ((2 * (h : ℚ) - 4 + (h : ℚ) * 0) * ((h : ℚ) + 1)) * (n : ℚ) -
                          2 * (h : ℚ) * ((h : ℚ) + (q : ℚ) - 6) =
                          2 * ((n : ℚ) - 2) * ((h : ℚ) * (h : ℚ) - 2 * (h : ℚ) - 2) +
                          2 * (h : ℚ) * ((h : ℚ) - (r : ℚ)) + (4 * (h : ℚ) - 8) := by
                        rw [← hnrq]; ring
                      have t1 : (0 : ℚ) ≤ ((n : ℚ) - 2) * ((h : ℚ) * (h : ℚ) - 2 * (h : ℚ) - 2) :=
                        mul_nonneg (by linarith) (by nlinarith)
                      have t2 : (0 : ℚ) ≤ (h : ℚ) * ((h : ℚ) - (r : ℚ)) :=
                        mul_nonneg (le_of_lt hpos_h) (by linarith)
                      linarith
                    exact hcore.trans (hR_mono 0 hunn)
                  · have hhrQ : (h : ℚ) ≤ (r : ℚ) := by exact_mod_cast (by omega : h ≤ r)
                    have hu_ge : (r : ℚ) - (h : ℚ) ≤ (u : ℚ) := by
                      have : (r : ℚ) ≤ (h : ℚ) + (u : ℚ) := by exact_mod_cast hr_le_hu
                      linarith
                    have hcore : 2 * (h : ℚ) * ((h : ℚ) + (q : ℚ) - 6) ≤
                        ((2 * (h : ℚ) - 4 + (h : ℚ) * ((r : ℚ) - (h : ℚ))) * ((h : ℚ) + 1)) * (n : ℚ) := by
                      have hslope : (0 : ℚ) ≤ (2 * (h : ℚ) - 4 + (h : ℚ) * ((r : ℚ) - (h : ℚ))) *
                          ((h : ℚ) + 1) - 2 * (h : ℚ) := by
                        by_cases hh2eq : h = 2
                        · have : (h : ℚ) = 2 := by exact_mod_cast hh2eq
                          rw [this]; linarith
                        · have hh3Q : (3 : ℚ) ≤ (h : ℚ) := by exact_mod_cast (by omega : 3 ≤ h)
                          have h1 : (0 : ℚ) ≤ (h : ℚ) * ((r : ℚ) - (h : ℚ)) * ((h : ℚ) + 1) :=
                            mul_nonneg (mul_nonneg (le_of_lt hpos_h) (by linarith)) (le_of_lt hpos_h1)
                          have h2 : (0 : ℚ) ≤ 2 * ((h : ℚ) * (h : ℚ) - 2 * (h : ℚ) - 2) := by nlinarith
                          linarith
                      have hdiff : ((2 * (h : ℚ) - 4 + (h : ℚ) * ((r : ℚ) - (h : ℚ))) * ((h : ℚ) + 1)) * (n : ℚ) -
                          2 * (h : ℚ) * ((h : ℚ) + (q : ℚ) - 6) =
                          ((n : ℚ) - 2) * ((2 * (h : ℚ) - 4 + (h : ℚ) * ((r : ℚ) - (h : ℚ))) * ((h : ℚ) + 1) - 2 * (h : ℚ)) +
                          2 * (h : ℚ) * (h : ℚ) * ((r : ℚ) - (h : ℚ)) + (4 * (h : ℚ) - 8) := by
                        rw [← hnrq]; ring
                      have t1 : (0 : ℚ) ≤ ((n : ℚ) - 2) *
                          ((2 * (h : ℚ) - 4 + (h : ℚ) * ((r : ℚ) - (h : ℚ))) * ((h : ℚ) + 1) - 2 * (h : ℚ)) :=
                        mul_nonneg (by linarith) hslope
                      have t2 : (0 : ℚ) ≤ 2 * (h : ℚ) * (h : ℚ) * ((r : ℚ) - (h : ℚ)) :=
                        mul_nonneg (by positivity) (by linarith)
                      linarith
                    exact hcore.trans (hR_mono ((r : ℚ) - (h : ℚ)) hu_ge)
                linarith
        calc 1 + ((q : ℚ) - 7) / (td.b : ℚ)
            = ∑ _y ∈ S, ((1 + ((q : ℚ) - 7) / (td.b : ℚ)) / (n : ℚ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; change _ = (n : ℚ) * _; field_simp
          _ ≤ ∑ y ∈ S, cFin y side A := Finset.sum_le_sum hperS
          _ ≤ ∑ x ∈ A, cFin x side A :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ =>
                hcFin_nonneg side A hA x hx
    -- Step 5: Combine global sums!
    have hsum_blocks :
        2 * (td.b : ℚ) + 2 * ((q : ℚ) - 7) ≤ ∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cFin x p.1 p.2 := by
      have h := Finset.sum_le_sum hblock_ge
      rw [Finset.sum_const, td.resBlocks_card, nsmul_eq_mul] at h
      have hb_ne : (td.b : ℚ) ≠ 0 := ne_of_gt hb_posQ
      have hEq : (↑(2 * td.b) : ℚ) * (1 + ((q : ℚ) - 7) / (td.b : ℚ)) =
          2 * (td.b : ℚ) + 2 * ((q : ℚ) - 7) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hb_ne]
      linarith
    have hfin_le_init :
        (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cFin x p.1 p.2) ≤
        (∑ p ∈ td.resBlocks, ∑ x ∈ p.2, cInit x p.1 p.2) := by
      rw [hswap cFin, hswap cInit]
      exact Finset.sum_le_sum hvertex_le
    have hQ : ((4 * td.X.card + 2 * (q - 7) : ℕ) : ℚ) ≤
        ((2 * (td.d * td.b + td.P) + td.Bstar1.card + td.Bstar2.card : ℕ) : ℚ) := by
      have hdQ : (td.d : ℚ) = (q : ℚ) - 1 := by
        have : td.d + 1 = q := by omega
        have : (td.d : ℚ) + 1 = (q : ℚ) := by exact_mod_cast this
        linarith
      have hq7Q : ((q - 7 : ℕ) : ℚ) = (q : ℚ) - 7 := by
        rw [Nat.cast_sub (by omega : 7 ≤ q)]; norm_num
      have hBnn : (0 : ℚ) ≤ (td.Bstar1.card : ℚ) + (td.Bstar2.card : ℚ) := by positivity
      push_cast
      rw [hq7Q]
      rw [hinit_val] at hfin_le_init
      nlinarith
    exact_mod_cast hQ

/-- **Exact Mixed-Trade Gap for All `q ≥ 9` (`b > 0`):**
`2 * q * |V(E)| + q * q ≤ 2 * |E| + 7 * q` (i.e. `2e - 2qv ≥ q(q - 7)`). -/
theorem closed_kq_trade_mixed_exact_ge_nine (hq9 : 9 ≤ q) (hb : 0 < td.b) :
    2 * q * (vertsOf E).card + q * q ≤ 2 * E.card + 7 * q := by
  have hL := td.mixed_L_Bstar_bound hb
  have hR := td.residual_discharging_exact_ge_nine hq9 hb
  have hXsub : td.X ⊆ vertsOf E := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    rcases Finset.mem_union.mp hA with h1 | h2
    · exact mem_vertsOf_of_mem_clique td.hT₁ (by omega) (Finset.mem_sdiff.mp h1).1 hxA
    · exact mem_vertsOf_of_mem_clique td.hT₂ (by omega) (Finset.mem_sdiff.mp h2).1 hxA
  have hVsplit : (vertsOf E \ td.X).card + td.X.card = (vertsOf E).card :=
    Finset.card_sdiff_add_card_eq_card hXsub
  have hcomb : 2 * (vertsOf E).card + (q - 7) ≤ td.L + td.d * td.b := by omega
  have he := td.two_mul_edge_card
  have hmul : q * (2 * (vertsOf E).card + (q - 7)) ≤ 2 * E.card := by
    rw [he]; exact Nat.mul_le_mul_left q hcomb
  have hsub : q * (q - 7) + 7 * q = q * q := by
    rw [Nat.mul_sub_left_distrib]; have : 7 * q ≤ q * q := by nlinarith
    omega
  nlinarith

end ExactMixedLarge

end DKPAbsorberBarrier.TradeTrailsAndRank.TradeData

/-! ### Part 2: Tight-Family Purity Induction for `q = 4` and `q = 5` -/

namespace DKPAbsorberBarrier.MixedExactGap

open MultisetTrade

/-- A uniform minimal closed multiset family with `|F| > 2` is *tight* if it achieves the sharp
equality `4 * |V(F)| = (q - 1) * |F| + 8` (i.e. `w(F) = 2|V(F)| - 4`). -/
def IsTight (q : ℕ) (F : SignedFamily) : Prop :=
  IsUniform q F ∧ IsMinimalClosed F ∧ 2 < F.card ∧
  4 * (usedVerts F).card = (q - 1) * F.card + 8

open Classical in
/-- Every tight family for `q ∈ {4, 5}` contains at least one twin pair. -/
lemma tight_has_twin {q : ℕ} (hq : q = 4 ∨ q = 5) {F : SignedFamily} (hT : IsTight q F) :
    ∃ W a b, HasTwinWith F W a b := by
  by_contra hnot
  push Not at hnot
  rcases hT with ⟨hF, hFmin, hFgt2, hEq⟩
  have hNoId := no_identical_opp_of_minimal hFmin hFgt2
  have hBdry : BdrySupp F ∅ := fun x y _ => hFmin.2.1 x y
  rcases hq with rfl | rfl
  · have hch := q4_residual_charge_ineq (T := 0) (F_res := F) (R := ∅)
      hF hNoId hBdry (by simp [twinFamily]) (by simp) (by simp) hnot
    dsimp only at hch; simp only [Finset.sdiff_empty] at hch; omega
  · have ihC : ∀ G : SignedFamily, G.card < F.card → IsUniform 5 G →
        IsMinimalClosed G → 2 < G.card → 4 * (usedVerts G).card ≤ 4 * G.card + 8 :=
      fun G _ hGu hmin hgt => by have := multiset_closed_bound_q5 hGu hmin hgt; omega
    have ihO : ∀ (G : SignedFamily) (RG : Finset ℕ), G.card < F.card → IsUniform 5 G →
        G ≠ 0 → HasNoClosedSub G → BdrySupp G RG →
        4 * (usedVerts G \ RG).card + 4 ≤ 4 * G.card :=
      fun G RG _ hGu hne hnc hbd => by have := multiset_open_bound_q5 hGu hne hnc hbd; omega
    by_cases hsd : ∃ C : PairComp F F ∅,
        C.PosU.card + C.NegU.card ≤ 6 ∧
        C.PosU.card + C.NegU.card <
          (C.PosU.biUnion (fun U => (U.filter (IsLow F F ∅)).toFinset)).card
    · rcases hsd with ⟨C, hm6, hgt⟩
      have hstr := (q5_small_dense_replacement_step_strict (T_tw := 0) (F_res := F) (R := ∅)
        hF hNoId hBdry (by simp [twinFamily]) (by simp) hnot C hm6 hgt ihC ihO).1 hFmin hFgt2
      omega
    · push Not at hsd
      have hNoSD : ∀ C : PairComp F F ∅,
          (C.PosU.biUnion (fun U => (U.filter (IsLow F F ∅)).toFinset)).card ≤
            C.PosU.card + C.NegU.card ∨ 7 ≤ C.PosU.card + C.NegU.card := by
        intro C; by_cases hm6 : C.PosU.card + C.NegU.card ≤ 6
        · exact Or.inl (hsd C hm6)
        · exact Or.inr (by omega)
      have hch := q5_charging_no_small_dense (T_tw := 0) (F_res := F) (R := ∅)
        hF hNoId hBdry (by simp [twinFamily]) (by simp) (by simp) hnot hNoSD
      dsimp only at hch; simp only [Finset.sdiff_empty] at hch; omega

/-- Helper: count of `x` in `M.map (mergeFn a b)` equals `M.count x` for `x ∉ {a, b}`. -/
lemma count_map_mergeFn_other {a b x : ℕ} (hxa : x ≠ a) (hxb : x ≠ b) (M : Multiset ℕ) :
    (M.map (mergeFn a b)).count x = M.count x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons z M ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    by_cases hzx : z = x
    · subst hzx; simp [mergeFn, hxb]
    · have hne : mergeFn a b z ≠ x := by
        simp only [mergeFn]; split_ifs with hzb
        · exact Ne.symm hxa
        · exact hzx
      simp [Ne.symm hzx, Ne.symm hne]

/-- Helper: count of `a` in `M.map (mergeFn a b)` equals `M.count a + M.count b` (for `a ≠ b`). -/
lemma count_map_mergeFn_self {a b : ℕ} (hab : a ≠ b) (M : Multiset ℕ) :
    (M.map (mergeFn a b)).count a = M.count a + M.count b := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons z M ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, Multiset.count_cons, ih]
    by_cases hza : z = a
    · subst hza; simp [mergeFn, hab, Ne.symm hab]; omega
    · by_cases hzb : z = b
      · subst hzb; simp [mergeFn, hab]; omega
      · simp [mergeFn, hzb, Ne.symm hza, Ne.symm hzb]

/-- Helper: `b` never occurs in `M.map (mergeFn a b)` (for `a ≠ b`). -/
lemma count_map_mergeFn_merged {a b : ℕ} (hab : a ≠ b) (M : Multiset ℕ) :
    (M.map (mergeFn a b)).count b = 0 := by
  rw [Multiset.count_eq_zero, Multiset.mem_map]
  rintro ⟨z, _, hz⟩
  simp only [mergeFn] at hz
  split_ifs at hz with hzb
  · exact hab hz
  · exact hzb hz

/-- Helper: if `W` is a multiset with `W.toFinset.card = W.card`, then every element has count `≤ 1`. -/
lemma count_le_one_of_toFinset_card_eq {W : Multiset ℕ} (h : W.toFinset.card = W.card) :
    ∀ u, W.count u ≤ 1 := by
  have hnd : W.Nodup := by
    rw [← Multiset.dedup_eq_self]
    exact Multiset.eq_of_le_of_card_le (Multiset.dedup_le W) (by simpa [Multiset.card_toFinset] using h.ge)
  intro u
  exact Multiset.nodup_iff_count_le_one.mp hnd u

private lemma multiset_count_singleton_ne {x y : ℕ} (h : x ≠ y) :
    ({x} : Multiset ℕ).count y = 0 := by
  rw [Multiset.count_singleton]; simp [h.symm]

private lemma multiset_card_filter_ne_pair (A : Multiset ℕ) {a b : ℕ} (hab : a ≠ b) :
    (A.filter (fun x => x ≠ a ∧ x ≠ b)).card + (A.count a + A.count b) = A.card := by
  have hpart : (A.filter (fun x => x ≠ a ∧ x ≠ b)).card +
      (A.filter (fun x => ¬ (x ≠ a ∧ x ≠ b))).card = A.card := by
    rw [← Multiset.card_add, Multiset.filter_add_not]
  have hfeq : A.filter (fun x => ¬ (x ≠ a ∧ x ≠ b)) = A.filter (a = ·) + A.filter (b = ·) := by
    ext z
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
    by_cases hza : z = a
    · subst hza; simp [hab, Ne.symm hab]
    · by_cases hzb : z = b
      · subst hzb; simp [hab, Ne.symm hab]
      · simp [hza, hzb, Ne.symm hza, Ne.symm hzb]
  have hnot : (A.filter (fun x => ¬ (x ≠ a ∧ x ≠ b))).card = A.count a + A.count b := by
    rw [hfeq, Multiset.card_add, Multiset.filter_eq, Multiset.filter_eq,
      Multiset.card_replicate, Multiset.card_replicate]
  omega

private lemma multiset_eq_filter_add_singleton (A B : Multiset ℕ) {a b : ℕ} (hab : a ≠ b)
    (hco : ∀ x, x ≠ a → x ≠ b → A.count x = B.count x)
    (hca : B.count a = 1) (hcb : B.count b = 0) :
    B = A.filter (fun x => x ≠ a ∧ x ≠ b) + {a} := by
  ext z
  rw [Multiset.count_add]
  by_cases hza : z = a
  · subst hza
    have hnot : z ∉ A.filter (fun x => x ≠ z ∧ x ≠ b) := fun h => (Multiset.mem_filter.mp h).2.1 rfl
    rw [Multiset.count_eq_zero.mpr hnot, Multiset.count_singleton_self, hca]
  · by_cases hzb : z = b
    · subst hzb
      have hnot : z ∉ A.filter (fun x => x ≠ a ∧ x ≠ z) := fun h => (Multiset.mem_filter.mp h).2.2 rfl
      rw [Multiset.count_eq_zero.mpr hnot, multiset_count_singleton_ne hab, hcb]
    · rw [multiset_count_singleton_ne (Ne.symm hza), add_zero, ← hco z hza hzb, Multiset.count_filter]
      exact (ite_eq_left_iff.mpr fun h => absurd ⟨hza, hzb⟩ h).symm

set_option maxHeartbeats 1200000 in
/-- Step 1 (Reading equality in a twin merge for `q ∈ {4, 5}`):
Merging any twin `(W, a, b)` in a tight family `F` partitions `F` into `n ≥ 2` parts `L[0], ..., L[n-1]`
(with `L[0] = twinPairBlocks W a b`) such that:
- every shared external symbol lies in EXACTLY 2 parts;
- every 2-block part has `O_i = ∅`, `|S_i| = q - 1`, and is a squarefree twin `{(s, Wi + {a}), (!s, Wi + {b})}`
  with `Wi.toFinset = S_i` and `a, b ∉ Wi`;
- every larger part (`|L[i]| > 2`) has `|S_i| = 2`, tight projection `mergeFamily a b L[i]`,
  and `BdrySupp L[i] ({a, b} ∪ S_i)`. -/
lemma tight_merge_equality {q : ℕ} (hq : q = 4 ∨ q = 5) {F : SignedFamily} (hT : IsTight q F)
    {W : Multiset ℕ} {a b : ℕ} (htwin : HasTwinWith F W a b) :
    ∃ (L : List SignedFamily),
      2 ≤ L.length ∧
      L.sum = F ∧
      (∃ h0 : 0 < L.length, L[0] = twinPairBlocks W a b) ∧
      let partOther (i : Fin L.length) : Finset ℕ := usedVerts L[i] \ ({a, b} : Finset ℕ)
      let shared : Finset ℕ :=
        (usedVerts F \ {a, b}).filter (fun x => 2 ≤ (Finset.univ.filter (fun i : Fin L.length => x ∈ partOther i)).card)
      let S_i (i : Fin L.length) : Finset ℕ := partOther i ∩ shared
      (∀ i : Fin L.length, L[i].card < F.card ∧ L[i] ≠ 0 ∧ HasNoClosedSub L[i] ∧
        IsMinimalClosed (mergeFamily a b L[i]) ∧ a ∈ usedVerts (mergeFamily a b L[i])) ∧
      (∀ x ∈ shared, (Finset.univ.filter (fun i : Fin L.length => x ∈ partOther i)).card = 2) ∧
      (∀ i : Fin L.length, L[i].card = 2 →
        (S_i i).card = q - 1 ∧ partOther i = S_i i ∧
        ∃ (s : Bool) (Wi : Multiset ℕ),
          L[i] = {(s, Wi + {a}), (!s, Wi + {b})} ∧
          Wi.card = q - 1 ∧ (∀ u, Wi.count u ≤ 1) ∧ a ∉ Wi ∧ b ∉ Wi ∧ Wi.toFinset = S_i i) ∧
      (∀ i : Fin L.length, 2 < L[i].card →
        (S_i i).card = 2 ∧ IsTight q (mergeFamily a b L[i]) ∧
        BdrySupp L[i] ({a, b} ∪ S_i i)) := by
  classical
  have hq4 : 4 ≤ q := by omega
  rcases hT with ⟨hF, hFmin, hFgt2, hTightEq⟩
  rcases htwin with ⟨hab, hpos, hneg⟩
  -- Unconditional `(C)` and `(O)` bounds for `q ∈ {4, 5}`:
  have ihC : ∀ G : SignedFamily, IsUniform q G → IsMinimalClosed G → 2 < G.card →
      4 * (usedVerts G).card ≤ (q - 1) * G.card + 8 := by
    intro G hGu hmin hgt
    rcases hq with rfl | rfl
    · exact multiset_closed_bound_q4 hGu hmin hgt
    · have := multiset_closed_bound_q5 hGu hmin hgt; omega
  have ihO : ∀ (G : SignedFamily) (RG : Finset ℕ), IsUniform q G →
      G ≠ 0 → HasNoClosedSub G → BdrySupp G RG →
      4 * (usedVerts G \ RG).card + eta2 q G.card ≤ (q - 1) * G.card := by
    intro G RG hGu hne hnc hbd
    rcases hq with rfl | rfl
    · exact multiset_open_bound_q4 hGu hne hnc hbd
    · have := multiset_open_bound_q5 hGu hne hnc hbd
      simpa [eta2] using (show 4 * (usedVerts G \ RG).card + 4 ≤ 4 * G.card by omega)
  -- Build twin pair `P₀ ≤ F` and merge `b ↦ a`:
  have hP₀le : twinPairBlocks W a b ≤ F := by
    rw [Multiset.le_iff_count]; intro sb
    by_cases h1 : sb = (true, W + {a})
    · subst h1
      have hne : (true, W + {a}) ≠ (false, W + {b}) := by simp
      simp [twinPairBlocks, hne]; exact Multiset.count_pos.mpr hpos
    · by_cases h2 : sb = (false, W + {b})
      · subst h2
        have hne : (false, W + {b}) ≠ (true, W + {a}) := by simp
        simp [twinPairBlocks, hne]; exact Multiset.count_pos.mpr hneg
      · simp [twinPairBlocks, h1, h2]
  let F' := mergeFamily a b F
  let P₀' := mergeFamily a b (twinPairBlocks W a b)
  have hP₀'le : P₀' ≤ F' := Multiset.map_le_map hP₀le
  have hP₀'eq : P₀' = {(true, (W + {a}).map (mergeFn a b)), (false, (W + {a}).map (mergeFn a b))} := by
    have hmap_ab : (W + {b}).map (mergeFn a b) = (W + {a}).map (mergeFn a b) := by
      simp [Multiset.map_add, mergeFn]
    simp [P₀', mergeFamily, twinPairBlocks, hmap_ab]
  have hP₀'c : IsClosed P₀' := by rw [hP₀'eq]; exact isClosed_identical_pair _
  have hF'c : IsClosed F' := isClosed_mergeFamily hFmin.2.1
  have hrem_c : IsClosed (F' - P₀') := by
    intro x y
    have h1 := boundary_add (F' - P₀') P₀' x y
    rw [tsub_add_cancel_of_le hP₀'le, hF'c x y, hP₀'c x y, add_zero] at h1
    exact h1.symm
  obtain ⟨L_rest', hL_rest_sum, hL_rest_min⟩ := exists_minimal_closed_partition (F' - P₀') hrem_c
  -- Lift `L_rest'` to a partition `L_rest` of `F - twinPairBlocks W a b`, then prepend `twinPairBlocks W a b`!
  have hLift : ∀ (A : SignedFamily) (parts' : List SignedFamily),
      parts'.sum = mergeFamily a b A →
      ∃ parts : List SignedFamily, parts.sum = A ∧ parts.map (mergeFamily a b) = parts' := by
    intro A parts'
    induction parts' generalizing A with
    | nil =>
      intro hsum
      have h0 : A = 0 := Multiset.card_eq_zero.mp (by rw [← card_mergeFamily a b A, ← hsum]; simp)
      exact ⟨[], by simp [h0], rfl⟩
    | cons Q' rest' ih =>
      intro hsum
      have hQ'le : Q' ≤ mergeFamily a b A := by rw [← hsum, List.sum_cons]; exact Multiset.le_add_right _ _
      obtain ⟨Q, hQA, hQmap⟩ := exists_preimage_subfamily a b hQ'le
      have hrest_sum : rest'.sum = mergeFamily a b (A - Q) := by
        have h1 : mergeFamily a b Q + mergeFamily a b (A - Q) = mergeFamily a b A := by
          unfold mergeFamily; rw [← Multiset.map_add, add_tsub_cancel_of_le hQA]
        rw [← hsum, List.sum_cons, hQmap] at h1
        exact (add_left_cancel h1).symm
      obtain ⟨rest, hrest_sumA, hrest_map⟩ := ih (A - Q) hrest_sum
      exact ⟨Q :: rest, by simp [hrest_sumA, add_tsub_cancel_of_le hQA], by simp [hQmap, hrest_map]⟩
  have hrem_merge : L_rest'.sum = mergeFamily a b (F - twinPairBlocks W a b) := by
    have h1 : mergeFamily a b (twinPairBlocks W a b) + mergeFamily a b (F - twinPairBlocks W a b) = F' := by
      unfold F' mergeFamily; rw [← Multiset.map_add, add_tsub_cancel_of_le hP₀le]
    rw [hL_rest_sum]
    have h2 : P₀' + (F' - P₀') = F' := add_tsub_cancel_of_le hP₀'le
    exact add_left_cancel (h2.trans h1.symm)
  obtain ⟨L_rest, hL_rest_orig, hL_rest_map⟩ := hLift (F - twinPairBlocks W a b) L_rest' hrem_merge
  let L : List SignedFamily := twinPairBlocks W a b :: L_rest
  have hL_sum : L.sum = F := by rw [List.sum_cons, hL_rest_orig, add_tsub_cancel_of_le hP₀le]
  have hP₀'min : IsMinimalClosed P₀' := by
    refine ⟨by rw [hP₀'eq]; simp, hP₀'c, fun G hG hGne hGc => ?_⟩
    have hGu : IsUniform q G := isUniform_of_le (isUniform_merge a b (isUniform_of_le hF hP₀le)) hG
    have hev := (closed_balanced (by omega) hGu hGc).2
    have hGpos : 0 < G.card := Multiset.card_pos.mpr hGne
    have hGle2 : G.card ≤ 2 := by have := Multiset.card_le_card hG; rwa [hP₀'eq] at this
    have hG2 : G.card = 2 := by rcases hev with ⟨k, hk⟩; omega
    exact Multiset.eq_of_le_of_card_le hG (by rw [hP₀'eq]; simp [hG2])
  let n := L.length
  have hn2 : 2 ≤ n := by
    have hne : L_rest ≠ [] := by
      intro hnil
      have hc : F.card = 2 := by rw [← hL_sum]; simp [L, hnil, twinPairBlocks]
      omega
    cases L_rest with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [n, L]
  have hpart_le : ∀ i : Fin n, L[i] ≤ F := fun i => by
    rw [← hL_sum]; exact List.le_sum_of_mem (List.getElem_mem i.2)
  have hpart_min' : ∀ i : Fin n, IsMinimalClosed (mergeFamily a b L[i]) := by
    intro i
    have hmem : mergeFamily a b L[i] ∈ P₀' :: L_rest' := by
      have : L.map (mergeFamily a b) = P₀' :: L_rest' := by simp [L, P₀', hL_rest_map]
      rw [← this]; exact List.mem_map_of_mem (List.getElem_mem i.2)
    rcases List.mem_cons.mp hmem with h0 | hr
    · exact h0 ▸ hP₀'min
    · exact hL_rest_min _ hr
  have hpart_ne : ∀ i : Fin n, L[i] ≠ 0 := fun i h0 => by
    have hne := (hpart_min' i).1; rw [h0] at hne; simp [mergeFamily] at hne
  have hpart_lt : ∀ i : Fin n, L[i].card < F.card := by
    intro i
    have hj_ex : ∃ j : Fin n, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = i.1 := congrArg Fin.val h; omega⟩
    obtain ⟨j, hji⟩ := hj_ex
    have hsplit : ∑ k : Fin n, L[k].card = F.card := by rw [← hL_sum, card_list_sum]
    have hjpos : 0 < L[j].card := Multiset.card_pos.mpr (hpart_ne j)
    have hle : L[i].card + L[j].card ≤ ∑ k : Fin n, L[k].card := by
      have := Finset.sum_le_sum_of_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
        (f := fun k : Fin n => L[k].card)
      rwa [Finset.sum_pair hji.symm] at this
    omega
  have hpart_noCl : ∀ i : Fin n, HasNoClosedSub L[i] := fun i G hG hGne hGc => by
    have heq := hFmin.2.2 G (hG.trans (hpart_le i)) hGne hGc
    have hlt := hpart_lt i; have hle := Multiset.card_le_card hG; rw [heq] at hle; omega
  have hpart_uses_a : ∀ i : Fin n, a ∈ usedVerts (mergeFamily a b L[i]) := by
    intro i; by_contra ha_not
    apply hpart_noCl i L[i] le_rfl (hpart_ne i)
    apply isClosed_of_merge_closed_and_apices_zero (hpart_min' i).2.1
    have ha_not_L : a ∉ usedVerts L[i] := fun h =>
      ha_not (by rw [usedVerts_mergeFamily]; exact Finset.mem_image.mpr ⟨a, h, by simp [mergeFn, hab]⟩)
    have hb_not_L : b ∉ usedVerts L[i] := fun h =>
      ha_not (by rw [usedVerts_mergeFamily]; exact Finset.mem_image.mpr ⟨b, h, by simp [mergeFn]⟩)
    intro x y hxy
    rcases hxy with rfl | rfl | rfl | rfl
    · exact boundary_eq_zero_of_not_mem_usedVerts ha_not_L
    · exact boundary_eq_zero_of_not_mem_usedVerts hb_not_L
    · rw [boundary_comm]; exact boundary_eq_zero_of_not_mem_usedVerts ha_not_L
    · rw [boundary_comm]; exact boundary_eq_zero_of_not_mem_usedVerts hb_not_L
  let partOther (i : Fin n) : Finset ℕ := usedVerts L[i] \ ({a, b} : Finset ℕ)
  let shared : Finset ℕ :=
    (usedVerts F \ {a, b}).filter (fun x => 2 ≤ (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card)
  let S_i (i : Fin n) : Finset ℕ := partOther i ∩ shared
  let O_i (i : Fin n) : Finset ℕ := partOther i \ shared
  -- Helper: `O_i i` is disjoint from every other `usedVerts L[j]`, hence `BdrySupp L[i] ({a, b} ∪ S_i i)`.
  have hpriv_disj : ∀ (i : Fin n), ∀ x ∈ O_i i, ∀ j : Fin n, j ≠ i → x ∉ usedVerts L[j] := by
    intro i x hx j hji hxLj
    rcases Finset.mem_sdiff.mp hx with ⟨hxPO, hxNotSh⟩
    have hxF : x ∈ usedVerts F \ {a, b} :=
      Finset.mem_sdiff.mpr ⟨usedVerts_mono (hpart_le i) (Finset.mem_sdiff.mp hxPO).1, (Finset.mem_sdiff.mp hxPO).2⟩
    have hxPOj : x ∈ partOther j := Finset.mem_sdiff.mpr ⟨hxLj, (Finset.mem_sdiff.mp hxPO).2⟩
    apply hxNotSh
    refine Finset.mem_filter.mpr ⟨hxF, ?_⟩
    have hpair : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k : Fin n => x ∈ partOther k) := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter]; rcases hk with rfl | rfl
      · exact ⟨Finset.mem_univ _, hxPO⟩
      · exact ⟨Finset.mem_univ _, hxPOj⟩
    have hc := Finset.card_le_card hpair; rwa [Finset.card_pair hji.symm] at hc
  have hBdry_part : ∀ i : Fin n, BdrySupp L[i] ({a, b} ∪ S_i i) := by
    intro i
    let R_i : Finset ℕ := {a, b} ∪ S_i i
    have haux : ∀ x y, x ∉ R_i → boundary L[i] x y = 0 := by
      intro x y hxRi
      by_cases hxLi : x ∈ usedVerts L[i]
      · have hxab : x ∉ ({a, b} : Finset ℕ) := fun h => hxRi (Finset.mem_union_left _ h)
        have hxSi : x ∉ S_i i := fun h => hxRi (Finset.mem_union_right _ h)
        have hxOi : x ∈ O_i i := by
          have hxPO : x ∈ partOther i := Finset.mem_sdiff.mpr ⟨hxLi, hxab⟩
          exact Finset.mem_sdiff.mpr ⟨hxPO, fun hsh => hxSi (Finset.mem_inter.mpr ⟨hxPO, hsh⟩)⟩
        have hsumF : ∑ k : Fin n, boundary L[k] x y = 0 := by
          have h1 := hFmin.2.1 x y
          rw [← hL_sum, boundary_sum_list, list_sum_eq_fin_sum] at h1
          have h2 : ∑ k : Fin (L.map (fun G => boundary G x y)).length,
              (L.map (fun G => boundary G x y))[k] = ∑ k : Fin n, boundary L[k] x y := by
            refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun k _ => by simp
          rwa [h2] at h1
        rw [Finset.sum_eq_single i] at hsumF
        · exact hsumF
        · intro j _ hji; exact boundary_eq_zero_of_not_mem_usedVerts (hpriv_disj i x hxOi j hji)
        · intro h; exact absurd (Finset.mem_univ i) h
      · exact boundary_eq_zero_of_not_mem_usedVerts hxLi
    intro x y hxy
    rcases hxy with hx | hy
    · exact haux x y hx
    · rw [boundary_comm]; exact haux y x hy
  -- Helper: `usedVerts (mergeFamily a b L[i]) = insert a (partOther i)` with `a ∉ partOther i`.
  have hv_merge : ∀ i : Fin n, (usedVerts (mergeFamily a b L[i])).card = 1 + (O_i i).card + (S_i i).card := by
    intro i
    have hv_eq : usedVerts (mergeFamily a b L[i]) = insert a (partOther i) := by
      apply Finset.ext; intro u
      rw [usedVerts_mergeFamily, Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hxL, rfl⟩
        by_cases hxb : x = b
        · left; simp [mergeFn, hxb]
        · by_cases hxa : x = a
          · left; simp [mergeFn, hxa, hab]
          · right; exact ⟨by simpa [mergeFn, hxb] using hxL, by simp [mergeFn, hxb, hxa]⟩
      · rintro (rfl | ⟨huL, huab⟩)
        · have := hpart_uses_a i; rw [usedVerts_mergeFamily] at this; exact Finset.mem_image.mp this
        · have hub : u ≠ b := fun h => huab (by simp [h])
          exact ⟨u, huL, by simp [mergeFn, hub]⟩
    have ha_not : a ∉ partOther i := by simp [partOther]
    have hPO_card : (partOther i).card = (O_i i).card + (S_i i).card :=
      (Finset.card_sdiff_add_card_inter (partOther i) shared).symm
    rw [hv_eq, Finset.card_insert_of_notMem ha_not, hPO_card]; omega
  -- Helper for 2-block parts: exact structure!
  have h2block_struct : ∀ i : Fin n, L[i].card = 2 →
      O_i i = ∅ ∧ (S_i i).card ≤ q - 1 ∧
      ∃ A B : Multiset ℕ, L[i] = {(true, A), (false, B)} ∧ A.card = q ∧ B.card = q ∧
        (∀ x, x ≠ a → x ≠ b → A.count x = B.count x) ∧
        A.count a + A.count b = B.count a + B.count b ∧
        A.count a ≠ B.count a ∧
        (partOther i).card = (A.toFinset \ {a, b}).card ∧
        partOther i = A.toFinset \ {a, b} := by
    intro i hcard2
    have hUi : IsUniform q L[i] := isUniform_of_le hF (hpart_le i)
    have hUi' : IsUniform q (mergeFamily a b L[i]) := isUniform_merge a b hUi
    have hsc0 : signedCard L[i] = 0 := by
      have h := (closed_balanced (by omega) hUi' (hpart_min' i).2.1).1
      simp [signedCard, mergeFamily, Multiset.map_map] at h ⊢; exact h
    obtain ⟨sb₁, hsb₁_mem⟩ := Multiset.exists_mem_of_ne_zero (hpart_ne i)
    let rest := L[i].erase sb₁
    have hLi_eq : L[i] = sb₁ ::ₘ rest := (Multiset.cons_erase hsb₁_mem).symm
    have hrest_card : rest.card = 1 := by
      have h1 : rest.card = L[i].card - 1 := Multiset.card_erase_of_mem hsb₁_mem
      omega
    obtain ⟨sb₂, hrest_eq⟩ := Multiset.card_eq_one.mp hrest_card
    rw [hrest_eq] at hLi_eq
    have hsigns : (sb₁.1 = true ∧ sb₂.1 = false) ∨ (sb₁.1 = false ∧ sb₂.1 = true) := by
      rw [hLi_eq] at hsc0; rcases sb₁ with ⟨s₁, B₁⟩; rcases sb₂ with ⟨s₂, B₂⟩
      cases s₁ <;> cases s₂ <;> simp [signedCard, signVal] at hsc0 ⊢
    obtain ⟨A, B, hAB⟩ : ∃ A B : Multiset ℕ, L[i] = {(true, A), (false, B)} := by
      rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨sb₁.2, sb₂.2, by rw [hLi_eq]; rcases sb₁ with ⟨_, _⟩; rcases sb₂ with ⟨_, _⟩; simp_all⟩
      · refine ⟨sb₂.2, sb₁.2, ?_⟩
        rw [hLi_eq]; rcases sb₁ with ⟨s₁, B⟩; rcases sb₂ with ⟨s₂, A⟩
        dsimp only at h1 h2; subst h1 h2; exact Multiset.pair_comm (false, B) (true, A)
    have hAcard : A.card = q := hUi (true, A) (by rw [hAB]; simp)
    have hBcard : B.card = q := hUi (false, B) (by rw [hAB]; simp)
    have hproj_eq : A.map (mergeFn a b) = B.map (mergeFn a b) := by
      apply eq_of_ordPairCount_eq (q := q) (by omega) (by simpa using hAcard) (by simpa using hBcard)
      intro x y
      have h0 := (hpart_min' i).2.1 x y; rw [hAB] at h0; simp [mergeFamily, boundary, signVal] at h0; linarith
    have hABne : A ≠ B := fun heq => by
      subst heq; apply hpart_noCl i L[i] le_rfl (hpart_ne i); rw [hAB]; exact isClosed_identical_pair A
    have hcount_other : ∀ x, x ≠ a → x ≠ b → A.count x = B.count x := fun x hxa hxb => by
      have h1 := congrArg (fun M => M.count x) hproj_eq
      rwa [count_map_mergeFn_other hxa hxb A, count_map_mergeFn_other hxa hxb B] at h1
    have hcount_ab : A.count a + A.count b = B.count a + B.count b := by
      have h1 := congrArg (fun M => M.count a) hproj_eq
      rwa [count_map_mergeFn_self hab A, count_map_mergeFn_self hab B] at h1
    have hcount_a_ne : A.count a ≠ B.count a := by
      intro hca; apply hABne; ext x
      by_cases hxa : x = a
      · subst hxa; exact hca
      · by_cases hxb : x = b
        · subst hxb; omega
        · exact hcount_other x hxa hxb
    have hPO_eq : partOther i = A.toFinset \ {a, b} := by
      ext x; simp only [partOther, Finset.mem_sdiff, mem_usedVerts_iff, hAB, Multiset.mem_toFinset,
        Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨⟨sb, rfl | rfl, hx⟩, hxa, hxb⟩
        · exact ⟨hx, hxa, hxb⟩
        · exact ⟨Multiset.count_pos.mp (by rw [hcount_other x hxa hxb]; exact Multiset.count_pos.mpr hx), hxa, hxb⟩
      · rintro ⟨hxA, hxa, hxb⟩
        exact ⟨⟨(true, A), Or.inl rfl, hxA⟩, hxa, hxb⟩
    have hOi_empty : O_i i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hxOi
      have hxPO : x ∈ partOther i := (Finset.mem_sdiff.mp hxOi).1
      have hxNotSh : x ∉ shared := (Finset.mem_sdiff.mp hxOi).2
      rw [hPO_eq, Finset.mem_sdiff] at hxPO
      have hxa : x ≠ a := fun h => hxPO.2 (by simp [h])
      have hxb : x ≠ b := fun h => hxPO.2 (by simp [h])
      have hcnt_pos : 0 < A.count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hxPO.1)
      have hbdry0 : boundary L[i] a x = 0 := hBdry_part i a x (Or.inr (by
        intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
        · exact hxPO.2 h1
        · exact hxNotSh (Finset.mem_inter.mp h2).2))
      rw [hAB, boundary_pair] at hbdry0
      simp only [signVal, Bool.false_eq_true, ↓reduceIte, ordPairCount, Ne.symm hxa, one_mul, neg_one_mul] at hbdry0
      rw [hcount_other x hxa hxb] at hbdry0
      have hdiff : ((A.count a : ℤ) - (B.count a : ℤ)) * (B.count x : ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact hcount_a_ne (by omega)
      · have : B.count x = 0 := by omega
        have := hcount_other x hxa hxb; omega
    have hSi_le : (S_i i).card ≤ q - 1 := by
      have hsub : S_i i ⊆ A.toFinset \ {a, b} := by rw [← hPO_eq]; exact Finset.inter_subset_left
      have hpos_ab : 1 ≤ A.count a + A.count b := by omega
      have hsum_card : (A.toFinset \ {a, b}).card ≤ q - 1 := by
        have h1 : (A.toFinset \ {a, b}).card ≤ (A.filter (fun x => x ≠ a ∧ x ≠ b)).card := by
          have hsubF : A.toFinset \ {a, b} ⊆ (A.filter (fun x => x ≠ a ∧ x ≠ b)).toFinset := by
            intro x hx; rw [Finset.mem_sdiff, Multiset.mem_toFinset] at hx
            rw [Multiset.mem_toFinset, Multiset.mem_filter]
            exact ⟨hx.1, fun h => hx.2 (by simp [h]), fun h => hx.2 (by simp [h])⟩
          exact (Finset.card_le_card hsubF).trans (Multiset.toFinset_card_le _)
        have h2 : (A.filter (fun x => x ≠ a ∧ x ≠ b)).card + (A.count a + A.count b) = A.card :=
          multiset_card_filter_ne_pair A hab
        omega
      exact (Finset.card_le_card hsub).trans hsum_card
    exact ⟨hOi_empty, hSi_le, A, B, hAB, hAcard, hBcard, hcount_other, hcount_ab, hcount_a_ne,
      congrArg Finset.card hPO_eq, hPO_eq⟩
  -- Per-part inequality `4 * |O_i| + 2 * |S_i| ≤ (q - 1) * |L[i]|`:
  have hbound_part : ∀ i : Fin n, 4 * (O_i i).card + 2 * (S_i i).card ≤ (q - 1) * L[i].card := by
    intro i
    have hUi : IsUniform q L[i] := isUniform_of_le hF (hpart_le i)
    have hUi' : IsUniform q (mergeFamily a b L[i]) := isUniform_merge a b hUi
    have hEven_i : Even L[i].card := by
      have h := (closed_balanced (by omega) hUi' (hpart_min' i).2.1).2
      rwa [card_mergeFamily] at h
    by_cases hs1 : (S_i i).card ≤ 1
    · have hIH := ihO L[i] ({a, b} ∪ S_i i) hUi (hpart_ne i) (hpart_noCl i) (hBdry_part i)
      have heta : eta2 q L[i].card = 4 := by
        unfold eta2; split_ifs with h
        · exact absurd hEven_i (Nat.not_even_iff_odd.mpr h.2)
        · rfl
      have hOeq : usedVerts L[i] \ ({a, b} ∪ S_i i) = O_i i := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, O_i, S_i, partOther, Finset.mem_inter]
        constructor
        · rintro ⟨hx, hnot⟩
          have h1 : x ∉ ({a, b} : Finset ℕ) := fun h => hnot (Or.inl h)
          have h2 : ¬ ((x ∈ usedVerts L[i] ∧ x ∉ ({a, b} : Finset ℕ)) ∧ x ∈ shared) := fun h => hnot (Or.inr h)
          exact ⟨⟨hx, h1⟩, fun hsh => h2 ⟨⟨hx, h1⟩, hsh⟩⟩
        · rintro ⟨⟨hx, h1⟩, hnotsh⟩
          exact ⟨hx, fun h => h.elim h1 (fun h2 => hnotsh h2.2)⟩
      rw [hOeq, heta] at hIH; omega
    · push Not at hs1
      by_cases hgt2 : 2 < L[i].card
      · have hIH := ihC (mergeFamily a b L[i]) hUi' (hpart_min' i) (by rwa [card_mergeFamily])
        rw [card_mergeFamily, hv_merge i] at hIH; omega
      · have hcard2 : L[i].card = 2 := by
          have hpos : 0 < L[i].card := Multiset.card_pos.mpr (hpart_ne i)
          rcases hEven_i with ⟨k, hk⟩; omega
        obtain ⟨hOi0, hSi_le, _⟩ := h2block_struct i hcard2
        rw [hOi0, Finset.card_empty, hcard2]; omega
  -- Global counting identities:
  have hab_in : a ∈ usedVerts F ∧ b ∈ usedVerts F :=
    ⟨mem_usedVerts_iff.mpr ⟨(true, W + {a}), hpos, by simp⟩,
     mem_usedVerts_iff.mpr ⟨(false, W + {b}), hneg, by simp⟩⟩
  have hV_split : (usedVerts F).card = 2 + shared.card + ∑ i : Fin n, (O_i i).card := by
    have hdisj_ab : ({a, b} : Finset ℕ) ⊆ usedVerts F := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hab_in.1; exact hab_in.2]
    have h1 : (usedVerts F \ {a, b}).card + 2 = (usedVerts F).card := by
      have := Finset.card_sdiff_add_card_eq_card hdisj_ab
      rwa [Finset.card_pair hab] at this
    have hO_sub : Finset.univ.biUnion O_i = (usedVerts F \ {a, b}) \ shared := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, O_i, partOther]
      constructor
      · rintro ⟨i, ⟨hxLi, hxab⟩, hxNotSh⟩
        exact ⟨⟨usedVerts_mono (hpart_le i) hxLi, hxab⟩, hxNotSh⟩
      · rintro ⟨⟨hxF, hxab⟩, hxNotSh⟩
        rcases mem_usedVerts_iff.mp hxF with ⟨sb, hsb, hxsb⟩
        rw [← hL_sum] at hsb
        obtain ⟨M, hML, hsbM⟩ := mem_list_sum_multiset hsb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hML
        exact ⟨⟨i, hi⟩, ⟨mem_usedVerts_iff.mpr ⟨sb, hsbM, hxsb⟩, hxab⟩, hxNotSh⟩
    have hO_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) O_i := by
      intro i _ j _ hji
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hxi hxj
      exact hpriv_disj i x hxi j hji.symm (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxj).1).1
    have hsh_sub : shared ⊆ usedVerts F \ {a, b} := Finset.filter_subset _ _
    have h2 : ((usedVerts F \ {a, b}) \ shared).card + shared.card = (usedVerts F \ {a, b}).card :=
      Finset.card_sdiff_add_card_eq_card hsh_sub
    have h3 : (Finset.univ.biUnion O_i).card = ∑ i : Fin n, (O_i i).card :=
      Finset.card_biUnion (fun i _ j _ h => hO_disj (Set.mem_univ i) (Set.mem_univ j) h)
    rw [hO_sub] at h3; omega
  have hS_double : ∑ i : Fin n, (S_i i).card =
      ∑ x ∈ shared, (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card := by
    calc ∑ i : Fin n, (S_i i).card
        = ∑ i : Fin n, ∑ x ∈ shared, if x ∈ partOther i then 1 else 0 :=
          Finset.sum_congr rfl fun i _ => by
            rw [← Finset.card_filter]; congr 1; ext x; simp [S_i, and_comm]
      _ = ∑ x ∈ shared, ∑ i : Fin n, if x ∈ partOther i then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ shared, (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card :=
          Finset.sum_congr rfl fun x _ => by rw [← Finset.card_filter]
  have hS_ge2 : ∀ x ∈ shared, 2 ≤ (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hsum_card_L : ∑ i : Fin n, L[i].card = F.card := by rw [← hL_sum, card_list_sum]
  -- Now read EQUALITY from `hTightEq`:
  have hS_sum_ge : 2 * shared.card ≤ ∑ i : Fin n, (S_i i).card := by
    rw [hS_double]
    calc 2 * shared.card = ∑ _x ∈ shared, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ shared, (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card :=
          Finset.sum_le_sum hS_ge2
  have hpart_sum_le : ∑ i : Fin n, (4 * (O_i i).card + 2 * (S_i i).card) ≤ (q - 1) * F.card := by
    calc ∑ i : Fin n, (4 * (O_i i).card + 2 * (S_i i).card)
        ≤ ∑ i : Fin n, (q - 1) * L[i].card := Finset.sum_le_sum fun i _ => hbound_part i
      _ = (q - 1) * ∑ i : Fin n, L[i].card := (Finset.mul_sum _ _ _).symm
      _ = (q - 1) * F.card := by rw [hsum_card_L]
  have hpart_sum_split : ∑ i : Fin n, (4 * (O_i i).card + 2 * (S_i i).card) =
      4 * (∑ i : Fin n, (O_i i).card) + 2 * (∑ i : Fin n, (S_i i).card) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Therefore BOTH sums are equalities!
  have hS_eq_tot : 2 * shared.card = ∑ i : Fin n, (S_i i).card := by omega
  have hpart_eq_tot : ∑ i : Fin n, (4 * (O_i i).card + 2 * (S_i i).card) =
      ∑ i : Fin n, (q - 1) * L[i].card := by
    rw [← Finset.mul_sum, hsum_card_L]; omega
  -- Equality 1: Every `x ∈ shared` occurs in EXACTLY 2 parts.
  have hshared_eq2 : ∀ x ∈ shared, (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card = 2 := by
    intro x hx
    by_contra hne
    have hgt : 2 < (Finset.univ.filter (fun i : Fin n => x ∈ partOther i)).card :=
      Nat.lt_of_le_of_ne (hS_ge2 x hx) (Ne.symm hne)
    have hlt := Finset.sum_lt_sum hS_ge2 ⟨x, hx, hgt⟩
    rw [Finset.sum_const, smul_eq_mul, mul_comm, ← hS_double] at hlt; omega
  -- Equality 2: Every part attains `4 * |O_i| + 2 * |S_i| = (q - 1) * |L[i]|`.
  have hpart_eq : ∀ i : Fin n, 4 * (O_i i).card + 2 * (S_i i).card = (q - 1) * L[i].card := by
    intro i; by_contra hne
    have hlt_i : 4 * (O_i i).card + 2 * (S_i i).card < (q - 1) * L[i].card :=
      Nat.lt_of_le_of_ne (hbound_part i) hne
    have hlt := Finset.sum_lt_sum (fun j _ => hbound_part j) ⟨i, Finset.mem_univ i, hlt_i⟩
    omega
  refine ⟨L, hn2, hL_sum, ⟨by omega, rfl⟩,
    fun i => ⟨hpart_lt i, hpart_ne i, hpart_noCl i, hpart_min' i, hpart_uses_a i⟩,
    hshared_eq2, ?_, ?_⟩
  · -- 2-block parts: `|S_i| = q - 1`, `O_i = ∅`, squarefree clean twin!
    intro i hcard2
    obtain ⟨hOi0, _, A, B, hAB, hAcard, hBcard, hco, hcab, hca_ne, hPOc, hPOeq⟩ := h2block_struct i hcard2
    have hpeq := hpart_eq i
    rw [hOi0, Finset.card_empty, hcard2] at hpeq
    have hSi_eq : (S_i i).card = q - 1 := by omega
    have hPO_eq_Si : partOther i = S_i i := by
      have := Finset.card_sdiff_add_card_inter (partOther i) shared
      change (O_i i).card + (S_i i).card = (partOther i).card at this
      rw [hOi0, Finset.card_empty, zero_add] at this
      exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left this.ge).symm
    -- Since `(A.toFinset \ {a, b}).card = q - 1` and `A.count a + A.count b ≥ 1`, `A.count a + A.count b = 1`!
    let Wi := A.filter (fun x => x ≠ a ∧ x ≠ b)
    have hWi_sub : A.toFinset \ {a, b} ⊆ Wi.toFinset := by
      intro x hx; rw [Finset.mem_sdiff, Multiset.mem_toFinset] at hx
      rw [Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨hx.1, fun h => hx.2 (by simp [h]), fun h => hx.2 (by simp [h])⟩
    have hWi_toF_eq : Wi.toFinset = S_i i := by
      ext x
      rw [← hPO_eq_Si, hPOeq]
      simp only [Wi, Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
    have hWi_card_add : Wi.card + (A.count a + A.count b) = q := by
      have h2 := multiset_card_filter_ne_pair A hab
      change Wi.card + (A.count a + A.count b) = A.card at h2; omega
    have hpos_ab : 1 ≤ A.count a + A.count b := by omega
    have hWi_ge : q - 1 ≤ Wi.card := by
      have := Multiset.toFinset_card_le Wi; rw [hWi_toF_eq, hSi_eq] at this; exact this
    have hWi_card : Wi.card = q - 1 := by omega
    have hA_ab1 : A.count a + A.count b = 1 := by omega
    have hB_ab1 : B.count a + B.count b = 1 := by omega
    have hWi_sf : ∀ u, Wi.count u ≤ 1 := count_le_one_of_toFinset_card_eq (by rw [hWi_toF_eq, hSi_eq, hWi_card])
    have ha_not : a ∉ Wi := fun h => (Multiset.mem_filter.mp h).2.1 rfl
    have hb_not : b ∉ Wi := fun h => (Multiset.mem_filter.mp h).2.2 rfl
    have hA_eq : (A.count a = 1 ∧ A.count b = 0 ∧ B.count a = 0 ∧ B.count b = 1) ∨
        (A.count a = 0 ∧ A.count b = 1 ∧ B.count a = 1 ∧ B.count b = 0) := by omega
    refine ⟨hSi_eq, hPO_eq_Si, ?_⟩
    rcases hA_eq with ⟨ha1, hb0, hba0, hbb1⟩ | ⟨ha0, hb1, hba1, hbb0⟩
    · refine ⟨true, Wi, ?_, hWi_card, hWi_sf, ha_not, hb_not, hWi_toF_eq⟩
      have hA1 : A = Wi + {a} := multiset_eq_filter_add_singleton A A hab (fun _ _ _ => rfl) ha1 hb0
      have hB1 : B = Wi + {b} := by
        have hWi_comm : Wi = A.filter (fun x => x ≠ b ∧ x ≠ a) :=
          Multiset.filter_congr (fun _ _ => and_comm)
        rw [hWi_comm]
        exact multiset_eq_filter_add_singleton A B hab.symm (fun x hxb hxa => hco x hxa hxb) hbb1 hba0
      rw [hAB, hA1, hB1]; rfl
    · refine ⟨false, Wi, ?_, hWi_card, hWi_sf, ha_not, hb_not, hWi_toF_eq⟩
      have hA1 : A = Wi + {b} := by
        have hWi_comm : Wi = A.filter (fun x => x ≠ b ∧ x ≠ a) :=
          Multiset.filter_congr (fun _ _ => and_comm)
        rw [hWi_comm]
        exact multiset_eq_filter_add_singleton A A hab.symm (fun _ _ _ => rfl) hb1 ha0
      have hB1 : B = Wi + {a} := multiset_eq_filter_add_singleton A B hab hco hba1 hbb0
      rw [hAB, hA1, hB1]; exact Multiset.pair_comm _ _
  · -- Larger parts (`2 < L[i].card`): `|S_i| = 2`, tight projection, `BdrySupp`.
    intro i hgt2
    have hUi : IsUniform q L[i] := isUniform_of_le hF (hpart_le i)
    have hUi' : IsUniform q (mergeFamily a b L[i]) := isUniform_merge a b hUi
    have hEven_i : Even L[i].card := by
      have h := (closed_balanced (by omega) hUi' (hpart_min' i).2.1).2
      rwa [card_mergeFamily] at h
    have hpeq := hpart_eq i
    have hs2 : 2 ≤ (S_i i).card := by
      by_contra hlt
      have hIH := ihO L[i] ({a, b} ∪ S_i i) hUi (hpart_ne i) (hpart_noCl i) (hBdry_part i)
      have heta : eta2 q L[i].card = 4 := by
        unfold eta2; split_ifs with h
        · exact absurd hEven_i (Nat.not_even_iff_odd.mpr h.2)
        · rfl
      have hOeq : usedVerts L[i] \ ({a, b} ∪ S_i i) = O_i i := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, O_i, S_i, partOther, Finset.mem_inter]
        constructor
        · rintro ⟨hx, hnot⟩
          have h1 : x ∉ ({a, b} : Finset ℕ) := fun h => hnot (Or.inl h)
          have h2 : ¬ ((x ∈ usedVerts L[i] ∧ x ∉ ({a, b} : Finset ℕ)) ∧ x ∈ shared) := fun h => hnot (Or.inr h)
          exact ⟨⟨hx, h1⟩, fun hsh => h2 ⟨⟨hx, h1⟩, hsh⟩⟩
        · rintro ⟨⟨hx, h1⟩, hnotsh⟩
          exact ⟨hx, fun h => h.elim h1 (fun h2 => hnotsh h2.2)⟩
      rw [hOeq, heta] at hIH; omega
    have hIH := ihC (mergeFamily a b L[i]) hUi' (hpart_min' i) (by rwa [card_mergeFamily])
    rw [card_mergeFamily, hv_merge i] at hIH
    have hSi_eq2 : (S_i i).card = 2 := by omega
    have hTight_i : IsTight q (mergeFamily a b L[i]) := by
      refine ⟨hUi', hpart_min' i, by rwa [card_mergeFamily], ?_⟩
      rw [card_mergeFamily, hv_merge i]; omega
    exact ⟨hSi_eq2, hTight_i, hBdry_part i⟩

/-- First strong induction: every block of a tight family (`q ∈ {4, 5}`) is squarefree (`count ≤ 1`). -/
lemma tight_squarefree {q : ℕ} (hq : q = 4 ∨ q = 5) :
    ∀ (n : ℕ) (F : SignedFamily), F.card ≤ n → IsTight q F →
      ∀ sb ∈ F, ∀ u, sb.2.count u ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro F hcard hT
    have := hT.2.2.1; omega
  | succ n ih =>
    intro F hcard hT sb hsb u
    obtain ⟨W, a, b, htwin⟩ := tight_has_twin hq hT
    obtain ⟨L, _, hLsum, _, hpart, _, h2blk, hbig⟩ := tight_merge_equality hq hT htwin
    rw [← hLsum] at hsb
    obtain ⟨M, hML, hsbM⟩ := mem_list_sum_multiset hsb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hML
    let idx : Fin L.length := ⟨i, hi⟩
    have hEv : Even L[idx].card := by
      have hLi_le : L[idx] ≤ F := by rw [← hLsum]; exact List.le_sum_of_mem (List.getElem_mem hi)
      have hUi' := isUniform_merge a b (isUniform_of_le hT.1 hLi_le)
      have h := (closed_balanced (by omega) hUi' (hpart idx).2.2.2.1.2.1).2
      rwa [card_mergeFamily] at h
    by_cases hgt2 : 2 < L[idx].card
    · obtain ⟨_, hT', _⟩ := hbig idx hgt2
      have hlt : (mergeFamily a b L[idx]).card ≤ n := by
        rw [card_mergeFamily]; have := (hpart idx).1; omega
      have hmem' : (sb.1, sb.2.map (mergeFn a b)) ∈ mergeFamily a b L[idx] :=
        Multiset.mem_map_of_mem _ hsbM
      have hsf' := ih (mergeFamily a b L[idx]) hlt hT' _ hmem' (mergeFn a b u)
      dsimp only at hsf'
      have hle : sb.2.count u ≤ (sb.2.map (mergeFn a b)).count (mergeFn a b u) := by
        by_cases hub : u = b
        · subst hub; simp only [mergeFn, ↓reduceIte]
          rw [count_map_mergeFn_self htwin.1]; omega
        · by_cases hua : u = a
          · subst hua; simp only [mergeFn, htwin.1, ↓reduceIte]
            rw [count_map_mergeFn_self htwin.1]; omega
          · simp only [mergeFn, hub, ↓reduceIte]
            rw [count_map_mergeFn_other hua hub]
      omega
    · have hcard2 : L[idx].card = 2 := by
        have hpos : 0 < L[idx].card := Multiset.card_pos.mpr (hpart idx).2.1
        rcases hEv with ⟨k, hk⟩; omega
      obtain ⟨_, _, s, Wi, hLi_eq, _, hWi_sf, ha_not, hb_not, _⟩ := h2blk idx hcard2
      change sb ∈ L[idx] at hsbM
      rw [hLi_eq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsbM
      rcases hsbM with rfl | rfl
      · dsimp only; rw [Multiset.count_add, Multiset.count_singleton]
        by_cases hua : u = a
        · subst hua; simp [Multiset.count_eq_zero.mpr ha_not]
        · simp [hua]; exact hWi_sf u
      · dsimp only; rw [Multiset.count_add, Multiset.count_singleton]
        by_cases hub : u = b
        · subst hub; simp [Multiset.count_eq_zero.mpr hb_not]
        · simp [hub]; exact hWi_sf u

/-- Corollary of `tight_squarefree`: in a tight family (`q ∈ {4, 5}`), NO block contains both apices
of any twin pair! -/
lemma tight_no_both_apices {q : ℕ} (hq : q = 4 ∨ q = 5) {F : SignedFamily} (hT : IsTight q F)
    {W : Multiset ℕ} {a b : ℕ} (htwin : HasTwinWith F W a b) :
    ∀ sb ∈ F, ¬ (a ∈ sb.2 ∧ b ∈ sb.2) := by
  intro sb hsb ⟨ha, hb⟩
  obtain ⟨L, _, hLsum, _, hpart, _, h2blk, hbig⟩ := tight_merge_equality hq hT htwin
  rw [← hLsum] at hsb
  obtain ⟨M, hML, hsbM⟩ := mem_list_sum_multiset hsb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hML
  let idx : Fin L.length := ⟨i, hi⟩
  have hEv : Even L[idx].card := by
    have hLi_le : L[idx] ≤ F := by rw [← hLsum]; exact List.le_sum_of_mem (List.getElem_mem hi)
    have hUi' := isUniform_merge a b (isUniform_of_le hT.1 hLi_le)
    have h := (closed_balanced (by omega) hUi' (hpart idx).2.2.2.1.2.1).2
    rwa [card_mergeFamily] at h
  by_cases hgt2 : 2 < L[idx].card
  · obtain ⟨_, hT', _⟩ := hbig idx hgt2
    have hmem' : (sb.1, sb.2.map (mergeFn a b)) ∈ mergeFamily a b L[idx] :=
      Multiset.mem_map_of_mem _ hsbM
    have hsf' := tight_squarefree hq (mergeFamily a b L[idx]).card (mergeFamily a b L[idx]) le_rfl hT' _ hmem' a
    dsimp only at hsf'
    rw [count_map_mergeFn_self htwin.1] at hsf'
    have h1 := Multiset.count_pos.mpr ha
    have h2 := Multiset.count_pos.mpr hb
    omega
  · have hcard2 : L[idx].card = 2 := by
      have hpos : 0 < L[idx].card := Multiset.card_pos.mpr (hpart idx).2.1
      rcases hEv with ⟨k, hk⟩; omega
    obtain ⟨_, _, s, Wi, hLi_eq, _, _, ha_not, hb_not, _⟩ := h2blk idx hcard2
    change sb ∈ L[idx] at hsbM
    rw [hLi_eq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsbM
    rcases hsbM with rfl | rfl
    · dsimp only at hb; rw [Multiset.mem_add, Multiset.mem_singleton] at hb
      rcases hb with h | h
      · exact hb_not h
      · exact htwin.1.symm h
    · dsimp only at ha; rw [Multiset.mem_add, Multiset.mem_singleton] at ha
      rcases ha with h | h
      · exact ha_not h
      · exact htwin.1 h

/-- Step 2 (Separation property): in a tight merge partition (`q ∈ {4, 5}`), a larger part `i`
cannot have both of its shared symbols contained in the same 2-block part `j`. -/
lemma tight_large_not_share_both_with_pair {q : ℕ} (hq : q = 4 ∨ q = 5) {F : SignedFamily}
    (hT : IsTight q F) {a b : ℕ} (hab : a ≠ b)
    (L : List SignedFamily) (hLsum : L.sum = F)
    (hNoBoth : ∀ sb ∈ F, ¬ (a ∈ sb.2 ∧ b ∈ sb.2))
    (i j : Fin L.length) (hij : i ≠ j)
    (S_i : Finset ℕ) (hSi_card : S_i.card = 2)
    (hSi_disj : a ∉ S_i ∧ b ∉ S_i)
    (hBdry_i : BdrySupp L[i] ({a, b} ∪ S_i))
    (hOnly_ij : ∀ x ∈ S_i, ∀ k : Fin L.length, k ≠ i → k ≠ j → x ∉ usedVerts L[k])
    (s : Bool) (Wj : Multiset ℕ)
    (hLj_eq : L[j] = {(s, Wj + {a}), (!s, Wj + {b})})
    (hWj_sf : ∀ u, Wj.count u ≤ 1) (ha_Wj : a ∉ Wj)
    (hSi_sub_Wj : S_i ⊆ Wj.toFinset) : False := by
  have hSF := tight_squarefree hq F.card F le_rfl hT
  have hLi_le : L[i] ≤ F := by rw [← hLsum]; exact List.le_sum_of_mem (List.getElem_mem i.2)
  have hUi : IsUniform q L[i] := isUniform_of_le hT.1 hLi_le
  -- `boundary L[i] a a = 0` and `boundary L[i] a b = 0`:
  have hbaa : boundary L[i] a a = 0 := by
    unfold boundary; refine multiset_map_sum_eq_zero fun sb hsb => ?_
    have hc : sb.2.count a ≤ 1 := hSF sb (Multiset.mem_of_le hLi_le hsb) a
    unfold ordPairCount; simp only [↓reduceIte]
    have h01 : (sb.2.count a : ℤ) = 0 ∨ (sb.2.count a : ℤ) = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  have hbab : boundary L[i] a b = 0 := by
    unfold boundary; refine multiset_map_sum_eq_zero fun sb hsb => ?_
    have hnb := hNoBoth sb (Multiset.mem_of_le hLi_le hsb)
    unfold ordPairCount; simp only [hab, ↓reduceIte]
    by_cases ha : a ∈ sb.2
    · have hb : b ∉ sb.2 := fun hb => hnb ⟨ha, hb⟩
      simp [Multiset.count_eq_zero.mpr hb]
    · simp [Multiset.count_eq_zero.mpr ha]
  -- For each `x ∈ S_i`, `boundary L[i] a x = - signVal s`:
  have hbx : ∀ x ∈ S_i, boundary L[i] a x = - signVal s := by
    intro x hx
    have hxa : x ≠ a := fun h => hSi_disj.1 (h ▸ hx)
    have hxb : x ≠ b := fun h => hSi_disj.2 (h ▸ hx)
    have hsum0 : ∑ k : Fin L.length, boundary L[k] a x = 0 := by
      have h1 := hT.2.1.2.1 a x
      rw [← hLsum, boundary_sum_list, list_sum_eq_fin_sum] at h1
      have h2 : ∑ k : Fin (L.map (fun G => boundary G a x)).length,
          (L.map (fun G => boundary G a x))[k] = ∑ k : Fin L.length, boundary L[k] a x := by
        refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun k _ => by simp
      rwa [h2] at h1
    have hsum_ij : boundary L[i] a x + boundary L[j] a x = 0 := by
      have hpair : ({i, j} : Finset (Fin L.length)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair] at hsum0
      · rwa [Finset.sum_pair hij] at hsum0
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [boundary_comm]
        exact boundary_eq_zero_of_not_mem_usedVerts (hOnly_ij x hx k hk.1 hk.2)
    have hLj_val : boundary L[j] a x = signVal s := by
      rw [hLj_eq, boundary_pair]
      simp only [ordPairCount, Ne.symm hxa, ↓reduceIte, signVal_neg]
      have hxW : Wj.count x = 1 := by
        have h1 : 1 ≤ Wj.count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hSi_sub_Wj hx))
        have h2 := hWj_sf x; omega
      have haW : Wj.count a = 0 := Multiset.count_eq_zero.mpr ha_Wj
      simp only [Multiset.count_add, hxW, haW, Multiset.count_singleton_self,
        multiset_count_singleton_ne hxa.symm, multiset_count_singleton_ne hab.symm,
        multiset_count_singleton_ne hxb.symm]
      ring
    linarith
  -- Sum over `S = usedVerts L[i] ∪ S_i` and apply `degree_identity`:
  let S : Finset ℕ := usedVerts L[i] ∪ S_i
  have hdeg := degree_identity (by omega : 1 ≤ q) hUi (S := S) Finset.subset_union_left a
  have hsum_eq : ∑ y ∈ S, boundary L[i] a y = -2 * signVal s := by
    have hSi_sub_S : S_i ⊆ S := Finset.subset_union_right
    rw [← Finset.sum_subset hSi_sub_S]
    · rw [Finset.sum_congr rfl hbx, Finset.sum_const, hSi_card, nsmul_eq_mul]; push_cast; ring
    · intro y _ hyNot
      by_cases hya : y = a
      · subst hya; exact hbaa
      · by_cases hyb : y = b
        · subst hyb; exact hbab
        · exact hBdry_i a y (Or.inr (by simp [hya, hyb, hyNot]))
  rw [hsum_eq] at hdeg
  -- `(q - 1) * signedCount L[i] a = -2 * signVal s`, impossible for `q ∈ {4, 5}`!
  have hs_pm : signVal s = 1 ∨ signVal s = -1 := by cases s <;> simp [signVal]
  rcases hq with rfl | rfl <;> rcases hs_pm with hs' | hs' <;> rw [hs'] at hdeg <;> norm_num at hdeg <;> omega

set_option maxHeartbeats 2400000 in
/-- Step 3 (Lifting twins in tight families for `q ∈ {4, 5}`):
Every block `sb` of a tight family `F` (`q ∈ {4, 5}`) belongs to a twin pair in `F`! -/
theorem tight_every_block_has_twin {q : ℕ} (hq : q = 4 ∨ q = 5) :
    ∀ (n : ℕ) (F : SignedFamily), F.card ≤ n → IsTight q F →
      ∀ sb ∈ F, ∃ W a b, HasTwinWith F W a b ∧
        (sb = (true, W + {a}) ∨ sb = (false, W + {b})) := by
  intro n
  induction n with
  | zero => intro F hcard hT; have := hT.2.2.1; omega
  | succ n ih =>
    intro F hcard hT sb hsb
    obtain ⟨W₀, a, b, htwin0⟩ := tight_has_twin hq hT
    have hab : a ≠ b := htwin0.1
    obtain ⟨L, _, hLsum, _, hpart, hsh2, h2blk, hbig⟩ := tight_merge_equality hq hT htwin0
    have hSF_F := tight_squarefree hq F.card F le_rfl hT
    have hNoBoth_F := tight_no_both_apices hq hT htwin0
    rw [← hLsum] at hsb
    obtain ⟨M, hML, hsbM⟩ := mem_list_sum_multiset hsb
    obtain ⟨i_nat, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hML
    let idx : Fin L.length := ⟨i_nat, hi_lt⟩
    have hLi_le : L[idx] ≤ F := by rw [← hLsum]; exact List.le_sum_of_mem (List.getElem_mem hi_lt)
    have hEv : Even L[idx].card := by
      have hUi' := isUniform_merge a b (isUniform_of_le hT.1 hLi_le)
      have h := (closed_balanced (by omega) hUi' (hpart idx).2.2.2.1.2.1).2
      rwa [card_mergeFamily] at h
    by_cases hgt2 : 2 < L[idx].card
    · -- Larger part `L[idx]`: project to tight `G = mergeFamily a b L[idx]` with `G.card ≤ n`.
      obtain ⟨hSi_card_raw, hTG, hBdry_i_raw⟩ := hbig idx hgt2
      set G := mergeFamily a b L[idx]
      have hG_le_n : G.card ≤ n := by rw [card_mergeFamily]; have := (hpart idx).1; omega
      have hsb'_mem : (sb.1, sb.2.map (mergeFn a b)) ∈ G := Multiset.mem_map_of_mem _ hsbM
      obtain ⟨W', P, Q, htwG, hsb'_eq⟩ := ih G hG_le_n hTG _ hsb'_mem
      clear hbig h2blk hpart hsh2 hLsum ih hcard hEv hgt2 hG_le_n htwin0
      let S_idx_val : Finset ℕ := (usedVerts L[idx] \ ({a, b} : Finset ℕ)) ∩
        ((usedVerts F \ {a, b}).filter (fun x =>
          2 ≤ (Finset.univ.filter (fun i : Fin L.length => x ∈ usedVerts L[i] \ ({a, b} : Finset ℕ))).card))
      have hSi_card_v : S_idx_val.card = 2 := hSi_card_raw
      have hBdry_i_v : BdrySupp L[idx] ({a, b} ∪ S_idx_val) := hBdry_i_raw
      clear hSi_card_raw hBdry_i_raw
      revert hSi_card_v hBdry_i_v
      generalize S_idx_val = S_idx
      intro hSi_card hBdry_i
      have hPQ : P ≠ Q := htwG.1
      have hSF_G := tight_squarefree hq G.card G le_rfl hTG
      -- `b` never occurs in `G`:
      have hb_not_G : ∀ sbG ∈ G, b ∉ sbG.2 := fun sbG hsbG hbG => by
        rcases Multiset.mem_map.mp hsbG with ⟨t, _, rfl⟩
        exact absurd (Multiset.count_pos.mpr hbG) (by rw [count_map_mergeFn_merged hab]; omega)
      have hPb : P ≠ b := fun h => hb_not_G _ htwG.2.1 (by simp [h])
      have hQb : Q ≠ b := fun h => hb_not_G _ htwG.2.2 (by simp [h])
      have hW'card : W'.card = q - 1 := by
        have := hTG.1 _ htwG.2.1; dsimp only at this; rw [Multiset.card_add] at this; simp at this; omega
      have hP_not_W' : P ∉ W' := fun hPW => by
        have := hSF_G _ htwG.2.1 P; dsimp only at this
        rw [Multiset.count_add, Multiset.count_singleton_self] at this
        have := Multiset.count_pos.mpr hPW; omega
      have hQ_not_W' : Q ∉ W' := fun hQW => by
        have := hSF_G _ htwG.2.2 Q; dsimp only at this
        rw [Multiset.count_add, Multiset.count_singleton_self] at this
        have := Multiset.count_pos.mpr hQW; omega
      -- Lift the two blocks of `htwG` back to `L[idx]`:
      obtain ⟨A_orig, hA_mem, hA_map⟩ : ∃ A_orig : Multiset ℕ,
          (true, A_orig) ∈ L[idx] ∧ A_orig.map (mergeFn a b) = W' + {P} ∧
          (sb.1 = true → A_orig = sb.2) := by
        rcases hsb'_eq with h1 | h2
        · injection h1 with hs1 hB1
          exact ⟨sb.2, by rwa [← hs1], hB1, fun _ => rfl⟩
        · injection h2 with hs2 _
          rcases Multiset.mem_map.mp htwG.2.1 with ⟨⟨s₁, A₁⟩, hA₁, hEq⟩
          injection hEq with hs₁ hB₁
          subst hs₁
          exact ⟨A₁, hA₁, hB₁, fun h => by rw [hs2] at h; cases h⟩
      obtain ⟨B_orig, hB_mem, hB_map⟩ : ∃ B_orig : Multiset ℕ,
          (false, B_orig) ∈ L[idx] ∧ B_orig.map (mergeFn a b) = W' + {Q} ∧
          (sb.1 = false → B_orig = sb.2) := by
        rcases hsb'_eq with h1 | h2
        · injection h1 with hs1 _
          rcases Multiset.mem_map.mp htwG.2.2 with ⟨⟨s₂, B₂⟩, hB₂, hEq⟩
          injection hEq with hs₂ hB₂eq
          subst hs₂
          exact ⟨B₂, hB₂, hB₂eq, fun h => by rw [hs1] at h; cases h⟩
        · injection h2 with hs2 hB2
          exact ⟨sb.2, by rwa [← hs2], hB2, fun _ => rfl⟩
      rcases hA_map with ⟨hA_map, hA_sb⟩
      rcases hB_map with ⟨hB_map, hB_sb⟩
      have hsb_in_AB : sb = (true, A_orig) ∨ sb = (false, B_orig) := by
        rcases sb with ⟨s_sb, B_sb⟩
        cases s_sb
        · right; simp [hB_sb rfl]
        · left; simp [hA_sb rfl]
      -- Helper: if `A_orig = W_l + {p_l}` and `B_orig = W_l + {q_l}` with `p_l ≠ q_l`, we are DONE!
      have hFinish : ∀ (W_l : Multiset ℕ) (p_l q_l : ℕ),
          A_orig = W_l + {p_l} → B_orig = W_l + {q_l} →
          ∃ W₁ a₁ b₁, HasTwinWith F W₁ a₁ b₁ ∧ (sb = (true, W₁ + {a₁}) ∨ sb = (false, W₁ + {b₁})) := by
        intro W_l p_l q_l hAe hBe
        have hpq : p_l ≠ q_l := by
          intro heq; subst heq
          exact no_identical_opp_of_minimal hT.2.1 hT.2.2.1
            ⟨W_l + {p_l}, Multiset.mem_of_le hLi_le (hAe ▸ hA_mem),
              Multiset.mem_of_le hLi_le (hBe ▸ hB_mem)⟩
        refine ⟨W_l, p_l, q_l,
          ⟨hpq, Multiset.mem_of_le hLi_le (hAe ▸ hA_mem), Multiset.mem_of_le hLi_le (hBe ▸ hB_mem)⟩, ?_⟩
        rcases hsb_in_AB with rfl | rfl
        · left; rw [hAe]
        · right; rw [hBe]
      -- Helper to recover a preimage multiset from its `mergeFn a b` image when `a` has count 0 or 1:
      have hLift_count : ∀ (M M' : Multiset ℕ), M.map (mergeFn a b) = M' →
          (∀ x, x ≠ a → x ≠ b → M.count x = M'.count x) ∧ M.count a + M.count b = M'.count a := by
        intro M M' hM
        exact ⟨fun x hxa hxb => by rw [← count_map_mergeFn_other hxa hxb M, hM],
               by rw [← count_map_mergeFn_self hab M, hM]⟩
      by_cases ha_W' : a ∉ W'
      · -- Subcase 3a: `a ∉ W'`, so `W'` lifts identically in both `A_orig` and `B_orig`!
        have hb_W' : b ∉ W' := fun hbW => hb_not_G _ htwG.2.1 (Multiset.mem_add.mpr (Or.inl hbW))
        have hLA := hLift_count A_orig (W' + {P}) hA_map
        have hLB := hLift_count B_orig (W' + {Q}) hB_map
        -- Determine the lifted apex `p_l` of `P` in `A_orig` and `q_l` of `Q` in `B_orig`:
        have hP_lift : ∃ p_l, A_orig = W' + {p_l} := by
          by_cases hPa : P = a
          · rw [hPa] at hLA
            have h1 : A_orig.count a + A_orig.count b = 1 := by
              rw [hLA.2, Multiset.count_add, Multiset.count_eq_zero.mpr ha_W', Multiset.count_singleton_self]
            have hcases : (A_orig.count a = 1 ∧ A_orig.count b = 0) ∨
                (A_orig.count a = 0 ∧ A_orig.count b = 1) := by omega
            rcases hcases with ⟨h1a, h0b⟩ | ⟨h0a, h1b⟩
            · refine ⟨a, ?_⟩; ext z; rw [Multiset.count_add]
              by_cases hza : z = a
              · subst z; rw [Multiset.count_eq_zero.mpr ha_W', Multiset.count_singleton_self, h1a]
              · by_cases hzb : z = b
                · subst z; rw [Multiset.count_eq_zero.mpr hb_W', multiset_count_singleton_ne hab, h0b]
                · rw [hLA.1 z hza hzb, Multiset.count_add]
            · refine ⟨b, ?_⟩; ext z; rw [Multiset.count_add]
              by_cases hza : z = a
              · subst z; rw [Multiset.count_eq_zero.mpr ha_W', multiset_count_singleton_ne hab.symm, h0a]
              · by_cases hzb : z = b
                · subst z; rw [Multiset.count_eq_zero.mpr hb_W', Multiset.count_singleton_self, h1b]
                · rw [hLA.1 z hza hzb, Multiset.count_add,
                    multiset_count_singleton_ne (Ne.symm hza), multiset_count_singleton_ne (Ne.symm hzb)]
          · refine ⟨P, ?_⟩; ext z
            by_cases hza : z = a
            · subst z
              have h0 : A_orig.count a + A_orig.count b = 0 := by
                rw [hLA.2, Multiset.count_add, Multiset.count_eq_zero.mpr ha_W',
                  multiset_count_singleton_ne hPa]
              rw [Multiset.count_add, Multiset.count_eq_zero.mpr ha_W',
                multiset_count_singleton_ne hPa]; omega
            · by_cases hzb : z = b
              · subst z
                have h0 : A_orig.count a + A_orig.count b = 0 := by
                  rw [hLA.2, Multiset.count_add, Multiset.count_eq_zero.mpr ha_W',
                    multiset_count_singleton_ne hPa]
                rw [Multiset.count_add, Multiset.count_eq_zero.mpr hb_W',
                  multiset_count_singleton_ne hPb]; omega
              · exact hLA.1 z hza hzb
        have hQ_lift : ∃ q_l, B_orig = W' + {q_l} := by
          by_cases hQa : Q = a
          · rw [hQa] at hLB
            have h1 : B_orig.count a + B_orig.count b = 1 := by
              rw [hLB.2, Multiset.count_add, Multiset.count_eq_zero.mpr ha_W', Multiset.count_singleton_self]
            have hcases : (B_orig.count a = 1 ∧ B_orig.count b = 0) ∨
                (B_orig.count a = 0 ∧ B_orig.count b = 1) := by omega
            rcases hcases with ⟨h1a, h0b⟩ | ⟨h0a, h1b⟩
            · refine ⟨a, ?_⟩; ext z; rw [Multiset.count_add]
              by_cases hza : z = a
              · subst z; rw [Multiset.count_eq_zero.mpr ha_W', Multiset.count_singleton_self, h1a]
              · by_cases hzb : z = b
                · subst z; rw [Multiset.count_eq_zero.mpr hb_W', multiset_count_singleton_ne hab, h0b]
                · rw [hLB.1 z hza hzb, Multiset.count_add]
            · refine ⟨b, ?_⟩; ext z; rw [Multiset.count_add]
              by_cases hza : z = a
              · subst z; rw [Multiset.count_eq_zero.mpr ha_W', multiset_count_singleton_ne hab.symm, h0a]
              · by_cases hzb : z = b
                · subst z; rw [Multiset.count_eq_zero.mpr hb_W', Multiset.count_singleton_self, h1b]
                · rw [hLB.1 z hza hzb, Multiset.count_add,
                    multiset_count_singleton_ne (Ne.symm hza), multiset_count_singleton_ne (Ne.symm hzb)]
          · refine ⟨Q, ?_⟩; ext z
            by_cases hza : z = a
            · subst z
              have h0 : B_orig.count a + B_orig.count b = 0 := by
                rw [hLB.2, Multiset.count_add, Multiset.count_eq_zero.mpr ha_W',
                  multiset_count_singleton_ne hQa]
              rw [Multiset.count_add, Multiset.count_eq_zero.mpr ha_W',
                multiset_count_singleton_ne hQa]; omega
            · by_cases hzb : z = b
              · subst z
                have h0 : B_orig.count a + B_orig.count b = 0 := by
                  rw [hLB.2, Multiset.count_add, Multiset.count_eq_zero.mpr ha_W',
                    multiset_count_singleton_ne hQa]
                rw [Multiset.count_add, Multiset.count_eq_zero.mpr hb_W',
                  multiset_count_singleton_ne hQb]; omega
              · exact hLB.1 z hza hzb
        obtain ⟨p_l, hp_l⟩ := hP_lift
        obtain ⟨q_l, hq_l⟩ := hQ_lift
        exact hFinish W' p_l q_l hp_l hq_l
      · -- Subcase 3b: `a ∈ W'`. Write `W' = C + {a}` with `C.card = q - 2`, `a, b ∉ C`, `P, Q ∉ {a, b}`.
        push Not at ha_W'
        let C := W'.erase a
        have hW'eq : W' = C + {a} := by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha_W']
        have hC_card : C.card = q - 2 := by
          have := congrArg Multiset.card hW'eq; rw [Multiset.card_add] at this; simp at this; omega
        have ha_C : a ∉ C := fun haC => by
          have h1 := hSF_G _ htwG.2.1 a; dsimp only at h1
          rw [hW'eq] at h1
          have := Multiset.count_pos.mpr haC
          simp only [Multiset.count_add, Multiset.count_singleton_self] at h1; omega
        have hb_C : b ∉ C := fun hbC =>
          hb_not_G _ htwG.2.1 (Multiset.mem_add.mpr (Or.inl (hW'eq ▸ Multiset.mem_add.mpr (Or.inl hbC))))
        have hPa : P ≠ a := fun h => hP_not_W' (h ▸ ha_W')
        have hQa : Q ≠ a := fun h => hQ_not_W' (h ▸ ha_W')
        have hP_C : P ∉ C := fun h => hP_not_W' (hW'eq ▸ Multiset.mem_add.mpr (Or.inl h))
        have hQ_C : Q ∉ C := fun h => hQ_not_W' (hW'eq ▸ Multiset.mem_add.mpr (Or.inl h))
        have hC_sf : ∀ u, C.count u ≤ 1 := fun u => by
          have := hSF_G _ htwG.2.1 u; dsimp only at this
          rw [hW'eq, Multiset.count_add, Multiset.count_add] at this; omega
        -- Lift `A_orig` and `B_orig`: each lifts `a` to either `a` or `b`!
        have hLift_body : ∀ (M : Multiset ℕ) (X : ℕ), X ≠ a → X ≠ b →
            M.map (mergeFn a b) = C + {a} + {X} →
            (M = C + {a} + {X}) ∨ (M = C + {b} + {X}) := by
          intro M X hXa hXb hM
          have hL := hLift_count M (C + {a} + {X}) hM
          have h1 : M.count a + M.count b = 1 := by
            rw [hL.2, Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr ha_C,
              Multiset.count_singleton_self, multiset_count_singleton_ne hXa]
          have hcases : (M.count a = 1 ∧ M.count b = 0) ∨ (M.count a = 0 ∧ M.count b = 1) := by omega
          rcases hcases with ⟨h1a, h0b⟩ | ⟨h0a, h1b⟩
          · left; ext z
            by_cases hza : z = a
            · subst z
              rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr ha_C,
                Multiset.count_singleton_self, multiset_count_singleton_ne hXa, h1a]
            · by_cases hzb : z = b
              · subst z
                rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr hb_C,
                  multiset_count_singleton_ne hab, multiset_count_singleton_ne hXb, h0b]
              · exact hL.1 z hza hzb
          · right; ext z
            by_cases hza : z = a
            · subst z
              rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr ha_C,
                multiset_count_singleton_ne hab.symm, multiset_count_singleton_ne hXa, h0a]
            · by_cases hzb : z = b
              · subst z
                rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr hb_C,
                  Multiset.count_singleton_self, multiset_count_singleton_ne hXb, h1b]
              · rw [hL.1 z hza hzb, Multiset.count_add, Multiset.count_add,
                  Multiset.count_add, Multiset.count_add,
                  multiset_count_singleton_ne (Ne.symm hza), multiset_count_singleton_ne (Ne.symm hzb)]
        have hAlift := hLift_body A_orig P hPa hPb (hW'eq ▸ hA_map)
        have hBlift := hLift_body B_orig Q hQa hQb (hW'eq ▸ hB_map)
        -- Factored opposite-lift handler (works symmetrically for `(ap1, ap2) = (a, b)` or `(b, a)`):
        have hStep3 : ∀ (ap1 ap2 : ℕ), ap1 ≠ ap2 →
            ({ap1, ap2} : Finset ℕ) = {a, b} →
            A_orig = C + {ap1} + {P} → B_orig = C + {ap2} + {Q} →
            ∃ W₁ a₁ b₁, HasTwinWith F W₁ a₁ b₁ ∧
              (sb = (true, W₁ + {a₁}) ∨ sb = (false, W₁ + {b₁})) := by
          intro ap1 ap2 hap12 hpair_ab hA_eq hB_eq
          have hP_ap1 : P ≠ ap1 := fun h => by
            have : ap1 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact hPa h; exact hPb h]
          have hP_ap2 : P ≠ ap2 := fun h => by
            have : ap2 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact hPa h; exact hPb h]
          have hQ_ap1 : Q ≠ ap1 := fun h => by
            have : ap1 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact hQa h; exact hQb h]
          have hQ_ap2 : Q ≠ ap2 := fun h => by
            have : ap2 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact hQa h; exact hQb h]
          have hap1_C : ap1 ∉ C := fun h => by
            have : ap1 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact ha_C h; exact hb_C h]
          have hap2_C : ap2 ∉ C := fun h => by
            have : ap2 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact ha_C h; exact hb_C h]
          -- Claim 1: Some `c ∈ C` occurs with `a` in a block of `G` other than `+(W' + {P}), -(W' + {Q})`.
          have hRec_c : ∃ c ∈ C, ∃ sb_o ∈ G - twinPairBlocks W' P Q, a ∈ sb_o.2 ∧ c ∈ sb_o.2 := by
            by_contra hno
            push Not at hno
            -- Then in `L[idx]`, for every `c ∈ C`, ONLY `(true, A_orig)` contains both `ap1` and `c`!
            have hP0_le_L : {(true, A_orig), (false, B_orig)} ≤ L[idx] := by
              rw [Multiset.le_iff_count]; intro t
              by_cases h1 : t = (true, A_orig)
              · subst h1
                have hne : (true, A_orig) ≠ (false, B_orig) := by simp
                simp [hne]; exact Multiset.count_pos.mpr hA_mem
              · by_cases h2 : t = (false, B_orig)
                · subst h2
                  have hne : (false, B_orig) ≠ (true, A_orig) := by simp
                  simp [hne]; exact Multiset.count_pos.mpr hB_mem
                · simp [h1, h2]
            have hRest_map : mergeFamily a b (L[idx] - {(true, A_orig), (false, B_orig)}) =
                G - twinPairBlocks W' P Q := by
              have hpair_map : mergeFamily a b {(true, A_orig), (false, B_orig)} = twinPairBlocks W' P Q := by
                simp [mergeFamily, twinPairBlocks, hA_map, hB_map]
              have h1 : mergeFamily a b {(true, A_orig), (false, B_orig)} +
                  mergeFamily a b (L[idx] - {(true, A_orig), (false, B_orig)}) = G := by
                unfold G mergeFamily; rw [← Multiset.map_add, add_tsub_cancel_of_le hP0_le_L]
              rw [hpair_map] at h1
              have hP0G : twinPairBlocks W' P Q ≤ G := by
                rw [← h1]; exact Multiset.le_add_right _ _
              have h2 : twinPairBlocks W' P Q + (G - twinPairBlocks W' P Q) = G :=
                add_tsub_cancel_of_le hP0G
              exact add_left_cancel (h1.trans h2.symm)
            have hbdry_c : ∀ c ∈ C, boundary L[idx] ap1 c = 1 := by
              intro c hc
              have hca : c ≠ a := fun h => ha_C (h ▸ hc)
              have hcb : c ≠ b := fun h => hb_C (h ▸ hc)
              have hcap1 : c ≠ ap1 := fun h => hap1_C (h ▸ hc)
              have hsplitL : L[idx] = {(true, A_orig), (false, B_orig)} +
                  (L[idx] - {(true, A_orig), (false, B_orig)}) := (add_tsub_cancel_of_le hP0_le_L).symm
              rw [hsplitL, boundary_add]
              have hrest0 : boundary (L[idx] - {(true, A_orig), (false, B_orig)}) ap1 c = 0 := by
                unfold boundary; refine multiset_map_sum_eq_zero fun t ht => ?_
                have htG : (t.1, t.2.map (mergeFn a b)) ∈ G - twinPairBlocks W' P Q := by
                  rw [← hRest_map]; exact Multiset.mem_map_of_mem _ ht
                by_cases hta : ap1 ∈ t.2
                · have ha_img : a ∈ t.2.map (mergeFn a b) := by
                    rw [Multiset.mem_map]; refine ⟨ap1, hta, ?_⟩
                    have : ap1 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl <;> simp [mergeFn, hab]
                  have hc_not_img : c ∉ t.2.map (mergeFn a b) := hno c hc _ htG ha_img
                  have hc_not_t : c ∉ t.2 := fun hct => hc_not_img (by
                    rw [Multiset.mem_map]; exact ⟨c, hct, by simp [mergeFn, hcb]⟩)
                  simp [ordPairCount, Ne.symm hcap1, Multiset.count_eq_zero.mpr hc_not_t]
                · simp [ordPairCount, Ne.symm hcap1, Multiset.count_eq_zero.mpr hta]
              rw [hrest0, add_zero, boundary_pair, hA_eq, hB_eq]
              have hc1 : C.count c = 1 := by
                have h1 := Multiset.count_pos.mpr hc; have h2 := hC_sf c; omega
              have hP_ne_c : P ≠ c := fun h => hP_C (h ▸ hc)
              have hQ_ne_c : Q ≠ c := fun h => hQ_C (h ▸ hc)
              simp only [signVal, Bool.false_eq_true, ↓reduceIte, ordPairCount, Ne.symm hcap1,
                Multiset.count_add, Multiset.count_singleton_self,
                Multiset.count_eq_zero.mpr hap1_C, hc1,
                multiset_count_singleton_ne hP_ap1, multiset_count_singleton_ne hP_ne_c,
                multiset_count_singleton_ne hap12.symm, multiset_count_singleton_ne hQ_ap1,
                multiset_count_singleton_ne hQ_ne_c, multiset_count_singleton_ne hcap1.symm]
              norm_num
            -- Every `c ∈ C` must lie in `S_idx`!
            have hC_sub_S : C.toFinset ⊆ S_idx := by
              intro c hc
              have hcC : c ∈ C := Multiset.mem_toFinset.mp hc
              have hbd := hbdry_c c hcC
              by_contra hnotS
              have h0 := hBdry_i ap1 c (Or.inr (by
                intro hmem; rcases Finset.mem_union.mp hmem with h1 | h2
                · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                  rcases h1 with rfl | rfl <;> [exact ha_C hcC; exact hb_C hcC]
                · exact hnotS h2))
              omega
            have hC_toF_card : C.toFinset.card = q - 2 := by
              rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.mpr hC_sf), hC_card]
            have hle2 := (Finset.card_le_card hC_sub_S).trans hSi_card.le
            rw [hC_toF_card] at hle2
            -- `q = 5` is immediately impossible (`3 ≤ 2`); for `q = 4`, `C.toFinset = S_idx` violates `degree_identity`!
            have hq4_eq : q = 4 := by rcases hq with rfl | rfl <;> omega
            subst hq4_eq
            have hC_eq_S : C.toFinset = S_idx :=
              Finset.eq_of_subset_of_card_le hC_sub_S (by rw [hC_toF_card, hSi_card])
            have hUi := isUniform_of_le hT.1 hLi_le
            let S_tot := usedVerts L[idx] ∪ S_idx
            have hdeg := degree_identity (by decide : 1 ≤ 4) hUi (S := S_tot) Finset.subset_union_left ap1
            have hsum_eq : ∑ y ∈ S_tot, boundary L[idx] ap1 y = 2 := by
              rw [← Finset.sum_subset (Finset.subset_union_right : S_idx ⊆ S_tot)]
              · rw [Finset.sum_congr rfl fun y hy => hbdry_c y (Multiset.mem_toFinset.mp (hC_eq_S ▸ hy)),
                  Finset.sum_const, hSi_card]; norm_num
              · intro y _ hyNot
                by_cases hyab : y ∈ ({a, b} : Finset ℕ)
                · by_cases hy1 : y = ap1
                  · subst hy1; unfold boundary; refine multiset_map_sum_eq_zero fun t ht => ?_
                    have hc := hSF_F t (Multiset.mem_of_le hLi_le ht) y
                    unfold ordPairCount; simp only [↓reduceIte]
                    have : (t.2.count y : ℤ) = 0 ∨ (t.2.count y : ℤ) = 1 := by omega
                    rcases this with h | h <;> simp [h]
                  · have hy2 : y = ap2 := by
                      rw [← hpair_ab, Finset.mem_insert, Finset.mem_singleton] at hyab
                      exact hyab.resolve_left hy1
                    subst y; unfold boundary; refine multiset_map_sum_eq_zero fun t ht => ?_
                    have hnb := hNoBoth_F t (Multiset.mem_of_le hLi_le ht)
                    unfold ordPairCount; simp only [hap12, ↓reduceIte]
                    by_cases h1 : ap1 ∈ t.2
                    · have h2 : ap2 ∉ t.2 := fun h2 => hnb (by
                        have h1ab : ap1 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
                        have h2ab : ap2 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
                        simp only [Finset.mem_insert, Finset.mem_singleton] at h1ab h2ab
                        rcases h1ab with rfl | rfl <;> rcases h2ab with rfl | rfl
                        · exact absurd rfl hap12
                        · exact ⟨h1, h2⟩
                        · exact ⟨h2, h1⟩
                        · exact absurd rfl hap12)
                      simp [Multiset.count_eq_zero.mpr h2]
                    · simp [Multiset.count_eq_zero.mpr h1]
                · exact hBdry_i ap1 y (Or.inr (fun hm => (Finset.mem_union.mp hm).elim hyab hyNot))
            rw [hsum_eq] at hdeg; norm_num at hdeg; omega
          -- Claim 2: Merge `P, Q` inside `G` starting with `twinPairBlocks W' P Q`!
          obtain ⟨c₀, hc₀C, sb_o, hsb_o_mem, ha_sbo, hc₀_sbo⟩ := hRec_c
          obtain ⟨LG, hLG2, hLGsum, ⟨h0LG, hLG0⟩, hpartG, hsh2G, h2blkG, hbigG⟩ :=
            tight_merge_equality hq hTG htwG
          have hNoBothG := tight_no_both_apices hq hTG htwG
          have hLG_tail_sum : LG.tail.sum = G - twinPairBlocks W' P Q := by
            cases hLGeq : LG with
            | nil => simp [hLGeq] at hLG2
            | cons hd tl =>
              have hhd : hd = twinPairBlocks W' P Q := by simpa [hLGeq] using hLG0
              have hsum' : hd + tl.sum = G := by simpa [hLGeq] using hLGsum
              rw [hhd] at hsum'
              have hle : twinPairBlocks W' P Q ≤ G := by rw [← hsum']; exact Multiset.le_add_right _ _
              exact add_left_cancel (hsum'.trans (add_tsub_cancel_of_le hle).symm)
          rw [← hLG_tail_sum] at hsb_o_mem
          obtain ⟨Mk, hMk_tail, hsb_o_Mk⟩ := mem_list_sum_multiset hsb_o_mem
          have hMk_mem : ∃ k : Fin LG.length, k.1 ≠ 0 ∧ LG[k] = Mk := by
            cases hLGeq : LG with
            | nil => simp [hLGeq] at hLG2
            | cons hd tl =>
              simp only [hLGeq, List.tail_cons] at hMk_tail
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hMk_tail
              exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, Nat.succ_ne_zero j, rfl⟩
          obtain ⟨k, hk0, hLGk⟩ := hMk_mem
          let i0 : Fin LG.length := ⟨0, h0LG⟩
          have hLGi0 : LG[i0] = twinPairBlocks W' P Q := hLG0
          have hk_ne0 : k ≠ i0 := fun h => hk0 (congrArg Fin.val h)
          have hc₀_neP : c₀ ≠ P := fun h => hP_C (h ▸ hc₀C)
          have hc₀_neQ : c₀ ≠ Q := fun h => hQ_C (h ▸ hc₀C)
          let partOtherG (m : Fin LG.length) : Finset ℕ := usedVerts LG[m] \ ({P, Q} : Finset ℕ)
          let sharedG : Finset ℕ :=
            (usedVerts G \ {P, Q}).filter (fun x =>
              2 ≤ (Finset.univ.filter (fun m : Fin LG.length => x ∈ partOtherG m)).card)
          -- Both `a` and `c₀` lie in `partOtherG 0` and `partOtherG k`, hence in `sharedG`!
          have ha_PO0 : a ∈ partOtherG ⟨0, h0LG⟩ := by
            refine Finset.mem_sdiff.mpr ⟨mem_usedVerts_iff.mpr ⟨(true, W' + {P}), ?_, by simp [hW'eq]⟩,
              by simp [Ne.symm hPa, Ne.symm hQa]⟩
            change (true, W' + {P}) ∈ LG[0]; rw [hLG0]; simp [twinPairBlocks]
          have hc₀_PO0 : c₀ ∈ partOtherG ⟨0, h0LG⟩ := by
            refine Finset.mem_sdiff.mpr ⟨mem_usedVerts_iff.mpr ⟨(true, W' + {P}), ?_,
              Multiset.mem_add.mpr (Or.inl (hW'eq ▸ Multiset.mem_add.mpr (Or.inl hc₀C)))⟩,
              by simp [hc₀_neP, hc₀_neQ]⟩
            change (true, W' + {P}) ∈ LG[0]; rw [hLG0]; simp [twinPairBlocks]
          have ha_POk : a ∈ partOtherG k :=
            Finset.mem_sdiff.mpr ⟨mem_usedVerts_iff.mpr ⟨sb_o, hLGk ▸ hsb_o_Mk, ha_sbo⟩,
              by simp [Ne.symm hPa, Ne.symm hQa]⟩
          have hc₀_POk : c₀ ∈ partOtherG k :=
            Finset.mem_sdiff.mpr ⟨mem_usedVerts_iff.mpr ⟨sb_o, hLGk ▸ hsb_o_Mk, hc₀_sbo⟩,
              by simp [hc₀_neP, hc₀_neQ]⟩
          have hLGk_le : LG[k] ≤ G := by rw [← hLGsum]; exact List.le_sum_of_mem (List.getElem_mem k.2)
          have ha_shG : a ∈ sharedG := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
              ⟨usedVerts_mono hLGk_le (Finset.mem_sdiff.mp ha_POk).1, (Finset.mem_sdiff.mp ha_POk).2⟩, ?_⟩
            have hsub : ({⟨0, h0LG⟩, k} : Finset (Fin LG.length)) ⊆
                Finset.univ.filter (fun m : Fin LG.length => a ∈ partOtherG m) := by
              intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rw [Finset.mem_filter]; rcases hm with rfl | rfl
              · exact ⟨Finset.mem_univ _, ha_PO0⟩
              · exact ⟨Finset.mem_univ _, ha_POk⟩
            have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hk_ne0.symm] at hc
          have hc₀_shG : c₀ ∈ sharedG := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
              ⟨usedVerts_mono hLGk_le (Finset.mem_sdiff.mp hc₀_POk).1, (Finset.mem_sdiff.mp hc₀_POk).2⟩, ?_⟩
            have hsub : ({⟨0, h0LG⟩, k} : Finset (Fin LG.length)) ⊆
                Finset.univ.filter (fun m : Fin LG.length => c₀ ∈ partOtherG m) := by
              intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rw [Finset.mem_filter]; rcases hm with rfl | rfl
              · exact ⟨Finset.mem_univ _, hc₀_PO0⟩
              · exact ⟨Finset.mem_univ _, hc₀_POk⟩
            have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hk_ne0.symm] at hc
          -- Every `x ∈ {a, c₀}` occurs ONLY in `LG[0]` and `LG[k]`!
          have hOnly_0k : ∀ x ∈ ({a, c₀} : Finset ℕ), ∀ m : Fin LG.length,
              m ≠ k → m ≠ i0 → x ∉ usedVerts LG[m] := by
            intro x hx m hmk hm0 hxm
            have hxsh : x ∈ sharedG := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> [exact ha_shG; exact hc₀_shG]
            have hxPOm : x ∈ partOtherG m :=
              Finset.mem_sdiff.mpr ⟨hxm, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxsh).1).2⟩
            have h3 : ({i0, k, m} : Finset (Fin LG.length)) ⊆
                Finset.univ.filter (fun t : Fin LG.length => x ∈ partOtherG t) := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rw [Finset.mem_filter]; rcases ht with rfl | rfl | rfl
              · exact ⟨Finset.mem_univ _, by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> [exact ha_PO0; exact hc₀_PO0]⟩
              · exact ⟨Finset.mem_univ _, by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> [exact ha_POk; exact hc₀_POk]⟩
              · exact ⟨Finset.mem_univ _, hxPOm⟩
            have hc3 : ({i0, k, m} : Finset (Fin LG.length)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hk_ne0.symm, hm0.symm]),
                Finset.card_pair hmk.symm]
            have hle := Finset.card_le_card h3
            rw [hc3] at hle
            have heq2 : (Finset.univ.filter (fun t : Fin LG.length => x ∈ partOtherG t)).card = 2 :=
              hsh2G x hxsh
            omega
          -- By Step 2, `LG[k]` CANNOT be a large part (`2 < LG[k].card` is impossible)!
          have hLGk_card2 : LG[k].card = 2 := by
            have hEvk : Even LG[k].card := by
              have hUk' := isUniform_merge P Q (isUniform_of_le hTG.1 hLGk_le)
              have h := (closed_balanced (by omega) hUk' (hpartG k).2.2.2.1.2.1).2
              rwa [card_mergeFamily] at h
            by_contra hne2
            have hgt2k : 2 < LG[k].card := by
              have hpos : 0 < LG[k].card := Multiset.card_pos.mpr (hpartG k).2.1
              rcases hEvk with ⟨r, hr⟩; omega
            obtain ⟨hSk_card, _, hBdry_k⟩ := hbigG k hgt2k
            have hac_sub_Sk : ({a, c₀} : Finset ℕ) ⊆ partOtherG k ∩ sharedG := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨ha_POk, ha_shG⟩
              · exact Finset.mem_inter.mpr ⟨hc₀_POk, hc₀_shG⟩
            have ha_ne_c0 : a ≠ c₀ := fun h => ha_C (h ▸ hc₀C)
            have hSk_eq : partOtherG k ∩ sharedG = {a, c₀} :=
              (Finset.eq_of_subset_of_card_le hac_sub_Sk
                (by rw [Finset.card_pair ha_ne_c0, hSk_card])).symm
            have hW'_sf : ∀ u, W'.count u ≤ 1 := fun u => by
              have := hSF_G _ htwG.2.1 u; dsimp only at this
              rw [Multiset.count_add] at this; omega
            exact tight_large_not_share_both_with_pair hq hTG hPQ LG hLGsum hNoBothG
              k ⟨0, h0LG⟩ hk_ne0 {a, c₀} (Finset.card_pair ha_ne_c0)
              ⟨by simp [hPa, hc₀_neP.symm], by simp [hQa, hc₀_neQ.symm]⟩
              (hSk_eq ▸ hBdry_k) hOnly_0k true W' hLG0 hW'_sf hP_not_W'
              (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rw [Multiset.mem_toFinset, hW'eq]
                  rcases hx with rfl | rfl
                  · simp
                  · exact Multiset.mem_add.mpr (Or.inl hc₀C))
          -- So `LG[k]` is a 2-block part containing `a`, and `a` occurs ONLY in `LG[0]` and `LG[k]`!
          obtain ⟨_, _, sk, Wk, hLGk_eq, hWk_card, hWk_sf, hP_Wk, hQ_Wk, hWk_toF⟩ := h2blkG k hLGk_card2
          have ha_Wk : a ∈ Wk := Multiset.mem_toFinset.mp (hWk_toF.symm ▸ Finset.mem_inter.mpr ⟨ha_POk, ha_shG⟩)
          let D' := Wk.erase a
          have hWk_eq : Wk = D' + {a} := by rw [add_comm, Multiset.singleton_add, Multiset.cons_erase ha_Wk]
          have hD'_card : D'.card = q - 2 := by
            have := congrArg Multiset.card hWk_eq; rw [Multiset.card_add] at this; simp at this; omega
          have ha_D' : a ∉ D' := fun h => by
            have := hWk_sf a; rw [hWk_eq, Multiset.count_add, Multiset.count_singleton_self] at this
            have := Multiset.count_pos.mpr h; omega
          have hb_D' : b ∉ D' := fun hbD =>
            hb_not_G (sk, Wk + {P}) (Multiset.mem_of_le hLGk_le (by rw [hLGk_eq]; simp))
              (Multiset.mem_add.mpr (Or.inl (hWk_eq ▸ Multiset.mem_add.mpr (Or.inl hbD))))
          have hP_D' : P ∉ D' := fun h => hP_Wk (hWk_eq ▸ Multiset.mem_add.mpr (Or.inl h))
          have hQ_D' : Q ∉ D' := fun h => hQ_Wk (hWk_eq ▸ Multiset.mem_add.mpr (Or.inl h))
          have hD'_sf : ∀ u, D'.count u ≤ 1 := fun u => by
            have := hWk_sf u; rw [hWk_eq, Multiset.count_add] at this; omega
          -- Balance at `(a, P)` in `G` forces `sk = false`!
          have hsk_false : sk = false := by
            have hsum0 : ∑ m : Fin LG.length, boundary LG[m] a P = 0 := by
              have h1 := hTG.2.1.2.1 a P
              rw [← hLGsum, boundary_sum_list, list_sum_eq_fin_sum] at h1
              have h2 : ∑ m : Fin (LG.map (fun H => boundary H a P)).length,
                  (LG.map (fun H => boundary H a P))[m] = ∑ m : Fin LG.length, boundary LG[m] a P := by
                refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun m _ => by simp
              rwa [h2] at h1
            have hsum_0k : boundary LG[i0] a P + boundary LG[k] a P = 0 := by
              have hpair : ({i0, k} : Finset (Fin LG.length)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hpair] at hsum0
              · rwa [Finset.sum_pair hk_ne0.symm] at hsum0
              · intro m _ hm
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
                exact boundary_eq_zero_of_not_mem_usedVerts (hOnly_0k a (by simp) m hm.2 hm.1)
            have hb0 : boundary LG[i0] a P = 1 := by
              rw [hLGi0, twinPairBlocks, boundary_pair, hW'eq]
              simp only [signVal, Bool.false_eq_true, ↓reduceIte, ordPairCount, Ne.symm hPa,
                Multiset.count_add, Multiset.count_singleton_self,
                Multiset.count_eq_zero.mpr ha_C, Multiset.count_eq_zero.mpr hP_C,
                multiset_count_singleton_ne hPa, multiset_count_singleton_ne hPa.symm,
                multiset_count_singleton_ne hQa, multiset_count_singleton_ne hPQ.symm]
              norm_num
            have hbk : boundary LG[k] a P = signVal sk := by
              rw [hLGk_eq, boundary_pair, hWk_eq]
              simp only [signVal_neg, ordPairCount, Ne.symm hPa, ↓reduceIte,
                Multiset.count_add, Multiset.count_singleton_self,
                Multiset.count_eq_zero.mpr ha_D', Multiset.count_eq_zero.mpr hP_D',
                multiset_count_singleton_ne hPa, multiset_count_singleton_ne hPa.symm,
                multiset_count_singleton_ne hQa, multiset_count_singleton_ne hPQ.symm]
              push_cast; ring
            cases sk
            · rfl
            · have hbk' : boundary LG[k] a P = 1 := by simpa [signVal] using hbk
              linarith
          subst hsk_false
          -- Also `D' ≠ C` (otherwise `+(W' + {P})` and `-(W' + {P})` would be identical opposite blocks in `G`!).
          have hD'_ne_C : D' ≠ C := fun hEq => by
            have h1 : (true, C + {a} + {P}) ∈ G := hW'eq ▸ htwG.2.1
            have h2 : (false, C + {a} + {P}) ∈ G :=
              Multiset.mem_of_le hLGk_le (by rw [hLGk_eq, hWk_eq, hEq]; simp)
            exact no_identical_opp_of_minimal hTG.2.1 hTG.2.2.1 ⟨C + {a} + {P}, h1, h2⟩
          -- Lift `LG[k] = {(false, D' + {a} + {P}), (true, D' + {a} + {Q})}` from `L[idx] - {(true, A_orig), (false, B_orig)}`!
          have h0k_le_G : twinPairBlocks W' P Q + LG[k] ≤ G := by
            have hpair_sub : ({i0, k} : Finset (Fin LG.length)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset hpair_sub (f := fun m : Fin LG.length => LG[m])
            rw [Finset.sum_pair hk_ne0.symm, hLGi0, ← list_sum_eq_fin_sum, hLGsum] at hle
            exact hle
          -- Split `L[idx]` into `{(true, A_orig), (false, B_orig)} + L_k_orig + L_other`,
          -- where `L_other` has NO `a` and NO `b`!
          have hP0_le_L : {(true, A_orig), (false, B_orig)} ≤ L[idx] := by
            rw [Multiset.le_iff_count]; intro t
            have hne : (true, A_orig) ≠ (false, B_orig) := by simp
            by_cases h1 : t = (true, A_orig)
            · subst h1; simp [hne]; exact Multiset.count_pos.mpr hA_mem
            · by_cases h2 : t = (false, B_orig)
              · subst h2; simp [hne.symm]; exact Multiset.count_pos.mpr hB_mem
              · simp [h1, h2]
          have hRem_map : mergeFamily a b (L[idx] - {(true, A_orig), (false, B_orig)}) =
              G - twinPairBlocks W' P Q := by
            have hpair_map : mergeFamily a b {(true, A_orig), (false, B_orig)} = twinPairBlocks W' P Q := by
              simp [mergeFamily, twinPairBlocks, hA_map, hB_map]
            have h1 : mergeFamily a b {(true, A_orig), (false, B_orig)} +
                mergeFamily a b (L[idx] - {(true, A_orig), (false, B_orig)}) = G := by
              unfold G mergeFamily; rw [← Multiset.map_add, add_tsub_cancel_of_le hP0_le_L]
            rw [hpair_map] at h1
            have hP0G : twinPairBlocks W' P Q ≤ G := by rw [← h1]; exact Multiset.le_add_right _ _
            exact add_left_cancel (h1.trans (add_tsub_cancel_of_le hP0G).symm)
          have hLGk_le_rem : LG[k] ≤ G - twinPairBlocks W' P Q := by
            rw [Multiset.le_iff_count]; intro x
            rw [Multiset.count_sub]
            have := (Multiset.le_iff_count.mp h0k_le_G) x
            rw [Multiset.count_add] at this; omega
          obtain ⟨Lk_orig, hLk_le, hLk_map⟩ := exists_preimage_subfamily a b (hRem_map ▸ hLGk_le_rem)
          -- Extract the two lifted blocks `K_neg = (false, K_P)` and `K_pos = (true, K_Q)` of `Lk_orig`!
          have hLk_card : Lk_orig.card = 2 := by rw [← card_mergeFamily a b Lk_orig, hLk_map, hLGk_card2]
          have hLk_blocks : ∃ (K_P K_Q : Multiset ℕ),
              Lk_orig = {(false, K_P), (true, K_Q)} ∧
              K_P.map (mergeFn a b) = D' + {a} + {P} ∧
              K_Q.map (mergeFn a b) = D' + {a} + {Q} := by
            obtain ⟨x₁, hx₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Lk_orig.card)
            have hr1 : (Lk_orig.erase x₁).card = 1 := by rw [Multiset.card_erase_of_mem hx₁, hLk_card] ; rfl
            obtain ⟨x₂, hx₂⟩ := Multiset.card_eq_one.mp hr1
            have hLk_pair : Lk_orig = {x₁, x₂} := by
              have := (Multiset.cons_erase hx₁).symm; rw [hx₂] at this; exact this
            have hmap_pair : {(x₁.1, x₁.2.map (mergeFn a b)), (x₂.1, x₂.2.map (mergeFn a b))} =
                ({(false, D' + {a} + {P}), (true, D' + {a} + {Q})} : SignedFamily) := by
              have := hLk_map; rw [hLk_pair] at this; simpa [mergeFamily, hLGk_eq, hWk_eq] using this
            have hx1_mem : (x₁.1, x₁.2.map (mergeFn a b)) ∈
                ({(false, D' + {a} + {P}), (true, D' + {a} + {Q})} : SignedFamily) := by
              rw [← hmap_pair]; simp
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx1_mem
            rcases hx1_mem with h1 | h1
            · have hx2_eq : (x₂.1, x₂.2.map (mergeFn a b)) = (true, D' + {a} + {Q}) := by
                rw [h1] at hmap_pair
                have hsub := congrArg (fun M : SignedFamily => M.erase (false, D' + {a} + {P})) hmap_pair
                simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head] at hsub
                exact Multiset.singleton_inj.mp hsub
              rcases x₁ with ⟨s₁, K₁⟩; rcases x₂ with ⟨s₂, K₂⟩
              injection h1 with hs₁ hK₁; injection hx2_eq with hs₂ hK₂
              subst hs₁; subst hs₂
              exact ⟨K₁, K₂, hLk_pair, hK₁, hK₂⟩
            · have hx2_eq : (x₂.1, x₂.2.map (mergeFn a b)) = (false, D' + {a} + {P}) := by
                rw [h1] at hmap_pair
                rw [Multiset.pair_comm (false, D' + {a} + {P})] at hmap_pair
                have hsub := congrArg (fun M : SignedFamily => M.erase (true, D' + {a} + {Q})) hmap_pair
                simp only [Multiset.insert_eq_cons, Multiset.erase_cons_head] at hsub
                exact Multiset.singleton_inj.mp hsub
              rcases x₁ with ⟨s₁, K₁⟩; rcases x₂ with ⟨s₂, K₂⟩
              injection h1 with hs₁ hK₁; injection hx2_eq with hs₂ hK₂
              subst hs₁; subst hs₂
              exact ⟨K₂, K₁, hLk_pair.trans (Multiset.pair_comm _ _), hK₂, hK₁⟩
          obtain ⟨K_P, K_Q, hLk_eq, hKP_map, hKQ_map⟩ := hLk_blocks
          -- Every block in `L_other := (L[idx] - P0) - Lk_orig` avoids `a` and `b`!
          let L_other := (L[idx] - {(true, A_orig), (false, B_orig)}) - Lk_orig
          have hLidx_split : L[idx] = {(true, A_orig), (false, B_orig)} + Lk_orig + L_other := by
            rw [add_assoc, add_tsub_cancel_of_le hLk_le, add_tsub_cancel_of_le hP0_le_L]
          have hLother_no_ab : ∀ t ∈ L_other, ap1 ∉ t.2 := by
            intro t ht hap1t
            have ht_map_mem : (t.1, t.2.map (mergeFn a b)) ∈ G - (twinPairBlocks W' P Q + LG[k]) := by
              have hmap_other : mergeFamily a b L_other = G - (twinPairBlocks W' P Q + LG[k]) := by
                have h1 : mergeFamily a b Lk_orig + mergeFamily a b L_other = G - twinPairBlocks W' P Q := by
                  rw [← hRem_map]; unfold mergeFamily
                  rw [← Multiset.map_add, add_tsub_cancel_of_le hLk_le]
                rw [hLk_map] at h1
                have h2 : LG[k] + (G - (twinPairBlocks W' P Q + LG[k])) = G - twinPairBlocks W' P Q := by
                  ext x
                  simp only [Multiset.count_add, Multiset.count_sub]
                  have := (Multiset.le_iff_count.mp h0k_le_G) x
                  rw [Multiset.count_add] at this; omega
                exact add_left_cancel (h1.trans h2.symm)
              rw [← hmap_other]; exact Multiset.mem_map_of_mem _ ht
            have ha_in_img : a ∈ t.2.map (mergeFn a b) := by
              rw [Multiset.mem_map]; refine ⟨ap1, hap1t, ?_⟩
              have : ap1 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl <;> simp [mergeFn, hab]
            -- Yet every block of `G - (LG[0] + LG[k])` lies in some `LG[m]` with `m ≠ 0, k`, which avoids `a`!
            have hG_other_eq : G - (twinPairBlocks W' P Q + LG[k]) =
                ∑ m ∈ (Finset.univ.erase k).erase i0, LG[m] := by
              have hsumAll : (twinPairBlocks W' P Q + LG[k]) +
                  ∑ m ∈ (Finset.univ.erase k).erase i0, LG[m] = G := by
                rw [← hLGi0]
                have h1 : LG[i0] + ∑ m ∈ (Finset.univ.erase k).erase i0, LG[m] =
                    ∑ m ∈ Finset.univ.erase k, LG[m] :=
                  Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk_ne0.symm, Finset.mem_univ _⟩)
                have h2 : LG[k] + ∑ m ∈ Finset.univ.erase k, LG[m] = ∑ m : Fin LG.length, LG[m] :=
                  Finset.add_sum_erase _ _ (Finset.mem_univ _)
                rw [← list_sum_eq_fin_sum, hLGsum] at h2
                calc LG[i0] + LG[k] + ∑ m ∈ (Finset.univ.erase k).erase i0, LG[m]
                    = LG[k] + (LG[i0] + ∑ m ∈ (Finset.univ.erase k).erase i0, LG[m]) := by abel
                  _ = LG[k] + ∑ m ∈ Finset.univ.erase k, LG[m] := by rw [h1]
                  _ = G := h2
              exact add_left_cancel ((add_tsub_cancel_of_le h0k_le_G).trans hsumAll.symm)
            rw [hG_other_eq] at ht_map_mem
            have hex_m : ∃ m ∈ (Finset.univ.erase k).erase i0, (t.1, t.2.map (mergeFn a b)) ∈ LG[m] := by
              -- Membership in a finset sum of multisets:
              have hcnt : 0 < (∑ m ∈ (Finset.univ.erase k).erase i0, LG[m]).count
                  (t.1, t.2.map (mergeFn a b)) := Multiset.count_pos.mpr ht_map_mem
              have hsum_cnt : (∑ m ∈ (Finset.univ.erase k).erase i0, LG[m]).count
                  (t.1, t.2.map (mergeFn a b)) =
                  ∑ m ∈ (Finset.univ.erase k).erase i0, (LG[m]).count (t.1, t.2.map (mergeFn a b)) := by
                exact map_sum (Multiset.countAddMonoidHom _) _ _
              rw [hsum_cnt] at hcnt
              obtain ⟨m, hm, hmpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hcnt)
              exact ⟨m, hm, Multiset.count_pos.mp (Nat.pos_of_ne_zero hmpos)⟩
            obtain ⟨m, hm, htm⟩ := hex_m
            have hm0 : m ≠ i0 := (Finset.mem_erase.mp hm).1
            have hmk : m ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            exact hOnly_0k a (by simp) m hmk hm0 (mem_usedVerts_iff.mpr ⟨_, htm, ha_in_img⟩)
          -- Lift `K_P` and `K_Q`: each lifts `a` to either `ap1` or `ap2`!
          have hLift_D' : ∀ (M : Multiset ℕ) (X : ℕ), X ≠ a → X ≠ b →
              M.map (mergeFn a b) = D' + {a} + {X} →
              (M = D' + {ap1} + {X}) ∨ (M = D' + {ap2} + {X}) := by
            intro M X hXa hXb hM
            have hL := hLift_count M (D' + {a} + {X}) hM
            have h1 : M.count a + M.count b = 1 := by
              rw [hL.2, Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr ha_D',
                Multiset.count_singleton_self, multiset_count_singleton_ne hXa]
            have hcases : (M.count a = 1 ∧ M.count b = 0) ∨ (M.count a = 0 ∧ M.count b = 1) := by omega
            have hcase_ab : (M = D' + {a} + {X}) ∨ (M = D' + {b} + {X}) := by
              rcases hcases with ⟨h1a, h0b⟩ | ⟨h0a, h1b⟩
              · left; ext z
                by_cases hza : z = a
                · subst z
                  rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr ha_D',
                    Multiset.count_singleton_self, multiset_count_singleton_ne hXa, h1a]
                · by_cases hzb : z = b
                  · subst z
                    rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr hb_D',
                      multiset_count_singleton_ne hab, multiset_count_singleton_ne hXb, h0b]
                  · exact hL.1 z hza hzb
              · right; ext z
                by_cases hza : z = a
                · subst z
                  rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr ha_D',
                    multiset_count_singleton_ne hab.symm, multiset_count_singleton_ne hXa, h0a]
                · by_cases hzb : z = b
                  · subst z
                    rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr hb_D',
                      Multiset.count_singleton_self, multiset_count_singleton_ne hXb, h1b]
                  · rw [hL.1 z hza hzb, Multiset.count_add, Multiset.count_add,
                      Multiset.count_add, Multiset.count_add,
                      multiset_count_singleton_ne (Ne.symm hza), multiset_count_singleton_ne (Ne.symm hzb)]
            have hap_cases : (ap1 = a ∧ ap2 = b) ∨ (ap1 = b ∧ ap2 = a) := by
              have h1 : ap1 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
              have h2 : ap2 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
              · exact absurd rfl hap12
              · left; exact ⟨rfl, rfl⟩
              · right; exact ⟨rfl, rfl⟩
              · exact absurd rfl hap12
            rcases hap_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcase_ab
            · exact hcase_ab.symm
          have hKP_lift := hLift_D' K_P P hPa hPb hKP_map
          have hKQ_lift := hLift_D' K_Q Q hQa hQb hKQ_map
          -- Compute `boundary L[idx] ap1 u` for any `u ∉ {a, b}`:
          have hbdry_4 : ∀ u, u ≠ a → u ≠ b →
              boundary L[idx] ap1 u =
                ordPairCount A_orig ap1 u - ordPairCount B_orig ap1 u -
                ordPairCount K_P ap1 u + ordPairCount K_Q ap1 u := by
            intro u hua hub
            rw [hLidx_split, boundary_add, boundary_add]
            have hoth0 : boundary L_other ap1 u = 0 := by
              unfold boundary; refine multiset_map_sum_eq_zero fun t ht => ?_
              have hnot := hLother_no_ab t ht
              have huap1 : u ≠ ap1 := fun h => by
                have : ap1 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl <;> [exact hua h; exact hub h]
              simp [ordPairCount, Ne.symm huap1, Multiset.count_eq_zero.mpr hnot]
            rw [hoth0, add_zero, boundary_pair, hLk_eq, boundary_pair]
            simp only [signVal, Bool.false_eq_true, ↓reduceIte]; ring
          -- Support helper: any `u ∉ {a, b}` with `boundary L[idx] ap1 u ≠ 0` lies in `S_idx`!
          have hsupp_S : ∀ u, u ≠ a → u ≠ b → boundary L[idx] ap1 u ≠ 0 → u ∈ S_idx := by
            intro u hua hub hne0
            by_contra hnotS
            exact hne0 (hBdry_i ap1 u (Or.inr (fun hm => (Finset.mem_union.mp hm).elim (by simp [hua, hub]) hnotS)))
          have hC_toF_card : C.toFinset.card = q - 2 := by
            rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.mpr hC_sf), hC_card]
          have hD'_toF_card : D'.toFinset.card = q - 2 := by
            rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.mpr hD'_sf), hD'_card]
          have hap1_D' : ap1 ∉ D' := fun h => by
            have : ap1 ∈ ({a, b} : Finset ℕ) := hpair_ab ▸ (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> [exact ha_D' h; exact hb_D' h]
          -- Fast helper for `ordPairCount (M + {ap} + {X}) ap1 u` when `ap1 ∉ M`, `X ≠ ap1`, `u ≠ ap1`:
          clear hbigG h2blkG hsh2G hpartG hNoBothG
          have hOPC_ap1 : ∀ (M : Multiset ℕ) (ap X u : ℕ), ap1 ∉ M → X ≠ ap1 → u ≠ ap1 →
              ordPairCount (M + {ap} + {X}) ap1 u =
                if ap = ap1 then ((M.count u + ({X} : Multiset ℕ).count u : ℕ) : ℤ) else 0 := by
            intro M ap X u hM hX hu
            unfold ordPairCount
            rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hu)]
            simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hM, multiset_count_singleton_ne hX]
            by_cases hap : ap = ap1
            · subst hap
              rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Multiset.count_singleton_self,
                multiset_count_singleton_ne hu.symm]
              push_cast; ring
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hap), multiset_count_singleton_ne hap]
              push_cast; ring
          have hite_ne : ∀ (x y : ℤ), (if ap2 = ap1 then x else y) = y := fun _ _ =>
            ite_eq_right_iff.mpr (fun h => absurd h.symm hap12)
          -- Now run the 4-row case table on `(K_Q, K_P)` lifts!
          rcases hKQ_lift with hKQ1 | hKQ2 <;> rcases hKP_lift with hKP1 | hKP2
          · -- Row 1: `(ap1, ap1)` → `boundary L[idx] ap1 u = 1` on `C ∪ {Q}` (`q - 1 ≥ 3` points > 2)!
            exfalso
            have hsub : insert Q C.toFinset ⊆ S_idx := by
              intro u hu
              simp only [Finset.mem_insert, Multiset.mem_toFinset] at hu
              have hua : u ≠ a := by rcases hu with rfl | huC; exact hQa; exact fun h => ha_C (h ▸ huC)
              have hub : u ≠ b := by rcases hu with rfl | huC; exact hQb; exact fun h => hb_C (h ▸ huC)
              have huap1 : u ≠ ap1 := by rcases hu with rfl | huC; exact hQ_ap1; exact fun h => hap1_C (h ▸ huC)
              apply hsupp_S u hua hub
              rw [hbdry_4 u hua hub, hA_eq, hB_eq, hKP1, hKQ1,
                hOPC_ap1 C ap1 P u hap1_C hP_ap1 huap1,
                hOPC_ap1 C ap2 Q u hap1_C hQ_ap1 huap1,
                hOPC_ap1 D' ap1 P u hap1_D' hP_ap1 huap1,
                hOPC_ap1 D' ap1 Q u hap1_D' hQ_ap1 huap1]
              simp only [hite_ne]
              rcases hu with rfl | huC
              · rw [Multiset.count_eq_zero.mpr hQ_C, Multiset.count_singleton_self,
                  multiset_count_singleton_ne hPQ]; push_cast; intro h; linarith
              · have hc1 : C.count u = 1 := le_antisymm (hC_sf u) (Multiset.count_pos.mpr huC)
                have huQ : Q ≠ u := fun h => hQ_C (h ▸ huC)
                have huP : P ≠ u := fun h => hP_C (h ▸ huC)
                rw [hc1, multiset_count_singleton_ne huP, multiset_count_singleton_ne huQ]; push_cast; intro h; linarith
            have hcard_ins : (insert Q C.toFinset).card = q - 1 := by
              rw [Finset.card_insert_of_notMem (by simp [hQ_C]), hC_toF_card]; rcases hq with rfl | rfl <;> rfl
            have hle := Finset.card_le_card hsub; rw [hcard_ins, hSi_card] at hle
            rcases hq with rfl | rfl <;> norm_num at hle
          · -- Row 3: `(ap1, ap2)` → `boundary L[idx] ap1 u ≥ 1` on `C ∪ {P, Q}` (`q ≥ 4` points > 2)!
            exfalso
            have hsub : insert P (insert Q C.toFinset) ⊆ S_idx := by
              intro u hu
              simp only [Finset.mem_insert, Multiset.mem_toFinset] at hu
              have hua : u ≠ a := by rcases hu with rfl | rfl | huC; exact hPa; exact hQa; exact fun h => ha_C (h ▸ huC)
              have hub : u ≠ b := by rcases hu with rfl | rfl | huC; exact hPb; exact hQb; exact fun h => hb_C (h ▸ huC)
              have huap1 : u ≠ ap1 := by rcases hu with rfl | rfl | huC; exact hP_ap1; exact hQ_ap1; exact fun h => hap1_C (h ▸ huC)
              apply hsupp_S u hua hub
              rw [hbdry_4 u hua hub, hA_eq, hB_eq, hKP2, hKQ1,
                hOPC_ap1 C ap1 P u hap1_C hP_ap1 huap1,
                hOPC_ap1 C ap2 Q u hap1_C hQ_ap1 huap1,
                hOPC_ap1 D' ap2 P u hap1_D' hP_ap1 huap1,
                hOPC_ap1 D' ap1 Q u hap1_D' hQ_ap1 huap1]
              simp only [hite_ne]
              rcases hu with rfl | rfl | huC
              · rw [Multiset.count_singleton_self]; push_cast
                have h1 : (0 : ℤ) ≤ (C.count u : ℤ) := Nat.cast_nonneg _
                have h2 : (0 : ℤ) ≤ (D'.count u : ℤ) := Nat.cast_nonneg _
                have h3 : (0 : ℤ) ≤ (({Q} : Multiset ℕ).count u : ℤ) := Nat.cast_nonneg _
                intro h; linarith
              · rw [Multiset.count_singleton_self]; push_cast
                have h1 : (0 : ℤ) ≤ (C.count u : ℤ) := Nat.cast_nonneg _
                have h2 : (0 : ℤ) ≤ (D'.count u : ℤ) := Nat.cast_nonneg _
                have h3 : (0 : ℤ) ≤ (({P} : Multiset ℕ).count u : ℤ) := Nat.cast_nonneg _
                intro h; linarith
              · have hc1 : C.count u = 1 := le_antisymm (hC_sf u) (Multiset.count_pos.mpr huC)
                rw [hc1]; push_cast
                have h1 : (0 : ℤ) ≤ (({P} : Multiset ℕ).count u : ℤ) := Nat.cast_nonneg _
                have h2 : (0 : ℤ) ≤ (D'.count u : ℤ) := Nat.cast_nonneg _
                have h3 : (0 : ℤ) ≤ (({Q} : Multiset ℕ).count u : ℤ) := Nat.cast_nonneg _
                intro h; linarith
            have hcard_ins : (insert P (insert Q C.toFinset)).card = q := by
              rw [Finset.card_insert_of_notMem (by simp [hPQ, hP_C]),
                Finset.card_insert_of_notMem (by simp [hQ_C]), hC_toF_card]; rcases hq with rfl | rfl <;> rfl
            have hle := Finset.card_le_card hsub; rw [hcard_ins, hSi_card] at hle
            rcases hq with rfl | rfl <;> norm_num at hle
          · -- Row 4: `(ap2, ap1)` → `boundary L[idx] ap1 u = 1_C(u) - 1_{D'}(u)`!
            -- Therefore `(C \ D') ∪ (D' \ C) ⊆ S_idx`, forcing `|C \ D'| = |D' \ C| = 1`,
            -- so `A_orig = C + {ap1, P}` and `K_P = D' + {ap1, P}` are TWINS,
            -- and `B_orig = C + {ap2, Q}` and `K_Q = D' + {ap2, Q}` are TWINS!!
            have hsymm_sub : (C.toFinset \ D'.toFinset) ∪ (D'.toFinset \ C.toFinset) ⊆ S_idx := by
              intro u hu
              rcases Finset.mem_union.mp hu with h1 | h2
              · rcases Finset.mem_sdiff.mp h1 with ⟨huC, huNotD⟩
                rw [Multiset.mem_toFinset] at huC huNotD
                have hua : u ≠ a := fun h => ha_C (h ▸ huC)
                have hub : u ≠ b := fun h => hb_C (h ▸ huC)
                have huap1 : u ≠ ap1 := fun h => hap1_C (h ▸ huC)
                apply hsupp_S u hua hub
                rw [hbdry_4 u hua hub, hA_eq, hB_eq, hKP1, hKQ2,
                  hOPC_ap1 C ap1 P u hap1_C hP_ap1 huap1,
                  hOPC_ap1 C ap2 Q u hap1_C hQ_ap1 huap1,
                  hOPC_ap1 D' ap1 P u hap1_D' hP_ap1 huap1,
                  hOPC_ap1 D' ap2 Q u hap1_D' hQ_ap1 huap1]
                simp only [hite_ne]
                have hc1 : C.count u = 1 := le_antisymm (hC_sf u) (Multiset.count_pos.mpr huC)
                have hd0 : D'.count u = 0 := Multiset.count_eq_zero.mpr huNotD
                rw [hc1, hd0]; push_cast; intro h; linarith
              · rcases Finset.mem_sdiff.mp h2 with ⟨huD, huNotC⟩
                rw [Multiset.mem_toFinset] at huD huNotC
                have hua : u ≠ a := fun h => ha_D' (h ▸ huD)
                have hub : u ≠ b := fun h => hb_D' (h ▸ huD)
                have huap1 : u ≠ ap1 := fun h => hap1_D' (h ▸ huD)
                apply hsupp_S u hua hub
                rw [hbdry_4 u hua hub, hA_eq, hB_eq, hKP1, hKQ2,
                  hOPC_ap1 C ap1 P u hap1_C hP_ap1 huap1,
                  hOPC_ap1 C ap2 Q u hap1_C hQ_ap1 huap1,
                  hOPC_ap1 D' ap1 P u hap1_D' hP_ap1 huap1,
                  hOPC_ap1 D' ap2 Q u hap1_D' hQ_ap1 huap1]
                simp only [hite_ne]
                have hd1 : D'.count u = 1 := le_antisymm (hD'_sf u) (Multiset.count_pos.mpr huD)
                have hc0 : C.count u = 0 := Multiset.count_eq_zero.mpr huNotC
                rw [hc0, hd1]; push_cast; intro h; linarith
            have hdisj_sd : Disjoint (C.toFinset \ D'.toFinset) (D'.toFinset \ C.toFinset) :=
              Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
            have hle2 := Finset.card_le_card hsymm_sub
            rw [Finset.card_union_of_disjoint hdisj_sd, hSi_card] at hle2
            have hCD_eq_sd : (C.toFinset \ D'.toFinset).card = (D'.toFinset \ C.toFinset).card := by
              have h1 := Finset.card_sdiff_add_card_inter C.toFinset D'.toFinset
              have h2 := Finset.card_sdiff_add_card_inter D'.toFinset C.toFinset
              rw [Finset.inter_comm] at h2; omega
            have hne_toF : C.toFinset ≠ D'.toFinset := fun hEq => hD'_ne_C (by
              ext z
              have h1 : z ∈ C ↔ z ∈ D' := by simpa [Multiset.mem_toFinset] using congrArg (z ∈ ·) hEq
              have hc := hC_sf z; have hd := hD'_sf z
              by_cases hz : z ∈ C
              · have hc1 := Multiset.count_pos.mpr hz
                have hd1 := Multiset.count_pos.mpr (h1.mp hz); omega
              · rw [Multiset.count_eq_zero.mpr hz, Multiset.count_eq_zero.mpr (mt h1.mpr hz)])
            have hpos_sd : 1 ≤ (C.toFinset \ D'.toFinset).card := by
              by_contra h0
              have h1 : C.toFinset ⊆ D'.toFinset := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
              exact hne_toF (Finset.eq_of_subset_of_card_le h1 (by omega))
            have hsd1 : (C.toFinset \ D'.toFinset).card = 1 := by omega
            have hsd2 : (D'.toFinset \ C.toFinset).card = 1 := by omega
            obtain ⟨u1, hu1_eq⟩ := Finset.card_eq_one.mp hsd1
            obtain ⟨u2, hu2_eq⟩ := Finset.card_eq_one.mp hsd2
            have hu1_in : u1 ∈ C.toFinset \ D'.toFinset := by rw [hu1_eq]; simp
            have hu2_in : u2 ∈ D'.toFinset \ C.toFinset := by rw [hu2_eq]; simp
            have hu12 : u1 ≠ u2 := fun h => (Finset.mem_sdiff.mp hu1_in).2 (h ▸ (Finset.mem_sdiff.mp hu2_in).1)
            let M_common := C.erase u1
            have hC_eq_M : C = M_common + {u1} := by
              rw [add_comm, Multiset.singleton_add, Multiset.cons_erase (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hu1_in).1)]
            have hD'_eq_M : D' = M_common + {u2} := by
              ext z
              by_cases hz1 : z = u1
              · subst hz1
                have hnotD : z ∉ D' := mt Multiset.mem_toFinset.mpr (Finset.mem_sdiff.mp hu1_in).2
                have hnotM : z ∉ M_common := fun hm => by
                  have := hC_sf z; rw [hC_eq_M, Multiset.count_add, Multiset.count_singleton_self] at this
                  have := Multiset.count_pos.mpr hm; omega
                rw [Multiset.count_eq_zero.mpr hnotD, Multiset.count_add,
                  Multiset.count_eq_zero.mpr hnotM, multiset_count_singleton_ne hu12.symm]
              · by_cases hz2 : z = u2
                · subst hz2
                  have hinD : z ∈ D' := Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hu2_in).1
                  have hnotC : z ∉ C := mt Multiset.mem_toFinset.mpr (Finset.mem_sdiff.mp hu2_in).2
                  have hnotM : z ∉ M_common := fun hm => hnotC (hC_eq_M ▸ Multiset.mem_add.mpr (Or.inl hm))
                  have hd1 : D'.count z = 1 := by have := Multiset.count_pos.mpr hinD; have := hD'_sf z; omega
                  rw [hd1, Multiset.count_add, Multiset.count_eq_zero.mpr hnotM, Multiset.count_singleton_self]
                · have hiff : z ∈ D' ↔ z ∈ C := by
                    constructor
                    · intro hzD; by_contra hnotC
                      have : z ∈ D'.toFinset \ C.toFinset := Finset.mem_sdiff.mpr
                        ⟨Multiset.mem_toFinset.mpr hzD, mt Multiset.mem_toFinset.mp hnotC⟩
                      rw [hu2_eq, Finset.mem_singleton] at this; exact hz2 this
                    · intro hzC; by_contra hnotD
                      have : z ∈ C.toFinset \ D'.toFinset := Finset.mem_sdiff.mpr
                        ⟨Multiset.mem_toFinset.mpr hzC, mt Multiset.mem_toFinset.mp hnotD⟩
                      rw [hu1_eq, Finset.mem_singleton] at this; exact hz1 this
                  have hC_z : C.count z = M_common.count z := by
                    rw [hC_eq_M, Multiset.count_add, multiset_count_singleton_ne (Ne.symm hz1), add_zero]
                  rw [Multiset.count_add, multiset_count_singleton_ne (Ne.symm hz2), add_zero, ← hC_z]
                  by_cases hzC : z ∈ C
                  · have h1 := Multiset.count_pos.mpr hzC; have h2 := hC_sf z
                    have h3 := Multiset.count_pos.mpr (hiff.mpr hzC); have h4 := hD'_sf z; omega
                  · rw [Multiset.count_eq_zero.mpr hzC, Multiset.count_eq_zero.mpr (mt hiff.mp hzC)]
            have hLk_le_F : Lk_orig ≤ F :=
              hLk_le.trans ((Multiset.sub_le_self _ _).trans hLi_le)
            have hKP_in_F : (false, K_P) ∈ F := Multiset.mem_of_le hLk_le_F (by rw [hLk_eq]; simp)
            have hKQ_in_F : (true, K_Q) ∈ F := Multiset.mem_of_le hLk_le_F (by rw [hLk_eq]; simp)
            rcases hsb_in_AB with rfl | rfl
            · -- `sb = (true, A_orig)` is twinned with `(false, K_P)`!
              refine ⟨M_common + {ap1} + {P}, u1, u2, ⟨hu12, ?_, ?_⟩, Or.inl ?_⟩
              · have h1 : M_common + {ap1} + {P} + {u1} = A_orig := by rw [hA_eq, hC_eq_M]; abel
                rw [h1]; exact Multiset.mem_of_le hLi_le hA_mem
              · have h2 : M_common + {ap1} + {P} + {u2} = K_P := by rw [hKP1, hD'_eq_M]; abel
                rw [h2]; exact hKP_in_F
              · congr 1; rw [hA_eq, hC_eq_M]; abel
            · -- `sb = (false, B_orig)` is twinned with `(true, K_Q)`!
              refine ⟨M_common + {ap2} + {Q}, u2, u1, ⟨hu12.symm, ?_, ?_⟩, Or.inr ?_⟩
              · have h1 : M_common + {ap2} + {Q} + {u2} = K_Q := by rw [hKQ2, hD'_eq_M]; abel
                rw [h1]; exact hKQ_in_F
              · have h2 : M_common + {ap2} + {Q} + {u1} = B_orig := by rw [hB_eq, hC_eq_M]; abel
                rw [h2]; exact Multiset.mem_of_le hLi_le hB_mem
              · congr 1; rw [hB_eq, hC_eq_M]; abel
          · -- Row 2: `(ap2, ap2)` → `boundary L[idx] ap1 u = 1` on `C ∪ {P}` (`q - 1 ≥ 3` points > 2)!
            exfalso
            have hsub : insert P C.toFinset ⊆ S_idx := by
              intro u hu
              simp only [Finset.mem_insert, Multiset.mem_toFinset] at hu
              have hua : u ≠ a := by rcases hu with rfl | huC; exact hPa; exact fun h => ha_C (h ▸ huC)
              have hub : u ≠ b := by rcases hu with rfl | huC; exact hPb; exact fun h => hb_C (h ▸ huC)
              have huap1 : u ≠ ap1 := by rcases hu with rfl | huC; exact hP_ap1; exact fun h => hap1_C (h ▸ huC)
              apply hsupp_S u hua hub
              rw [hbdry_4 u hua hub, hA_eq, hB_eq, hKP2, hKQ2,
                hOPC_ap1 C ap1 P u hap1_C hP_ap1 huap1,
                hOPC_ap1 C ap2 Q u hap1_C hQ_ap1 huap1,
                hOPC_ap1 D' ap2 P u hap1_D' hP_ap1 huap1,
                hOPC_ap1 D' ap2 Q u hap1_D' hQ_ap1 huap1]
              simp only [hite_ne]
              rcases hu with rfl | huC
              · rw [Multiset.count_singleton_self]; push_cast
                have h1 : (0 : ℤ) ≤ (C.count u : ℤ) := Nat.cast_nonneg _
                intro h; linarith
              · have hc1 : C.count u = 1 := le_antisymm (hC_sf u) (Multiset.count_pos.mpr huC)
                rw [hc1]; push_cast
                have h1 : (0 : ℤ) ≤ (({P} : Multiset ℕ).count u : ℤ) := Nat.cast_nonneg _
                intro h; linarith
            have hcard_ins : (insert P C.toFinset).card = q - 1 := by
              rw [Finset.card_insert_of_notMem (by simp [hP_C]), hC_toF_card]; rcases hq with rfl | rfl <;> rfl
            have hle := Finset.card_le_card hsub; rw [hcard_ins, hSi_card] at hle
            rcases hq with rfl | rfl <;> norm_num at hle
        rcases hAlift with hAa | hAb <;> rcases hBlift with hBa | hBb
        · exact hFinish (C + {a}) P Q hAa hBa
        · exact hStep3 a b hab rfl hAa hBb
        · exact hStep3 b a hab.symm (Finset.pair_comm b a) hAb hBa
        · exact hFinish (C + {b}) P Q hAb hBb
    · -- 2-block part `L[idx]`: ALREADY a twin pair in `L[idx] ≤ F`!
      have hcard2 : L[idx].card = 2 := by
        have hpos : 0 < L[idx].card := Multiset.card_pos.mpr (hpart idx).2.1
        rcases hEv with ⟨k, hk⟩; omega
      obtain ⟨_, _, s, Wi, hLi_eq, _, _, _, _, _⟩ := h2blk idx hcard2
      change sb ∈ L[idx] at hsbM
      rw [hLi_eq, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hsbM
      cases s
      · refine ⟨Wi, b, a, ⟨hab.symm,
          Multiset.mem_of_le hLi_le (by rw [hLi_eq]; simp),
          Multiset.mem_of_le hLi_le (by rw [hLi_eq]; simp)⟩, ?_⟩
        rcases hsbM with rfl | rfl
        · right; rfl
        · left; rfl
      · refine ⟨Wi, a, b, ⟨hab,
          Multiset.mem_of_le hLi_le (by rw [hLi_eq]; simp),
          Multiset.mem_of_le hLi_le (by rw [hLi_eq]; simp)⟩, ?_⟩
        rcases hsbM with rfl | rfl
        · left; rfl
        · right; rfl

/-! ### Part 3: Simple-Trade Purity for `q = 4, 5` and Unified All-`q ≥ 4` Exact Mixed-Trade Gap -/

/-- For `q ∈ {4, 5}`, every edge-connected simple closed `K_q`-trade attaining the sharp equality
`q * |V(E)| = |E| + 2 * q` is pure (`residualCount q T₁ T₂ = 0`). -/
theorem closed_kq_trade_pure_of_eq_sharp_q4_q5 {V : Type*} [DecidableEq V] {q : ℕ}
    (hq : q = 4 ∨ q = 5) {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (heq : q * (vertsOf E).card = E.card + 2 * q) :
    (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card = 0 := by
  classical
  let S := vertsOf E
  let eFin : {v : V // v ∈ S} ≃ Fin S.card := S.equivFin
  let embSub : {v : V // v ∈ S} → ℕ := fun x => (eFin x).1
  have hinjSub : Function.Injective embSub := fun x y h => eFin.injective (Fin.ext h)
  let toSub (A : Finset V) : Finset {v : V // v ∈ S} := A.subtype (· ∈ S)
  have htoSub_mem : ∀ (A : Finset V) (x : {v : V // v ∈ S}), x ∈ toSub A ↔ x.1 ∈ A :=
    fun _ _ => Finset.mem_subtype
  have htoSub_card : ∀ (A : Finset V), A ⊆ S → (toSub A).card = A.card := by
    intro A hA; rw [Finset.card_subtype]
    rw [Finset.filter_true_of_mem fun x hx => hA hx]
  have htoSub_injOn : ∀ (A B : Finset V), A ⊆ S → B ⊆ S → toSub A = toSub B → A = B := by
    intro A B hA hB hEq; ext v
    by_cases hvS : v ∈ S
    · have := congrArg (fun X => (⟨v, hvS⟩ : {x : V // x ∈ S}) ∈ X) hEq
      simpa [toSub] using this
    · exact ⟨fun h => absurd (hA h) hvS, fun h => absurd (hB h) hvS⟩
  have hE_sub : ∀ e ∈ E, e ⊆ S := fun e he x hx => mem_vertsOf_iff.mpr ⟨e, he, hx⟩
  have hT1_sub : ∀ Q ∈ T₁, Q ⊆ S := fun Q hQ x hx => mem_vertsOf_of_mem_clique hT₁ (by omega) hQ hx
  have hT2_sub : ∀ Q ∈ T₂, Q ⊆ S := fun Q hQ x hx => mem_vertsOf_of_mem_clique hT₂ (by omega) hQ hx
  let E' : Finset (Finset {v : V // v ∈ S}) := E.image toSub
  let T₁' : Finset (Finset {v : V // v ∈ S}) := T₁.image toSub
  let T₂' : Finset (Finset {v : V // v ∈ S}) := T₂.image toSub
  have hce_toSub : ∀ Q : Finset V, Q ⊆ S → cliqueEdges (toSub Q) = (cliqueEdges Q).image toSub := by
    intro Q hQ; ext f; simp only [mem_cliqueEdges_iff, Finset.mem_image]
    constructor
    · rintro ⟨hfsub, hfcard⟩
      refine ⟨f.image Subtype.val, ⟨fun v hv => ?_, ?_⟩, ?_⟩
      · rcases Finset.mem_image.mp hv with ⟨x, hxf, rfl⟩; exact (htoSub_mem Q x).mp (hfsub hxf)
      · rw [Finset.card_image_of_injective _ Subtype.val_injective, hfcard]
      · ext x; simp only [htoSub_mem, Finset.mem_image]
        exact ⟨fun ⟨y, hyf, hyx⟩ => (Subtype.ext hyx) ▸ hyf, fun hxf => ⟨x, hxf, rfl⟩⟩
    · rintro ⟨e, ⟨hesub, hecard⟩, rfl⟩
      exact ⟨fun x hx => (htoSub_mem Q x).mpr (hesub ((htoSub_mem e x).mp hx)),
        htoSub_card e (hesub.trans hQ) ▸ hecard⟩
  have hDecomp' : ∀ (B : Finset (Finset V)), IsKqDecomp q E B → (∀ Q ∈ B, Q ⊆ S) →
      IsKqDecomp q E' (B.image toSub) := by
    intro B hB hBsub; refine ⟨?_, ?_, ?_⟩
    · intro Q' hQ'; rcases Finset.mem_image.mp hQ' with ⟨Q, hQB, rfl⟩
      rw [htoSub_card Q (hBsub Q hQB), hB.1 Q hQB]
    · ext f; simp only [Finset.mem_biUnion, Finset.mem_image, E']
      constructor
      · rintro ⟨_, ⟨Q, hQB, rfl⟩, hf⟩
        rw [hce_toSub Q (hBsub Q hQB), Finset.mem_image] at hf
        rcases hf with ⟨e, heQ, rfl⟩
        exact ⟨e, hB.2.1 ▸ Finset.mem_biUnion.mpr ⟨Q, hQB, heQ⟩, rfl⟩
      · rintro ⟨e, heE, rfl⟩
        rw [← hB.2.1, Finset.mem_biUnion] at heE
        rcases heE with ⟨Q, hQB, heQ⟩
        exact ⟨toSub Q, ⟨Q, hQB, rfl⟩, hce_toSub Q (hBsub Q hQB) ▸ Finset.mem_image_of_mem _ heQ⟩
    · intro Q₁' h₁ Q₂' h₂ hne'
      rcases Finset.mem_image.mp h₁ with ⟨Q₁, hQ₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨Q₂, hQ₂, rfl⟩
      have hneQ : Q₁ ≠ Q₂ := fun h => hne' (h ▸ rfl)
      rw [hce_toSub Q₁ (hBsub Q₁ hQ₁), hce_toSub Q₂ (hBsub Q₂ hQ₂), Finset.disjoint_left]
      intro f hf1 hf2
      rcases Finset.mem_image.mp hf1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hf2 with ⟨e₂, he₂, hEq⟩
      have he12 : e₁ = e₂ := htoSub_injOn e₁ e₂ ((mem_cliqueEdges_iff.mp he₁).1.trans (hBsub Q₁ hQ₁))
        ((mem_cliqueEdges_iff.mp he₂).1.trans (hBsub Q₂ hQ₂)) hEq.symm
      exact Finset.disjoint_left.mp (hB.2.2 Q₁ hQ₁ Q₂ hQ₂ hneQ) he₁ (he12 ▸ he₂)
  have hT₁' : IsKqDecomp q E' T₁' := hDecomp' T₁ hT₁ hT1_sub
  have hT₂' : IsKqDecomp q E' T₂' := hDecomp' T₂ hT₂ hT2_sub
  have hdisj' : Disjoint T₁' T₂' := by
    rw [Finset.disjoint_left]; intro Q' h1 h2
    rcases Finset.mem_image.mp h1 with ⟨Q₁, hQ₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨Q₂, hQ₂, hEq⟩
    exact Finset.disjoint_left.mp hdisj hQ₁ ((htoSub_injOn Q₁ Q₂ (hT1_sub Q₁ hQ₁) (hT2_sub Q₂ hQ₂) hEq.symm) ▸ hQ₂)
  have hconn' : IsEdgeConnected T₁' T₂' := by
    intro Q₁' h₁ Q₂' h₂
    have hmem : ∀ Q' ∈ T₁' ∪ T₂', ∃ Q ∈ T₁ ∪ T₂, toSub Q = Q' := fun Q' hQ' => by
      rcases Finset.mem_union.mp hQ' with h | h
      · rcases Finset.mem_image.mp h with ⟨Q, hQ, rfl⟩; exact ⟨Q, Finset.mem_union_left _ hQ, rfl⟩
      · rcases Finset.mem_image.mp h with ⟨Q, hQ, rfl⟩; exact ⟨Q, Finset.mem_union_right _ hQ, rfl⟩
    rcases hmem Q₁' h₁ with ⟨Q₁, hQ₁, rfl⟩
    rcases hmem Q₂' h₂ with ⟨Q₂, hQ₂, rfl⟩
    have hpath := hconn Q₁ hQ₁ Q₂ hQ₂
    clear hQ₂ h₂
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail B C _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hstep with ⟨ha, hb, hnd⟩
      have hsub_of : ∀ Q ∈ T₁ ∪ T₂, Q ⊆ S := fun Q hQ => (Finset.mem_union.mp hQ).elim (hT1_sub Q) (hT2_sub Q)
      refine ⟨(Finset.mem_union.mp ha).elim (fun h => Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
                (fun h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)),
              (Finset.mem_union.mp hb).elim (fun h => Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
                (fun h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)), ?_⟩
      rw [hce_toSub B (hsub_of B ha), hce_toSub C (hsub_of C hb), Finset.not_disjoint_iff]
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨e, he1, he2⟩
      exact ⟨toSub e, Finset.mem_image_of_mem _ he1, Finset.mem_image_of_mem _ he2⟩
  let F := simpleTradeToFamily embSub T₁' T₂'
  obtain ⟨hUnif, hMin, hFcard, hgt2, hVcard⟩ :=
    simpleTrade_to_minimalClosed (by omega) hT₁' hT₂' hdisj' (hne.image toSub) hconn' hinjSub
  have hE'_card : E'.card = E.card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq => htoSub_injOn e₁ e₂ (hE_sub e₁ he₁) (hE_sub e₂ he₂) hEq
  have hV'_card : (vertsOf E').card = S.card := by
    have hV'_eq : vertsOf E' = Finset.univ := by
      ext x; simp only [Finset.mem_univ, iff_true, mem_vertsOf_iff]
      rcases mem_vertsOf_iff.mp x.2 with ⟨e, heE, hxe⟩
      exact ⟨toSub e, Finset.mem_image_of_mem _ heE, (htoSub_mem e x).mpr hxe⟩
    rw [hV'_eq, Finset.card_univ, Fintype.card_coe]
  have hE'_T1' : E'.card = T₁'.card * q.choose 2 := card_edges_of_decomp hT₁'
  have hTightF : IsTight q F := by
    refine ⟨hUnif, hMin, hgt2, ?_⟩
    have hch : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    have hq_mul : q * (4 * (usedVerts F).card) = q * ((q - 1) * F.card + 8) := by
      rw [hVcard, hV'_card, hFcard]
      calc q * (4 * S.card) = 4 * (q * S.card) := by ring
        _ = 4 * (E.card + 2 * q) := by rw [heq]
        _ = 4 * E'.card + 8 * q := by rw [hE'_card]; ring
        _ = 2 * T₁'.card * (2 * q.choose 2) + 8 * q := by rw [hE'_T1']; ring
        _ = 2 * T₁'.card * (q * (q - 1)) + 8 * q := by rw [hch]
        _ = q * ((q - 1) * (2 * T₁'.card) + 8) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hq_mul
  -- Every `Q₁ ∈ T₁` maps to `(true, finsetToBlock embSub (toSub Q₁)) ∈ F`, which has an opposite twin in `F`!
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  intro Q₁ hQ₁
  have hQ₁' : toSub Q₁ ∈ T₁' := Finset.mem_image_of_mem _ hQ₁
  have hmemF : (true, finsetToBlock embSub (toSub Q₁)) ∈ F := by
    unfold F simpleTradeToFamily
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨toSub Q₁, Finset.mem_val.mpr hQ₁', rfl⟩))
  obtain ⟨W, a, b, htw, hsb_eq⟩ := tight_every_block_has_twin hq F.card F le_rfl hTightF _ hmemF
  have hpos_eq : finsetToBlock embSub (toSub Q₁) = W + {a} := by
    rcases hsb_eq with h1 | h2
    · exact congrArg Prod.snd h1
    · cases h2
  have hneg_mem : (false, W + {b}) ∈ F := htw.2.2
  unfold F simpleTradeToFamily at hneg_mem
  rcases Multiset.mem_add.mp hneg_mem with hL | hR
  · rcases Multiset.mem_map.mp hL with ⟨_, _, h⟩; cases h
  · rcases Multiset.mem_map.mp hR with ⟨Q₂', hQ₂'m, hEq2⟩
    have hQ₂' : Q₂' ∈ T₂' := Finset.mem_val.mp hQ₂'m
    rcases Finset.mem_image.mp hQ₂' with ⟨Q₂, hQ₂, rfl⟩
    have hQ₂_eq : finsetToBlock embSub (toSub Q₂) = W + {b} := congrArg Prod.snd hEq2
    -- Since `embSub` is injective, `|(toSub Q₁) ∩ (toSub Q₂)| = |W.toFinset| = q - 1`, hence `|Q₁ ∩ Q₂| = q - 1`!
    have hW_card : W.card = q - 1 := by
      have h1 := congrArg Multiset.card hpos_eq
      rw [finsetToBlock, Multiset.card_map, Finset.card_val, htoSub_card Q₁ (hT1_sub Q₁ hQ₁),
        hT₁.1 Q₁ hQ₁, Multiset.card_add] at h1
      simp at h1; omega
    have hSF_W : ∀ u, W.count u ≤ 1 := fun u => by
      have := tight_squarefree hq F.card F le_rfl hTightF _ hmemF u
      dsimp only at this; rw [hpos_eq, Multiset.count_add] at this; omega
    have ha_W : a ∉ W := fun haW => by
      have := tight_squarefree hq F.card F le_rfl hTightF _ hmemF a
      dsimp only at this; rw [hpos_eq, Multiset.count_add, Multiset.count_singleton_self] at this
      have := Multiset.count_pos.mpr haW; omega
    have hb_W : b ∉ W := fun hbW => by
      have := tight_squarefree hq F.card F le_rfl hTightF _ htw.2.2 b
      dsimp only at this; rw [Multiset.count_add, Multiset.count_singleton_self] at this
      have := Multiset.count_pos.mpr hbW; omega
    have himg1 : (toSub Q₁).image embSub = insert a W.toFinset := by
      ext x; rw [Finset.mem_image, Finset.mem_insert, Multiset.mem_toFinset]
      have hiff : x ∈ finsetToBlock embSub (toSub Q₁) ↔ x ∈ W + {a} := by rw [hpos_eq]
      simp only [finsetToBlock, Multiset.mem_map, Finset.mem_val, Multiset.mem_add,
        Multiset.mem_singleton] at hiff
      rw [hiff, or_comm]
    have himg2 : (toSub Q₂).image embSub = insert b W.toFinset := by
      ext x; rw [Finset.mem_image, Finset.mem_insert, Multiset.mem_toFinset]
      have hiff : x ∈ finsetToBlock embSub (toSub Q₂) ↔ x ∈ W + {b} := by rw [hQ₂_eq]
      simp only [finsetToBlock, Multiset.mem_map, Finset.mem_val, Multiset.mem_add,
        Multiset.mem_singleton] at hiff
      rw [hiff, or_comm]
    have hinter_img : ((toSub Q₁ ∩ toSub Q₂).image embSub) = W.toFinset := by
      have himg_inter : (toSub Q₁ ∩ toSub Q₂).image embSub =
          (toSub Q₁).image embSub ∩ (toSub Q₂).image embSub := by
        ext x; simp only [Finset.mem_image, Finset.mem_inter]
        constructor
        · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨y, h1, rfl⟩, ⟨y, h2, rfl⟩⟩
        · rintro ⟨⟨y₁, h1, rfl⟩, ⟨y₂, h2, hEq⟩⟩; exact ⟨y₁, ⟨h1, hinjSub hEq ▸ h2⟩, rfl⟩
      rw [himg_inter, himg1, himg2]
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxW, rfl | hxW2⟩
        · exact absurd rfl htw.1
        · exact hxW2
        · exact hxW
        · exact hxW
      · intro hxW; exact ⟨Or.inr hxW, Or.inr hxW⟩
    have hcard_inter' : (toSub Q₁ ∩ toSub Q₂).card = q - 1 := by
      rw [← Finset.card_image_of_injective _ hinjSub, hinter_img,
        Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.mpr hSF_W), hW_card]
    have hcard_inter : (Q₁ ∩ Q₂).card = q - 1 := by
      have htoSub_inter : toSub (Q₁ ∩ Q₂) = toSub Q₁ ∩ toSub Q₂ := by
        ext x; simp [toSub]
      rw [← htoSub_card (Q₁ ∩ Q₂) (Finset.inter_subset_left.trans (hT1_sub Q₁ hQ₁)),
        htoSub_inter, hcard_inter']
    exact Finset.mem_image.mpr ⟨(Q₁, Q₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQ₁, hQ₂⟩, hcard_inter⟩, rfl⟩

/-- Exact mixed-trade gap at `q = 4`: `b > 0 → 4 * |V(E)| ≤ |E| + 6` (equivalently `2qv + q^2 ≤ 2e + 7q`). -/
theorem closed_kq_trade_mixed_exact_q4 {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 4 E T₁) (hT₂ : IsKqDecomp 4 E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = 4 - 1)).image Prod.fst).card) :
    4 * (vertsOf E).card ≤ E.card + 6 := by
  have hle := closed_k4_trade_sharp_bound hT₁ hT₂ hdisj hne hconn
  have hne_eq : 4 * (vertsOf E).card ≠ E.card + 8 := fun hEq => by
    have h0 := closed_kq_trade_pure_of_eq_sharp_q4_q5 (Or.inl rfl) hT₁ hT₂ hdisj hne hconn hEq
    omega
  have hE6 : E.card = T₁.card * 6 := by
    have h42 : Nat.choose 4 2 = 6 := by decide
    rw [← h42]; exact card_edges_of_decomp hT₁
  omega

/-- Exact mixed-trade gap at `q = 5`: `b > 0 → 5 * |V(E)| ≤ |E| + 5` (equivalently `2qv + q^2 ≤ 2e + 7q`). -/
theorem closed_kq_trade_mixed_exact_q5 {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 5 E T₁) (hT₂ : IsKqDecomp 5 E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = 5 - 1)).image Prod.fst).card) :
    5 * (vertsOf E).card ≤ E.card + 5 := by
  have hle := closed_k5_trade_sharp_bound hT₁ hT₂ hdisj hne hconn
  have hne_eq : 5 * (vertsOf E).card ≠ E.card + 10 := fun hEq => by
    have h0 := closed_kq_trade_pure_of_eq_sharp_q4_q5 (Or.inr rfl) hT₁ hT₂ hdisj hne hconn hEq
    omega
  have hE10 : E.card = T₁.card * 10 := by
    have h52 : Nat.choose 5 2 = 10 := by decide
    rw [← h52]; exact card_edges_of_decomp hT₁
  omega

/-- **Universal Exact Mixed-Trade Gap for ALL `q ≥ 4`:**
Every simple edge-connected closed `K_q`-trade `(T₁, T₂)` with `q ≥ 4` and positive residual count
satisfies `2 * q * |V(E)| + q * q ≤ 2 * |E| + 7 * q` (i.e. `2e - 2qv ≥ q(q - 7)`). -/
theorem closed_kq_trade_mixed_exact_all_q {V : Type*} [DecidableEq V] {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card) :
    2 * q * (vertsOf E).card + q * q ≤ 2 * E.card + 7 * q := by
  by_cases hq4 : q = 4
  · subst hq4; have := closed_kq_trade_mixed_exact_q4 hT₁ hT₂ hdisj hne hconn hb; omega
  · by_cases hq5 : q = 5
    · subst hq5; have := closed_kq_trade_mixed_exact_q5 hT₁ hT₂ hdisj hne hconn hb; omega
    · by_cases hq6 : q = 6
      · subst hq6
        let td : TradeTrailsAndRank.TradeData 6 E T₁ T₂ := ⟨by omega, hT₁, hT₂, hdisj, hconn, hne⟩
        have := td.closed_kq_trade_mixed_six rfl hb; omega
      · by_cases hq7 : q = 7
        · subst hq7
          let td : TradeTrailsAndRank.TradeData 7 E T₁ T₂ := ⟨by omega, hT₁, hT₂, hdisj, hconn, hne⟩
          have := td.closed_kq_trade_mixed_ge_seven le_rfl hb; omega
        · by_cases hq8 : q = 8
          · subst hq8
            have := DAbsAllQ.closed_kq_trade_mixed_strict_ge_eight le_rfl hT₁ hT₂ hdisj hne hconn hb
            omega
          · have hq9 : 9 ≤ q := by omega
            let td : TradeTrailsAndRank.TradeData q E T₁ T₂ := ⟨by omega, hT₁, hT₂, hdisj, hconn, hne⟩
            exact td.closed_kq_trade_mixed_exact_ge_nine hq9 hb

/-- **Universal Purity of Sharp Extremizers for ALL `q ≥ 4`:**
Every simple edge-connected closed `K_q`-trade (`q ≥ 4`) attaining `q * |V(E)| = |E| + 2 * q`
has zero residual blocks (every block has a `(q - 1)`-twin). -/
theorem closed_kq_trade_pure_of_eq_sharp_all_q {V : Type*} [DecidableEq V] {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (heq : q * (vertsOf E).card = E.card + 2 * q) :
    (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card = 0 := by
  by_contra hne0
  have hb : 0 < (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card :=
    Nat.pos_of_ne_zero hne0
  have hgap := closed_kq_trade_mixed_exact_all_q hq hT₁ hT₂ hdisj hne hconn hb
  nlinarith

/-- **Universal Sharpness of the Exact Mixed-Trade Gap for ALL `q ≥ 4`:**
For every `q ≥ 4`, there exists an explicit edge-connected simple closed `K_q`-trade with
`residualCount = 1` attaining exact equality `2 * q * |V(E)| + q * q = 2 * |E| + 7 * q`. -/
theorem mixed_trade_exact_gap_sharp_all_q (q : ℕ) (hq : 4 ≤ q) :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade q T₁ T₂ ∧
      IsKqDecomp q E T₁ ∧
      IsKqDecomp q E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧
      (T₁ \ ((T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)).image Prod.fst).card = 1 ∧
      2 * q * (vertsOf E).card + q * q = 2 * E.card + 7 * q := by
  obtain ⟨E, T₁, T₂, hTr, hD1, hD2, hconn, hres, hv, he⟩ := MixedTradeWitnesses.mixed_trade_witness_family q hq
  refine ⟨E, T₁, T₂, hTr, hD1, hD2, hconn, hres, ?_⟩
  have hch : 2 * q.choose 2 = q * (q - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
  have h2e : 2 * E.card = (4 * q - 1) * (q * (q - 1)) := by
    rw [he, ← mul_assoc, mul_comm 2 (4 * q - 1), mul_assoc, hch]
  have hqZ : (2 * q * (vertsOf E).card + q * q : ℤ) = (2 * E.card + 7 * q : ℤ) := by
    have hvZ : ((vertsOf E).card : ℤ) = (q : ℤ) + 2 + 2 * ((q : ℤ) - 1) ^ 2 := by
      rw [hv]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
    have heZ : (2 * E.card : ℤ) = (4 * (q : ℤ) - 1) * ((q : ℤ) * ((q : ℤ) - 1)) := by
      have : ((2 * E.card : ℕ) : ℤ) = (((4 * q - 1) * (q * (q - 1)) : ℕ) : ℤ) := by exact_mod_cast h2e
      push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * q), Nat.cast_sub (by omega : 1 ≤ q)] at this
      push_cast at this; linarith
    rw [hvZ, heZ]; ring
  exact_mod_cast hqZ

end DKPAbsorberBarrier.MixedExactGap

end
