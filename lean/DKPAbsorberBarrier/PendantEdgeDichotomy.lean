module

public import DKPAbsorberBarrier.Basic
public import Mathlib.Tactic

/-!
# The Universal Pendant-Edge Dichotomy: `d_abs^{[r]}(F) = m_r(F)`

Author: James Kurz. Released under the MIT license.

Let `F` be a finite `r`-uniform hypergraph (`r ≥ 2`) with a *pendant edge*: an edge `p` with exactly
one vertex `w` of degree above one. This module proves that the absorber density threshold of `F`
equals its ordinary `r`-density,

  `d_abs^{[r]}(F) = m_r(F) = max_{H ⊆ F, v(H) > r} (e(H) - 1) / (v(H) - r)`,

and that the threshold is attained whenever `m_r(F) > 1 / (r - 1)`.

* **Definitions.** Copies, decompositions, divisibility at every level `0 ≤ i < r`, absorbers with
  independent roots, the rooted and ordinary density tests, `AdmissibleF`, `dAbsF` and `mr`.
* **Lower bound.** A matching of `e(F)` edges is divisible, and every absorber of it contains a
  copy of `F` (`mr_le_of_admissible`).
* **Upper bound.** Each leave edge is joined to an edge of a fresh copy of `F` by a long loose path,
  and a private copy of `F - p` is attached at every port of the path (`Rig`). Both consecutive path
  edges at a port complete that copy to a copy of `F`, which gives the two decompositions.
* **Example.** The paw graph has threshold `2`, and `2` is attained.
-/

@[expose] public section

namespace DKPAbsorberBarrier.PendantEdgeDichotomy

open Finset

/-! ### Definitions -/

section Defs

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Every edge of `E` has exactly `r` vertices. -/
def IsRUniform (r : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = r

/-- The number of edges of `E` containing the set `S`. -/
def codeg (E : Finset (Finset V)) (S : Finset V) : ℕ :=
  (E.filter (fun e => S ⊆ e)).card

/-- The greatest common divisor of the degrees of all `i`-sets of vertices of `F`. -/
def degGcd (F : Finset (Finset W)) (i : ℕ) : ℕ :=
  ((vertsOf F).powersetCard i).gcd (codeg F)

/-- `F`-divisibility of the `r`-graph `E_L` on `V_L`, at every level `0 ≤ i < r`. -/
def IsFDivisible (r : ℕ) (F : Finset (Finset W)) (E_L : Finset (Finset V)) (V_L : Finset V) :
    Prop :=
  IsRUniform r E_L ∧ vertsOf E_L ⊆ V_L ∧
    ∀ S ⊆ V_L, S.card < r → degGcd F S.card ∣ codeg E_L S

/-- `K` is the edge set of a copy of `F`. -/
def IsFCopy (F : Finset (Finset W)) (K : Finset (Finset V)) : Prop :=
  ∃ φ : W → V, Set.InjOn φ ↑(vertsOf F) ∧ K = F.image (fun e => e.image φ)

/-- `B` is a decomposition of `E` into edge-disjoint copies of `F`. -/
def IsFDecomp (F : Finset (Finset W)) (E : Finset (Finset V)) (B : Finset (Finset (Finset V))) :
    Prop :=
  (∀ K ∈ B, IsFCopy F K) ∧ B.biUnion id = E ∧
    ∀ K₁ ∈ B, ∀ K₂ ∈ B, K₁ ≠ K₂ → Disjoint K₁ K₂

/-- `E_A` is an `F`-absorber for the leave `E_L`, with independent root set `V_L`: both `E_A` and
`E_A ∪ E_L` decompose into copies of `F`. -/
def IsFAbsorber (r : ℕ) (F : Finset (Finset W)) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset (Finset V))) : Prop :=
  IsRUniform r E_L ∧ IsRUniform r E_A ∧ vertsOf E_L ⊆ V_L ∧ (∀ e ∈ E_A, ¬ e ⊆ V_L) ∧
    Disjoint E_L E_A ∧ IsFDecomp F E_A B₁ ∧ IsFDecomp F (E_A ∪ E_L) B₂

/-- The rooted `r`-density bound `m_r(E, R) ≤ D`: the rooted test and the ordinary test. -/
def RDensLe (r : ℕ) (E : Finset (Finset V)) (R : Finset V) (D : ℝ) : Prop :=
  (∀ H ⊆ E, (vertsOf H \ R).Nonempty → (H.card : ℝ) / ((vertsOf H \ R).card : ℝ) ≤ D) ∧
  (∀ H ⊆ E, r < (vertsOf H).card →
    ((H.card : ℝ) - 1) / (((vertsOf H).card : ℝ) - (r : ℝ)) ≤ D)

/-- `D > 0` is admissible for `F`-absorbers: every `F`-divisible leave on at most `C₁` vertices has
an absorber on at most `C₂` vertices whose rooted `r`-density is at most `D`. -/
def AdmissibleF (r : ℕ) (F : Finset (Finset W)) (D : ℝ) : Prop :=
  0 < D ∧ ∀ C₁ : ℕ, ∃ C₂ : ℕ, ∀ (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ),
    V_L.card ≤ C₁ → IsFDivisible r F E_L V_L →
    ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset (Finset ℕ))),
      V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧ V_A.card ≤ C₂ ∧
      IsFAbsorber r F E_L E_A V_L B₁ B₂ ∧ RDensLe r E_A V_L D

/-- The absorber density threshold `d_abs^{[r]}(F)`. -/
noncomputable def dAbsF (r : ℕ) (F : Finset (Finset W)) : ℝ :=
  sInf {D : ℝ | AdmissibleF r F D}

/-- The values `(e(H) - 1) / (v(H) - r)` over subgraphs `H ⊆ F` with `v(H) > r`. -/
def densityValues (r : ℕ) (F : Finset (Finset W)) : Set ℝ :=
  {x | ∃ H ⊆ F, r < (vertsOf H).card ∧
    x = ((H.card : ℝ) - 1) / (((vertsOf H).card : ℝ) - (r : ℝ))}

/-- The ordinary `r`-density `m_r(F)`. -/
noncomputable def mr (r : ℕ) (F : Finset (Finset W)) : ℝ :=
  sSup (densityValues r F)

/-- `p` is a pendant edge of `F` attached at `w`: another edge contains `w`, and every other vertex
of `p` lies in no other edge. -/
structure IsPendantEdge (F : Finset (Finset W)) (p : Finset W) (w : W) : Prop where
  mem : p ∈ F
  port : w ∈ p
  meets : ∃ q ∈ F, q ≠ p ∧ w ∈ q
  tips : ∀ x ∈ p, x ≠ w → ∀ q ∈ F, x ∈ q → q = p

end Defs

/-! ### Elementary facts about supports and densities -/

section Elementary

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

lemma mem_verts {E : Finset (Finset V)} {v : V} : v ∈ vertsOf E ↔ ∃ e ∈ E, v ∈ e := by
  simp [vertsOf]

lemma verts_mono {E₁ E₂ : Finset (Finset V)} (h : E₁ ⊆ E₂) : vertsOf E₁ ⊆ vertsOf E₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

lemma edge_sub_verts {E : Finset (Finset V)} {e : Finset V} (he : e ∈ E) : e ⊆ vertsOf E :=
  fun _ hx => mem_verts.mpr ⟨e, he, hx⟩

lemma verts_insert (e : Finset V) (E : Finset (Finset V)) :
    vertsOf (insert e E) = e ∪ vertsOf E := by
  simp [vertsOf]

lemma densityValues_finite (r : ℕ) (F : Finset (Finset W)) : (densityValues r F).Finite := by
  refine (F.powerset.image (fun H => ((H.card : ℝ) - 1) /
    (((vertsOf H).card : ℝ) - (r : ℝ)))).finite_toSet.subset ?_
  rintro x ⟨H, hH, -, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨H, Finset.mem_powerset.mpr hH, rfl⟩)

lemma ratio_le_mr {r : ℕ} {F H : Finset (Finset W)} (hH : H ⊆ F) (hv : r < (vertsOf H).card) :
    ((H.card : ℝ) - 1) / (((vertsOf H).card : ℝ) - (r : ℝ)) ≤ mr r F :=
  le_csSup (densityValues_finite r F).bddAbove ⟨H, hH, hv, rfl⟩

/-- The ordinary test in product form, for every nonempty subgraph of `F`. -/
lemma ordinary_le {r : ℕ} {F H : Finset (Finset W)} {D : ℝ} (hF : IsRUniform r F)
    (hD : mr r F ≤ D) (hH : H ⊆ F) (hne : H.Nonempty) :
    (H.card : ℝ) - 1 ≤ D * (((vertsOf H).card : ℝ) - r) := by
  obtain ⟨e, he⟩ := hne
  have hge : r ≤ (vertsOf H).card := (hF e (hH he)) ▸ Finset.card_le_card (edge_sub_verts he)
  rcases hge.eq_or_lt with heq | hlt
  · have hall : ∀ g ∈ H, g = vertsOf H := fun g hg =>
      Finset.eq_of_subset_of_card_le (edge_sub_verts hg) (by rw [hF g (hH hg), ← heq])
    have hcard : H.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      (hall x hx).trans (hall y hy).symm
    have h1 : (H.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    rw [← heq]; simpa using h1
  · have hpos : (0 : ℝ) < ((vertsOf H).card : ℝ) - r := by
      have : (r : ℝ) < ((vertsOf H).card : ℝ) := by exact_mod_cast hlt
      linarith
    exact (div_le_iff₀ hpos).mp ((ratio_le_mr hH hlt).trans hD)

/-- A pendant edge forces `m_r(F) ≥ 1 / (r - 1)`. -/
lemma mr_ge {r : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W} (hr : 2 ≤ r)
    (hF : IsRUniform r F) (hp : IsPendantEdge F p w) : 1 / ((r : ℝ) - 1) ≤ mr r F := by
  obtain ⟨q, hq, hqp, hwq⟩ := hp.meets
  have hsub : ({p, q} : Finset (Finset W)) ⊆ F := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp.mem
    · rw [Finset.mem_singleton.mp hx]; exact hq
  have hverts : vertsOf ({p, q} : Finset (Finset W)) = p ∪ q := by simp [vertsOf]
  have hunion := Finset.card_union_add_card_inter p q
  rw [hF p hp.mem, hF q hq] at hunion
  have hinter : 1 ≤ (p ∩ q).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hp.port, hwq⟩⟩
  have hlt : r < (p ∪ q).card := by
    by_contra hcon
    have h1 : p = p ∪ q := Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (by rw [hF p hp.mem]; omega)
    have h2 : q = p ∪ q := Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (by rw [hF q hq]; omega)
    exact hqp (h2.trans h1.symm)
  have hle : (p ∪ q).card + 1 ≤ 2 * r := by omega
  have hmain := ratio_le_mr (r := r) hsub (by rw [hverts]; exact hlt)
  rw [hverts, Finset.card_pair (Ne.symm hqp)] at hmain
  refine le_trans ?_ hmain
  have h1 : (r : ℝ) < ((p ∪ q).card : ℝ) := by exact_mod_cast hlt
  have h2 : ((p ∪ q).card : ℝ) + 1 ≤ 2 * r := by exact_mod_cast hle
  have h3 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  push_cast
  linarith

end Elementary

/-! ### Lower bound -/

section LowerBound

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- A host graph that contains a copy of `F` and passes the ordinary test at `D ≥ 0` satisfies
`m_r(F) ≤ D`. This holds for every `F`. -/
theorem mr_le_of_copy {r : ℕ} {F : Finset (Finset W)} {K E : Finset (Finset V)} {R : Finset V}
    {D : ℝ} (hK : IsFCopy F K) (hKE : K ⊆ E) (hD : 0 ≤ D) (hE : RDensLe r E R D) :
    mr r F ≤ D := by
  obtain ⟨φ, hφ, rfl⟩ := hK
  refine Real.sSup_le ?_ hD
  rintro x ⟨H, hH, hv, rfl⟩
  have hverts : vertsOf (H.image (fun e => e.image φ)) = (vertsOf H).image φ := by
    ext y; simp only [mem_verts, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨z, ⟨e, he, hz⟩, rfl⟩
    · rintro ⟨z, ⟨e, he, hz⟩, rfl⟩
      exact ⟨_, ⟨e, he, rfl⟩, Finset.mem_image_of_mem φ hz⟩
  have hcv : ((vertsOf H).image φ).card = (vertsOf H).card :=
    Finset.card_image_of_injOn (hφ.mono (by exact_mod_cast verts_mono hH))
  have hce : (H.image (fun e => e.image φ)).card = H.card := by
    refine Finset.card_image_of_injOn ?_
    intro e he g hg heg
    have h1 : (e : Set W) ⊆ ↑(vertsOf F) := by exact_mod_cast edge_sub_verts (hH he)
    have h2 : (g : Set W) ⊆ ↑(vertsOf F) := by exact_mod_cast edge_sub_verts (hH hg)
    have h3 : φ '' (e : Set W) = φ '' (g : Set W) := by
      have := congrArg (fun s : Finset V => (s : Set V)) heg
      simpa using this
    exact_mod_cast (hφ.image_eq_image_iff h1 h2).mp h3
  have hsub : H.image (fun e => e.image φ) ⊆ E := (Finset.image_subset_image hH).trans hKE
  have := hE.2 _ hsub (by rw [hverts, hcv]; exact hv)
  rwa [hverts, hcv, hce] at this

/-- The leave used for the lower bound: `b` disjoint blocks of `r` consecutive integers. -/
def matching (r b : ℕ) : Finset (Finset ℕ) :=
  (range b).image (fun j => Finset.Ico (j * r) (j * r + r))

lemma matching_disjoint {r b : ℕ} {e g : Finset ℕ} (he : e ∈ matching r b)
    (hg : g ∈ matching r b) {x : ℕ} (hxe : x ∈ e) (hxg : x ∈ g) : e = g := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hg
  rw [Finset.mem_Ico] at hxe hxg
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · nlinarith [Nat.mul_le_mul_right r (Nat.succ_le_of_lt h), Nat.succ_mul i r]
    · exact h
    · nlinarith [Nat.mul_le_mul_right r (Nat.succ_le_of_lt h), Nat.succ_mul j r]
  rw [hij]

lemma matching_card {r b : ℕ} (hr : 1 ≤ r) : (matching r b).card = b := by
  unfold matching
  rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro i j hij
  have h1 : i * r ∈ Finset.Ico (j * r) (j * r + r) := by
    have h : i * r ∈ Finset.Ico (i * r) (i * r + r) := by simp; omega
    have hij' : Finset.Ico (i * r) (i * r + r) = Finset.Ico (j * r) (j * r + r) := hij
    rwa [hij'] at h
  have h2 : j * r ∈ Finset.Ico (i * r) (i * r + r) := by
    have h : j * r ∈ Finset.Ico (j * r) (j * r + r) := by simp; omega
    have hij' : Finset.Ico (i * r) (i * r + r) = Finset.Ico (j * r) (j * r + r) := hij
    rwa [← hij'] at h
  rw [Finset.mem_Ico] at h1 h2
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (le_antisymm h2.1 h1.1)

/-- With a pendant edge, every level `1 ≤ i < r` has degree gcd `1`. -/
lemma degGcd_eq_one {r i : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W}
    (hF : IsRUniform r F) (hp : IsPendantEdge F p w) (hi : 1 ≤ i) (hir : i < r) :
    degGcd F i = 1 := by
  have hcard : i ≤ (p.erase w).card := by
    rw [Finset.card_erase_of_mem hp.port, hF p hp.mem]; omega
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hcard
  have hSp : S ⊆ p := hS.trans (Finset.erase_subset _ _)
  have hone : codeg F S = 1 := by
    unfold codeg
    rw [Finset.card_eq_one]
    refine ⟨p, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hSq⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hx' := Finset.mem_erase.mp (hS hx)
      exact hp.tips x hx'.2 hx'.1 q hq (hSq hx)
    · rintro rfl; exact ⟨hp.mem, hSp⟩
  have hdvd : degGcd F i ∣ codeg F S := Finset.gcd_dvd
    (Finset.mem_powersetCard.mpr ⟨hSp.trans (edge_sub_verts hp.mem), hSc⟩)
  rw [hone] at hdvd
  exact Nat.dvd_one.mp hdvd

lemma degGcd_zero (F : Finset (Finset W)) : degGcd F 0 = F.card := by
  simp [degGcd, codeg, Finset.powersetCard_zero]

/-- **Lower bound.** Every admissible density for a hypergraph with a pendant edge is at least
`m_r(F)`: absorbers of a matching of `e(F)` edges contain a copy of `F`. -/
theorem mr_le_of_admissible {r : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W} {D : ℝ}
    (hr : 2 ≤ r) (hF : IsRUniform r F) (hp : IsPendantEdge F p w) (hD : AdmissibleF r F D) :
    mr r F ≤ D := by
  obtain ⟨hD0, hAdm⟩ := hD
  let E_L := matching r F.card
  let V_L := vertsOf E_L
  have hunif : IsRUniform r E_L := by
    intro e he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
    simp
  have hdiv : IsFDivisible r F E_L V_L := by
    refine ⟨hunif, Finset.Subset.refl _, fun S _ hSr => ?_⟩
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0, degGcd_zero, Finset.card_eq_zero.mp h0]
      have : codeg E_L ∅ = F.card := by
        simp only [codeg, Finset.empty_subset, Finset.filter_true]
        exact matching_card (by omega)
      rw [this]
    · rw [degGcd_eq_one hF hp hpos hSr]; exact one_dvd _
  obtain ⟨C₂, hC₂⟩ := hAdm V_L.card
  obtain ⟨E_A, V_A, B₁, B₂, -, -, -, hAbs, hDens⟩ := hC₂ E_L V_L le_rfl hdiv
  obtain ⟨-, -, -, -, -, hB1, hB2⟩ := hAbs
  have hAne : E_A.Nonempty := by
    by_contra hA
    rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    rw [Finset.empty_union] at hB2
    have hLne : E_L.Nonempty := Finset.card_pos.mp (by
      rw [show E_L.card = F.card from matching_card (by omega)]
      exact Finset.card_pos.mpr ⟨p, hp.mem⟩)
    obtain ⟨e, he⟩ := hLne
    rw [← hB2.2.1] at he
    obtain ⟨K, hK, -⟩ := Finset.mem_biUnion.mp he
    have hKL : K ⊆ E_L := by
      rw [← hB2.2.1]; exact Finset.subset_biUnion_of_mem id hK
    obtain ⟨φ, hφ, rfl⟩ := hB2.1 K hK
    obtain ⟨q, hq, hqp, hwq⟩ := hp.meets
    have h1 := matching_disjoint (hKL (Finset.mem_image_of_mem _ hp.mem))
      (hKL (Finset.mem_image_of_mem _ hq)) (Finset.mem_image_of_mem φ hp.port)
      (Finset.mem_image_of_mem φ hwq)
    have h2 : φ '' (p : Set W) = φ '' (q : Set W) := by
      have := congrArg (fun s : Finset ℕ => (s : Set ℕ)) h1
      simpa using this
    have h3 : (p : Set W) = q := (hφ.image_eq_image_iff
      (by exact_mod_cast edge_sub_verts hp.mem) (by exact_mod_cast edge_sub_verts hq)).mp h2
    exact hqp (by exact_mod_cast h3.symm)
  obtain ⟨e, he⟩ := hAne
  rw [← hB1.2.1] at he
  obtain ⟨K, hK, -⟩ := Finset.mem_biUnion.mp he
  have hKA : K ⊆ E_A := by rw [← hB1.2.1]; exact Finset.subset_biUnion_of_mem id hK
  exact mr_le_of_copy (hB1.1 K hK) hKA hD0.le hDens

end LowerBound

/-! ### The leaf flip at a port -/

section Flip

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- **Leaf flip.** Place `F - p` by `ψ`. Any `r`-edge `E` that meets this placement exactly in the
image of the port `w` completes it to a copy of `F`. -/
theorem isFCopy_insert {r : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W}
    (hF : IsRUniform r F) (hp : IsPendantEdge F p w) {E : Finset V} (hE : E.card = r)
    {ψ : W → V} (hψ : Function.Injective ψ) (hw : ψ w ∈ E) (hout : ∀ x, x ≠ w → ψ x ∉ E) :
    IsFCopy F (insert E ((F.erase p).image (fun e => e.image ψ))) := by
  have hcard : (p.erase w).card = (E.erase (ψ w)).card := by
    rw [Finset.card_erase_of_mem hp.port, Finset.card_erase_of_mem hw, hF p hp.mem, hE]
  let θ := Finset.equivOfCardEq hcard
  let φ : W → V := fun x => if h : x ∈ p.erase w then (θ ⟨x, h⟩ : V) else ψ x
  have hφin : ∀ x (h : x ∈ p.erase w), φ x = (θ ⟨x, h⟩ : V) := fun x h => dite_eq_left h
  have hφout : ∀ x, x ∉ p.erase w → φ x = ψ x := fun x h => dite_eq_right h
  have hθmem : ∀ x (h : x ∈ p.erase w), φ x ∈ E.erase (ψ w) := fun x h => by
    rw [hφin x h]; exact (θ ⟨x, h⟩).2
  have hmixed : ∀ x ∈ p.erase w, ∀ y ∉ p.erase w, φ x ≠ φ y := by
    intro x hx y hy hxy
    have h1 := Finset.mem_erase.mp (hθmem x hx)
    rw [hxy, hφout y hy] at h1
    by_cases hyw : y = w
    · exact h1.1 (by rw [hyw])
    · exact hout y hyw h1.2
  refine ⟨φ, ?_, ?_⟩
  · intro x _ y _ hxy
    by_cases hx : x ∈ p.erase w <;> by_cases hy : y ∈ p.erase w
    · rw [hφin x hx, hφin y hy] at hxy
      have := θ.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
    · exact absurd hxy (hmixed x hx y hy)
    · exact absurd hxy.symm (hmixed y hy x hx)
    · rw [hφout x hx, hφout y hy] at hxy; exact hψ hxy
  · have hrest : (F.erase p).image (fun e => e.image φ) =
        (F.erase p).image (fun e => e.image ψ) := by
      refine Finset.image_congr fun q hq => ?_
      have hq' := Finset.mem_erase.mp (Finset.mem_coe.mp hq)
      refine Finset.image_congr fun x hx => hφout x fun hxp => ?_
      have hx' := Finset.mem_erase.mp hxp
      exact hq'.1 (hp.tips x hx'.2 hx'.1 q hq'.2 hx)
    have hpimg : p.image φ = E := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        by_cases hxw : x = w
        · rw [hφout x (by simp [hxw]), hxw]; exact hw
        · exact Finset.mem_of_mem_erase (hθmem x (Finset.mem_erase.mpr ⟨hxw, hx⟩))
      · have hsub : E ⊆ p.image φ := by
          intro y hy
          by_cases hyw : y = ψ w
          · exact Finset.mem_image.mpr ⟨w, hp.port, by rw [hφout w (by simp), hyw]⟩
          · obtain ⟨⟨x, hx⟩, hxy⟩ := θ.surjective ⟨y, Finset.mem_erase.mpr ⟨hyw, hy⟩⟩
            refine Finset.mem_image.mpr ⟨x, Finset.mem_of_mem_erase hx, ?_⟩
            rw [hφin x hx, hxy]
        exact Finset.card_le_card hsub
    conv_rhs => rw [← Finset.insert_erase hp.mem]
    rw [Finset.image_insert, hrest, hpimg]

end Flip

/-! ### The absorber: loose paths with a copy of `F - p` at every port -/

/-- Labels of the fresh vertices: vertices of the closing copies, interior path nodes, private path
vertices, and vertices of the attached copies of `F - p`. -/
abbrev Cell (W : Type*) : Type _ :=
  (Σ _ : ℕ, W) ⊕ (Σ _ : ℕ × Finset W, ℕ) ⊕ (Σ _ : ℕ × Finset W, ℕ × ℕ) ⊕
    (Σ _ : (ℕ × Finset W) × ℕ, W)

/-- Input of the construction. The leave edges are indexed by `range m ×ˢ F` through `f`: the edge
`f (c, g)` is joined to the edge `g` of the `c`-th closing copy by a loose path with `n` interior
edges, from the vertex `a (c, g)` to the vertex `b g`. -/
structure Rig {W : Type*} [DecidableEq W] (r n m : ℕ) (F : Finset (Finset W)) (p : Finset W)
    (w : W) (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ) where
  enc : Cell W → ℕ
  f : ℕ × Finset W → Finset ℕ
  a : ℕ × Finset W → ℕ
  b : Finset W → W
  hr : 2 ≤ r
  hn : 3 ≤ n
  hF : IsRUniform r F
  hp : IsPendantEdge F p w
  hLr : IsRUniform r E_L
  hLV : vertsOf E_L ⊆ V_L
  enc_inj : Function.Injective enc
  enc_not : ∀ z, enc z ∉ V_L
  f_bij : Set.BijOn f ↑(range m ×ˢ F) ↑E_L
  a_mem : ∀ l ∈ range m ×ˢ F, a l ∈ f l
  b_mem : ∀ g ∈ F, b g ∈ g

namespace Rig

variable {W : Type*} [DecidableEq W] {r n m : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W}
  {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ} (R : Rig r n m F p w E_L V_L)

/-- Vertex `x` of the `c`-th closing copy. -/
def cp (c : ℕ) (x : W) : ℕ := R.enc (Sum.inl ⟨c, x⟩)
/-- Interior node `i` of the path `l`. -/
def nd (l : ℕ × Finset W) (i : ℕ) : ℕ := R.enc (Sum.inr (Sum.inl ⟨l, i⟩))
/-- Private vertex `t` of edge `i` of the path `l`. -/
def pv (l : ℕ × Finset W) (i t : ℕ) : ℕ := R.enc (Sum.inr (Sum.inr (Sum.inl ⟨l, (i, t)⟩)))
/-- Vertex `x` of the copy of `F - p` attached at port `i` of the path `l`. -/
def qv (l : ℕ × Finset W) (i : ℕ) (x : W) : ℕ := R.enc (Sum.inr (Sum.inr (Sum.inr ⟨(l, i), x⟩)))
/-- Port `i` (`0 ≤ i ≤ n`) of the path `l`. -/
def node (l : ℕ × Finset W) (i : ℕ) : ℕ :=
  if i = 0 then R.a l else if i = n then R.cp l.1 (R.b l.2) else R.nd l i
/-- Interior edge `i` (`i < n`) of the path `l`. -/
def pathE (l : ℕ × Finset W) (i : ℕ) : Finset ℕ :=
  insert (R.node l i) (insert (R.node l (i + 1)) ((range (r - 2)).image (R.pv l i)))
/-- Edge `g` of the `c`-th closing copy. -/
def cE (c : ℕ) (g : Finset W) : Finset ℕ := g.image (R.cp c)
/-- Placement of `F - p` at port `i` of the path `l`. -/
def qmap (l : ℕ × Finset W) (i : ℕ) (x : W) : ℕ := if x = w then R.node l i else R.qv l i x
/-- Edge `q` of the copy of `F - p` attached at port `i` of the path `l`. -/
def qE (l : ℕ × Finset W) (i : ℕ) (q : Finset W) : Finset ℕ := q.image (R.qmap l i)
/-- The extended path: the leave edge (`j = 0`), the interior edges (`1 ≤ j ≤ n`), and the edge of
the closing copy (`j = n + 1`). -/
def conn (l : ℕ × Finset W) (j : ℕ) : Finset ℕ :=
  if j = 0 then R.f l else if j = n + 1 then R.cE l.1 l.2 else R.pathE l (j - 1)

/-- The absorber. -/
def absorber : Finset (Finset ℕ) :=
  ((range m ×ˢ F) ×ˢ Finset.Icc 1 (n + 1)).image (fun x => R.conn x.1 x.2) ∪
  (((range m ×ˢ F) ×ˢ range (n + 1)) ×ˢ F.erase p).image (fun x => R.qE x.1.1 x.1.2 x.2)

/-- The copy of `F` at port `i`, closed by the edge `j` of the extended path. -/
def block (l : ℕ × Finset W) (i j : ℕ) : Finset (Finset ℕ) :=
  insert (R.conn l j) ((F.erase p).image (R.qE l i))

/-- The decomposition of the absorber alone. -/
def without : Finset (Finset (Finset ℕ)) :=
  ((range m ×ˢ F) ×ˢ range (n + 1)).image (fun x => R.block x.1 x.2 (x.2 + 1))

/-- The decomposition of the absorber together with the leave. -/
def withL : Finset (Finset (Finset ℕ)) :=
  ((range m ×ˢ F) ×ˢ range (n + 1)).image (fun x => R.block x.1 x.2 x.2) ∪
  (range m).image (fun c => F.image (R.cE c))

/-! #### Separation of the vertex classes -/

lemma a_root {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) : R.a l ∈ V_L :=
  R.hLV (mem_verts.mpr ⟨R.f l, R.f_bij.mapsTo (Finset.mem_coe.mpr hl), R.a_mem l hl⟩)

lemma enc_ne_a {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) (z : Cell W) : R.enc z ≠ R.a l :=
  fun h => R.enc_not z (h ▸ R.a_root hl)

lemma f_sub {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) : R.f l ⊆ V_L :=
  (edge_sub_verts (R.f_bij.mapsTo (Finset.mem_coe.mpr hl))).trans R.hLV

lemma cp_injective (c : ℕ) : Function.Injective (R.cp c) := fun x y h => by
  simpa [cp, R.enc_inj.eq_iff] using h

lemma nd_eq_node {l l' : ℕ × Finset W} (hl' : l' ∈ range m ×ˢ F) {k i : ℕ}
    (h : R.nd l k = R.node l' i) : l = l' ∧ k = i := by
  unfold node at h
  split_ifs at h
  · exact absurd h (R.enc_ne_a hl' _)
  · simp [nd, cp, R.enc_inj.eq_iff] at h
  · simpa [nd, R.enc_inj.eq_iff] using h

lemma qv_ne_node {l l' : ℕ × Finset W} (hl' : l' ∈ range m ×ˢ F) {k i : ℕ} {x : W} :
    R.qv l k x ≠ R.node l' i := by
  intro h
  unfold node at h
  split_ifs at h
  · exact absurd h (R.enc_ne_a hl' _)
  · simp [qv, cp, R.enc_inj.eq_iff] at h
  · simp [qv, nd, R.enc_inj.eq_iff] at h

lemma pv_ne_node {l l' : ℕ × Finset W} (hl' : l' ∈ range m ×ˢ F) {k i t : ℕ} :
    R.pv l k t ≠ R.node l' i := by
  intro h
  unfold node at h
  split_ifs at h
  · exact absurd h (R.enc_ne_a hl' _)
  · simp [pv, cp, R.enc_inj.eq_iff] at h
  · simp [pv, nd, R.enc_inj.eq_iff] at h

lemma node_succ_ne {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) {i : ℕ} (hi : i < n) :
    R.node l i ≠ R.node l (i + 1) := by
  have hn := R.hn
  intro h
  by_cases h0 : i = 0
  · subst h0
    have h1 : R.node l (0 + 1) = R.nd l 1 := by
      unfold node; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [h1] at h
    have := (R.nd_eq_node hl h.symm).2
    omega
  · have h1 : R.node l i = R.nd l i := by
      unfold node; rw [ite_eq_right h0, ite_eq_right (by omega)]
    rw [h1] at h
    have := (R.nd_eq_node hl h).2
    omega

lemma nd_mem_path {l l' : ℕ × Finset W} (hl' : l' ∈ range m ×ˢ F) {k i : ℕ}
    (h : R.nd l k ∈ R.pathE l' i) : l = l' ∧ (k = i ∨ k = i + 1) := by
  unfold pathE at h
  rcases Finset.mem_insert.mp h with h | h
  · exact ⟨(R.nd_eq_node hl' h).1, Or.inl (R.nd_eq_node hl' h).2⟩
  rcases Finset.mem_insert.mp h with h | h
  · exact ⟨(R.nd_eq_node hl' h).1, Or.inr (R.nd_eq_node hl' h).2⟩
  · obtain ⟨t, -, h⟩ := Finset.mem_image.mp h
    simp [nd, pv, R.enc_inj.eq_iff] at h

lemma nd_left {l : ℕ × Finset W} {i : ℕ} (h0 : 0 < i) (hi : i < n) :
    R.nd l i ∈ R.pathE l i := by
  have : R.node l i = R.nd l i := by unfold node; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold pathE; rw [this]; exact Finset.mem_insert_self _ _

lemma nd_right {l : ℕ × Finset W} {i : ℕ} (hi : i + 1 < n) :
    R.nd l (i + 1) ∈ R.pathE l i := by
  have : R.node l (i + 1) = R.nd l (i + 1) := by
    unfold node; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold pathE; rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma exists_nd {l : ℕ × Finset W} {i : ℕ} (hi : i < n) : ∃ k, R.nd l k ∈ R.pathE l i := by
  have hn := R.hn
  by_cases h0 : i = 0
  · exact ⟨i + 1, R.nd_right (by omega)⟩
  · exact ⟨i, R.nd_left (by omega) hi⟩

lemma path_index {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) {i i' : ℕ} (hii : i < i')
    (hi' : i' < n) : R.pathE l i ≠ R.pathE l i' := by
  have hn := R.hn
  intro h
  by_cases h1 : i' + 1 < n
  · have h2 := R.nd_right (l := l) h1
    rw [← h] at h2
    have := (R.nd_mem_path hl h2).2
    omega
  · have h2 := R.nd_left (l := l) (by omega : 0 < i') hi'
    rw [← h] at h2
    have h3 := (R.nd_mem_path hl h2).2
    have h4 := R.nd_left (l := l) (by omega : 0 < i) (by omega)
    rw [h] at h4
    have := (R.nd_mem_path hl h4).2
    omega

lemma conn_zero (l : ℕ × Finset W) : R.conn l 0 = R.f l := by simp [conn]

lemma conn_last (l : ℕ × Finset W) : R.conn l (n + 1) = R.cE l.1 l.2 := by simp [conn]

lemma conn_mid (l : ℕ × Finset W) {i : ℕ} (hi : i < n) : R.conn l (i + 1) = R.pathE l i := by
  unfold conn; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

/-- Every index of the extended path is the start, an interior index, or the end. -/
lemma conn_cases {j : ℕ} (hj : j ≤ n + 1) : j = 0 ∨ (∃ i < n, j = i + 1) ∨ j = n + 1 := by
  rcases Nat.eq_zero_or_pos j with h | h
  · exact Or.inl h
  · by_cases h' : j = n + 1
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl ⟨j - 1, by omega, by omega⟩)

lemma nd_not_conn_zero {l l' : ℕ × Finset W} (hl' : l' ∈ range m ×ˢ F) {k : ℕ} :
    R.nd l k ∉ R.conn l' 0 := by
  rw [conn_zero]; exact fun h => R.enc_not _ (R.f_sub hl' h)

lemma nd_not_conn_last {l l' : ℕ × Finset W} {k : ℕ} : R.nd l k ∉ R.conn l' (n + 1) := by
  rw [conn_last]
  intro h
  obtain ⟨x, -, h⟩ := Finset.mem_image.mp h
  simp [nd, cp, R.enc_inj.eq_iff] at h

lemma cE_ne_f {l l' : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) (hl' : l' ∈ range m ×ˢ F) :
    R.conn l (n + 1) ≠ R.conn l' 0 := by
  rw [conn_last, conn_zero]
  intro h
  have h1 : R.cp l.1 (R.b l.2) ∈ R.f l' :=
    h ▸ Finset.mem_image_of_mem _ (R.b_mem l.2 (Finset.mem_product.mp hl).2)
  exact R.enc_not _ (R.f_sub hl' h1)

lemma cE_inj {l l' : ℕ × Finset W} (hl : l ∈ range m ×ˢ F)
    (h : R.cE l.1 l.2 = R.cE l'.1 l'.2) : l = l' := by
  have h1 : R.cp l.1 (R.b l.2) ∈ R.cE l'.1 l'.2 :=
    h ▸ Finset.mem_image_of_mem _ (R.b_mem l.2 (Finset.mem_product.mp hl).2)
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h1
  have hc : l'.1 = l.1 := by
    have := hx
    simp only [cp, R.enc_inj.eq_iff, Sum.inl.injEq, Sigma.mk.injEq] at this
    exact this.1
  unfold cE at h
  rw [hc] at h
  exact Prod.ext hc.symm (Finset.image_injective (R.cp_injective l.1) h)

/-- All edges of all extended paths are distinct. -/
lemma conn_inj {l l' : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) (hl' : l' ∈ range m ×ˢ F)
    {j j' : ℕ} (hj : j ≤ n + 1) (hj' : j' ≤ n + 1) (h : R.conn l j = R.conn l' j') :
    l = l' ∧ j = j' := by
  rcases conn_cases hj with rfl | ⟨i, hi, rfl⟩ | rfl <;>
    rcases conn_cases hj' with rfl | ⟨i', hi', rfl⟩ | rfl
  · rw [conn_zero, conn_zero] at h
    exact ⟨R.f_bij.injOn (Finset.mem_coe.mpr hl) (Finset.mem_coe.mpr hl') h, rfl⟩
  · obtain ⟨k, hk⟩ := R.exists_nd (l := l') hi'
    rw [← R.conn_mid l' hi', ← h] at hk
    exact absurd hk (R.nd_not_conn_zero hl)
  · exact absurd h.symm (R.cE_ne_f hl' hl)
  · obtain ⟨k, hk⟩ := R.exists_nd (l := l) hi
    rw [← R.conn_mid l hi, h] at hk
    exact absurd hk (R.nd_not_conn_zero hl')
  · rw [R.conn_mid l hi, R.conn_mid l' hi'] at h
    obtain ⟨k, hk⟩ := R.exists_nd (l := l) hi
    rw [h] at hk
    obtain rfl := (R.nd_mem_path hl' hk).1
    refine ⟨rfl, ?_⟩
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · exact absurd h (R.path_index hl h1 hi')
    · rw [h1]
    · exact absurd h.symm (R.path_index hl h1 hi)
  · obtain ⟨k, hk⟩ := R.exists_nd (l := l) hi
    rw [← R.conn_mid l hi, h] at hk
    exact absurd hk R.nd_not_conn_last
  · exact absurd h (R.cE_ne_f hl hl')
  · obtain ⟨k, hk⟩ := R.exists_nd (l := l') hi'
    rw [← R.conn_mid l' hi', ← h] at hk
    exact absurd hk R.nd_not_conn_last
  · rw [conn_last, conn_last] at h
    exact ⟨R.cE_inj hl h, rfl⟩

lemma qv_not_conn {l l' : ℕ × Finset W} (hl' : l' ∈ range m ×ˢ F) {i j : ℕ} {x : W} :
    R.qv l i x ∉ R.conn l' j := by
  intro h
  unfold conn at h
  split_ifs at h
  · exact R.enc_not _ (R.f_sub hl' h)
  · obtain ⟨y, -, h⟩ := Finset.mem_image.mp h
    simp [qv, cp, R.enc_inj.eq_iff] at h
  · unfold pathE at h
    rcases Finset.mem_insert.mp h with h | h
    · exact R.qv_ne_node hl' h
    rcases Finset.mem_insert.mp h with h | h
    · exact R.qv_ne_node hl' h
    · obtain ⟨t, -, h⟩ := Finset.mem_image.mp h
      simp [qv, pv, R.enc_inj.eq_iff] at h

lemma qmap_injective {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) (i : ℕ) :
    Function.Injective (R.qmap l i) := by
  intro x y h
  unfold qmap at h
  split_ifs at h with hx hy hy
  · rw [hx, hy]
  · exact absurd h.symm (R.qv_ne_node hl)
  · exact absurd h (R.qv_ne_node hl)
  · simpa [qv, R.enc_inj.eq_iff] using h

include R in
lemma exists_tip {q : Finset W} (hq : q ∈ F.erase p) : ∃ x ∈ q, x ≠ w := by
  have h1 := R.hF q (Finset.mem_of_mem_erase hq)
  have h2 := R.hr
  obtain ⟨x, hx, hxw⟩ := Finset.exists_mem_ne (by omega : 1 < q.card) w
  exact ⟨x, hx, hxw⟩

lemma qv_mem_qE {l : ℕ × Finset W} {i : ℕ} {q : Finset W} {x : W} (hx : x ∈ q) (hxw : x ≠ w) :
    R.qv l i x ∈ R.qE l i q :=
  Finset.mem_image.mpr ⟨x, hx, by simp [qmap, hxw]⟩

lemma qv_mem_qE_index {l l' : ℕ × Finset W} (hl' : l' ∈ range m ×ˢ F) {i i' : ℕ} {q : Finset W}
    {x : W} (h : R.qv l i x ∈ R.qE l' i' q) : l = l' ∧ i = i' := by
  obtain ⟨y, -, h⟩ := Finset.mem_image.mp h
  unfold qmap at h
  split_ifs at h
  · exact absurd h.symm (R.qv_ne_node hl')
  · simp only [qv, R.enc_inj.eq_iff, Sum.inr.injEq, Sigma.mk.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.1.symm, h.1.2.symm⟩

lemma conn_ne_qE {l l' : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) {i j : ℕ} {q : Finset W}
    (hq : q ∈ F.erase p) : R.conn l j ≠ R.qE l' i q := by
  intro h
  obtain ⟨x, hx, hxw⟩ := R.exists_tip hq
  exact R.qv_not_conn hl (h ▸ R.qv_mem_qE (l := l') (i := i) hx hxw)

/-! #### Uniformity and independence -/

lemma pathE_card {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) {i : ℕ} (hi : i < n) :
    (R.pathE l i).card = r := by
  have hr := R.hr
  have himg : ((range (r - 2)).image (R.pv l i)).card = r - 2 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro s t h
    simpa [pv, R.enc_inj.eq_iff] using h
  have hnot : ∀ k, R.node l k ∉ (range (r - 2)).image (R.pv l i) := by
    intro k h
    obtain ⟨t, -, h⟩ := Finset.mem_image.mp h
    exact R.pv_ne_node hl h
  unfold pathE
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (hnot _), himg]
  · omega
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact R.node_succ_ne hl hi h
    · exact hnot _ h

lemma conn_card {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) {j : ℕ} (hj : j ≤ n + 1) :
    (R.conn l j).card = r := by
  rcases conn_cases hj with rfl | ⟨i, hi, rfl⟩ | rfl
  · rw [conn_zero]; exact R.hLr _ (R.f_bij.mapsTo (Finset.mem_coe.mpr hl))
  · rw [R.conn_mid l hi]; exact R.pathE_card hl hi
  · rw [conn_last]
    exact (Finset.card_image_of_injective _ (R.cp_injective _)).trans
      (R.hF _ (Finset.mem_product.mp hl).2)

lemma mem_absorber {e : Finset ℕ} : e ∈ R.absorber ↔
    (∃ l ∈ range m ×ˢ F, ∃ j, 1 ≤ j ∧ j ≤ n + 1 ∧ e = R.conn l j) ∨
    (∃ l ∈ range m ×ˢ F, ∃ i < n + 1, ∃ q ∈ F.erase p, e = R.qE l i q) := by
  unfold absorber
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨⟨l, j⟩, hx, rfl⟩ := Finset.mem_image.mp h
      have hx := Finset.mem_product.mp hx
      have hj := Finset.mem_Icc.mp hx.2
      exact Or.inl ⟨l, hx.1, j, hj.1, hj.2, rfl⟩
    · obtain ⟨⟨⟨l, i⟩, q⟩, hx, rfl⟩ := Finset.mem_image.mp h
      have hx := Finset.mem_product.mp hx
      have hy := Finset.mem_product.mp hx.1
      exact Or.inr ⟨l, hy.1, i, Finset.mem_range.mp hy.2, q, hx.2, rfl⟩
  · rintro (⟨l, hl, j, h1, h2, rfl⟩ | ⟨l, hl, i, hi, q, hq, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(l, j),
        Finset.mem_product.mpr ⟨hl, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((l, i), q), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hl, Finset.mem_range.mpr hi⟩, hq⟩, rfl⟩)

lemma absorber_uniform : IsRUniform r R.absorber := by
  intro e he
  rcases R.mem_absorber.mp he with ⟨l, hl, j, -, hj, rfl⟩ | ⟨l, hl, i, -, q, hq, rfl⟩
  · exact R.conn_card hl hj
  · exact (Finset.card_image_of_injective _ (R.qmap_injective hl i)).trans
      (R.hF q (Finset.mem_of_mem_erase hq))

lemma absorber_indep : ∀ e ∈ R.absorber, ¬ e ⊆ V_L := by
  intro e he hsub
  rcases R.mem_absorber.mp he with ⟨l, hl, j, hj1, hj, rfl⟩ | ⟨l, hl, i, -, q, hq, rfl⟩
  · rcases conn_cases hj with rfl | ⟨i, hi, rfl⟩ | rfl
    · omega
    · obtain ⟨k, hk⟩ := R.exists_nd (l := l) hi
      rw [← R.conn_mid l hi] at hk
      exact R.enc_not _ (hsub hk)
    · rw [conn_last] at hsub
      exact R.enc_not _ (hsub (Finset.mem_image_of_mem _
        (R.b_mem l.2 (Finset.mem_product.mp hl).2)))
  · obtain ⟨x, hx, hxw⟩ := R.exists_tip hq
    exact R.enc_not _ (hsub (R.qv_mem_qE hx hxw))

/-! #### The two decompositions -/

lemma node_mem_left {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) {i : ℕ} (hi : i ≤ n) :
    R.node l i ∈ R.conn l i := by
  rcases conn_cases (by omega : i ≤ n + 1) with rfl | ⟨k, hk, rfl⟩ | rfl
  · rw [conn_zero]; simpa [node] using R.a_mem l hl
  · rw [R.conn_mid l hk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · omega

lemma node_mem_right {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) {i : ℕ} (hi : i ≤ n) :
    R.node l i ∈ R.conn l (i + 1) := by
  have hn := R.hn
  rcases hi.eq_or_lt with rfl | hlt
  · rw [conn_last]
    have : R.node l i = R.cp l.1 (R.b l.2) := by
      unfold node; rw [ite_eq_right (by omega), ite_eq_left rfl]
    rw [this]
    exact Finset.mem_image_of_mem _ (R.b_mem l.2 (Finset.mem_product.mp hl).2)
  · rw [R.conn_mid l hlt]; exact Finset.mem_insert_self _ _

lemma block_isFCopy {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) {i j : ℕ} (hj : j ≤ n + 1)
    (hmem : R.node l i ∈ R.conn l j) : IsFCopy F (R.block l i j) := by
  refine isFCopy_insert R.hF R.hp (R.conn_card hl hj) (R.qmap_injective hl i) ?_ ?_
  · simpa [qmap] using hmem
  · intro x hx
    have : R.qmap l i x = R.qv l i x := by simp [qmap, hx]
    rw [this]; exact R.qv_not_conn hl

lemma closing_isFCopy (c : ℕ) : IsFCopy F (F.image (R.cE c)) :=
  ⟨R.cp c, (R.cp_injective c).injOn, rfl⟩

lemma block_disjoint {l l' : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) (hl' : l' ∈ range m ×ˢ F)
    {i i' j j' : ℕ} (hj : j ≤ n + 1) (hj' : j' ≤ n + 1) (h1 : ¬ (l = l' ∧ j = j'))
    (h2 : ¬ (l = l' ∧ i = i')) : Disjoint (R.block l i j) (R.block l' i' j') := by
  rw [Finset.disjoint_left]
  intro e he he'
  rcases Finset.mem_insert.mp he with rfl | he
  · rcases Finset.mem_insert.mp he' with h | he'
    · exact h1 (R.conn_inj hl hl' hj hj' h)
    · obtain ⟨q, hq, h⟩ := Finset.mem_image.mp he'
      exact R.conn_ne_qE hl hq h.symm
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    rcases Finset.mem_insert.mp he' with h | he'
    · exact R.conn_ne_qE hl' hq h.symm
    · obtain ⟨q', hq', h⟩ := Finset.mem_image.mp he'
      obtain ⟨x, hx, hxw⟩ := R.exists_tip hq
      exact h2 (R.qv_mem_qE_index hl' (h ▸ R.qv_mem_qE (l := l) (i := i) hx hxw))

lemma without_decomp : IsFDecomp F R.absorber R.without := by
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨⟨l, i⟩, hx, rfl⟩ := Finset.mem_image.mp hK
    have hx := Finset.mem_product.mp hx
    have hi := Finset.mem_range.mp hx.2
    exact R.block_isFCopy hx.1 (Nat.succ_le_of_lt hi)
      (R.node_mem_right hx.1 (Nat.lt_succ_iff.mp hi))
  · ext e
    simp only [Finset.mem_biUnion, id_eq]
    rw [R.mem_absorber]
    constructor
    · rintro ⟨K, hK, he⟩
      obtain ⟨⟨l, i⟩, hx, rfl⟩ := Finset.mem_image.mp hK
      have hx := Finset.mem_product.mp hx
      have hi : i < n + 1 := Finset.mem_range.mp hx.2
      rcases Finset.mem_insert.mp he with rfl | he
      · exact Or.inl ⟨l, hx.1, i + 1, by omega, by omega, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
        exact Or.inr ⟨l, hx.1, i, hi, q, hq, rfl⟩
    · rintro (⟨l, hl, j, h1, h2, rfl⟩ | ⟨l, hl, i, hi, q, hq, rfl⟩)
      · refine ⟨R.block l (j - 1) (j - 1 + 1), Finset.mem_image.mpr ⟨(l, j - 1),
          Finset.mem_product.mpr ⟨hl, Finset.mem_range.mpr (by omega)⟩, rfl⟩, ?_⟩
        rw [Nat.sub_add_cancel h1]; exact Finset.mem_insert_self _ _
      · exact ⟨R.block l i (i + 1), Finset.mem_image.mpr ⟨(l, i),
          Finset.mem_product.mpr ⟨hl, Finset.mem_range.mpr hi⟩, rfl⟩,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)⟩
  · intro K₁ h₁ K₂ h₂ hne
    obtain ⟨⟨l, i⟩, hx, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨l', i'⟩, hx', rfl⟩ := Finset.mem_image.mp h₂
    have hx := Finset.mem_product.mp hx
    have hx' := Finset.mem_product.mp hx'
    have hi : i < n + 1 := Finset.mem_range.mp hx.2
    have hi' : i' < n + 1 := Finset.mem_range.mp hx'.2
    have hneq : ¬ (l = l' ∧ i = i') := by rintro ⟨rfl, rfl⟩; exact hne rfl
    exact R.block_disjoint hx.1 hx'.1 (by omega) (by omega)
      (fun h => hneq ⟨h.1, by omega⟩) hneq

lemma block_closing_disjoint {l : ℕ × Finset W} (hl : l ∈ range m ×ˢ F) {i c : ℕ} (hi : i ≤ n)
    (hc : c ∈ range m) : Disjoint (R.block l i i) (F.image (R.cE c)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he'
  have hcg : (c, g) ∈ range m ×ˢ F := Finset.mem_product.mpr ⟨hc, hg⟩
  have hE : R.cE c g = R.conn (c, g) (n + 1) := (R.conn_last (c, g)).symm
  rw [hE] at he
  rcases Finset.mem_insert.mp he with h | h
  · have := (R.conn_inj hcg hl le_rfl (by omega) h).2
    omega
  · obtain ⟨q, hq, h⟩ := Finset.mem_image.mp h
    exact R.conn_ne_qE hcg hq h.symm

lemma withL_decomp : IsFDecomp F (R.absorber ∪ E_L) R.withL := by
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · obtain ⟨⟨l, i⟩, hx, rfl⟩ := Finset.mem_image.mp hK
      have hx := Finset.mem_product.mp hx
      have hi : i < n + 1 := Finset.mem_range.mp hx.2
      exact R.block_isFCopy hx.1 hi.le (R.node_mem_left hx.1 (Nat.lt_succ_iff.mp hi))
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hK
      exact R.closing_isFCopy c
  · ext e
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_union]
    rw [R.mem_absorber]
    constructor
    · rintro ⟨K, hK, he⟩
      rcases Finset.mem_union.mp hK with hK | hK
      · obtain ⟨⟨l, i⟩, hx, rfl⟩ := Finset.mem_image.mp hK
        have hx := Finset.mem_product.mp hx
        have hi : i < n + 1 := Finset.mem_range.mp hx.2
        rcases Finset.mem_insert.mp he with rfl | he
        · rcases Nat.eq_zero_or_pos i with rfl | hpos
          · right
            simp only [conn_zero]
            exact R.f_bij.mapsTo (Finset.mem_coe.mpr hx.1)
          · exact Or.inl (Or.inl ⟨l, hx.1, i, hpos, hi.le, rfl⟩)
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
          exact Or.inl (Or.inr ⟨l, hx.1, i, hi, q, hq, rfl⟩)
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
        exact Or.inl (Or.inl ⟨(c, g), Finset.mem_product.mpr ⟨hc, hg⟩, n + 1, by omega, le_rfl,
          (R.conn_last (c, g)).symm⟩)
    · rintro ((⟨l, hl, j, h1, h2, rfl⟩ | ⟨l, hl, i, hi, q, hq, rfl⟩) | he)
      · by_cases hj : j = n + 1
        · subst hj
          have hl' := Finset.mem_product.mp hl
          exact ⟨F.image (R.cE l.1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl'.1),
            by rw [conn_last]; exact Finset.mem_image_of_mem _ hl'.2⟩
        · exact ⟨R.block l j j, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(l, j),
            Finset.mem_product.mpr ⟨hl, Finset.mem_range.mpr (by omega)⟩, rfl⟩),
            Finset.mem_insert_self _ _⟩
      · exact ⟨R.block l i i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(l, i),
          Finset.mem_product.mpr ⟨hl, Finset.mem_range.mpr hi⟩, rfl⟩),
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)⟩
      · obtain ⟨l, hl, rfl⟩ := R.f_bij.surjOn (Finset.mem_coe.mpr he)
        have hl := Finset.mem_coe.mp hl
        exact ⟨R.block l 0 0, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(l, 0),
          Finset.mem_product.mpr ⟨hl, Finset.mem_range.mpr (by omega)⟩, rfl⟩),
          by rw [← R.conn_zero l]; exact Finset.mem_insert_self _ _⟩
  · intro K₁ h₁ K₂ h₂ hne
    rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp h₂ with h₂ | h₂
    · obtain ⟨⟨l, i⟩, hx, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨⟨l', i'⟩, hx', rfl⟩ := Finset.mem_image.mp h₂
      have hx := Finset.mem_product.mp hx
      have hx' := Finset.mem_product.mp hx'
      have hi : i < n + 1 := Finset.mem_range.mp hx.2
      have hi' : i' < n + 1 := Finset.mem_range.mp hx'.2
      have hneq : ¬ (l = l' ∧ i = i') := by rintro ⟨rfl, rfl⟩; exact hne rfl
      exact R.block_disjoint hx.1 hx'.1 hi.le hi'.le hneq hneq
    · obtain ⟨⟨l, i⟩, hx, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h₂
      have hx := Finset.mem_product.mp hx
      exact R.block_closing_disjoint hx.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx.2)) hc
    · obtain ⟨⟨l, i⟩, hx, rfl⟩ := Finset.mem_image.mp h₂
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h₁
      have hx := Finset.mem_product.mp hx
      exact (R.block_closing_disjoint hx.1
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx.2)) hc).symm
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp h₂
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨g', hg', h⟩ := Finset.mem_image.mp he'
      have := R.cE_inj (l := (c', g')) (l' := (c, g))
        (Finset.mem_product.mpr ⟨hc', hg'⟩) h
      exact hne (by rw [(Prod.mk.inj this).1])

/-- The construction is an `F`-absorber. -/
theorem isFAbsorber : IsFAbsorber r F E_L R.absorber V_L R.without R.withL := by
  refine ⟨R.hLr, R.absorber_uniform, R.hLV, R.absorber_indep, ?_, R.without_decomp,
    R.withL_decomp⟩
  rw [Finset.disjoint_left]
  exact fun e heL heA => R.absorber_indep e heA ((edge_sub_verts heL).trans R.hLV)

end Rig

/-! ### Counting on one path -/

/-- The interior nodes `0 < k < n` met by a set `I` of path edges. -/
def interior (n : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo 0 n).filter (fun k => k ∈ I ∨ k - 1 ∈ I)

lemma interior_ge_of_missing {n m : ℕ} {I : Finset ℕ} (hI : I ⊆ range n) (hm : m < n)
    (hmI : m ∉ I) : I.card ≤ (interior n I).card := by
  refine Finset.card_le_card_of_injOn (fun i => if i < m then i + 1 else i) ?_ ?_
  · intro i hi
    have hi := Finset.mem_coe.mp hi
    have hin := Finset.mem_range.mp (hI hi)
    have him : i ≠ m := fun h => hmI (h ▸ hi)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ?_)
    by_cases h : i < m
    · simp only [h, ite_true, Finset.mem_Ioo]
      exact ⟨by omega, Or.inr (by simpa using hi)⟩
    · simp only [h, ite_false, Finset.mem_Ioo]
      exact ⟨by omega, Or.inl hi⟩
  · intro i hi j hj h
    have him : i ≠ m := fun h => hmI (h ▸ Finset.mem_coe.mp hi)
    have hjm : j ≠ m := fun h => hmI (h ▸ Finset.mem_coe.mp hj)
    simp only at h
    split_ifs at h <;> omega

lemma interior_ge_full {n : ℕ} : n - 1 ≤ (interior n (range n)).card := by
  have : Finset.Ioo 0 n ⊆ interior n (range n) := fun k hk =>
    Finset.mem_filter.mpr ⟨hk, Or.inl (Finset.mem_range.mpr (Finset.mem_Ioo.mp hk).2)⟩
  simpa using Finset.card_le_card this

/-- Counting both ends as well, a nonempty set of path edges meets more nodes than edges. -/
lemma interior_with_ends {n : ℕ} {I : Finset ℕ} (hI : I ⊆ range n) (hne : I.Nonempty) :
    I.card + 1 ≤ (interior n I).card + (if 0 ∈ I then 1 else 0) + (if n - 1 ∈ I then 1 else 0) := by
  let s := I.min' hne
  have hs : s ∈ I := I.min'_mem hne
  have hJ : (insert s (I.image (· + 1))).card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (add_left_injective 1)]
    intro h
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp h
    have := I.min'_le i hi
    omega
  have hsub : insert s (I.image (· + 1)) ⊆
      (interior n I ∪ (if 0 ∈ I then {0} else ∅)) ∪ (if n - 1 ∈ I then {n} else ∅) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · have hsn := Finset.mem_range.mp (hI hs)
      by_cases h0 : s = 0
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [ite_eq_left (h0 ▸ hs)]; exact Finset.mem_singleton.mpr h0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨by omega, hsn⟩, Or.inl hs⟩))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have hin := Finset.mem_range.mp (hI hi)
      by_cases h : i + 1 = n
      · refine Finset.mem_union_right _ ?_
        have : n - 1 = i := by omega
        rw [this, ite_eq_left hi]; exact Finset.mem_singleton.mpr h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, Or.inr (by simpa using hi)⟩))
  have h1 := Finset.card_le_card hsub
  rw [hJ] at h1
  refine h1.trans ((Finset.card_union_le _ _).trans ?_)
  have h2 := Finset.card_union_le (interior n I) (if 0 ∈ I then {0} else ∅)
  have h3 : (if 0 ∈ I then ({0} : Finset ℕ) else ∅).card = if 0 ∈ I then 1 else 0 := by
    split_ifs <;> simp
  have h4 : (if n - 1 ∈ I then ({n} : Finset ℕ) else ∅).card = if n - 1 ∈ I then 1 else 0 := by
    split_ifs <;> simp
  omega

/-- Adding a surplus in one term of a termwise inequality. -/
lemma sum_boost {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ} {δ : ℝ} {i₀ : ι}
    (h : ∀ i ∈ s, f i ≤ g i) (hi₀ : i₀ ∈ s) (h₀ : f i₀ + δ ≤ g i₀) :
    ∑ i ∈ s, f i + δ ≤ ∑ i ∈ s, g i := by
  rw [← Finset.add_sum_erase s f hi₀, ← Finset.add_sum_erase s g hi₀]
  have := Finset.sum_le_sum (s := s.erase i₀) fun i hi => h i (Finset.mem_of_mem_erase hi)
  linarith

/-! ### Density of the absorber -/

namespace Rig

variable {W : Type*} [DecidableEq W] {r n m : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W}
  {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ} (R : Rig r n m F p w E_L V_L)

/-- Edges of `S` in the `c`-th closing copy. -/
def sC (S : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset W) := F.filter (fun g => R.cE c g ∈ S)
/-- Indices of the interior edges of the path `l` that lie in `S`. -/
def sI (S : Finset (Finset ℕ)) (l : ℕ × Finset W) : Finset ℕ :=
  (range n).filter (fun i => R.pathE l i ∈ S)
/-- Edges of `S` in the attached copy of `F - p` at the port `k`. -/
def sQ (S : Finset (Finset ℕ)) (k : (ℕ × Finset W) × ℕ) : Finset (Finset W) :=
  (F.erase p).filter (fun q => R.qE k.1 k.2 q ∈ S)

/-- Labels of fresh vertices that are certainly met by `S`. -/
def cells (S : Finset (Finset ℕ)) : Finset (Cell W) :=
  ((range m).sigma fun c => vertsOf (R.sC S c)).disjSum
    (((range m ×ˢ F).sigma fun l => interior n (R.sI S l)).disjSum
      (((range m ×ˢ F).sigma fun l => R.sI S l ×ˢ range (r - 2)).disjSum
        (((range m ×ˢ F) ×ˢ range (n + 1)).sigma fun k => (vertsOf (R.sQ S k)).erase w)))

lemma card_cells (S : Finset (Finset ℕ)) : (R.cells S).card =
    ∑ c ∈ range m, (vertsOf (R.sC S c)).card +
    (∑ l ∈ range m ×ˢ F, ((interior n (R.sI S l)).card + (R.sI S l).card * (r - 2)) +
     ∑ k ∈ (range m ×ˢ F) ×ˢ range (n + 1), ((vertsOf (R.sQ S k)).erase w).card) := by
  simp only [cells, Finset.card_disjSum, Finset.card_sigma, Finset.card_product,
    Finset.card_range, Finset.sum_add_distrib]
  ring

lemma card_edges_le {S : Finset (Finset ℕ)} (hS : S ⊆ R.absorber) : S.card ≤
    ∑ c ∈ range m, (R.sC S c).card + (∑ l ∈ range m ×ˢ F, (R.sI S l).card +
     ∑ k ∈ (range m ×ˢ F) ×ˢ range (n + 1), (R.sQ S k).card) := by
  have hsub : S ⊆ ((range m).biUnion fun c => (R.sC S c).image (R.cE c)) ∪
      (((range m ×ˢ F).biUnion fun l => (R.sI S l).image (R.pathE l)) ∪
       (((range m ×ˢ F) ×ˢ range (n + 1)).biUnion fun k =>
        (R.sQ S k).image (R.qE k.1 k.2))) := by
    intro e he
    rcases R.mem_absorber.mp (hS he) with ⟨l, hl, j, hj1, hj, rfl⟩ | ⟨l, hl, i, hi, q, hq, rfl⟩
    · rcases conn_cases hj with rfl | ⟨i, hi, rfl⟩ | rfl
      · omega
      · rw [R.conn_mid l hi] at he ⊢
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, hl,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, he⟩)⟩))
      · rw [conn_last] at he ⊢
        have hl := Finset.mem_product.mp hl
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l.1, hl.1,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hl.2, he⟩)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(l, i),
        Finset.mem_product.mpr ⟨hl, Finset.mem_range.mpr hi⟩,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, he⟩)⟩))
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
    ((Finset.card_union_le _ _).trans (add_le_add
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))))))

lemma enc_cells_mem {S : Finset (Finset ℕ)} {z : Cell W} (hz : z ∈ R.cells S) :
    R.enc z ∈ vertsOf S := by
  unfold cells at hz
  rcases Finset.mem_disjSum.mp hz with ⟨⟨c, x⟩, hx, rfl⟩ | ⟨z₁, hz₁, rfl⟩
  · obtain ⟨-, hx⟩ := Finset.mem_sigma.mp hx
    obtain ⟨g, hg, hxg⟩ := mem_verts.mp hx
    exact mem_verts.mpr ⟨_, (Finset.mem_filter.mp hg).2, Finset.mem_image_of_mem (R.cp c) hxg⟩
  rcases Finset.mem_disjSum.mp hz₁ with ⟨⟨l, k⟩, hx, rfl⟩ | ⟨z₂, hz₂, rfl⟩
  · obtain ⟨-, hx⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hk, hkI⟩ := Finset.mem_filter.mp hx
    have hk : 0 < k ∧ k < n := Finset.mem_Ioo.mp hk
    rcases hkI with h | h
    · exact mem_verts.mpr ⟨_, (Finset.mem_filter.mp h).2, R.nd_left hk.1 hk.2⟩
    · refine mem_verts.mpr ⟨_, (Finset.mem_filter.mp h).2, ?_⟩
      have := R.nd_right (l := l) (i := k - 1) (by omega)
      rwa [Nat.sub_add_cancel hk.1] at this
  rcases Finset.mem_disjSum.mp hz₂ with ⟨⟨l, i, t⟩, hx, rfl⟩ | ⟨⟨k, x⟩, hx, rfl⟩
  · obtain ⟨-, hx⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hi, ht⟩ := Finset.mem_product.mp hx
    exact mem_verts.mpr ⟨_, (Finset.mem_filter.mp hi).2, Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (R.pv l i) ht))⟩
  · obtain ⟨-, hx⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hxw, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨q, hq, hxq⟩ := mem_verts.mp hx
    exact mem_verts.mpr ⟨_, (Finset.mem_filter.mp hq).2, R.qv_mem_qE hxq hxw⟩

/-- Fresh labels met by `S`, and any further vertices `X` of `S`, are counted without overlap. -/
lemma cells_add_le {S : Finset (Finset ℕ)} {X : Finset ℕ} (hX : X ⊆ vertsOf S)
    (hdisj : ∀ z ∈ R.cells S, R.enc z ∉ X) :
    (R.cells S).card + X.card ≤ (vertsOf S).card := by
  rw [← Finset.card_image_of_injective (R.cells S) R.enc_inj, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset ?_ hX)
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact R.enc_cells_mem hz
  · rw [Finset.disjoint_left]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact hdisj z hz

lemma cells_le_fresh (S : Finset (Finset ℕ)) :
    (R.cells S).card ≤ (vertsOf S \ V_L).card := by
  rw [← Finset.card_image_of_injective (R.cells S) R.enc_inj]
  refine Finset.card_le_card ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_sdiff.mpr ⟨R.enc_cells_mem hz, R.enc_not z⟩

/-! #### Local estimates -/

section Local

variable {D : ℝ} (hD : mr r F ≤ D) (hDr : 1 < D * ((r : ℝ) - 1))

include R hDr in
lemma D_pos : 0 < D := by
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast R.hr
  by_contra h
  nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp h)) (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)]

include hD hDr in
lemma local_closing (S : Finset (Finset ℕ)) (c : ℕ) :
    ((R.sC S c).card : ℝ) ≤ D * ((vertsOf (R.sC S c)).card : ℝ) := by
  have hpos := R.D_pos hDr
  rcases (R.sC S c).eq_empty_or_nonempty with h | h
  · rw [h]; simp [vertsOf]
  · have := ordinary_le R.hF hD (Finset.filter_subset _ _) h
    simp only [sC] at this ⊢
    nlinarith

include hDr in
lemma local_path (hnD : D ≤ (n : ℝ) * (D * ((r : ℝ) - 1) - 1)) (S : Finset (Finset ℕ))
    (l : ℕ × Finset W) : ((R.sI S l).card : ℝ) ≤
      D * (((interior n (R.sI S l)).card + (R.sI S l).card * (r - 2) : ℕ) : ℝ) := by
  have hpos := R.D_pos hDr
  have hr := R.hr
  have hn := R.hn
  have hI : R.sI S l ⊆ range n := Finset.filter_subset _ _
  generalize R.sI S l = I at hI ⊢
  push_cast [Nat.cast_sub hr]
  by_cases hfull : I = range n
  · subst hfull
    have h1 : ((n : ℝ) - 1) ≤ ((interior n (range n)).card : ℝ) := by
      have := interior_ge_full (n := n)
      have h2 : ((n - 1 : ℕ) : ℝ) ≤ ((interior n (range n)).card : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h2
    rw [Finset.card_range]
    nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  · obtain ⟨k, hk, hkI⟩ : ∃ k ∈ range n, k ∉ I := by
      by_contra hcon
      push Not at hcon
      exact hfull (Finset.Subset.antisymm hI hcon)
    have h1 : (I.card : ℝ) ≤ ((interior n I).card : ℝ) := by
      exact_mod_cast interior_ge_of_missing hI (Finset.mem_range.mp hk) hkI
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    have h3 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
    nlinarith [mul_nonneg h3 (by linarith : (0 : ℝ) ≤ D * ((r : ℝ) - 1) - 1)]

include hD in
lemma local_attached (S : Finset (Finset ℕ)) (k : (ℕ × Finset W) × ℕ) :
    ((R.sQ S k).card : ℝ) ≤ D * (((vertsOf (R.sQ S k)).erase w).card : ℝ) := by
  have hsub : R.sQ S k ⊆ F.erase p := Finset.filter_subset _ _
  generalize R.sQ S k = Q at hsub ⊢
  have hpQ : p ∉ Q := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
  have hins : insert p Q ⊆ F :=
    Finset.insert_subset R.hp.mem (hsub.trans (Finset.erase_subset _ _))
  have hverts : vertsOf (insert p Q) = p ∪ (vertsOf Q).erase w := by
    rw [verts_insert]
    ext x
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hx : x = w
        · exact Or.inl (hx ▸ R.hp.port)
        · exact Or.inr ⟨hx, h⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.2
  have hdisj : Disjoint p ((vertsOf Q).erase w) := by
    rw [Finset.disjoint_left]
    intro x hxp hx
    obtain ⟨hxw, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨q, hq, hxq⟩ := mem_verts.mp hx
    have hq' := Finset.mem_erase.mp (hsub hq)
    exact hq'.1 (R.hp.tips x hxp hxw q hq'.2 hxq)
  have := ordinary_le R.hF hD hins (Finset.insert_nonempty _ _)
  rw [hverts, Finset.card_union_of_disjoint hdisj, R.hF p R.hp.mem,
    Finset.card_insert_of_notMem hpQ] at this
  push_cast at this
  have h2 : D * ((r : ℝ) + (((vertsOf Q).erase w).card : ℝ) - r) =
      D * (((vertsOf Q).erase w).card : ℝ) := by ring
  rw [h2] at this
  linarith

include hD hDr in
/-- **Rooted test.** -/
theorem rooted (hnD : D ≤ (n : ℝ) * (D * ((r : ℝ) - 1) - 1)) {S : Finset (Finset ℕ)}
    (hS : S ⊆ R.absorber) : (S.card : ℝ) ≤ D * ((vertsOf S \ V_L).card : ℝ) := by
  have hpos := R.D_pos hDr
  have h1 := (Nat.cast_le (α := ℝ)).mpr (R.card_edges_le hS)
  have h2 : ((R.cells S).card : ℝ) ≤ ((vertsOf S \ V_L).card : ℝ) := by
    exact_mod_cast R.cells_le_fresh S
  rw [R.card_cells S] at h2
  push_cast at h1 h2
  have hc := Finset.sum_le_sum fun c (_ : c ∈ range m) => R.local_closing hD hDr S c
  have hp := Finset.sum_le_sum fun l (_ : l ∈ range m ×ˢ F) => R.local_path hDr hnD S l
  have hq := Finset.sum_le_sum fun k (_ : k ∈ (range m ×ˢ F) ×ˢ range (n + 1)) =>
    R.local_attached hD S k
  rw [← Finset.mul_sum] at hc hp hq
  push_cast at hp
  have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
  linarith

include hD hDr in
/-- **Ordinary test.** -/
theorem ordinary (hnD : D ≤ (n : ℝ) * (D * ((r : ℝ) - 1) - 1)) {S : Finset (Finset ℕ)}
    (hS : S ⊆ R.absorber) (hSne : S.Nonempty) :
    (S.card : ℝ) - 1 ≤ D * (((vertsOf S).card : ℝ) - r) := by
  have hpos := R.D_pos hDr
  have hn := R.hn
  have h1 := (Nat.cast_le (α := ℝ)).mpr (R.card_edges_le hS)
  have hcell := R.card_cells S
  push_cast at h1
  have hc := fun c (_ : c ∈ range m) => R.local_closing hD hDr S c
  have hp := fun l (_ : l ∈ range m ×ˢ F) => R.local_path hDr hnD S l
  have hq := fun k (_ : k ∈ (range m ×ˢ F) ×ˢ range (n + 1)) => R.local_attached hD S k
  by_cases hC : ∃ c ∈ range m, (R.sC S c).Nonempty
  · obtain ⟨c, hcm, hcne⟩ := hC
    have h2 := R.cells_add_le (S := S) (X := ∅) (Finset.empty_subset _) (by simp)
    rw [hcell, Finset.card_empty, Nat.add_zero] at h2
    replace h2 := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at h2
    have hb := sum_boost (δ := D * r - 1) hc hcm (by
      have := ordinary_le R.hF hD (Finset.filter_subset _ _) hcne
      simp only [sC] at this ⊢
      linarith)
    have hp := Finset.sum_le_sum hp
    have hq := Finset.sum_le_sum hq
    rw [← Finset.mul_sum] at hb hp hq
    push_cast at hp
    have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
    simp only [Finset.sum_add_distrib] at h3 hp ⊢
    linarith
  push Not at hC
  have hC0 : ∀ c ∈ range m, vertsOf (R.sC S c) = ∅ := fun c hcm => by
    rw [hC c hcm]; simp [vertsOf]
  by_cases hP : ∃ l ∈ range m ×ˢ F, (R.sI S l).Nonempty
  · obtain ⟨l, hl, hlne⟩ := hP
    have hIn : R.sI S l ⊆ range n := Finset.filter_subset _ _
    let X : Finset ℕ := (if 0 ∈ R.sI S l then {R.a l} else ∅) ∪
      (if n - 1 ∈ R.sI S l then {R.cp l.1 (R.b l.2)} else ∅)
    have hXcard : X.card = (if 0 ∈ R.sI S l then 1 else 0) + (if n - 1 ∈ R.sI S l then 1 else 0) := by
      have hne : R.cp l.1 (R.b l.2) ≠ R.a l := R.enc_ne_a hl _
      simp only [X]
      split_ifs <;> simp [hne.symm]
    have hXsub : X ⊆ vertsOf S := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · split_ifs at hy with h0
        · rw [Finset.mem_singleton.mp hy]
          refine mem_verts.mpr ⟨_, (Finset.mem_filter.mp h0).2, ?_⟩
          have : R.node l 0 = R.a l := by simp [node]
          unfold pathE; rw [this]; exact Finset.mem_insert_self _ _
        · simp at hy
      · split_ifs at hy with h0
        · rw [Finset.mem_singleton.mp hy]
          refine mem_verts.mpr ⟨_, (Finset.mem_filter.mp h0).2, ?_⟩
          have : R.node l (n - 1 + 1) = R.cp l.1 (R.b l.2) := by
            unfold node; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          unfold pathE; rw [this]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · simp at hy
    have h2 := R.cells_add_le hXsub (by
      intro z hz hy
      rcases Finset.mem_union.mp hy with hy | hy
      · split_ifs at hy
        · exact R.enc_ne_a hl z (Finset.mem_singleton.mp hy)
        · simp at hy
      · split_ifs at hy
        · have hzz := R.enc_inj (Finset.mem_singleton.mp hy)
          subst hzz
          unfold cells at hz
          rw [Finset.inl_mem_disjSum, Finset.mem_sigma] at hz
          have := hC0 _ hz.1
          simp only at hz
          rw [this] at hz
          simp at hz
        · simp at hy)
    rw [hcell, hXcard] at h2
    have hends := interior_with_ends hIn hlne
    set y : ℕ := (if 0 ∈ R.sI S l then 1 else 0) + (if n - 1 ∈ R.sI S l then 1 else 0) with hy
    have hends' : ((R.sI S l).card : ℝ) + 1 ≤ ((interior n (R.sI S l)).card : ℝ) + (y : ℝ) := by
      exact_mod_cast (by omega : (R.sI S l).card + 1 ≤ (interior n (R.sI S l)).card + y)
    replace h2 := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at h2
    have hb := sum_boost (δ := D * r - 1 - D * y) hp hl (by
      have hI1 : (1 : ℝ) ≤ ((R.sI S l).card : ℝ) := by exact_mod_cast hlne.card_pos
      push_cast [Nat.cast_sub R.hr]
      have h4 := mul_le_mul_of_nonneg_left hends' hpos.le
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((R.sI S l).card : ℝ) - 1)
        (by linarith : (0 : ℝ) ≤ D * ((r : ℝ) - 1) - 1)])
    have hc := Finset.sum_le_sum hc
    have hq := Finset.sum_le_sum hq
    rw [← Finset.mul_sum] at hb hc hq
    push_cast at hb
    have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
    simp only [Finset.sum_add_distrib] at h3 hb ⊢
    linarith
  push Not at hP
  · obtain ⟨k, hk, hkne⟩ : ∃ k ∈ (range m ×ˢ F) ×ˢ range (n + 1), (R.sQ S k).Nonempty := by
      by_contra hcon
      push Not at hcon
      have h0 := R.card_edges_le hS
      rw [Finset.sum_eq_zero fun c hc => by rw [hC c hc]; rfl,
        Finset.sum_eq_zero fun l hl => by rw [hP l hl]; rfl,
        Finset.sum_eq_zero fun k hk => by rw [hcon k hk]; rfl] at h0
      have := hSne.card_pos
      omega
    have hkl := (Finset.mem_product.mp hk).1
    let X : Finset ℕ := if w ∈ vertsOf (R.sQ S k) then {R.node k.1 k.2} else ∅
    have hXcard : ((vertsOf (R.sQ S k)).erase w).card + X.card = (vertsOf (R.sQ S k)).card := by
      simp only [X]
      split_ifs with h
      · rw [Finset.card_singleton, Finset.card_erase_add_one h]
      · rw [Finset.card_empty, Finset.erase_eq_of_notMem h, Nat.add_zero]
    have hXsub : X ⊆ vertsOf S := by
      intro y hy
      simp only [X] at hy
      split_ifs at hy with h
      · rw [Finset.mem_singleton.mp hy]
        obtain ⟨q, hq, hwq⟩ := mem_verts.mp h
        exact mem_verts.mpr ⟨_, (Finset.mem_filter.mp hq).2,
          Finset.mem_image.mpr ⟨w, hwq, by simp [qmap]⟩⟩
      · simp at hy
    have h2 := R.cells_add_le hXsub (by
      intro z hz hy
      simp only [X] at hy
      split_ifs at hy with h
      · have hy := Finset.mem_singleton.mp hy
        unfold cells at hz
        rcases Finset.mem_disjSum.mp hz with ⟨⟨c, x⟩, hx, rfl⟩ | ⟨z₁, hz₁, rfl⟩
        · have hx := Finset.mem_sigma.mp hx
          have h0 := hC0 _ hx.1
          simp only at hx h0
          rw [h0] at hx
          simp at hx
        rcases Finset.mem_disjSum.mp hz₁ with ⟨⟨l, i⟩, hx, rfl⟩ | ⟨z₂, hz₂, rfl⟩
        · have hx := Finset.mem_sigma.mp hx
          have h0 := hP _ hx.1
          simp only at hx h0
          rw [h0] at hx
          simp [interior] at hx
        rcases Finset.mem_disjSum.mp hz₂ with ⟨⟨l, i, t⟩, hx, rfl⟩ | ⟨⟨k', x⟩, hx, rfl⟩
        · have hx := Finset.mem_sigma.mp hx
          have h0 := hP _ hx.1
          simp only at hx h0
          rw [h0] at hx
          simp at hx
        · exact R.qv_ne_node (l := k'.1) (k := k'.2) (x := x) hkl hy
      · simp at hy)
    rw [hcell] at h2
    replace h2 := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at h2
    have hb := sum_boost (δ := D * r - 1 - D * X.card) hq hk (by
      have h4 := ordinary_le R.hF hD
        ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)) hkne
      have h5 : (((vertsOf (R.sQ S k)).erase w).card : ℝ) + (X.card : ℝ) =
          ((vertsOf (R.sQ S k)).card : ℝ) := by exact_mod_cast hXcard
      have h6 : ((R.sQ S k).card : ℝ) - 1 ≤ D * (((vertsOf (R.sQ S k)).card : ℝ) - r) := h4
      rw [← h5] at h6
      linarith)
    have hc := Finset.sum_le_sum hc
    have hp := Finset.sum_le_sum hp
    rw [← Finset.mul_sum] at hb hc hp
    push_cast at hp
    have h3 := mul_le_mul_of_nonneg_left h2 hpos.le
    simp only [Finset.sum_add_distrib] at h3 hp ⊢
    linarith

include hD hDr in
/-- Both density tests hold at `D` as soon as the paths are long enough. -/
theorem rDensLe (hnD : D ≤ (n : ℝ) * (D * ((r : ℝ) - 1) - 1)) :
    RDensLe r R.absorber V_L D := by
  constructor
  · intro H hH hne
    rw [div_le_iff₀ (by exact_mod_cast hne.card_pos)]
    exact R.rooted hD hDr hnD hH
  · intro H hH hv
    have hHne : H.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at hv; simp [vertsOf] at hv
    have h1 : (r : ℝ) < ((vertsOf H).card : ℝ) := by exact_mod_cast hv
    rw [div_le_iff₀ (by linarith)]
    exact R.ordinary hD hDr hnD hH hHne

end Local

lemma absorber_card_le : R.absorber.card ≤
    (m * F.card) * (n + 1) + (m * F.card) * (n + 1) * F.card := by
  unfold absorber
  refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    simp [Finset.card_product]
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.erase_subset _ _))

end Rig

/-! ### The dichotomy -/

section Main

variable {W : Type*} [DecidableEq W] [Countable W]

lemma verts_card_le {r : ℕ} {E : Finset (Finset ℕ)} (hE : IsRUniform r E) :
    (vertsOf E).card ≤ E.card * r :=
  Finset.card_biUnion_le_card_mul _ _ _ fun e he => (hE e he).le

/-- The construction exists for every leave whose number of edges is a multiple of `e(F)`. -/
theorem exists_rig {r n m : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W} (hr : 2 ≤ r)
    (hn : 3 ≤ n) (hF : IsRUniform r F) (hp : IsPendantEdge F p w) {E_L : Finset (Finset ℕ)}
    {V_L : Finset ℕ} (hLr : IsRUniform r E_L) (hLV : vertsOf E_L ⊆ V_L)
    (hm : E_L.card = m * F.card) : Nonempty (Rig r n m F p w E_L V_L) := by
  classical
  obtain ⟨ν, hν⟩ := exists_injective_nat (Cell W)
  have hcard : (range m ×ˢ F).card = E_L.card := by simp [Finset.card_product, hm]
  let θ := Finset.equivOfCardEq hcard
  let f : ℕ × Finset W → Finset ℕ := fun l => if h : l ∈ range m ×ˢ F then (θ ⟨l, h⟩ : Finset ℕ)
    else ∅
  have hf : ∀ l (h : l ∈ range m ×ˢ F), f l = (θ ⟨l, h⟩ : Finset ℕ) := fun l h => dite_eq_left h
  have hfE : ∀ l ∈ range m ×ˢ F, f l ∈ E_L := fun l h => by rw [hf l h]; exact (θ ⟨l, h⟩).2
  have hfne : ∀ l ∈ range m ×ˢ F, (f l).Nonempty := fun l h =>
    Finset.card_pos.mp (by rw [hLr _ (hfE l h)]; omega)
  have hgne : ∀ g ∈ F, g.Nonempty := fun g h => Finset.card_pos.mp (by rw [hF g h]; omega)
  exact ⟨{
    enc := fun z => V_L.sup id + 1 + ν z
    f := f
    a := fun l => if h : (f l).Nonempty then h.choose else 0
    b := fun g => if h : g.Nonempty then h.choose else w
    hr := hr
    hn := hn
    hF := hF
    hp := hp
    hLr := hLr
    hLV := hLV
    enc_inj := fun x y h => hν (Nat.add_left_cancel h)
    enc_not := fun z hz => by
      have h1 : V_L.sup id + 1 + ν z ≤ V_L.sup id := Finset.le_sup (f := id) hz
      omega
    f_bij := by
      refine ⟨fun l hl => hfE l hl, ?_, ?_⟩
      · intro l hl l' hl' h
        rw [hf l hl, hf l' hl'] at h
        exact congrArg Subtype.val (θ.injective (Subtype.ext h))
      · intro e he
        obtain ⟨⟨l, hl⟩, h⟩ := θ.surjective ⟨e, he⟩
        exact ⟨l, hl, by rw [hf l hl, h]⟩
    a_mem := fun l hl => by
      have h := hfne l hl
      simp only [h, dite_eq_left]
      exact h.choose_spec
    b_mem := fun g hg => by
      have h := hgne g hg
      simp only [h, dite_eq_left]
      exact h.choose_spec }⟩

/-- **Upper bound.** Every `D ≥ m_r(F)` with `D > 1 / (r - 1)` is admissible. -/
theorem admissible_of_ge {r : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W} {D : ℝ}
    (hr : 2 ≤ r) (hF : IsRUniform r F) (hp : IsPendantEdge F p w) (hD : mr r F ≤ D)
    (hDr : 1 / ((r : ℝ) - 1) < D) : AdmissibleF r F D := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hDr' : 1 < D * ((r : ℝ) - 1) := (div_lt_iff₀ hr1).mp hDr
  have hD0 : 0 < D := (one_div_pos.mpr hr1).trans hDr
  refine ⟨hD0, fun C₁ => ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (D / (D * ((r : ℝ) - 1) - 1))
  let n := n₀ + 3
  have hnD : D ≤ (n : ℝ) * (D * ((r : ℝ) - 1) - 1) := by
    have hpos : 0 < D * ((r : ℝ) - 1) - 1 := by linarith
    have h1 := (div_le_iff₀ hpos).mp hn₀
    have h2 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n₀ ≤ n)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos.le)
  refine ⟨C₁ + (2 ^ C₁ * (n + 1) + 2 ^ C₁ * (n + 1) * F.card) * r, fun E_L V_L hVL hdiv => ?_⟩
  obtain ⟨hLr, hLV, hdeg⟩ := hdiv
  have hFdvd : F.card ∣ E_L.card := by
    have := hdeg ∅ (Finset.empty_subset _) (by simp; omega)
    rw [Finset.card_empty, degGcd_zero] at this
    simpa [codeg] using this
  obtain ⟨m, hm⟩ := hFdvd
  rw [Nat.mul_comm] at hm
  obtain ⟨R⟩ := exists_rig (n := n) hr (by omega) hF hp hLr hLV hm
  refine ⟨R.absorber, V_L ∪ vertsOf R.absorber, R.without, R.withL, Finset.subset_union_left,
    Finset.subset_union_right, ?_, R.isFAbsorber, R.rDensLe hD hDr' hnD⟩
  have hLcard : E_L.card ≤ 2 ^ C₁ := by
    have h1 : E_L ⊆ V_L.powerset := fun e he =>
      Finset.mem_powerset.mpr ((edge_sub_verts he).trans hLV)
    refine (Finset.card_le_card h1).trans ?_
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) hVL
  have hA := R.absorber_card_le
  rw [← hm] at hA
  refine (Finset.card_union_le _ _).trans (add_le_add hVL
    ((verts_card_le R.absorber_uniform).trans (Nat.mul_le_mul_right r (hA.trans ?_))))
  gcongr

/-- **Universal pendant-edge dichotomy.** If the `r`-uniform hypergraph `F` has a pendant edge, then
`d_abs^{[r]}(F) = m_r(F)`. -/
theorem dAbsF_eq_mr {r : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W} (hr : 2 ≤ r)
    (hF : IsRUniform r F) (hp : IsPendantEdge F p w) : dAbsF r F = mr r F := by
  have hge := mr_ge hr hF hp
  have hbdd : BddBelow {D : ℝ | AdmissibleF r F D} := ⟨0, fun _ h => h.1.le⟩
  have hadm : ∀ ε : ℝ, 0 < ε → AdmissibleF r F (mr r F + ε) := fun ε hε =>
    admissible_of_ge hr hF hp (by linarith) (by linarith)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => csInf_le hbdd (hadm ε hε)) ?_
  exact le_csInf ⟨_, hadm 1 one_pos⟩ fun D hD => mr_le_of_admissible hr hF hp hD

/-- **Exact attainment.** If moreover `m_r(F) > 1 / (r - 1)`, the threshold itself is admissible. -/
theorem admissible_dAbsF {r : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W} (hr : 2 ≤ r)
    (hF : IsRUniform r F) (hp : IsPendantEdge F p w) (hm : 1 / ((r : ℝ) - 1) < mr r F) :
    AdmissibleF r F (dAbsF r F) := by
  rw [dAbsF_eq_mr hr hF hp]
  exact admissible_of_ge hr hF hp le_rfl hm

/-- Above the value `1 / (r - 1)`, the admissible densities are exactly those `≥ m_r(F)`. -/
theorem admissible_iff {r : ℕ} {F : Finset (Finset W)} {p : Finset W} {w : W} {D : ℝ}
    (hr : 2 ≤ r) (hF : IsRUniform r F) (hp : IsPendantEdge F p w)
    (hm : 1 / ((r : ℝ) - 1) < mr r F) : AdmissibleF r F D ↔ mr r F ≤ D :=
  ⟨mr_le_of_admissible hr hF hp, fun h => admissible_of_ge hr hF hp h (hm.trans_le h)⟩

end Main

/-! ### The paw graph -/

section Paw

/-- The paw: a triangle `012` with a pendant edge `23`. -/
def paw : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 2}, {2, 3}}

lemma paw_uniform : IsRUniform 2 paw := by unfold IsRUniform; decide

lemma paw_pendant : IsPendantEdge paw {2, 3} 2 :=
  ⟨by decide, by decide, ⟨{0, 2}, by decide, by decide, by decide⟩, by decide⟩

/-- Every subgraph of the paw satisfies `e - 1 ≤ 2 (v - 2)`. -/
lemma paw_ordinary : ∀ H ∈ paw.powerset, 2 < (vertsOf H).card →
    H.card + 3 ≤ 2 * (vertsOf H).card := by
  intro H hH hv
  have hsub := Finset.mem_powerset.mp hH
  have h4 : paw.card = 4 := by decide
  have hle := Finset.card_le_card hsub
  by_cases heq : H = paw
  · subst heq
    have : (vertsOf paw).card = 4 := by decide
    omega
  · have hlt := Finset.card_lt_card (hsub.ssubset_of_ne heq)
    omega

lemma paw_mr : mr 2 paw = 2 := by
  refine le_antisymm (Real.sSup_le ?_ (by norm_num)) ?_
  · rintro x ⟨H, hH, hv, rfl⟩
    have h1 := paw_ordinary H (Finset.mem_powerset.mpr hH) hv
    have h2 : (H.card : ℝ) + 3 ≤ 2 * ((vertsOf H).card : ℝ) := by exact_mod_cast h1
    have h3 : (2 : ℝ) < ((vertsOf H).card : ℝ) := by exact_mod_cast hv
    push_cast
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have h := ratio_le_mr (r := 2) (F := paw) (H := {{0, 1}, {0, 2}, {1, 2}}) (by decide)
      (by decide)
    have h1 : (({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4)))).card = 3 := by decide
    have h2 : (vertsOf ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4)))).card = 3 := by decide
    rw [h1, h2] at h
    norm_num at h
    exact h

/-- The paw has absorber density threshold exactly `2`. -/
theorem dAbsF_paw : dAbsF 2 paw = 2 :=
  (dAbsF_eq_mr le_rfl paw_uniform paw_pendant).trans paw_mr

/-- The paw attains its threshold: `2` itself is admissible. -/
theorem paw_admissible_two : AdmissibleF 2 paw 2 := by
  have h := admissible_dAbsF le_rfl paw_uniform paw_pendant (by rw [paw_mr]; norm_num)
  rwa [dAbsF_paw] at h

end Paw

end DKPAbsorberBarrier.PendantEdgeDichotomy

end
