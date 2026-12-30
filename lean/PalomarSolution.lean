module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Function
public import Mathlib.Basic.Countable.Defs
import DKPAbsorberBarrier

/-!
# Complete Resolution of Delcourt–Kelly–Postle Conjecture 11.3 & v2 Extensions — Palomar Solution

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Discharges all 49 declarations of `PalomarChallenge` directly from `DKPAbsorberBarrier`
using pure explicit term-mode forwarding wrappers, zero tactic blocks, zero `private`
declarations, zero `native_decide`, zero unproven placeholders, and strictly standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace PalomarDKPAbsorberBarrier

open Finset

/-! ### Self-Contained Graph, Absorber, Trade, and Rooted Density Definitions -/

section SharedDefs

variable {V : Type*} [DecidableEq V]

def cliqueEdges (Q : Finset V) : Finset (Finset V) :=
  Q.powersetCard 2

def IsSimpleEdgeSet (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = 2

def vertsOf (E : Finset (Finset V)) : Finset V :=
  E.biUnion id

def degOf (E : Finset (Finset V)) (v : V) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

def IsKqDecomp (q : ℕ) (E B : Finset (Finset V)) : Prop :=
  (∀ Q ∈ B, Q.card = q) ∧
  B.biUnion cliqueEdges = E ∧
  ∀ Q₁ ∈ B, ∀ Q₂ ∈ B, Q₁ ≠ Q₂ → Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂)

def IsKqFree (q : ℕ) (E_L : Finset (Finset V)) : Prop :=
  ∀ Q : Finset V, Q.card = q → ¬ (cliqueEdges Q ⊆ E_L)

def IsKqDivisible (q : ℕ) (E_L : Finset (Finset V)) (V_L : Finset V) : Prop :=
  IsSimpleEdgeSet E_L ∧
  vertsOf E_L ⊆ V_L ∧
  (q.choose 2 ∣ E_L.card) ∧
  (∀ v ∈ V_L, (q - 1) ∣ degOf E_L v)

def IsKqAbsorber (q : ℕ) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset V)) : Prop :=
  IsSimpleEdgeSet E_L ∧
  IsSimpleEdgeSet E_A ∧
  vertsOf E_L ⊆ V_L ∧
  (∀ e ∈ E_A, ¬ (e ⊆ V_L)) ∧
  Disjoint E_L E_A ∧
  IsKqDecomp q E_A B₁ ∧
  IsKqDecomp q (E_A ∪ E_L) B₂

def IsClosedKqTrade (q : ℕ) (T₁ T₂ : Finset (Finset V)) : Prop :=
  T₁.Nonempty ∧
  Disjoint T₁ T₂ ∧
  ∃ E : Finset (Finset V), IsKqDecomp q E T₁ ∧ IsKqDecomp q E T₂

def cliqueAdj (T₁ T₂ : Finset (Finset V)) (Q₁ Q₂ : Finset V) : Prop :=
  Q₁ ∈ T₁ ∪ T₂ ∧ Q₂ ∈ T₁ ∪ T₂ ∧ ¬ Disjoint (cliqueEdges Q₁) (cliqueEdges Q₂)

def IsEdgeConnected (T₁ T₂ : Finset (Finset V)) : Prop :=
  ∀ Q₁ ∈ T₁ ∪ T₂, ∀ Q₂ ∈ T₁ ∪ T₂, Relation.ReflTransGen (cliqueAdj T₁ T₂) Q₁ Q₂

def edgeAdj (E : Finset (Finset V)) (u v : V) : Prop :=
  ({u, v} : Finset V) ∈ E

def IsGraphConnectedOn (E : Finset (Finset V)) (V_L : Finset V) : Prop :=
  ∀ u ∈ V_L, ∀ v ∈ V_L, Relation.ReflTransGen (edgeAdj E) u v

def HasRooted2Density (G : Finset (Finset V)) (R : Finset V) (num den : ℕ) : Prop :=
  (∀ H ⊆ G, den * H.card ≤ num * (vertsOf H \ R).card) ∧
  (∀ H ⊆ G, 3 ≤ (vertsOf H).card → den * H.card ≤ num * ((vertsOf H).card - 2) + den)

def twinPairs (q : ℕ) (T₁ T₂ : Finset (Finset V)) : Finset (Finset V × Finset V) :=
  (T₁ ×ˢ T₂).filter (fun p => (p.1 ∩ p.2).card = q - 1)

def residualCount (q : ℕ) (T₁ T₂ : Finset (Finset V)) : ℕ :=
  (T₁ \ (twinPairs q T₁ T₂).image Prod.fst).card

end SharedDefs

def DensLe (E : Finset (Finset ℕ)) (R : Finset ℕ) (r : ℝ) : Prop :=
  (∀ H ⊆ E, (vertsOf H \ R).Nonempty → (H.card : ℝ) / ((vertsOf H \ R).card : ℝ) ≤ r) ∧
  (∀ H ⊆ E, 3 ≤ (vertsOf H).card → ((H.card : ℝ) - 1) / (((vertsOf H).card : ℝ) - 2) ≤ r)

def Admissible (q : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ C₁ : ℕ, ∃ C₂ : ℕ, ∀ (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ),
    V_L.card ≤ C₁ → IsSimpleEdgeSet E_L → vertsOf E_L ⊆ V_L →
    (q.choose 2 ∣ E_L.card) → (∀ v ∈ V_L, (q - 1) ∣ degOf E_L v) →
    ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset ℕ)),
      V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧ V_A.card ≤ C₂ ∧
      IsKqAbsorber q E_L E_A V_L B₁ B₂ ∧ DensLe E_A V_L r

noncomputable def dAbs (q : ℕ) : ℝ := sInf {r | Admissible q r}

/-! ### Additional Self-Contained Definitions for Cycles, `K_{2,t}`, Pendant-Edge `F`, and `r`-Simplices -/

section ExtendedDefs

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def finNext {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩

def cycleEdgesEmb {ℓ : ℕ} (f : Fin ℓ ↪ V) : Finset (Finset V) :=
  (Finset.univ : Finset (Fin ℓ)).image (fun i => ({f i, f (finNext i)} : Finset V))

def IsCycle (ℓ : ℕ) (C : Finset (Finset V)) : Prop :=
  3 ≤ ℓ ∧ ∃ f : Fin ℓ ↪ V, C = cycleEdgesEmb f

def IsCycleDecomp (ℓ : ℕ) (E : Finset (Finset V)) (B : Finset (Finset (Finset V))) : Prop :=
  (∀ C ∈ B, IsCycle ℓ C) ∧
  B.biUnion id = E ∧
  ∀ C₁ ∈ B, ∀ C₂ ∈ B, C₁ ≠ C₂ → Disjoint C₁ C₂

def IsCycleDivisible (ℓ : ℕ) (E_L : Finset (Finset V)) (V_L : Finset V) : Prop :=
  IsSimpleEdgeSet E_L ∧
  vertsOf E_L ⊆ V_L ∧
  (ℓ ∣ E_L.card) ∧
  (∀ v ∈ V_L, 2 ∣ degOf E_L v)

def IsCycleAbsorber (ℓ : ℕ) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset (Finset V))) : Prop :=
  IsSimpleEdgeSet E_L ∧
  IsSimpleEdgeSet E_A ∧
  vertsOf E_L ⊆ V_L ∧
  (∀ e ∈ E_A, ¬ (e ⊆ V_L)) ∧
  Disjoint E_L E_A ∧
  IsCycleDecomp ℓ E_A B₁ ∧
  IsCycleDecomp ℓ (E_A ∪ E_L) B₂

def cycleAdj (T₁ T₂ : Finset (Finset (Finset V))) (C₁ C₂ : Finset (Finset V)) : Prop :=
  C₁ ∈ T₁ ∪ T₂ ∧ C₂ ∈ T₁ ∪ T₂ ∧ ¬ Disjoint C₁ C₂

def IsCycleEdgeConnected (T₁ T₂ : Finset (Finset (Finset V))) : Prop :=
  ∀ C₁ ∈ T₁ ∪ T₂, ∀ C₂ ∈ T₁ ∪ T₂, Relation.ReflTransGen (cycleAdj T₁ T₂) C₁ C₂

def k2tEdges (u v : V) (M : Finset V) : Finset (Finset V) :=
  M.image (fun m => ({u, m} : Finset V)) ∪ M.image (fun m => ({v, m} : Finset V))

def IsK2t (t : ℕ) (K : Finset (Finset V)) : Prop :=
  2 ≤ t ∧ ∃ (u v : V) (M : Finset V), u ≠ v ∧ u ∉ M ∧ v ∉ M ∧ M.card = t ∧ K = k2tEdges u v M

def IsK2tDecomp (t : ℕ) (E : Finset (Finset V)) (B : Finset (Finset (Finset V))) : Prop :=
  (∀ K ∈ B, IsK2t t K) ∧
  B.biUnion id = E ∧
  ∀ K₁ ∈ B, ∀ K₂ ∈ B, K₁ ≠ K₂ → Disjoint K₁ K₂

def IsK2tDivisible (t : ℕ) (E_L : Finset (Finset V)) (V_L : Finset V) : Prop :=
  IsSimpleEdgeSet E_L ∧
  vertsOf E_L ⊆ V_L ∧
  (2 * t) ∣ E_L.card ∧
  ∀ v ∈ V_L, Nat.gcd 2 t ∣ degOf E_L v

def IsK2tAbsorber (t : ℕ) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset (Finset V))) : Prop :=
  IsSimpleEdgeSet E_L ∧
  IsSimpleEdgeSet E_A ∧
  vertsOf E_L ⊆ V_L ∧
  (∀ e ∈ E_A, ¬ e ⊆ V_L) ∧
  Disjoint E_L E_A ∧
  IsK2tDecomp t E_A B₁ ∧
  IsK2tDecomp t (E_A ∪ E_L) B₂

def IsRUniform (r : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = r

def codeg (E : Finset (Finset V)) (S : Finset V) : ℕ :=
  (E.filter (fun e => S ⊆ e)).card

def degGcd (F : Finset (Finset W)) (i : ℕ) : ℕ :=
  ((vertsOf F).powersetCard i).gcd (codeg F)

def IsFDivisible (r : ℕ) (F : Finset (Finset W)) (E_L : Finset (Finset V)) (V_L : Finset V) :
    Prop :=
  IsRUniform r E_L ∧ vertsOf E_L ⊆ V_L ∧
    ∀ S ⊆ V_L, S.card < r → degGcd F S.card ∣ codeg E_L S

def IsFCopy (F : Finset (Finset W)) (K : Finset (Finset V)) : Prop :=
  ∃ φ : W → V, Set.InjOn φ ↑(vertsOf F) ∧ K = F.image (fun e => e.image φ)

def IsFDecomp (F : Finset (Finset W)) (E : Finset (Finset V)) (B : Finset (Finset (Finset V))) :
    Prop :=
  (∀ K ∈ B, IsFCopy F K) ∧ B.biUnion id = E ∧
    ∀ K₁ ∈ B, ∀ K₂ ∈ B, K₁ ≠ K₂ → Disjoint K₁ K₂

def IsFAbsorber (r : ℕ) (F : Finset (Finset W)) (E_L E_A : Finset (Finset V)) (V_L : Finset V)
    (B₁ B₂ : Finset (Finset (Finset V))) : Prop :=
  IsRUniform r E_L ∧ IsRUniform r E_A ∧ vertsOf E_L ⊆ V_L ∧ (∀ e ∈ E_A, ¬ e ⊆ V_L) ∧
    Disjoint E_L E_A ∧ IsFDecomp F E_A B₁ ∧ IsFDecomp F (E_A ∪ E_L) B₂

def RDensLe (r : ℕ) (E : Finset (Finset V)) (R : Finset V) (D : ℝ) : Prop :=
  (∀ H ⊆ E, (vertsOf H \ R).Nonempty → (H.card : ℝ) / ((vertsOf H \ R).card : ℝ) ≤ D) ∧
  (∀ H ⊆ E, r < (vertsOf H).card →
    ((H.card : ℝ) - 1) / (((vertsOf H).card : ℝ) - (r : ℝ)) ≤ D)

def AdmissibleF (r : ℕ) (F : Finset (Finset W)) (D : ℝ) : Prop :=
  0 < D ∧ ∀ C₁ : ℕ, ∃ C₂ : ℕ, ∀ (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ),
    V_L.card ≤ C₁ → IsFDivisible r F E_L V_L →
    ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset (Finset ℕ))),
      V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧ V_A.card ≤ C₂ ∧
      IsFAbsorber r F E_L E_A V_L B₁ B₂ ∧ RDensLe r E_A V_L D

noncomputable def dAbsF (r : ℕ) (F : Finset (Finset W)) : ℝ :=
  sInf {D : ℝ | AdmissibleF r F D}

def densityValues (r : ℕ) (F : Finset (Finset W)) : Set ℝ :=
  {x | ∃ H ⊆ F, r < (vertsOf H).card ∧
    x = ((H.card : ℝ) - 1) / (((vertsOf H).card : ℝ) - (r : ℝ))}

noncomputable def mr (r : ℕ) (F : Finset (Finset W)) : ℝ :=
  sSup (densityValues r F)

def IsPendantEdgeProp (F : Finset (Finset W)) (p : Finset W) (w : W) : Prop :=
  p ∈ F ∧ w ∈ p ∧ (∃ q ∈ F, q ≠ p ∧ w ∈ q) ∧ (∀ x ∈ p, x ≠ w → ∀ q ∈ F, x ∈ q → q = p)

def IsRUniformEdgeSet (r : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = r

def vertsOfR (E : Finset (Finset V)) : Finset V :=
  E.biUnion id

def HasRootedRDensity (r : ℕ) (E : Finset (Finset V)) (R : Finset V) (num den : ℕ) : Prop :=
  (∀ H ⊆ E, den * H.card ≤ num * (vertsOfR H \ R).card) ∧
  (∀ H ⊆ E, r ≤ (vertsOfR H).card → 1 ≤ H.card →
    den * (H.card - 1) ≤ num * ((vertsOfR H).card - r))

end ExtendedDefs

def AdmissibleCycle (ℓ : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ C₁ : ℕ, ∃ C₂ : ℕ, ∀ (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ),
    V_L.card ≤ C₁ → IsCycleDivisible ℓ E_L V_L →
    ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset (Finset ℕ))),
      V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧ V_A.card ≤ C₂ ∧
      IsCycleAbsorber ℓ E_L E_A V_L B₁ B₂ ∧ DensLe E_A V_L r

noncomputable def dAbsCycle (ℓ : ℕ) : ℝ := sInf {r | AdmissibleCycle ℓ r}

def AdmissibleK2t (t : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ C₁ : ℕ, ∃ C₂ : ℕ,
    ∀ (E_L : Finset (Finset ℕ)) (V_L : Finset ℕ),
      V_L.card ≤ C₁ →
      IsK2tDivisible t E_L V_L →
      ∃ (E_A : Finset (Finset ℕ)) (V_A : Finset ℕ) (B₁ B₂ : Finset (Finset (Finset ℕ))),
        V_L ⊆ V_A ∧ vertsOf E_A ⊆ V_A ∧ V_A.card ≤ C₂ ∧
        IsK2tAbsorber t E_L E_A V_L B₁ B₂ ∧
        DensLe E_A V_L r

noncomputable def dAbsK2t (t : ℕ) : ℝ := sInf {r : ℝ | AdmissibleK2t t r}

def paw : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 2}, {2, 3}}

/-! ### Part 1: Unconditional All-`q` Resolution of DKP Conjecture 11.3 (5 Theorems) -/

theorem dAbs_eq_all_q (q : ℕ) (hq : 3 ≤ q) : dAbs q = (q : ℝ) :=
  DKPAbsorberBarrier.DAbsAllQ.dAbs_eq_all_q q hq

theorem admissible_gt_all_q {q : ℕ} {r : ℝ} (hq : 3 ≤ q) (h : Admissible q r) : (q : ℝ) < r :=
  DKPAbsorberBarrier.DAbsAllQ.admissible_gt_all_q hq h

theorem dAbs_ge_all_q {q : ℕ} (hq : 3 ≤ q) : (q : ℝ) ≤ dAbs q :=
  DKPAbsorberBarrier.DAbsAllQ.dAbs_ge_all_q hq

theorem dAbs_le_all_q {q : ℕ} (hq : 3 ≤ q) : dAbs q ≤ (q : ℝ) :=
  DKPAbsorberBarrier.UpperBoundAllQ.dAbs_le_all_q hq

theorem admissible_q_add_eps {q : ℕ} (hq : 3 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    Admissible q ((q : ℝ) + ε) :=
  DKPAbsorberBarrier.UpperBoundAllQ.admissible_q_add_eps hq hε

/-! ### Part 2: Self-Contained Initial & Arbitrarily Tight `K_q`-Absorber Existence (2 Theorems) -/

theorem exists_initial_kq_absorber {q : ℕ} (hq : 3 ≤ q)
    {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ}
    (hDiv : IsKqDivisible q E_L V_L) :
    ∃ (E_A B₁ B₂ : Finset (Finset ℕ)), IsKqAbsorber q E_L E_A V_L B₁ B₂ :=
  DKPAbsorberBarrier.InitialAbsorber.exists_initial_kq_absorber hq hDiv.1 hDiv.2.1 hDiv.2.2.1 hDiv.2.2.2

theorem exists_dense_kq_absorber {q k : ℕ} (hq : 3 ≤ q) (hk : 1 ≤ k)
    {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ}
    (hDiv : IsKqDivisible q E_L V_L) :
    ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
      IsKqAbsorber q E_L E_A V_L B₁ B₂ ∧
      HasRooted2Density E_A V_L (q * k + 1) k :=
  DKPAbsorberBarrier.UpperBoundAllQ.exists_dense_kq_absorber hq hk E_L V_L hDiv.1 hDiv.2.1 hDiv.2.2.1 hDiv.2.2.2

/-! ### Part 3: Sharp Closed-Trade Lower Bounds for `q = 3, 4, 5, 6, ≥ 7` and All `q ≥ 3` (6 Theorems) -/

theorem closed_kq_trade_sharp_bound_all_q {V : Type*} [DecidableEq V] {q : ℕ} (hq : 3 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    q * (vertsOf E).card ≤ E.card + 2 * q :=
  DKPAbsorberBarrier.DAbsAllQ.closed_kq_trade_sharp_bound_all_q hq hT₁ hT₂ hdisj hne hconn

theorem closed_k3_trade_euler_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 3 E T₁) (hT₂ : IsKqDecomp 3 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    3 * (vertsOf E).card ≤ E.card + 6 :=
  DKPAbsorberBarrier.closed_k3_trade_euler_bound hT₁ hT₂ hdisjT hne hconn

theorem closed_k4_trade_sharp_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 4 E T₁) (hT₂ : IsKqDecomp 4 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    4 * (vertsOf E).card ≤ E.card + 8 :=
  DKPAbsorberBarrier.MultisetTrade.closed_k4_trade_sharp_bound hT₁ hT₂ hdisjT hne hconn

theorem closed_k5_trade_sharp_bound {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 5 E T₁) (hT₂ : IsKqDecomp 5 E T₂)
    (hdisjT : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂) :
    5 * (vertsOf E).card ≤ E.card + 10 :=
  DKPAbsorberBarrier.MultisetTrade.closed_k5_trade_sharp_bound hT₁ hT₂ hdisjT hne hconn

theorem closed_kq_trade_sharp_bound_six {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hTrade : IsClosedKqTrade 6 T₁ T₂) (hT₁ : IsKqDecomp 6 E T₁)
    (hconn : IsEdgeConnected T₁ T₂) :
    6 * (vertsOf E).card ≤ E.card + 12 :=
  DKPAbsorberBarrier.BlockCutsQ6.closed_kq_trade_sharp_bound_six hTrade hT₁ hconn

theorem closed_kq_trade_sharp_bound_ge_seven {V : Type*} [DecidableEq V] {q : ℕ} (hq7 : 7 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hTrade : IsClosedKqTrade q T₁ T₂) (hT₁ : IsKqDecomp q E T₁)
    (hconn : IsEdgeConnected T₁ T₂) :
    q * (vertsOf E).card ≤ E.card + 2 * q :=
  DKPAbsorberBarrier.ResidualDischargingQGe7.closed_kq_trade_sharp_bound_ge_seven hq7 hTrade hT₁ hconn

/-! ### Part 4: Sharp Mixed-Trade Stability Gap, Strict `q ≥ 8` Gap, Witnesses & Purity (10 Theorems) -/

theorem closed_kq_trade_mixed_six {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 6 E T₁) (hT₂ : IsKqDecomp 6 E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < residualCount 6 T₁ T₂) :
    6 * (vertsOf E).card ≤ E.card + 3 :=
  DKPAbsorberBarrier.TradeTrailsAndRank.TradeData.closed_kq_trade_mixed_six
    ⟨Nat.le_succ_of_le (Nat.le_succ_of_le Nat.le.refl), hT₁, hT₂, hdisj, hconn, hne⟩ rfl hb

theorem closed_kq_trade_mixed_ge_seven {V : Type*} [DecidableEq V] {q : ℕ} (hq7 : 7 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < residualCount q T₁ T₂) :
    q * (vertsOf E).card ≤ E.card :=
  DKPAbsorberBarrier.TradeTrailsAndRank.TradeData.closed_kq_trade_mixed_ge_seven
    ⟨Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le Nat.le.refl))) hq7, hT₁, hT₂, hdisj, hconn, hne⟩ hq7 hb

theorem closed_kq_trade_mixed_strict_ge_eight {V : Type*} [DecidableEq V] {q : ℕ} (hq8 : 8 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < residualCount q T₁ T₂) :
    2 * q * (vertsOf E).card + q ≤ 2 * E.card :=
  DKPAbsorberBarrier.DAbsAllQ.closed_kq_trade_mixed_strict_ge_eight hq8 hT₁ hT₂ hdisj hne hconn hb

theorem closed_kq_trade_mixed_odd_ge_nine {V : Type*} [DecidableEq V] {q : ℕ} (hq9 : 9 ≤ q)
    (hodd : q % 2 = 1) {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < residualCount q T₁ T₂) :
    q * (vertsOf E).card + q ≤ E.card :=
  DKPAbsorberBarrier.DAbsAllQ.closed_kq_trade_mixed_odd_ge_nine hq9 hodd hT₁ hT₂ hdisj hne hconn hb

theorem closed_kq_trade_pure_of_lt_six {V : Type*} [DecidableEq V]
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp 6 E T₁) (hT₂ : IsKqDecomp 6 E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hlt : E.card + 3 < 6 * (vertsOf E).card) :
    residualCount 6 T₁ T₂ = 0 :=
  DKPAbsorberBarrier.DAbsAllQ.closed_kq_trade_pure_of_lt_six hT₁ hT₂ hdisj hne hconn hlt

theorem closed_kq_trade_pure_of_lt_ge_seven {V : Type*} [DecidableEq V] {q : ℕ} (hq7 : 7 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hlt : E.card < q * (vertsOf E).card) :
    residualCount q T₁ T₂ = 0 :=
  DKPAbsorberBarrier.DAbsAllQ.closed_kq_trade_pure_of_lt_ge_seven hq7 hT₁ hT₂ hdisj hne hconn hlt

theorem closed_kq_trade_pure_of_lt_ge_eight {V : Type*} [DecidableEq V] {q : ℕ} (hq8 : 8 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hlt : 2 * E.card < 2 * q * (vertsOf E).card + q) :
    residualCount q T₁ T₂ = 0 :=
  DKPAbsorberBarrier.DAbsAllQ.closed_kq_trade_pure_of_lt_ge_eight hq8 hT₁ hT₂ hdisj hne hconn hlt

theorem mixed_trade_witness_family (q : ℕ) (hq : 4 ≤ q) :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade q T₁ T₂ ∧ IsKqDecomp q E T₁ ∧ IsKqDecomp q E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧ residualCount q T₁ T₂ = 1 ∧
      (vertsOf E).card = q + 2 + 2 * (q - 1) ^ 2 ∧ E.card = (4 * q - 1) * q.choose 2 :=
  DKPAbsorberBarrier.MixedTradeWitnesses.mixed_trade_witness_family q hq

theorem mixed_trade_witness_six :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade 6 T₁ T₂ ∧ IsKqDecomp 6 E T₁ ∧ IsKqDecomp 6 E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧ residualCount 6 T₁ T₂ = 1 ∧
      (vertsOf E).card = 58 ∧ E.card = 345 :=
  DKPAbsorberBarrier.MixedTradeWitnesses.mixed_trade_witness_six

theorem mixed_trade_witness_seven :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade 7 T₁ T₂ ∧ IsKqDecomp 7 E T₁ ∧ IsKqDecomp 7 E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧ residualCount 7 T₁ T₂ = 1 ∧
      (vertsOf E).card = 81 ∧ E.card = 567 :=
  DKPAbsorberBarrier.MixedTradeWitnesses.mixed_trade_witness_seven

/-! ### Part 5: Doubling Reduction (1 Theorem) -/

theorem doubling_reduction {V : Type*} [DecidableEq V]
    {q C_q : ℕ} (hq : 3 ≤ q)
    (hBound : ∀ (D₁ D₂ E_G : Finset (Finset (Fin 2 × V))),
      IsClosedKqTrade q D₁ D₂ →
      IsKqDecomp q E_G D₁ →
      IsEdgeConnected D₁ D₂ →
      q * (vertsOf E_G).card ≤ E_G.card + C_q)
    {E_L E_A : Finset (Finset V)} {V_L : Finset V} {B₁ B₂ : Finset (Finset V)}
    (hAbs : IsKqAbsorber q E_L E_A V_L B₁ B₂)
    (hLne : E_L.Nonempty) (hLfree : IsKqFree q E_L)
    (hLreg : ∀ v ∈ V_L, degOf E_L v = q - 1)
    (hLconn : IsGraphConnectedOn E_L V_L) :
    ∃ E_H : Finset (Finset V),
      E_H ⊆ E_A ∧
      (vertsOf E_H \ V_L).Nonempty ∧
      4 * q * (vertsOf E_H \ V_L).card + (q + 1) * V_L.card ≤ 4 * E_H.card + 2 * C_q :=
  DKPAbsorberBarrier.doubling_reduction hq hBound hAbs hLne hLfree hLreg hLconn

/-! ### Part 6: Universal Exact Mixed-Trade Gap for All `q ≥ 4` (3 Theorems) -/

theorem closed_kq_trade_mixed_exact_all_q {V : Type*} [DecidableEq V] {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (hb : 0 < residualCount q T₁ T₂) :
    2 * q * (vertsOf E).card + q * q ≤ 2 * E.card + 7 * q :=
  DKPAbsorberBarrier.MixedExactGap.closed_kq_trade_mixed_exact_all_q hq hT₁ hT₂ hdisj hne hconn hb

theorem closed_kq_trade_pure_of_eq_sharp_all_q {V : Type*} [DecidableEq V] {q : ℕ} (hq : 4 ≤ q)
    {E T₁ T₂ : Finset (Finset V)}
    (hT₁ : IsKqDecomp q E T₁) (hT₂ : IsKqDecomp q E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsEdgeConnected T₁ T₂)
    (heq : q * (vertsOf E).card = E.card + 2 * q) :
    residualCount q T₁ T₂ = 0 :=
  DKPAbsorberBarrier.MixedExactGap.closed_kq_trade_pure_of_eq_sharp_all_q hq hT₁ hT₂ hdisj hne hconn heq

theorem mixed_trade_exact_gap_sharp_all_q (q : ℕ) (hq : 4 ≤ q) :
    ∃ (E T₁ T₂ : Finset (Finset ℕ)),
      IsClosedKqTrade q T₁ T₂ ∧
      IsKqDecomp q E T₁ ∧
      IsKqDecomp q E T₂ ∧
      IsEdgeConnected T₁ T₂ ∧
      residualCount q T₁ T₂ = 1 ∧
      2 * q * (vertsOf E).card + q * q = 2 * E.card + 7 * q :=
  DKPAbsorberBarrier.MixedExactGap.mixed_trade_exact_gap_sharp_all_q q hq

/-! ### Part 7: Exact Cycle Absorber Density Barrier `∀ ℓ ≥ 3, d_abs(C_ℓ) = ℓ/(ℓ-2)` (4 Theorems) -/

theorem dAbsCycle_eq_all_l {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    dAbsCycle ℓ = (ℓ : ℝ) / ((ℓ : ℝ) - 2) :=
  DKPAbsorberBarrier.CycleDensityBarrier.dAbsCycle_eq_all_l hℓ

theorem admissibleCycle_gt_all_l {ℓ : ℕ} {r : ℝ} (hℓ : 3 ≤ ℓ) (h : AdmissibleCycle ℓ r) :
    (ℓ : ℝ) / ((ℓ : ℝ) - 2) < r :=
  DKPAbsorberBarrier.CycleDensityBarrier.admissibleCycle_gt_all_l hℓ h

theorem admissibleCycle_add_eps {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    AdmissibleCycle ℓ ((ℓ : ℝ) / ((ℓ : ℝ) - 2) + ε) :=
  DKPAbsorberBarrier.CycleDensityBarrier.admissibleCycle_add_eps hℓ hε

theorem closed_cycle_trade_sharp_bound {V : Type*} [DecidableEq V] {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {E : Finset (Finset V)} {T₁ T₂ : Finset (Finset (Finset V))}
    (hT₁ : IsCycleDecomp ℓ E T₁) (hT₂ : IsCycleDecomp ℓ E T₂)
    (hdisj : Disjoint T₁ T₂) (hne : T₁.Nonempty) (hconn : IsCycleEdgeConnected T₁ T₂) :
    ℓ * (vertsOf E).card ≤ (ℓ - 2) * E.card + 2 * ℓ :=
  DKPAbsorberBarrier.CycleDensityBarrier.closed_cycle_trade_sharp_bound hℓ hT₁ hT₂ hdisj hne hconn

/-! ### Part 8: Exact Complete Bipartite Absorber Density Barrier `∀ t ≥ 2, d_abs(K_{2,t}) = 2` (4 Theorems) -/

theorem dAbsK2t_eq_two {t : ℕ} (ht : 2 ≤ t) : dAbsK2t t = 2 :=
  DKPAbsorberBarrier.EvenBipartiteBarrier.dAbsK2t_eq_two ht

theorem admissibleK2t_gt_two {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (h : AdmissibleK2t t r) :
    2 < r :=
  DKPAbsorberBarrier.EvenBipartiteBarrier.admissibleK2t_gt_two ht h

theorem admissibleK2t_add_eps {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    AdmissibleK2t t (2 + ε) :=
  DKPAbsorberBarrier.EvenBipartiteBarrier.admissibleK2t_add_eps ht hε

theorem dAbsK2t_even_eq_two {j : ℕ} (hj : 1 ≤ j) : dAbsK2t (2 * j) = 2 :=
  DKPAbsorberBarrier.EvenBipartiteBarrier.dAbsK2t_even_eq_two hj

/-! ### Part 9: Universal Pendant-Edge Dichotomy `d_abs^{[r]}(F) = m_r(F)` & Attainment (4 Theorems) -/

theorem dAbsF_eq_mr {W : Type*} [DecidableEq W] [Countable W] {r : ℕ} {F : Finset (Finset W)} {p : Finset W}
    {w : W} (hr : 2 ≤ r) (hF : IsRUniform r F) (hp : IsPendantEdgeProp F p w) :
    dAbsF r F = mr r F :=
  DKPAbsorberBarrier.PendantEdgeDichotomy.dAbsF_eq_mr hr hF ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

theorem admissible_dAbsF {W : Type*} [DecidableEq W] [Countable W] {r : ℕ} {F : Finset (Finset W)}
    {p : Finset W} {w : W} (hr : 2 ≤ r) (hF : IsRUniform r F) (hp : IsPendantEdgeProp F p w)
    (hm : 1 / ((r : ℝ) - 1) < mr r F) :
    AdmissibleF r F (dAbsF r F) :=
  DKPAbsorberBarrier.PendantEdgeDichotomy.admissible_dAbsF hr hF ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩ hm

theorem dAbsF_paw : dAbsF 2 paw = 2 :=
  DKPAbsorberBarrier.PendantEdgeDichotomy.dAbsF_paw

theorem paw_admissible_two : AdmissibleF 2 paw 2 :=
  DKPAbsorberBarrier.PendantEdgeDichotomy.paw_admissible_two

/-! ### Part 10: Linear-Size `O_q((m + 1) / ε)` Dense `K_q`-Absorbers (1 Theorem) -/

theorem exists_linear_dense_kq_absorber {q : ℕ} (hq : 3 ≤ q) :
    ∃ C_q : ℕ, ∀ {k : ℕ} (_hk : 1 ≤ k) {E_L : Finset (Finset ℕ)} {V_L : Finset ℕ},
      IsSimpleEdgeSet E_L → vertsOf E_L ⊆ V_L →
      (q.choose 2 ∣ E_L.card) → (∀ v ∈ V_L, (q - 1) ∣ degOf E_L v) →
      ∃ (E_A B₁ B₂ : Finset (Finset ℕ)),
        IsKqAbsorber q E_L E_A V_L B₁ B₂ ∧
        HasRooted2Density E_A V_L (q * k + 1) k ∧
        (vertsOf E_A \ V_L).card ≤ C_q * (E_L.card + 1) * k :=
  DKPAbsorberBarrier.LinearStripAbsorber.exists_linear_dense_kq_absorber hq

/-! ### Part 11: Hypergraph Simplex Chain Averaging & Holonomy Elimination (9 Theorems) -/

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
      ((2 ^ r - 1) * (m + 2 * (r + 1))) m :=
  DKPAbsorberBarrier.SimplexHypergraphBarrier.cross_polytope_chain_averaging
    hr hm E R stepVerts hUnif hstep_loss hstep_ord hcover_two

theorem holonomy_elimination_56_9 {N e v v_hat P_tilde P_hat : ℕ}
    (hN : 1 ≤ N)
    (h1 : 2 * N * P_tilde ≤ N * e + 2 * v_hat)
    (h2 : 9 * v_hat ≤ 2 * P_hat + 24)
    (h3 : P_hat ≤ N * P_tilde)
    (h4 : 4 * v ≤ P_tilde + 10) :
    14 * N * P_tilde ≤ 9 * N * e + 48 ∧ 56 * v ≤ 9 * e + 188 :=
  DKPAbsorberBarrier.SimplexHypergraphBarrier.holonomy_elimination_56_9 hN h1 h2 h3 h4

theorem holonomy_elimination_19_3 {V : Type*} [DecidableEq V]
    (W : Finset V) (χ o : V → ℤ) (e P_tilde : ℤ)
    (hEuler : e = 2 * P_tilde - ∑ w ∈ W, χ w)
    (hCover : 3 * (∑ w ∈ W, o w) - 24 ≤ 2 * P_tilde)
    (hRigid : 8 * (W.card : ℤ) - 20 ≤ 2 * P_tilde)
    (hClass : ∀ w ∈ W, 3 ≤ 3 * o w - 3 * χ w) :
    19 * (W.card : ℤ) - 64 ≤ 3 * e :=
  DKPAbsorberBarrier.SimplexHypergraphBarrier.holonomy_elimination_19_3 W χ o e P_tilde hEuler hCover hRigid hClass

theorem holonomy_defect_theorem {V : Type*} [DecidableEq V]
    (W : Finset V) (χ o : V → ℤ) (e P_tilde : ℤ)
    (hEuler : e = 2 * P_tilde - ∑ w ∈ W, χ w)
    (hCover : 3 * (∑ w ∈ W, o w) - 24 ≤ 2 * P_tilde) :
    7 * (W.card : ℤ) - 24 - ∑ w ∈ W, max 0 (7 + χ w - 3 * o w) ≤ e :=
  DKPAbsorberBarrier.SimplexHypergraphBarrier.holonomy_defect_theorem W χ o e P_tilde hEuler hCover

theorem holonomy_free_exact_seven {V : Type*} [DecidableEq V]
    (W : Finset V) (χ o : V → ℤ) (e P_tilde : ℤ)
    (hEuler : e = 2 * P_tilde - ∑ w ∈ W, χ w)
    (hCover : 3 * (∑ w ∈ W, o w) - 24 ≤ 2 * P_tilde)
    (hFree : ∀ w ∈ W, 7 + χ w ≤ 3 * o w) :
    7 * (W.card : ℤ) - 24 ≤ e :=
  DKPAbsorberBarrier.SimplexHypergraphBarrier.holonomy_free_exact_seven W χ o e P_tilde hEuler hCover hFree

theorem simplex_r4_elimination_21_2 {e v P : ℕ}
    (hLinkSum : 38 * P ≤ 12 * e + 64 * v)
    (hRigid5 : 5 * v ≤ P + 15) :
    21 * v ≤ 2 * e + 95 :=
  DKPAbsorberBarrier.SimplexHypergraphBarrier.simplex_r4_elimination_21_2 hLinkSum hRigid5

theorem partite_simplex_inductive_step {r e v P : ℕ} (hr : 2 ≤ r)
    (hLinkSum : 2 * (2 ^ (r - 1) - 1) * P ≤ r * e + r * (2 ^ (r - 1) - 2) * v)
    (hOba : 3 * r * v ≤ 2 * P + 2 * r * (r + 1)) :
    (2 ^ r - 1) * v ≤ e + (r + 1) * (2 ^ r - 2) :=
  DKPAbsorberBarrier.SimplexHypergraphBarrier.partite_simplex_inductive_step hr hLinkSum hOba

theorem simplex_doubling_strict_surplus {a b c e_H u v_L e_L : ℕ}
    (ha : 0 < a) (hu : 0 < u)
    (hDouble : b * (2 * u + v_L) ≤ a * (2 * e_H + e_L) + c)
    (hSurplus : a * e_L + c < b * v_L) :
    (b : ℝ) / (a : ℝ) < (e_H : ℝ) / (u : ℝ) :=
  DKPAbsorberBarrier.SimplexHypergraphBarrier.simplex_doubling_strict_surplus ha hu hDouble hSurplus

theorem flagship_simplex_doubling_surpluses (r : ℕ) (hr : 2 ≤ r) :
    (9 * 12 + 188 < 56 * 8) ∧
    (3 * 12 + 64 < 19 * 8) ∧
    (1 * 12 + 24 < 7 * 8) ∧
    (2 * 20 + 95 < 21 * 10) ∧
    (1 * (r * (r + 1)) + (r + 1) * (2 ^ r - 2) < (2 ^ r - 1) * (2 * (r + 1))) :=
  DKPAbsorberBarrier.SimplexHypergraphBarrier.flagship_simplex_doubling_surpluses r hr

end PalomarDKPAbsorberBarrier

end
