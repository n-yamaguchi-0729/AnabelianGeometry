/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FixedPrimeCohomologyBounds
public import Nyll.EtaleFundamentalGroups.Cohomology.ProperH1CoprimeCoefficient

/-!
# Fixed-prime H1 growth detects nontrivial deck action

The gcd coefficient order is at most the actual positive covering index. Hence its H1
cardinality contributes a fixed factor, while prime-power coefficients detect any strict
increase in the geometric exponent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace EtaleFundamentalGroups.Cohomology

/-- The actual H1 exponent cannot increase when the entire deck group acts trivially
at every power of one invertible prime. No coprimality with the index is required. -/
theorem finiteH1_exponent_le_of_fixedPrime_deckInvariant
    {S : Scheme} [ConnectedSpace S]
    (A : FiniteEtale S) [IsGalois A] [ConnectedSpace A.left]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ A.left)
    {K : Type} [Field K] (p : ℕ) (hp : p.Prime) (hpunit : IsUnit (p : K))
    (a b : ℕ)
    (hS : ∀ (n : ℕ+), IsUnit ((n : ℕ) : K) →
      Nat.card (Sheaf.H.{0}
        ((constantSheaf S.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))) 1) = (n : ℕ) ^ a)
    (hA : ∀ (n : ℕ+), IsUnit ((n : ℕ) : K) →
      Nat.card (Sheaf.H.{0}
        ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K)))) 1) = (n : ℕ) ^ b)
    (hinv : ∀ (m : ℕ) (σ : Aut A) c,
      constantCohomologyPullback σ.asIso.hom.left
        (AddCommGrpCat.of (Additive (rootsOfUnity (p ^ m) K))) 1 c = c) :
    b ≤ a := by
  let : TopologicalSpace Kˣ := ⊥
  let : DiscreteTopology Kˣ := ⟨rfl⟩
  let H (X : Scheme) (n : ℕ) := Sheaf.H.{0}
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (Additive (rootsOfUnity n K)))) 1
  let d := (pointedCoverOpenSubgroup A geom).toSubgroup.index
  have hd : 0 < d := pointedCoverOpenSubgroup_index_pos A geom
  apply ProCGroups.Abelian.exponent_le_of_uniform_power_bound p a b (d ^ b) hp.one_lt
  intro m
  have hnpos : 0 < p ^ m := pow_pos hp.pos m
  let : NeZero (p ^ m) := ⟨hnpos.ne'⟩
  have hnunit : IsUnit (((p ^ m : ℕ) : K)) := by
    simpa only [Nat.cast_pow] using hpunit.pow m
  let q : ℕ+ := ⟨d.gcd (p ^ m), Nat.gcd_pos_of_pos_right d hnpos⟩
  let : NeZero (d.gcd (p ^ m)) := ⟨q.ne_zero⟩
  have hqUnit : IsUnit ((q : ℕ) : K) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.gcd_dvd_right d (p ^ m))) hnunit
  have hqle : (q : ℕ) ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_left d (p ^ m))
  have hS' : Nat.card (H S (p ^ m)) = (p ^ m) ^ a := hS ⟨p ^ m, hnpos⟩ hnunit
  have hA' : Nat.card (H A.left (p ^ m)) = (p ^ m) ^ b := hA ⟨p ^ m, hnpos⟩ hnunit
  have hD : Nat.card (H A.left (q : ℕ)) = (q : ℕ) ^ b := hA q hqUnit
  have : Finite (H S (p ^ m)) :=
    Nat.finite_of_card_ne_zero (by rw [hS']; exact pow_ne_zero _ hnpos.ne')
  have : Finite (H A.left (p ^ m)) :=
    Nat.finite_of_card_ne_zero (by rw [hA']; exact pow_ne_zero _ hnpos.ne')
  have : Finite (Sheaf.H.{0}
      ((constantSheaf A.left.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (Additive
          (rootsOfUnity ((pointedCoverOpenSubgroup A geom).toSubgroup.index.gcd (p ^ m))
            K)))) 1) := by
    apply Nat.finite_of_card_ne_zero
    change Nat.card (H A.left (q : ℕ)) ≠ 0
    rw [hD]
    exact pow_ne_zero _ q.ne_zero
  have hbound := natCard_finiteH1_le_gcd_mul_of_deckInvariant
    (S := S) A geom (K := K) (p ^ m) (hinv m)
  change Nat.card (H A.left (p ^ m)) ≤
    Nat.card (H A.left (q : ℕ)) * Nat.card (H S (p ^ m)) at hbound
  rw [hA', hD, hS'] at hbound
  have hle := hbound.trans
    (Nat.mul_le_mul_right ((p ^ m) ^ a) (Nat.pow_le_pow_left hqle b))
  simpa only [pow_mul] using hle

end EtaleFundamentalGroups.Cohomology
