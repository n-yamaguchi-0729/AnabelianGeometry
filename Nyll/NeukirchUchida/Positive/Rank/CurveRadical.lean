/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.InertiaRadical

/-! # Dependence of every pair of Kummer characters on curve inertia -/

public section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B]
    (l : Type*) [Field l] [Finite l] [Algebra l L] [Algebra (RatFunc l) L]
    [IsScalarTower l (RatFunc l) L] [FunctionField l L]
    {p ℓ : ℕ} [Fact p.Prime] [CharP L p] [hℓ : Fact ℓ.Prime]
    {W : ValuationSubring B}

include p in
omit [IsAlgClosure L B] [Finite l] [Algebra (RatFunc l) L] [IsScalarTower l (RatFunc l) L]
  [FunctionField l L] in
private theorem inertia_fixed_of_dvd {v : Place l L}
    (hv : v.toValuationSubring = W.comap (algebraMap L B))
    {x : B} (hx : x ≠ 0) {a : L} (ha : x ^ ℓ = algebraMap L B a)
    (hd : (ℓ : ℤ) ∣ v.ord a) (g : W.decompositionSubgroup L)
    (hg : g ∈ W.inertiaSubgroup L) : g.val x = x := by
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have he : (W.valuation.comap (algebraMap L B)).IsEquiv v.adicValuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, v.adicValuation_valuationSubring, hv]
    ext y
    exact (Valuation.mem_valuationSubring_iff _ _).trans (W.valuation_le_one_iff _)
  obtain ⟨s, hs⟩ := v.exists_ord_eq_one
  have hs₀ : s ≠ 0 := fun e ↦ zero_ne_one (v.ord_zero.symm.trans (e ▸ hs))
  obtain ⟨j, hj⟩ := hd
  let z := s ^ (-j)
  have hz : z ≠ 0 := zpow_ne_zero _ hs₀
  have ha₀ : a ≠ 0 := fun e ↦ pow_ne_zero ℓ hx (by rw [ha, e, map_zero])
  have ho : v.ord (a * z ^ ℓ) = 0 := by
    rw [v.ord_mul ha₀ (pow_ne_zero _ hz), hj, ← zpow_natCast, v.ord_zpow, v.ord_zpow,
      hs, mul_one, mul_neg, add_neg_cancel]
  have hu : W.valuation (x * algebraMap L B z) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hℓ.out.ne_zero).mp
    rw [← map_pow, mul_pow, ha, ← map_pow, ← map_mul]
    exact he.eq_one_iff_eq_one.mpr
      ((v.ord_eq_zero_iff_adicValuation_eq_one (mul_ne_zero ha₀ (pow_ne_zero _ hz))).mp ho)
  have h := inertia_fixed_unit (ℓ := ℓ) hu g hg (by
    rw [mul_pow, ha, map_mul, g.val.commutes, map_pow, g.val.commutes])
  rw [map_mul, g.val.commutes] at h
  exact mul_right_cancel₀ ((map_ne_zero _).mpr hz) h

include p l in
/-- At every place of a global function field, some monomial in two
prime radicals is fixed by all inertia and has exponents not both
divisible by the prime. -/
theorem curve_inertia_dependence (hw : W ≠ ⊤)
    {x y : B} (hx : x ≠ 0) (hy : y ≠ 0)
    {a b : L} (ha : x ^ ℓ = algebraMap L B a) (hb : y ^ ℓ = algebraMap L B b) :
    ∃ m n : ℤ, (¬ (ℓ : ℤ) ∣ m ∨ ¬ (ℓ : ℤ) ∣ n) ∧
      ∀ g ∈ W.inertiaSubgroup L, g.val (x ^ m * y ^ n) = x ^ m * y ^ n := by
  obtain ⟨v, hv⟩ := curve_place l (W.comap (algebraMap L B))
    (fun h ↦ hw (W.eq_top_of_comap_eq_top h))
  by_cases h : (ℓ : ℤ) ∣ v.ord a
  · refine ⟨1, 0, Or.inl (by exact_mod_cast hℓ.out.not_dvd_one), fun g hg ↦ ?_⟩
    rw [zpow_one, zpow_zero, mul_one]
    exact inertia_fixed_of_dvd l hv hx ha h g hg
  let m := v.ord b
  let n := -v.ord a
  have ha₀ : a ≠ 0 := fun e ↦ pow_ne_zero ℓ hx (by rw [ha, e, map_zero])
  have hb₀ : b ≠ 0 := fun e ↦ pow_ne_zero ℓ hy (by rw [hb, e, map_zero])
  have hxy : (x ^ m * y ^ n) ^ ℓ = algebraMap L B (a ^ m * b ^ n) := by
    rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, ha,
      ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, hb, map_mul,
      map_zpow₀, map_zpow₀]
  have he : v.ord (a ^ m * b ^ n) = 0 := by
    rw [v.ord_mul (zpow_ne_zero _ ha₀) (zpow_ne_zero _ hb₀), v.ord_zpow, v.ord_zpow]
    exact (show m * v.ord a + -v.ord a * m = 0 by
      rw [neg_mul, mul_comm m, add_neg_cancel])
  refine ⟨m, n, Or.inr (mt dvd_neg.mp h), ?_⟩
  exact inertia_fixed_of_dvd l hv (mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy))
    hxy (he.symm ▸ dvd_zero _)

end Nyll.NeukirchUchida.Positive
