/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerAction
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.RingTheory.Valuation.Basic

/-! # Detecting local units and the sign of a discrete valuation -/

public section

namespace Nyll.NeukirchUchida.Local

open WithZero KummerAction

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsSepClosure K A]
    (σ : A ≃+* A) (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))
    (τ : K ≃+* K) (he : ∀ x : K, σ (algebraMap K A x) = algebraMap K A (τ x))

include hσ he in
/-- Compute the Kummer class of the base automorphism with the exponent
by which the given lift acts on roots of unity. -/
theorem kummer_base {a n : ℕ} [NeZero (n : A)] (ha : ∀ ζ : A, ζ ^ n = 1 → σ ζ = ζ ^ a)
    {x : K} (hx : x ≠ 0) : ∃ z : K, τ x = z ^ n * x ^ a := by
  have : IsSepClosed A := IsSepClosure.sep_closed K
  obtain ⟨u, hf, hu⟩ := kummer_fixed_witness σ hσ ha hx
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  rw [he, ← map_pow, ← map_div₀, ← hz, ← map_pow] at hu
  exact ⟨z, ((eq_div_iff (pow_ne_zero _ hx)).mp ((algebraMap K A).injective hu)).symm⟩

private theorem exists_large (A : Type*) [Field A] (d : ℕ) :
    ∃ n : ℕ, d < n ∧ (n : A) ≠ 0 := by
  by_cases h : ((d + 1 : ℕ) : A) = 0
  · exact ⟨d + 1 + 1, by omega, by rw [Nat.cast_add, h, Nat.cast_one, zero_add]; exact one_ne_zero⟩
  exact ⟨d + 1, Nat.lt_succ_self _, h⟩

include hσ he in
/-- Kummer comparisons at arbitrarily large invertible moduli detect units
without assuming continuity or valuation preservation of the lift. -/
theorem map_unit (v : Valuation K ℤᵐ⁰) {x : K} (hx : v x = 1) : v (τ x) = 1 := by
  have : IsSepClosed A := IsSepClosure.sep_closed K
  have hx' := v.ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hy := v.ne_zero_iff.mpr ((map_ne_zero τ).mpr hx')
  obtain ⟨n, hn, h₀⟩ := exists_large A (log (v (τ x))).natAbs
  have : NeZero (n : A) := ⟨h₀⟩
  obtain ⟨a, -, ha⟩ := cyclotomic_exponent σ n
  obtain ⟨z, hz⟩ := kummer_base σ hσ τ he ha hx'
  have hv : n ∣ (log (v (τ x))).natAbs := by
    rw [← Int.natCast_dvd, hz, map_mul, map_pow, map_pow, hx, one_pow, mul_one,
      log_pow, nsmul_eq_mul]
    exact dvd_mul_right _ _
  rw [← exp_log hy, Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hv hn), exp_zero]

/-- If a surjective second valuation sends every unit into the unit group,
it agrees with the first valuation on a uniformizer. The sign comes from
the unit `t - 1`. -/
theorem map_uniformizer (v w : Valuation K ℤᵐ⁰) (hw : Function.Surjective w)
    (hu : ∀ x : K, v x = 1 → w x = 1)
    {t : K} (ht : v t = exp (-1)) : log (w t) = -1 := by
  have ht₀ := v.ne_zero_iff.mp (ht.trans_ne exp_ne_zero)
  have ht₁ : v t < v 1 := by rw [ht, map_one, ← exp_zero, exp_lt_exp]; decide
  have ht₂ := hu (t - 1) ((v.map_sub_eq_of_lt_right ht₁).trans (map_one v))
  have hle : w t ≤ 1 := by
    simpa only [ht₂, map_one, max_self, sub_add_cancel] using w.map_add (t - 1) 1
  have ht' := w.ne_zero_iff.mpr ht₀
  obtain ⟨x, hx⟩ := hw (exp (-1))
  have hx₀ := w.ne_zero_iff.mp (hx.trans_ne exp_ne_zero)
  let m := log (v x)
  have hv : v (x * t ^ m) = 1 := by
    rw [map_mul, map_zpow₀, ht, ← exp_log (v.ne_zero_iff.mpr hx₀), ← exp_zsmul, ← exp_add]
    rw [zsmul_eq_mul, Int.cast_id, mul_neg, mul_one, add_neg_cancel, exp_zero]
  have hz := congrArg log (hu _ hv)
  rw [map_mul, map_zpow₀, log_mul (w.ne_zero_iff.mpr hx₀) (zpow_ne_zero m ht'), log_zpow,
    zsmul_eq_mul, Int.cast_id, hx, log_exp, log_one] at hz
  have hmul : log (w t) * m = 1 := by rw [mul_comm]; omega
  rw [← log_le_log ht' one_ne_zero, log_one] at hle
  exact (Int.eq_one_or_neg_one_of_mul_eq_one hmul).resolve_left (by omega)

end Nyll.NeukirchUchida.Local
