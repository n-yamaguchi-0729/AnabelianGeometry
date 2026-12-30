/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.NormClasses
public import Nyll.NeukirchUchida.Horizontal.InertiaTransport

/-! # Cancelling a ramification index by changing the exponent -/

public section

namespace Nyll.NeukirchUchida.Divisors

open WithZero KummerMap Horizontal

variable {R E : Type*} [Field R] [Field E] [Algebra R E]
    {v : Valuation R ℤᵐ⁰} {w : Valuation E ℤᵐ⁰}

/-- Divisibility of the order of a power class can be checked on any
representative. -/
theorem dvd_of_class_eq {n : ℕ} {a b : Rˣ}
    (he : classOf n a = classOf n b) (h : (n : ℤ) ∣ log (v b)) :
    (n : ℤ) ∣ log (v a) := by
  obtain ⟨c, hc⟩ := QuotientGroup.eq_iff_div_mem.mp he
  change c ^ n = a / b at hc
  have hh := congrArg (fun x : Rˣ ↦ log (v x)) hc
  change log (v (↑(c ^ n) : R)) = log (v (↑(a / b) : R)) at hh
  rw [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, map_div₀, map_pow,
    log_pow, nsmul_eq_mul, log_div (v.ne_zero_iff.mpr a.ne_zero)
      (v.ne_zero_iff.mpr b.ne_zero)] at hh
  exact (dvd_sub_left h).mp (hh ▸ dvd_mul_right _ _)

private theorem order_multiple (π : R) (hπ : v π = exp (-1))
    (he : (w.comap (algebraMap R E)).IsEquiv v) (x : Rˣ) :
    log (w (algebraMap R E x)) = -log (w (algebraMap R E π)) * log (v x) := by
  let f := w.comap (algebraMap R E)
  have h₀ := v.ne_zero_iff.mp (hπ.trans_ne exp_ne_zero)
  have hu : f (x.val * π ^ log (v x)) = 1 := by
    apply he.eq_one_iff_eq_one.mpr
    rw [map_mul, map_zpow₀, hπ, exp_neg, inv_zpow, ← exp_zsmul, zsmul_eq_mul, mul_one,
      Int.cast_id, exp_log (v.ne_zero_iff.mpr x.ne_zero),
      mul_inv_cancel₀ (v.ne_zero_iff.mpr x.ne_zero)]
  have hc := congrArg log hu
  rw [map_mul, log_mul (f.ne_zero_iff.mpr x.ne_zero) (f.ne_zero_iff.mpr (zpow_ne_zero _ h₀)),
    map_zpow₀, log_zpow, zsmul_eq_mul, Int.cast_id, log_one] at hc
  rw [neg_mul, mul_comm]
  exact eq_neg_of_add_eq_zero_left hc

/-- If the class has a unit representative upstairs at exponent `ne`,
its order below is divisible by `n`, where `e` is the ramification index. -/
theorem order_downstairs (π : R) (hπ : v π = exp (-1))
    (hw : w.valuationSubring.comap (algebraMap R E) = v.valuationSubring) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ (n : ℕ) (x : Rˣ) (a : Eˣ),
      w (algebraMap R E x * (a : E) ^ (n * e)) = 1 → (n : ℤ) ∣ log (v x) := by
  have he : (w.comap (algebraMap R E)).IsEquiv v :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mpr hw
  have hlt : log (w (algebraMap R E π)) < 0 := by
    have h₀ := v.ne_zero_iff.mp (hπ.trans_ne exp_ne_zero)
    rw [← log_one, log_lt_log (w.ne_zero_iff.mpr ((map_ne_zero _).mpr h₀)) one_ne_zero]
    apply he.lt_one_iff_lt_one.mpr
    rw [hπ, ← exp_zero, exp_lt_exp]
    exact neg_one_lt_zero
  let e := (-log (w (algebraMap R E π))).natAbs
  have h : (e : ℤ) = -log (w (algebraMap R E π)) := Int.natAbs_of_nonneg (neg_nonneg.mpr hlt.le)
  have h₀ : (e : ℤ) ≠ 0 := by rw [h]; exact (neg_pos.mpr hlt).ne'
  refine ⟨e, Nat.cast_ne_zero.mp h₀, fun n x a ha ↦ ?_⟩
  have hc := congrArg log ha
  rw [map_mul, log_mul (w.ne_zero_iff.mpr ((map_ne_zero _).mpr x.ne_zero))
      (w.ne_zero_iff.mpr (pow_ne_zero _ a.ne_zero)), map_pow, log_pow, nsmul_eq_mul,
    Nat.cast_mul, order_multiple π hπ he x, ← h, log_one] at hc
  apply (mul_dvd_mul_iff_right h₀).mp
  rw [mul_comm (log (v x))]
  exact (dvd_add_left (dvd_mul_right _ (log (w a)))).mp (hc.symm ▸ dvd_zero _)

end Nyll.NeukirchUchida.Divisors
