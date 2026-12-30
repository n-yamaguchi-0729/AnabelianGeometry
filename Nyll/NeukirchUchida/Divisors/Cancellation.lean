/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Divisors.Support
public import Nyll.NeukirchUchida.Horizontal.Support

/-! # Removing orders divisible by the exponent in a factorial ring -/

public section

namespace Nyll.NeukirchUchida.Divisors

open WithZero Filter Horizontal KummerMap

variable (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Multiply by a single power to cancel all divisible orders, including
the negative ones. Only finitely many prime elements enter the product. -/
theorem cancel_orders (n : ℕ) (x : Kˣ) :
    ∃ y : Kˣ, classOf n y = classOf n x ∧
      ∀ p : PrimeIndex R, (n : ℤ) ∣ log (place K p x) → place K p y = 1 := by
  classical
  let k (p : PrimeIndex R) := log (place K p x) / n
  let a (p : PrimeIndex R) := Units.mk0 (algebraMap R K p.val)
    (fun h ↦ p.property.1.ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h))
  have hfin := eventually_cofinite.mp (eventually_one R x.ne_zero)
  let s := hfin.toFinset
  let b := ∏ p ∈ s, (a p) ^ k p
  refine ⟨x * b ^ n, ?_, fun p hp ↦ ?_⟩
  · apply QuotientGroup.eq_iff_div_mem.mpr
    exact ⟨b, by change b ^ n = x * b ^ n / x; rw [mul_comm, mul_div_cancel_right]⟩
  have he : place K p b = exp (-1 : ℤ) ^ k p := by
    change place K p (Units.coeHom K b) = _
    unfold b
    rw [map_prod, map_prod, Finset.prod_eq_single p]
    · change place K p ((a p ^ k p : Kˣ) : K) = _
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀,
        show (a p : K) = algebraMap R K p.val from rfl, place_eq]
    · intro q _ hq
      change place K p ((a q ^ k q : Kˣ) : K) = _
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀,
        show (a q : K) = algebraMap R K q.val from rfl, place_ne hq.symm, one_zpow]
    intro h
    have hv : place K p x = 1 := by
      by_contra h'
      exact h (hfin.mem_toFinset.mpr h')
    have hk : k p = 0 := by unfold k; rw [hv, log_one, Int.zero_ediv]
    rw [hk, zpow_zero, map_one, map_one]
  have hn := (place K p).ne_zero_iff.mpr (x * b ^ n).ne_zero
  rw [← exp_log hn, Units.val_mul, Units.val_pow_eq_pow_val, map_mul,
    log_mul ((place K p).ne_zero_iff.mpr x.ne_zero)
      ((place K p).ne_zero_iff.mpr (pow_ne_zero _ b.ne_zero)), map_pow, he, log_pow,
    log_zpow, log_exp, nsmul_eq_mul, zsmul_eq_mul, mul_neg_one, mul_neg,
    show k p = log (place K p x) / n from rfl,
    Int.cast_id, Int.mul_ediv_cancel' hp, add_neg_cancel, exp_zero]

variable [CharZero K]

/-- Finite support modulo the exponent suffices in a unique factorization
domain whose units are algebraic constants. -/
theorem finiteRank_of_dvd {p : ∀ n : ℕ, n ≠ 0 → Classes n K}
    (hc : ∀ a : Rˣ, IsAlgebraic ℚ (algebraMap R K a))
    (h : ∀ᶠ q : PrimeIndex R in cofinite, ∀ n hn, ∀ y : Kˣ,
      p n hn = classOf n y → (n : ℤ) ∣ log (place K q y)) :
    FiniteRankReps p := by
  classical
  let good := {q : PrimeIndex R | ∀ n hn, ∀ y : Kˣ,
    p n hn = classOf n y → (n : ℤ) ∣ log (place K q y)}
  have hf : goodᶜ.Finite := eventually_cofinite.mp h
  refine finiteRankReps_of_support (s := place K '' good) (hf.image (place K)) ?_ ?_
  · intro x hx
    have h₁ (q : PrimeIndex R) : place K q x = 1 := by
      apply hx
      by_cases hq : q ∈ good
      · exact Or.inl ⟨q, hq, rfl⟩
      exact Or.inr ⟨q, hq, rfl⟩
    obtain ⟨a, ha⟩ := unit_of_places x.ne_zero h₁
    rw [← ha]
    exact hc a
  intro n hn
  obtain ⟨x, hx⟩ := classOf_surjective _ (p n hn)
  obtain ⟨y, hy, he⟩ := cancel_orders R n x
  refine ⟨y, hx.symm.trans hy.symm, orders_eq_zero.mpr ?_⟩
  rintro v ⟨q, hq, rfl⟩
  exact he q (hq n hn x hx.symm)

end Nyll.NeukirchUchida.Divisors
