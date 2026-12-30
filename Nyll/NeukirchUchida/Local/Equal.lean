/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.ArtinSchreier

/-! # Centralizing lifts over equal characteristic local fields -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory WithZero

variable {K : Type*} [Field K]

/-- A pole in the image of the Artin–Schreier operator of degree q has
order at least q. In particular the intersection over unbounded degrees
is contained in the valuation ring. -/
theorem bounded_of_additive_powers (v : Valuation K ℤᵐ⁰) {x : K}
    (h : ∀ d : ℕ, ∃ q : ℕ, d < q ∧ 1 < q ∧ ∃ w : K, w ^ q - w = x) : v x ≤ 1 := by
  by_contra! hx
  obtain ⟨q, hq, hq', w, hw⟩ := h (log (v x)).natAbs
  have hw' : 1 < v w := by
    by_contra! hle
    apply hx.not_ge
    rw [← hw]
    exact (v.map_sub _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hle)
  have hlog : (0 : ℤ) < log (v w) := by
    rw [← log_one, log_lt_log one_ne_zero (zero_lt_one.trans hw').ne']
    exact hw'
  have hd : (q : ℤ) ≤ log (v x) := by
    have ht : v w < v (w ^ q) := by rw [map_pow]; exact lt_self_pow₀ hw' hq'
    rw [← hw, v.map_sub_eq_of_lt_left ht, map_pow, log_pow, nsmul_eq_mul]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) hlog
  omega

/-- A field automorphism with bounded additive displacement on the whole
field is the identity. No pre-existing continuity assumption is used. -/
theorem eq_of_bounded (v : Valuation K ℤᵐ⁰) (hv : Function.Surjective v)
    (τ : K ≃+* K) (h : ∀ x : K, v (τ x - x) ≤ 1) (x : K) : τ x = x := by
  by_contra hne
  let b := max 1 (v (τ x))
  have hb : b ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  obtain ⟨z, hz⟩ := hv (exp (log b + 1))
  have hlarge : b < v z := by
    rw [hz, ← exp_log hb, log_exp, exp_lt_exp]
    exact lt_add_one _
  let t := z / (τ x - x)
  have hid : z = (τ (x * t) - x * t) - τ x * (τ t - t) := by
    calc
      z = (τ x - x) * t := (mul_div_cancel₀ z (sub_ne_zero.mpr hne)).symm
      _ = _ := by rw [map_mul, mul_sub, sub_mul]; abel
  apply hlarge.not_ge
  rw [hid]
  apply (v.map_sub _ _).trans
  refine max_le ((h _).trans (le_max_left _ _)) ?_
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (h t) zero_le).trans (by rw [mul_one]; exact le_max_right _ _)

variable {A : Type*} [Field A] [Algebra K A] [IsSepClosure K A]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (σ : A ≃+* A) (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))
    (τ : K ≃+* K) (he : ∀ x : K, σ (algebraMap K A x) = algebraMap K A (τ x))

include hσ he in
/-- The base action is trivial also in equal characteristic, including
characteristic two. Use arbitrarily large additive powers to bound its
displacement and then use multiplicativity. -/
theorem equal_fixes_base (p : ℕ) [hp : Fact p.Prime] [CharP K p] (x : K) : τ x = x := by
  apply eq_of_bounded _ (localIntegerValuation_surjective K) τ _ x
  intro y
  apply bounded_of_additive_powers
  intro d
  have hq : d + 1 < p ^ (d + 1) := Nat.lt_pow_self hp.out.one_lt
  exact ⟨p ^ (d + 1), by omega, by omega, displacement_image σ hσ τ he y (Nat.succ_pos d)⟩

end Nyll.NeukirchUchida.Local
