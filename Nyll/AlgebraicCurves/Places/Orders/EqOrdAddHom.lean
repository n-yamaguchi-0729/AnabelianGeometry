/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR

/-!
# Place eq ord of add Hom of nonneg iff
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_eq_ord_of_addHom_of_nonneg_iff

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.eq_ord_of_addHom_of_nonneg_iff {K F : Type*} [Field K] [Field
  F] [Algebra K F] (w : Place K F) (φ : F → ℤ)
    (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → φ (x * y) = φ x + φ y)
    (hone : ∃ t, t ≠ 0 ∧ φ t = 1)
    (hiff : ∀ x, x ≠ 0 → (0 ≤ φ x ↔ x ∈ w.toValuationSubring))
    {x : F} (hx : x ≠ 0) : φ x = w.ord x := by
  have at_one : φ 1 = 0 := by
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  have inverse (a : F) (ha : a ≠ 0) : φ a⁻¹ = -φ a := by
    have h := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, at_one] at h
    omega
  -- The common valuation ring determines the full ordering of nonzero elements.
  have compare (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
      φ a ≤ φ b ↔ w.ord a ≤ w.ord b := by
    have h := (hiff _ (mul_ne_zero hb (inv_ne_zero ha))).trans
      (w.mem_iff_ord_nonneg (mul_ne_zero hb (inv_ne_zero ha)))
    rw [hmul _ _ hb (inv_ne_zero ha), inverse a ha,
      w.ord_mul hb (inv_ne_zero ha), w.ord_inv] at h
    omega
  obtain ⟨π, hπ⟩ := w.exists_ord_eq_one
  have nz : π ≠ 0 := by
    intro eq
    rw [eq, w.ord_zero] at hπ
    omega
  have unit_step : φ π = 1 := by
    obtain ⟨t, ht, ht'⟩ := hone
    have a := compare π 1 nz one_ne_zero
    have b := compare t 1 ht one_ne_zero
    have c := compare π t nz ht
    rw [w.ord_one, at_one] at a b
    omega
  have powers (n : ℕ) : φ (π ^ n) = (n : ℤ) := by
    induction n with
    | zero => rw [pow_zero, at_one, Nat.cast_zero]
    | succ n ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero n nz) nz, ih, unit_step, Nat.cast_succ]
  have nonneg (y : F) (hy : y ≠ 0) (h : 0 ≤ w.ord y) : φ y = w.ord y := by
    let n := (w.ord y).toNat
    have same : w.ord (π ^ n) = w.ord y := by
      rw [← zpow_natCast, w.ord_zpow, hπ, mul_one]
      exact Int.toNat_of_nonneg h
    have eq : φ y = φ (π ^ n) := le_antisymm
      ((compare _ _ hy (pow_ne_zero n nz)).mpr same.ge)
      ((compare _ _ (pow_ne_zero n nz) hy).mpr same.le)
    exact eq.trans ((powers n).trans (Int.toNat_of_nonneg h))
  rcases le_total 0 (w.ord x) with h | h
  · exact nonneg x hx h
  · have hi := nonneg x⁻¹ (inv_ne_zero hx) (by rw [w.ord_inv]; exact neg_nonneg.mpr h)
    rw [inverse x hx, w.ord_inv] at hi
    exact neg_inj.mp hi

end AlgebraicCurves.Places.Proofs.Place_eq_ord_of_addHom_of_nonneg_iff
end ProofImplementation
