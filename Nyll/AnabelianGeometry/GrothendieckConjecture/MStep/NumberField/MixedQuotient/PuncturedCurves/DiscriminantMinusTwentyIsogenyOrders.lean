/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.DiscriminantMinusTwentyEllipticMaps

/-! # Orders of the horizontal isogeny coordinates at infinity -/

@[expose] public section

noncomputable section

open AlgebraicCurve

namespace AnabelianGeometry.PuncturedElliptic

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem ord_add_integral_of_ord_neg (w : Place K F) {x z : F}
    (hx : w.ord x < 0) (hz : z ∈ w.toValuationSubring) :
    w.ord (x + z) = w.ord x := by
  have hx₀ : x ≠ 0 := by
    rintro rfl
    rw [w.ord_zero] at hx
    exact (lt_irrefl _ hx)
  by_cases hz₀ : z = 0
  · rw [hz₀, add_zero]
  exact w.ord_add_eq_of_lt hx₀ hz₀ (hx.trans_le (w.ord_nonneg_of_mem hz))

/-- The degree-two horizontal formula has the same pole order at infinity as
the source coordinate. -/
theorem ord_discriminantMinusTwentyTwoX_of_ord_neg (w : Place K F)
    (b : K) {x : F} (hx : w.ord x < 0) :
    w.ord (discriminantMinusTwentyTwoX (algebraMap K F b) x) = w.ord x := by
  let f := algebraMap K F
  have hx₀ : x ≠ 0 := by
    rintro rfl
    rw [w.ord_zero] at hx
    exact (lt_irrefl _ hx)
  have hInv : x⁻¹ ∈ w.toValuationSubring := by
    apply w.mem_toValuationSubring_of_ord_nonneg
    rw [w.ord_inv]
    exact (neg_pos.mpr hx).le
  have heq : discriminantMinusTwentyTwoX (f b) x =
      x + (f (discriminantMinusTwentyCoeff b) + f b * x⁻¹) := by
    have hC : f (discriminantMinusTwentyCoeff b) = discriminantMinusTwentyCoeff (f b) := by
      simp only [discriminantMinusTwentyCoeff, map_div₀, map_sub, map_mul, map_pow, map_ofNat]
    rw [hC]
    unfold discriminantMinusTwentyTwoX
    field_simp [hx₀]
    ring
  rw [heq]
  exact ord_add_integral_of_ord_neg w hx
    (add_mem (w.algebraMap_mem' _) (mul_mem (w.algebraMap_mem' _) hInv))

variable [CharZero K]

/-- The degree-three horizontal formula has the same pole order at infinity as
the source coordinate. -/
theorem ord_discriminantMinusTwentyThreeX_of_ord_neg (w : Place K F)
    {b : K} (hb : b ^ 4 - 20 * b ^ 3 + 182 * b ^ 2 - 180 * b + 81 = 0)
    {x : F} (hx : w.ord x < 0) :
    w.ord (discriminantMinusTwentyThreeX (algebraMap K F b) x) = w.ord x := by
  let f := algebraMap K F
  let s := discriminantMinusTwentyScale b
  let r := discriminantMinusTwentyShift b
  let t := discriminantMinusTwentyQuotientT b
  let u := discriminantMinusTwentyQuotientU b
  have hx₁ : x ≠ 1 := by
    rintro rfl
    rw [w.ord_one] at hx
    exact (lt_irrefl _ hx)
  have hOrd : w.ord (x - 1) = w.ord x := by
    rw [sub_eq_add_neg]
    exact ord_add_integral_of_ord_neg w hx (neg_mem (one_mem _))
  have hInv : (x - 1)⁻¹ ∈ w.toValuationSubring := by
    apply w.mem_toValuationSubring_of_ord_nonneg
    rw [w.ord_inv, hOrd]
    exact (neg_pos.mpr hx).le
  let q := f t * (x - 1)⁻¹ + f u * ((x - 1)⁻¹) ^ 2
  have hQ : w.ord (x + q) = w.ord x := by
    exact ord_add_integral_of_ord_neg w hx (add_mem (mul_mem (w.algebraMap_mem' _) hInv)
      (mul_mem (w.algebraMap_mem' _) (pow_mem hInv 2)))
  have heq : discriminantMinusTwentyThreeX (f b) x = s • (x + q) + f r := by
    have hS : f s = discriminantMinusTwentyScale (f b) := by
      simp only [s, discriminantMinusTwentyScale, map_div₀, map_neg, map_sub, map_add, map_mul,
        map_pow, map_ofNat]
    have hR : f r = discriminantMinusTwentyShift (f b) := by
      simp only [r, discriminantMinusTwentyShift, discriminantMinusTwentyScale,
        discriminantMinusTwentyCoeff, map_div₀, map_neg, map_sub, map_add, map_mul, map_pow,
        map_ofNat]
    have hT : f t = discriminantMinusTwentyQuotientT (f b) := by
      simp only [t, discriminantMinusTwentyQuotientT, map_mul, map_sub, map_one, map_ofNat]
    have hU : f u = discriminantMinusTwentyQuotientU (f b) := by
      simp only [u, discriminantMinusTwentyQuotientU, map_pow, map_sub, map_one]
    rw [discriminantMinusTwentyThreeX, Algebra.smul_def, hS, hR]
    dsimp only [q]
    rw [hT, hU]
    unfold discriminantMinusTwentyQuotientX
    field_simp [sub_ne_zero.mpr hx₁]
    ring
  have hs : w.ord (s • (x + q)) = w.ord x :=
    (w.ord_smul_of_ne_zero (discriminantMinusTwentyScale_ne_zero hb) _).trans hQ
  have hsNeg : w.ord (s • (x + q)) < 0 := hs.symm ▸ hx
  rw [heq, ord_add_integral_of_ord_neg w hsNeg (w.algebraMap_mem' _), hs]

end AnabelianGeometry.PuncturedElliptic
