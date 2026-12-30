/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilDivisorTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilRatios

/-!
# The induced scalar map on a marked pencil

A zero, a pole and a value one normalize coordinates on a pair of
corresponding pencils. The multiplicative kernel determines every
finite value, including at a ramified place.
-/

public section

namespace AlgebraicCurve

open Divisor

variable {K F G : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]

private theorem ne_scalar_of_pole {q : Place K F} {x : F} (h : q.ord x < 0) (a : K) :
    x ≠ algebraMap K F a := by
  rintro rfl
  rw [q.ord_algebraMap] at h
  exact lt_irrefl _ h

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K G]

/-- All finite values on a normalized pencil are carried by the same
multiplicative map on the base field. -/
theorem Modulus.MatchesNormalizedValues.pencil
    {e : Place K F ≃ Place K G} {p q : Place K F} {ρ : K ≃* K}
    (h : Modulus.MatchesNormalizedValues e p q ρ)
    (hpr : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    {D : Divisor K F} (hD : 0 ≤ D)
    (hℓ : ∀ w, ell (Finsupp.domCongr e D - Finsupp.single w 1) = 1)
    {x : F} {y : G} (hx : x ∈ LSpace D) (hy : y ∈ LSpace (Finsupp.domCongr e D))
    (hx₀ : p.HasValue x 0) (hy₀ : (e p).HasValue y 0)
    (hxq : q.ord x < 0) (hyq : (e q).ord y < 0)
    {r : Place K F} (hx₁ : r.HasValue x 1) (hy₁ : (e r).HasValue y 1)
    (v : Place K F) (a : K) (ha : v.HasValue x a) : (e v).HasValue y (ρ a) := by
  have hx' := ne_scalar_of_pole hxq
  have hy' := ne_scalar_of_pole hyq
  have ho := ord_sub_value_of_complete_pencil e hpr hD hℓ hx hy
    (hx' _) (hy' _) hx₀ hy₀ v
  rw [map_zero, map_zero, sub_zero, sub_zero] at ho
  let b := (e v).evalAt y
  have hr := (e v).isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _)
  have hb : (e v).HasValue y b := (e v).hasValue_evalAt_of_ord_nonneg hr y
    (hy₁.ne_zero one_ne_zero) (ho.symm ▸ v.ord_nonneg_of_mem ha.mem)
  by_cases h₀ : a = 0
  · rw [h₀, map_zero]
    have ht := ((v.hasValue_iff_mem_and_eq_or_ord_sub_pos x a).mp ha).2.resolve_left (hx' _)
    rw [h₀, map_zero, sub_zero] at ht
    rw [Place.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, Place.vanishesAt_iff, ho]
    exact Or.inr ht
  have hb₀ : b ≠ 0 := by
    intro he
    have ht := (((e v).hasValue_iff_mem_and_eq_or_ord_sub_pos y b).mp hb).2.resolve_left (hy' _)
    rw [he, map_zero, sub_zero, ho, ha.ord_eq_zero h₀] at ht
    exact lt_irrefl _ ht
  unfold Modulus.MatchesNormalizedValues at h
  have he := h _ _ a b h₀ hb₀ (Place.hasValue_ratio_at_zero hx₀ a)
    (Place.hasValue_ratio_at_pole hxq a) (Place.hasValue_ratio_at_zero hy₀ b)
    (Place.hasValue_ratio_at_pole hyq b) (fun w => by
      rw [div_eq_mul_inv, div_eq_mul_inv, Place.ord_mul _ (sub_ne_zero.mpr (hy' _))
        (inv_ne_zero (sub_ne_zero.mpr (hy' _))),
        Place.ord_mul _ (sub_ne_zero.mpr (hx' _)) (inv_ne_zero (sub_ne_zero.mpr (hx' _))),
        Place.ord_inv, Place.ord_inv,
        ord_sub_value_of_complete_pencil e hpr hD hℓ hx hy (hx' _) (hy' _) ha hb w,
        ord_sub_value_of_complete_pencil e hpr hD hℓ hx hy (hx' _) (hy' _) hx₁ hy₁ w])
  rw [he]
  exact hb

end AlgebraicCurve
