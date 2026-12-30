/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.WeilPairing.Divisorial
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic

/-! # Moving a representative by a prescribed principal divisor -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

/-- Evaluate a nonzero scalar via the degree character on rational divisors. -/
theorem Divisor.evalFun_constants (D : Divisor K F) (split : ∀ v ∈ D.support, v.IsRational)
    {c : K} (hc : c ≠ 0) : Divisor.evalFun (algebraMap K F c) D = c ^ Divisor.degree D := by
  let χ : Multiplicative ℤ →* K :=
    { toFun := fun a => c ^ a.toAdd
      map_one' := zpow_zero c
      map_mul' := fun a b => by
        change c ^ (a.toAdd + b.toAdd) = c ^ a.toAdd * c ^ b.toAdd
        rw [zpow_add₀ hc] }
  change Divisor.evalFun _ D = χ (Multiplicative.ofAdd (Divisor.degree D))
  rw [Divisor.evalFun_def, Divisor.degree_eq_sum, ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [Place.evalAt_algebraMap, Place.deg_eq_one_of_isRational (split v hv), Nat.cast_one, mul_one] ;
    rfl

namespace WeilDatum

/-- Move the left representative by a principal divisor while preserving disjointness. -/
def shift (d : WeilDatum K F n) (D : Divisor K F) (g : F) (hg : g ≠ 0)
    (ord : ∀ v : Place K F, (D - d.D₁) v = v.ord g)
    (split : ∀ v ∈ D.support, v.IsRational)
    (avoid : Disjoint D.support d.D₂.support) : WeilDatum K F n where
  left := {
    divisor := D
    witness := Units.mk0 (d.f₁ * g ^ n) (mul_ne_zero d.f₁_ne_zero (pow_ne_zero n hg))
    orders := fun v => by
      change v.ord (d.f₁ * g ^ n) = _
      rw [v.ord_mul d.f₁_ne_zero (pow_ne_zero n hg), ← zpow_natCast g n, v.ord_zpow,
        d.ord_f₁, ← ord, ← mul_add, sub_apply, add_comm (d.D₁ v), sub_add_cancel]
    split := split }
  right := d.right
  apart := avoid

theorem shift_pairing (d : WeilDatum K F n) (recip : WeilReciprocity K F)
    (D : Divisor K F) (g : F) (hg : g ≠ 0)
    (ord : ∀ v : Place K F, (D - d.D₁) v = v.ord g)
    (split : ∀ v ∈ D.support, v.IsRational) (avoid : Disjoint D.support d.D₂.support) :
    (d.shift D g hg ord split avoid).pairing = d.pairing :=
  d.pairing_eq_of_addPrincipalLeft recip _ hg ord
    ((add_comm d.D₁ (D - d.D₁)).trans (sub_add_cancel D d.D₁)).symm
    rfl (congrArg (d.f₁ * ·) (zpow_natCast g n).symm) rfl

end WeilDatum

end AlgebraicCurve

end
