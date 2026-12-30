/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardAction
public import Nyll.AlgebraicCurves.Divisors.Semilinear.RamificationIndexSmul
public import Nyll.AlgebraicCurves.Divisors.Semilinear.RestrictSmul

/-! # Constant extension as an equivariant square of fields -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

open scoped Pointwise

attribute [local instance]
  instMulSemiringActionSubtypeProdRingAutMemSubgroup
  instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor

variable {k E K L : Type*} [Field k] [Field E] [Field K] [Field L]
    [Algebra k K] [Algebra E L] [Algebra K L]
    {g : SemilinearAut k K} {h : SemilinearAut E L}

theorem intertwines_constants_inv
    (hc : ∀ x : K, h • algebraMap K L x = algebraMap K L (g • x)) (x : K) :
    h⁻¹ • algebraMap K L x = algebraMap K L (g⁻¹ • x) :=
  inverse_square (i := algebraMap K L) (j := algebraMap K L) (g := g) (h := h) hc x

theorem ord_constants_smul
    (hc : ∀ x : K, h • algebraMap K L x = algebraMap K L (g • x))
    (w : Place E L) (x : K) :
    (h • w).ord (algebraMap K L x) = w.ord (algebraMap K L (g⁻¹ • x)) :=
  order_square (i := algebraMap K L) (j := algebraMap K L) (g := g) (h := h) hc w x

variable [Algebra k E] [Algebra k L] [IsScalarTower k E L]

theorem ramificationIndex_constants_smul
    (hc : ∀ x : K, h • algebraMap K L x = algebraMap K L (g • x))
    (w : Place E L) :
    ((h • w).forgetConstants (K := k)).ramificationIndex K =
      (w.forgetConstants (K := k)).ramificationIndex K :=
  congrArg sInf (positiveOrders_square (i := algebraMap K L) (j := algebraMap K L)
    (g := g) (h := h) hc w)

variable [IsScalarTower k K L] [Algebra.IsIntegral K L]

theorem restrictConstants_smul
    (hc : ∀ x : K, h • algebraMap K L x = algebraMap K L (g • x))
    (w : Place E L) :
    Place.restrictConstants K (K := k) (h • w) =
      g • Place.restrictConstants K (K := k) w := by
  apply Place.toValuationSubring_injective
  rw [Place.restrictConstants_toValuationSubring, smul_toValuationSubring,
    smul_toValuationSubring, Place.restrictConstants_toValuationSubring]
  exact comap_square (i := algebraMap K L) (j := algebraMap K L) (g := g) (h := h) hc w

variable [HasPrincipalDivisors E L]

theorem pullbackConstants_smul
    (hc : ∀ x : K, h • algebraMap K L x = algebraMap K L (g • x))
    (D : Divisor k K) :
    Divisor.pullbackConstants E L (g • D) = h • Divisor.pullbackConstants E L D := by
  refine Finsupp.ext fun t => ?_
  obtain ⟨w, rfl⟩ := MulAction.surjective h t
  rw [divisor_smul_apply_smul, Divisor.pullbackConstants_apply, Divisor.pullbackConstants_apply,
    ramificationIndex_constants_smul hc, restrictConstants_smul hc, divisor_smul_apply_smul]

theorem baseChange_smul
    (hc : ∀ x : K, h • algebraMap K L x = algebraMap K L (g • x))
    (x : Pic k K) :
    Pic.baseChange k E K L (g • x) = h • Pic.baseChange k E K L x := by
  refine (H1Gm.mk_surjective x).elim fun D eq => ?_
  subst x
  exact congrArg H1Gm.mk (pullbackConstants_smul hc D)

end AlgebraicCurve.SemilinearAut
