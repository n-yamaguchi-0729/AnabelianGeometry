/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
import Nyll.AlgebraicCurves.Differentials.Regular.Polar
import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd

/-! # Logarithmic residues from the unit decomposition

The unit contributes zero. The remaining integer power of the uniformizer
contributes its exponent in the residue field.
-/

@[expose] public section

open AlgebraicCurve KaehlerDifferential

namespace AlgebraicCurves.Places.Proofs.LocalResidueSimplePole
namespace AlgebraicCurve.T1ResInv

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem differentialCoeff_add'' [v.DCoordGenerates] [Nontrivial Ω[F⁄K]] (ω₁ ω₂ : Ω[F⁄K]) :
    v.differentialCoeff (ω₁ + ω₂) = v.differentialCoeff ω₁ + v.differentialCoeff ω₂ := by
  exact v.differentialCoeff_add ω₁ ω₂

theorem res_uniformizer_inv (R : v.CanonicalLocalResidueDataK) : R.res v.uniformizer⁻¹ = 1 := by
  have inverse := mul_inv_cancel₀ v.uniformizer_ne_zero
  have mem : v.uniformizer * v.uniformizer⁻¹ ∈ v.toValuationSubring :=
    inverse.symm ▸ one_mem v.toValuationSubring
  exact (R.res_simplePole _ mem).trans
    ((congrArg (IsLocalRing.residue v.toValuationSubring)
      (show (⟨_, mem⟩ : v.toValuationSubring) = 1 from Subtype.ext inverse)).trans (map_one _))

end AlgebraicCurve.T1ResInv
end AlgebraicCurves.Places.Proofs.LocalResidueSimplePole

namespace AlgebraicCurve.Place.CanonicalLocalResidueDataK

open AlgebraicCurves.Places.Proofs.LocalResidueSimplePole.AlgebraicCurve.T1ResInv
open AlgebraicCurves.Places.Proofs
open Place_mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord.AlgebraicCurve.Place

theorem res_differentialCoeff_D_mul_inv_eq_intCast_ord
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (D K F h) ∈ v.toValuationSubring)
    (R : v.CanonicalLocalResidueDataK) {f : F} (hf : f ≠ 0) :
    R.res (v.differentialCoeff (D K F f) * f⁻¹) = (v.ord f : v.ResidueField) := by
  let δ := v.parameterEquiv.symm.toLinearMap.compDer (D K F)
  have normalized : δ v.uniformizer = 1 := v.differentialCoeff_dCoord
  obtain ⟨u, factor⟩ := v.exists_unit_mul_zpow hf v.irreducible_mk_uniformizer
  let a := ((u : v.toValuationSubring) : F)
  have nz : a ≠ 0 := fun eq => u.ne_zero (Subtype.ext eq)
  have invMem : a⁻¹ ∈ v.toValuationSubring := by
    rewrite [v.integral_iff_order, v.ord_inv, show v.ord a = 0 from v.ord_coe_unit u, neg_zero]
    exact le_rfl
  have zero : R.res (δ a / a) = 0 := by
    rw [div_eq_mul_inv]
    exact R.res_of_mem _ (mul_mem (hint a (u : v.toValuationSubring).property) invMem)
  have log := mul_derivation_mul_div_mul δ 1 nz (zpow_ne_zero (v.ord f) v.uniformizer_ne_zero)
  change f = a * v.uniformizer ^ v.ord f at factor
  rw [← factor, mul_derivation_zpow_div_zpow δ 1 v.uniformizer_ne_zero, normalized,
    one_mul, one_mul, one_mul, one_div, ← zsmul_eq_mul] at log
  change R.res (δ f * f⁻¹) = _
  rw [← div_eq_mul_inv, log, map_add, zero, zero_add, map_zsmul, res_uniformizer_inv v R,
    zsmul_eq_mul, mul_one]

theorem res_differentialCoeff_D_mul_inv_eq_one
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : AlgebraicCurve.Place K F) [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    (hint : ∀ h : F, h ∈ v.toValuationSubring →
      v.differentialCoeff (KaehlerDifferential.D K F h) ∈ v.toValuationSubring)
    (R : v.CanonicalLocalResidueDataK) {t : F} (ht : v.ord t = 1) :
    R.res (v.differentialCoeff (KaehlerDifferential.D K F t) * t⁻¹) = 1 := by
  have nz : t ≠ 0 := fun h => zero_ne_one (v.ord_zero.symm.trans
    ((congrArg v.ord h).symm.trans ht))
  rw [res_differentialCoeff_D_mul_inv_eq_intCast_ord v hint R nz, ht, Int.cast_one]

end AlgebraicCurve.Place.CanonicalLocalResidueDataK
