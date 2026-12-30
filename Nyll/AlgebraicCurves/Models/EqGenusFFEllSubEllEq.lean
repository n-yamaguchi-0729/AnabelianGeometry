/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.EqGenusFFEllSubEllEq
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseDegEqOne

/-! # Riemann–Roch genus in the coordinates of a model -/

@[expose] public section

universe u v

namespace AlgebraicCurve.CurveModel

/-- Both finiteness assertions refer to the specified coordinate field. -/
theorem coordinateFieldProperties {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) : IsCurveOver K L ∧ Algebra.EssFiniteType K L := by
  let _ := M.functionFieldAlgebra
  have : AlgebraicGeometry.Smooth M.toBase :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth 1 M.toBase
  refine ⟨?_, (Algebra.EssFiniteType.iff_of_algEquiv M.ffAlgEquiv).mpr
    (essFiniteType_functionField M.toBase)⟩
  exact isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
    M.toBase M.ffEquiv M.ffEquiv_algebraMap

theorem eq_genusFF_of_forall_ell_sub_ell_eq
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type v} [Field L] [Algebra K L]
    (M : CurveModel K L) {Kc : Divisor K L} {g : ℕ}
    (hRR : ∀ D : Divisor K L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g) :
    g = genusFF K L := by
  obtain ⟨curve, finite⟩ := M.coordinateFieldProperties
  obtain ⟨v⟩ := M.nonempty_place
  have : Module.Finite K v.ResidueField := IsCurveOver.finite_residueField v
  exact AlgebraicCurve.eq_genusFF_of_forall_ell_sub_ell_eq
    (constantsAreBase_of_residueEquiv v v.residueConstants) hRR

end AlgebraicCurve.CurveModel
