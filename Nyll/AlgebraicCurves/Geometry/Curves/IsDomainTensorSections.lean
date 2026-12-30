/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections

/-! # Domain of the geometric fibre of an affine chart -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

theorem isDomain_tensorProduct_sections_of_geometricallyIntegral
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    [GeometricallyIntegral c] (U : C.Opens) (hU : IsAffineOpen U)
    (K : Type u) [Field K] [Algebra R K]
    (hne : let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
           Nontrivial (K ⊗[R] Γ(C, U))) :
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom c U
    IsDomain (K ⊗[R] Γ(C, U)) := by
  intro coeff
  let Y := pullback c (SmoothProperCurve.specMap R K)
  let V : Y.Opens := (pullback.fst c (SmoothProperCurve.specMap R K)) ⁻¹ᵁ U
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom (SmoothProperCurve.baseChange R c K) V
  obtain ⟨aff, e, -⟩ := Scheme.TwoAffineOpenCover.AffineBaseChange.tensorChart c K U hU
  have : Nontrivial (K ⊗[R] Γ(C, U)) := hne
  have : Nontrivial Γ(Y, V) := e.symm.toEquiv.nontrivial
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum Γ(Y, V)))
  have : Nonempty V := ⟨aff.isoSpec.inv x⟩
  have : IsIntegral Y := SmoothProperCurve.isIntegral_pullback_Spec_field
    (c := c) (SmoothProperCurve.specMap R K)
  have : IsDomain Γ(Y, V) := IsIntegral.component_integral V
  exact MulEquiv.isDomain Γ(Y, V) e.toRingEquiv.toMulEquiv

end AlgebraicGeometry
