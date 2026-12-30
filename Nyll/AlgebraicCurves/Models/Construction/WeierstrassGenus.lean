/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.QuadraticCubicGenus
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassCompactificationFunctionField
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassQuadraticSplitting

/-! # Genus of the smooth proper Weierstrass model -/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry CategoryTheory Polynomial

namespace WeierstrassCurve

universe u

variable {k : Type u} [Field k] [CharZero k] (W : WeierstrassCurve k) [W.IsElliptic]

/-- The original fraction field of the smooth Weierstrass chart has genus one
over an algebraically closed field. -/
theorem genusFF_affineFunctionField_eq_one [IsAlgClosed k] (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    genusFF k W.toAffine.FunctionField = 1 := by
  classical
  let F := W.toAffine.FunctionField
  let _ : Algebra (RatFunc k) F := W.toAffine.rationalFunctionFieldAlgebra
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun a =>
    (Affine.rationalFunctionFieldMap_coefficients W.toAffine a).symm
  have hfin : Module.finrank (RatFunc k) F = 2 := W.affineFunctionField_finrank_ratFunc
  let _ : FiniteDimensional (RatFunc k) F := Module.finite_of_finrank_pos (by rw [hfin]; decide)
  let f := W.affineBranchCubic.toPoly
  let _ : IsSplittingField (RatFunc k) F (X ^ 2 - C (algebraMap k[X] (RatFunc k) f)) :=
    W.isSplittingField_affineBranchCubic_quadratic h₁ h₃
  have hdeg : f.natDegree = 3 := Cubic.natDegree_of_a_ne_zero one_ne_zero
  exact genusFF_eq_one_of_isSplittingField_quadratic_cubic hdeg
    (W.separable_affineBranchCubic h₁ h₃) hfin

/-- Any smooth proper geometrically integral compactification of the actual
affine Weierstrass scheme has geometric genus one. -/
theorem geometricGenus_compactification_eq_one
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {C : Scheme.{u}} [AlgebraicGeometry.IsIntegral C]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : W.affineScheme ⟶ C) [IsOpenImmersion j] (hj : j ≫ c = W.affineSchemeToBase) :
    SmoothProperCurve.geometricGenus k c = 1 := by
  let K := AlgebraicClosure k
  let W' := W.map (algebraMap k K)
  have h₁' : W'.a₁ = 0 := by simp only [W', map_a₁, h₁, map_zero]
  have h₃' : W'.a₃ = 0 := by simp only [W', map_a₃, h₃, map_zero]
  exact (W.geometricGenus_eq_genusFF_of_affineScheme_openImmersion (K := K) c j hj).trans
    (W'.genusFF_affineFunctionField_eq_one h₁' h₃')

end WeierstrassCurve
