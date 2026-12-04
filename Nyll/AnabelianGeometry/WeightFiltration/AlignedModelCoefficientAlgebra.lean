module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.RationalModels.RationalModelOriginalPoint

/-! # The split model uses the original aligned coefficient embedding -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits
open AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra

/-- At an aligned model point, the canonical constant algebra of the split
function-field chart is the given coefficient embedding into the same ambient field. -/
theorem alignedModel_constantAmbientAlgebra_eq
    (E κ Ω : Type) [Field E] [Field κ] [Field Ω] [Algebra E κ] [Infinite E]
    (s : Finset (Projectivization E (E × E)))
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω]
    [A : Algebra κ Ω]
    (h : (originalFieldGeometricScheme E κ s).genericExtensionMorphism Ω ≫
      pullback.fst (specMap E κ) ((rationalConfigurationOpen s).ι ≫ π E 1) = ξ κ Ω) :
    rationalConfigurationConstantAmbientAlgebra E κ s Ω = A := by
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra E κ s Ω
  let : IsScalarTower κ (RatFunc κ) Ω := rationalConfiguration_fixedConstant_scalarTower E κ s Ω h
  apply Algebra.algebra_ext
  intro z
  change algebraMap (RatFunc κ) Ω (algebraMap κ (RatFunc κ) z) = algebraMap κ Ω z
  exact (IsScalarTower.algebraMap_apply κ (RatFunc κ) Ω z).symm

end AnabelianGeometry.WeightFiltration
