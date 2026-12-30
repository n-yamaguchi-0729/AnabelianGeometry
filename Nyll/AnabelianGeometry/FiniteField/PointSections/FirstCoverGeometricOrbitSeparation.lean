/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.PositiveGenusFirstCoverOrbits
public import Nyll.AnabelianGeometry.FiniteField.PointSections.GenusZeroFirstCoverOrbits

/-!
# Geometric orbit separation for the original hyperbolic curve

The actual Lang-cover argument in positive genus and the actual finite
constant-field rational model in genus zero exhaust the hyperbolic cases.
The boundary count is that of the original geometric points. No split model,
rationality assumption or geometric-displacement premise occurs here.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

/-- Equal stabilizers of closed points of the actual first cover of a
hyperbolic curve determine the same original geometric normalization orbit.
Both points may lie on the boundary and may have arbitrary residue degree. -/
theorem firstCoverGeometricNormalizationOrbit_eq_of_stabilizer_eq
    (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
    [Algebra k κ] [IsAlgClosed κ] [IsSepClosed κ] [IsSepClosure k κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
    [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U] [CompactSpace U]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : U ⟶ C) [IsOpenImmersion j]
    [GeometricallyConnected (j ≫ c)]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c j) : ℤ))
    (z z' : (U.genericExtensionMorphism Ω ≫ j).normalization)
    (hz : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z})
    (hz' : IsClosed {(U.genericExtensionMorphism Ω ≫ j).fromNormalization z'})
    (hD :
      let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
      MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z) =
        MulAction.stabilizer (ArithmeticFirstQuotient π.toMonoidHom.ker)
          (firstCoverNormalizationPointMk j Ω π z')) :
    let π := arithmeticFundamentalGroupHom k κ (j ≫ c) (U.genericExtensionMorphism Ω)
    firstCoverGeometricNormalizationOrbit j Ω π (firstCoverNormalizationPointMk j Ω π z) =
      firstCoverGeometricNormalizationOrbit j Ω π (firstCoverNormalizationPointMk j Ω π z') := by
  by_cases hg : SmoothProperCurve.geometricGenus k c = 0
  · have hboundary : 2 < Nat.card (GeometricBoundaryPoint k κ c j) := by
      rw [hg, Nat.cast_zero, mul_zero, zero_sub] at hhyperbolic
      omega
    exact firstCoverGeometricNormalizationOrbit_eq_of_stabilizer_eq_of_genus_zero
      k κ Ω c j hg hboundary z z' hz hz' hD
  · exact firstCoverGeometricNormalizationOrbit_eq_of_stabilizer_eq_of_genus_pos
      k κ Ω c j (Nat.pos_of_ne_zero hg) z z' hz hz' hD

end AnabelianGeometry.FiniteField
