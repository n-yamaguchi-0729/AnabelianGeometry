module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitChartDecompositionPrimeComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.FieldChartNativePeripheral
public import Nyll.EtaleFundamentalGroups.Inertia.PointedFieldChartRestriction

/-! # The actual cover decomposition through its specified arithmetic model -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open scoped RatFunc Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  RatFunc.algebraSMul placeBaseAmbientAlgebra
  placeBaseAmbientTower normalizationCommAlgGaloisAction

/-- The localized prime of the original cover computes the literal model
decomposition at the same cusp, with a geometric conjugator. -/
theorem rationalConfiguration_nativePrimeDecomposition_into_model
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    {X : Scheme} [IsIntegral X] (J : X ≅ (rationalConfigurationOpen s : Scheme))
    [Algebra k X.functionField] [Algebra (RatFunc k) X.functionField]
    [Algebra X.functionField Ω] [IsSepClosure X.functionField Ω]
    (C : RatFunc k ≃ₐ[k] X.functionField)
    (hC : ∀ z, C z = algebraMap (RatFunc k) X.functionField z)
    (hx : X.genericExtensionMorphism Ω ≫ J.hom = rationalConfigurationArithmeticBasePoint k κ s Ω)
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    let Rv := Place.congrRingEquiv C.toRingEquiv C.commutes V
    ∀ [IsScalarTower (RatFunc k) X.functionField Ω]
      (R : Ideal (normalizationCommAlgCat Rv.toValuationSubring Ω)),
      R.IsMaximal →
      let y := rationalConfigurationArithmeticBasePoint k κ s Ω
      let m := (pointedFundamentalGroupHom J.hom (X.genericExtensionMorphism Ω) y hx).toMonoidHom
      ∃ c : π₁ᵉᵗ(y),
        arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1) y c = 1 ∧
        ((MulAction.stabilizer Gal(Ω/X.functionField) R).map
          (absoluteGenericGaloisToFundamentalGroup X Ω)).map m =
          (rationalConfigurationChosenDecomposition k κ s Ω p).map
            (MulAut.conj c).toMonoidHom := by
  intro ambientF V Rv tower R hR y m
  let : IsSepClosure (RatFunc k) Ω := by
    let : IsAlgClosure (RatFunc k) Ω :=
      rationalConfigurationAmbient_isAlgClosure_arithmetic k κ s Ω
    infer_instance
  let j := rationalConfigurationArithmeticGenericPoint k s
  let x := ξ (RatFunc k) Ω ≫ j
  have hy : x = y := rationalConfiguration_arithmeticRatFuncChart_point k κ s Ω
  let t := (pointedFundamentalGroupHom (𝟙 (rationalConfigurationOpen s : Scheme)) x y
    ((Category.comp_id x).trans hy)).toMonoidHom
  let mF := t.comp (fieldSourceAbsoluteGaloisHom (RatFunc k) Ω j).toMonoidHom
  let mL := m.comp (absoluteGenericGaloisToFundamentalGroup X Ω)
  have hm : mF.comp (AlgEquiv.restrictScalarsHom (RatFunc k)) = mL :=
    fieldSourceAbsoluteGaloisHom_chart_to_native_through_pointed (RatFunc k) Ω J.hom j y hy hx
  obtain ⟨Q, hQ, _, hRQ⟩ := exists_fieldCoordinate_originalPrime_ambient C hC V R hR
  let : Q.IsMaximal := hQ
  obtain ⟨R', _, hR'Q, _, hD⟩ :=
    exists_fieldCoordinate_normalizationPrime_same_peripheral C hC V Q mF mL hm
  have hRR' : R' = R := NormalizationPrimeContractsAlongAmbient.unique hR'Q hRQ
  obtain ⟨c, hc, hchart⟩ := rationalConfiguration_chartDecomposition_geometric_conjugate
    k κ s Ω p hy Q hQ
  refine ⟨c, hc, ?_⟩
  let D := MulAction.stabilizer Gal(Ω/X.functionField) R
  let D₀ := MulAction.stabilizer Gal(Ω/RatFunc k) Q
  have hD' : D₀.map mF = D.map mL :=
    hD.trans (congrArg (fun q => (MulAction.stabilizer Gal(Ω/X.functionField) q).map mL) hRR')
  exact (Subgroup.map_map D m (absoluteGenericGaloisToFundamentalGroup X Ω)).trans
    (hD'.symm.trans ((Subgroup.map_map D₀ t
      (fieldSourceAbsoluteGaloisHom (RatFunc k) Ω j).toMonoidHom).symm.trans hchart))

end AnabelianGeometry.WeightFiltration
