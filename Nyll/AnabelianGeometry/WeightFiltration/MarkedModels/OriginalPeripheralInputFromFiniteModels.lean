module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalModelMarkedPeripheralCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalRationalModelInertiaCorrespondence
public import Nyll.AnabelianGeometry.WeightFiltration.SquareCovers.BaseChange.NamedSquareLiteralBaseTransport

/-! # Finite rational models provide the original marked inertia match -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc markedCuspSourceCurve
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- The original composite chart and the split chart give the same algebra
on the unchanged ambient field. -/
theorem originalRationalModel_chartAmbientAlgebra_eq
    (E κ : Type) [Field E] [Infinite E] [Field κ] [IsAlgClosed κ] [Algebra E κ]
    (s : Finset (Projectivization E (E × E)))
    {Y : Scheme} [IsIntegral Y] (B : Y ≅ originalFieldGeometricScheme E κ s)
    (Ω : Type) [Field Ω] [Algebra (originalFieldGeometricScheme E κ s).functionField Ω] :
    let M := projectiveLineRatFuncModel κ
    let jV : originalFieldGeometricScheme E κ s ⟶ M.C :=
      rationalConfigurationBaseChangeChart E κ s
    let j := B.hom ≫ jV
    let : IsOpenImmersion jV := rationalConfigurationBaseChangeChart_isOpenImmersion E κ s
    let : IsOpenImmersion j := by
      change IsOpenImmersion (B.hom ≫ jV)
      infer_instance
    let : Algebra Y.functionField Ω := namedBaseTransportAmbientAlgebra B.symm Ω
    let eL := M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion
    ((algebraMap Y.functionField Ω).comp eL.toRingHom).toAlgebra =
      rationalConfigurationGeometricAmbientAlgebra E κ s Ω := by
  intro M jV j hjV hj aY eL
  let V := originalFieldGeometricScheme E κ s
  let : Algebra (RatFunc κ) V.functionField := rationalConfigurationGeometricFieldAlgebra E κ s
  let : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra E κ s Ω
  let : IsScalarTower (RatFunc κ) V.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (RatFunc κ) Y.functionField := eL.toRingHom.toAlgebra
  let : IsScalarTower (RatFunc κ) Y.functionField Ω :=
    sameModelIso_chart_scalarTower (Ω := Ω) M B jV
      (rationalConfigurationBaseChangeChart_denseRange E κ s)
      (rationalConfigurationGeometricFunctionFieldEquiv_hfield E κ s)
  apply Algebra.algebra_ext
  intro z
  exact (IsScalarTower.algebraMap_apply (RatFunc κ) Y.functionField Ω z).symm

/-- Marked geometric naturality for two finite rational models supplies
the exact subgroup matching used by the original peripheral correspondence.
The two families of maximal normalization primes are arbitrary. -/
theorem originalModel_markedPeripheralInput_of_finiteModels
    (k E κ : Type) [Field k] [CharZero k] [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [Algebra E κ]
    [IsAlgClosure k κ] [IsAlgClosure E κ]
    {C₁ C₂ X₁ X₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral X₁] [IsIntegral X₂]
    [CompactSpace X₁] [QuasiSeparatedSpace X₁] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (i₁ : X₁ ⟶ C₁) (i₂ : X₂ ⟶ C₂) [IsOpenImmersion i₁] [IsOpenImmersion i₂]
    [GeometricallyConnected (i₁ ≫ c₁)] [GeometricallyConnected (i₂ ≫ c₂)]
    [IsIntegral (pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsIntegral (pullback (specMap k κ) (i₂ ≫ c₂))]
    [IsNormalIntegral (pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsNormalIntegral (pullback (specMap k κ) (i₂ ≫ c₂))]
    [IsLocallyNoetherian (pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsLocallyNoetherian (pullback (specMap k κ) (i₂ ≫ c₂))]
    [CompactSpace ↑(pullback (specMap k κ) (i₁ ≫ c₁))]
    [CompactSpace ↑(pullback (specMap k κ) (i₂ ≫ c₂))]
    (eC₁ : (projectiveLineRatFuncModel κ).C ≅ pullback c₁ (specMap k κ))
    (eC₂ : (projectiveLineRatFuncModel κ).C ≅ pullback c₂ (specMap k κ))
    (heC₁ : eC₁.hom ≫ pullback.snd c₁ (specMap k κ) = (projectiveLineRatFuncModel κ).toBase)
    (heC₂ : eC₂.hom ≫ pullback.snd c₂ (specMap k κ) = (projectiveLineRatFuncModel κ).toBase)
    (s₁ s₂ : Finset (Projectivization E (E × E))) (hs₁ : 3 ≤ s₁.card) (hs₂ : 3 ≤ s₂.card)
    (B₁ : pullback (specMap k κ) (i₁ ≫ c₁) ≅ originalFieldGeometricScheme E κ s₁)
    (B₂ : pullback (specMap k κ) (i₂ ≫ c₂) ≅ originalFieldGeometricScheme E κ s₂)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra (originalFieldGeometricScheme E κ s₁).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme E κ s₂).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme E κ s₁).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme E κ s₂).functionField Ω₂]
    [Algebra κ Ω₁] [Algebra k Ω₁] [IsScalarTower k κ Ω₁]
    [Algebra κ Ω₂] [Algebra k Ω₂] [IsScalarTower k κ Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (H : Subgroup Gal(κ/k)) (i : Gal(κ/E) →* Gal(κ/k)) (hi : Function.Injective i) :
    let M := projectiveLineRatFuncModel κ
    let f₁ := i₁ ≫ c₁
    let f₂ := i₂ ≫ c₂
    let U₁ := pullback (specMap k κ) f₁
    let U₂ := pullback (specMap k κ) f₂
    let V₁ := originalFieldGeometricScheme E κ s₁
    let V₂ := originalFieldGeometricScheme E κ s₂
    let jV₁ : V₁ ⟶ M.C := rationalConfigurationBaseChangeChart E κ s₁
    let jV₂ : V₂ ⟶ M.C := rationalConfigurationBaseChangeChart E κ s₂
    let : IsOpenImmersion jV₁ := rationalConfigurationBaseChangeChart_isOpenImmersion E κ s₁
    let : IsOpenImmersion jV₂ := rationalConfigurationBaseChangeChart_isOpenImmersion E κ s₂
    let j₁ := B₁.hom ≫ jV₁
    let j₂ := B₂.hom ≫ jV₂
    let : IsOpenImmersion j₁ := by
      change IsOpenImmersion (B₁.hom ≫ jV₁)
      infer_instance
    let : IsOpenImmersion j₂ := by
      change IsOpenImmersion (B₂.hom ≫ jV₂)
      infer_instance
    let : Algebra U₁.functionField Ω₁ := namedBaseTransportAmbientAlgebra B₁.symm Ω₁
    let : Algebra U₂.functionField Ω₂ := namedBaseTransportAmbientAlgebra B₂.symm Ω₂
    let : IsAlgClosure U₁.functionField Ω₁ := namedBaseTransport_isAlgClosure B₁.symm Ω₁
    let : IsAlgClosure U₂.functionField Ω₂ := namedBaseTransport_isAlgClosure B₂.symm Ω₂
    let eL₁ := M.ffEquiv.trans j₁.functionFieldRingEquivOfIsOpenImmersion
    let eL₂ := M.ffEquiv.trans j₂.functionFieldRingEquivOfIsOpenImmersion
    let CΩ₁ : Algebra (RatFunc κ) Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp eL₁.toRingHom).toAlgebra
    let CΩ₂ : Algebra (RatFunc κ) Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp eL₂.toRingHom).toAlgebra
    let : Algebra (RatFunc κ) Ω₁ := CΩ₁
    let : Algebra (RatFunc κ) Ω₂ := CΩ₂
    let u₁ := U₁.genericExtensionMorphism Ω₁
    let u₂ := U₂.genericExtensionMorphism Ω₂
    let v₁ := V₁.genericExtensionMorphism Ω₁
    let v₂ := V₂.genericExtensionMorphism Ω₂
    let t₁ := pullback.snd (specMap k κ) f₁
    let t₂ := pullback.snd (specMap k κ) f₂
    let q₁ := arithmeticFundamentalGroupHom k κ f₁ (u₁ ≫ t₁)
    let q₂ := arithmeticFundamentalGroupHom k κ f₂ (u₂ ≫ t₂)
    let r₁ := arithmeticProPMetabelianProjection ell q₁
    let r₂ := arithmeticProPMetabelianProjection ell q₂
    let qV₁ := rationalConfigurationArithmeticProjection E κ s₁ Ω₁
    let qV₂ := rationalConfigurationArithmeticProjection E κ s₂ Ω₂
    let F₁ := (rationalConfigurationRetainedProjection E κ s₁ Ω₁ ell).toMonoidHom
    let F₂ := (rationalConfigurationRetainedProjection E κ s₂ Ω₂ ell).toMonoidHom
    ∀ (hp₁ : u₁ ≫ B₁.hom = v₁) (hp₂ : u₂ ≫ B₂.hom = v₂)
      (S₁ : MarkedModelPreimage r₁ F₁ H i) (S₂ : MarkedModelPreimage r₂ F₂ H i)
      (g₁ : ArithmeticProPMetabelianQuotient ell q₁) (g₂ : ArithmeticProPMetabelianQuotient ell q₂)
      (δ₁ δ₂ : Gal(κ/E)) (_hg₁ : r₁ g₁ = i δ₁) (_hg₂ : r₂ g₂ = i δ₂),
      (∀ z : π₁ᵉᵗ(u₁),
        (S₁.equiv (arithmeticProPMetabelianMk ell qV₁
          (rationalConfigurationGeometricInclusion E κ s₁ Ω₁
            (namedModelPointedGroupEquiv B₁ u₁ v₁ hp₁ z)))).val =
          g₁ * arithmeticProPMetabelianMk ell q₁ (fundamentalGroupHom t₁ u₁ z) * g₁⁻¹) →
      (∀ z : π₁ᵉᵗ(u₂),
        (S₂.equiv (arithmeticProPMetabelianMk ell qV₂
          (rationalConfigurationGeometricInclusion E κ s₂ Ω₂
            (namedModelPointedGroupEquiv B₂ u₂ v₂ hp₂ z)))).val =
          g₂ * arithmeticProPMetabelianMk ell q₂ (fundamentalGroupHom t₂ u₂ z) * g₂⁻¹) →
    ∀ (Φ : OverQuotientEquiv r₁.toMonoidHom r₂.toMonoidHom)
      (_hqc₁ : QuasiCompact j₁) (_hqs₁ : QuasiSeparated j₁)
      (_hqc₂ : QuasiCompact j₂) (_hqs₂ : QuasiSeparated j₂)
      (hproj₁ : j₁ ≫ eC₁.hom ≫ pullback.fst c₁ (specMap k κ) = t₁ ≫ i₁)
      (hproj₂ : j₂ ≫ eC₂.hom ≫ pullback.fst c₂ (specMap k κ) = t₂ ≫ i₂)
      (hbase₁ : j₁ ≫ M.toBase = pullback.fst (specMap k κ) f₁)
      (hbase₂ : j₂ ≫ M.toBase = pullback.fst (specMap k κ) f₂)
      Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂,
      OriginalModelMarkedPeripheralInput
        k κ c₁ i₁ M eC₁ heC₁ j₁ hproj₁ hbase₁ Ω₁
        c₂ i₂ M eC₂ heC₂ j₂ hproj₂ hbase₂ Ω₂ ell
        Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ Φ.val Φ.property := by
  intro M f₁ f₂ U₁ U₂ V₁ V₂ jV₁ jV₂ hjV₁ hjV₂ j₁ j₂ hj₁ hj₂
    aU₁ aU₂ clU₁ clU₂ eL₁ eL₂ CΩ₁ CΩ₂ aC₁ aC₂ u₁ u₂ v₁ v₂ t₁ t₂
    q₁ q₂ r₁ r₂ qV₁ qV₂ F₁ F₂ hp₁ hp₂ S₁ S₂ g₁ g₂ δ₁ δ₂ hg₁ hg₂ hm₁ hm₂ Φ
    hqc₁ hqs₁ hqc₂ hqs₂ hproj₁ hproj₂ hbase₁ hbase₂
    Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂
  have hA₁ : CΩ₁ = rationalConfigurationGeometricAmbientAlgebra E κ s₁ Ω₁ :=
    originalRationalModel_chartAmbientAlgebra_eq E κ s₁ B₁ Ω₁
  have hA₂ : CΩ₂ = rationalConfigurationGeometricAmbientAlgebra E κ s₂ Ω₂ :=
    originalRationalModel_chartAmbientAlgebra_eq E κ s₂ B₂ Ω₂
  obtain ⟨τ, hτ⟩ := originalRationalModel_inertiaCorrespondence
    k E κ f₁ f₂ s₁ s₂ hs₁ hs₂ B₁ B₂ Ω₁ Ω₂ ell H i hi
    hp₁ hp₂ S₁ S₂ g₁ g₂ δ₁ δ₂ hg₁ hg₂ hm₁ hm₂ Φ
  refine ⟨τ, ?_⟩
  intro w
  exact hτ CΩ₁ hA₁ CΩ₂ hA₂ Q₁ hQ₁ Q₂ hQ₂ w

end AnabelianGeometry.WeightFiltration
