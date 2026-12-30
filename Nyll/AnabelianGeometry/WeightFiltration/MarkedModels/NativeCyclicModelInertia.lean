module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PointedFieldIsoInertiaParameter
public import Nyll.AnabelianGeometry.WeightFiltration.SplitCoverPrimaryParameter

/-! # The literal model parameter of the selected geometric cover prime -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AlgebraicGeometry.ProjSpace SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

/-- Compute the literal cover-model boundary parameter by applying the
pointed model map to the absolute inertia at the selected native prime. -/
theorem rationalConfiguration_nativePrimeInertia_into_model
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    {X : Scheme} [IsIntegral X] [Algebra κ X.functionField] [Algebra X.functionField Ω]
    [IsSepClosure X.functionField Ω]
    (J : X ≅ originalFieldGeometricScheme k κ s)
    (hJ : X.genericExtensionMorphism Ω ≫ J.hom =
      (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω)
    [Algebra X.functionField (originalFieldGeometricScheme k κ s).functionField]
    [IsScalarTower X.functionField (originalFieldGeometricScheme k κ s).functionField Ω]
    (e : X.functionField ≃ₐ[κ] (originalFieldGeometricScheme k κ s).functionField)
    (he : ∀ x, e x = algebraMap X.functionField
      (originalFieldGeometricScheme k κ s).functionField x)
    (v : Place κ X.functionField)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal] :
    let U := originalFieldGeometricScheme k κ s
    let C := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    ∀ [IsScalarTower κ X.functionField Ω],
      Place.congrRingEquiv e.toRingEquiv e.commutes v =
        Place.congrRingEquiv C.toRingEquiv C.commutes p.val →
      ∀ b : (primeToRootsSystem κ κ).inverseLimit,
        TopologicalAbelianization.mk _ (rationalConfigurationProPProjection k κ s Ω ell
          (pointedFundamentalGroupHom J.hom (X.genericExtensionMorphism Ω)
            (U.genericExtensionMorphism Ω) hJ
              (absoluteGenericGaloisToFundamentalGroup X Ω
                (actualNormalizationInertiaElement v.toValuationSubring X.functionField Ω Q
                  (placeInertiaConstantRootsEquiv κ X.functionField Ω v Q b))))) =
          rationalConfigurationPrimaryBoundaryHom k κ s Ω ell p
            (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) _) b) := by
  intro U C coeff hTower hv b
  let : CharZero U.functionField := Algebra.charZero_of_charZero (R := κ) (A := U.functionField)
  let : IsSepClosure U.functionField Ω := inferInstance
  let : IsScalarTower κ U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let w := Place.congrRingEquiv e.toRingEquiv e.commutes v
  obtain ⟨R, hR, h⟩ := exists_pointedSchemeIso_placeInertia_parameter
    κ J e he Ω hJ v Q
  let : R.IsMaximal := hR
  let π := (TopologicalAbelianization.mkₜ (rationalConfigurationProPGroup k κ s Ω ell)).comp
    (rationalConfigurationProPProjection k κ s Ω ell)
  have hNative (a : Place κ U.functionField)
      (ha : a = Place.congrRingEquiv C.toRingEquiv C.commutes p.val)
      (S : Ideal (normalizationCommAlgCat a.toValuationSubring Ω)) (hS : S.IsMaximal) :
      let : S.IsMaximal := hS
      π (absoluteGenericGaloisToFundamentalGroup U Ω
        (actualNormalizationInertiaElement a.toValuationSubring U.functionField Ω S
          (placeInertiaConstantRootsEquiv κ U.functionField Ω a S b))) =
      rationalConfigurationPrimaryBoundaryHom k κ s Ω ell p
        (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) _) b) := by
    subst a
    exact rationalConfigurationPrimaryBoundaryHom_eq_actual_parameter k κ s hs Ω ell p S hS b
  exact (congrArg π (h b)).trans (hNative w hv R hR)

/-- A selected root label gives the model parameter directly when the
native lift and the model have the same root chart in the common field. -/
theorem rationalConfiguration_nativePrimeInertia_of_commonChart
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime]
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s))
    {X : Scheme} [IsIntegral X] [Algebra κ X.functionField] [Algebra X.functionField Ω]
    [IsSepClosure X.functionField Ω]
    (J : X ≅ originalFieldGeometricScheme k κ s)
    (hJ : X.genericExtensionMorphism Ω ≫ J.hom =
      (originalFieldGeometricScheme k κ s).genericExtensionMorphism Ω)
    (C : RatFunc κ ≃ₐ[κ] X.functionField) :
    let U := originalFieldGeometricScheme k κ s
    let D := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let v := Place.congrRingEquiv C.toRingEquiv C.commutes p.val
    let : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra k κ s Ω
    (algebraMap X.functionField Ω).comp C.toRingHom =
      (algebraMap U.functionField Ω).comp D.toRingHom →
    ∀ (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal]
      (b : (primeToRootsSystem κ κ).inverseLimit),
      TopologicalAbelianization.mk _ (rationalConfigurationProPProjection k κ s Ω ell
        (pointedFundamentalGroupHom J.hom (X.genericExtensionMorphism Ω)
          (U.genericExtensionMorphism Ω) hJ
            (absoluteGenericGaloisToFundamentalGroup X Ω
              (actualNormalizationInertiaElement v.toValuationSubring X.functionField Ω Q
                (placeInertiaConstantRootsEquiv κ X.functionField Ω v Q b))))) =
        rationalConfigurationPrimaryBoundaryHom k κ s Ω ell p
          (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup ell) _) b) := by
  intro U D v coeff hchart Q maxQ b
  let e := C.symm.trans D
  let : Algebra X.functionField U.functionField := e.toRingHom.toAlgebra
  let : IsScalarTower X.functionField U.functionField Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    obtain ⟨z, rfl⟩ := C.surjective a
    exact (DFunLike.congr_fun hchart z).trans
      (congrArg (fun z => algebraMap U.functionField Ω (D z)) (C.symm_apply_apply z).symm)
  let : IsScalarTower κ U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower κ X.functionField U.functionField :=
    IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  let : IsScalarTower κ X.functionField Ω := IsScalarTower.to₁₂₄ κ X.functionField U.functionField Ω
  have hv : Place.congrRingEquiv e.toRingEquiv e.commutes v =
      Place.congrRingEquiv D.toRingEquiv D.commutes p.val := by
    apply Place.ext
    apply SetLike.ext
    intro a
    change C.symm (C (D.symm a)) ∈ p.val.toValuationSubring ↔
      D.symm a ∈ p.val.toValuationSubring
    rw [C.symm_apply_apply]
  exact rationalConfiguration_nativePrimeInertia_into_model k κ s hs Ω ell p J hJ e
    (fun _ => rfl) v Q hv b

end AnabelianGeometry.WeightFiltration
