module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveMetabelianBoundaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.SameModelInertiaParameter
public import Nyll.AnabelianGeometry.WeightFiltration.SplitMetabelianParameterRepresentative

/-! # Exact boundary parameter under the aligned rational model comparison -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc markedCuspSourceCurve
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactAlignedBoundaryParameterKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- A comparison of the two original geometric inclusions carries every
literal boundary element, computed with the same normalization prime. -/
theorem alignedRationalModel_boundaryParameter_mk
    (k E κ : Type) [Field k] [Field E] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [Algebra E κ] [Infinite E] [IsSepClosure k κ] [IsSepClosure E κ]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    [IsIntegral (pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)]
    [CompactSpace ↑(pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)]
    (s : Finset (Projectivization E (E × E))) (hs : 3 ≤ s.card)
    (B : pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f ≅
      originalFieldGeometricScheme E κ s)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [IsSepClosed Ω]
    [Algebra (originalFieldGeometricScheme E κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme E κ s).functionField Ω]
    (ell : ℕ) [Fact ell.Prime] :
    let U := pullback (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f
    let V := originalFieldGeometricScheme E κ s
    let _hP : IsIntegral (projectiveLineScheme κ) := projectiveSpace_isIntegral κ 1
    let M := projectiveLineRatFuncModel κ
    let jV : V ⟶ M.C := rationalConfigurationBaseChangeChart E κ s
    let _hVopen : IsOpenImmersion jV := rationalConfigurationBaseChangeChart_isOpenImmersion E κ s
    let j : U ⟶ M.C := B.hom ≫ jV
    let _hOpen : IsOpenImmersion j := by
      change IsOpenImmersion (B.hom ≫ jV)
      infer_instance
    let hj := j.denseRange_of_isOpenImmersion
    let hV := rationalConfigurationBaseChangeChart_denseRange E κ s
    let _AFV : Algebra (RatFunc κ) V.functionField :=
      rationalConfigurationGeometricFieldAlgebra E κ s
    let _AKV : Algebra κ V.functionField := rationalConfigurationGeometricConstantAlgebra E κ s
    let _AFU : Algebra (RatFunc κ) U.functionField :=
      ((j.functionFieldMap hj).comp M.ffEquiv.toRingHom).toAlgebra
    let _AU : Algebra U.functionField Ω := namedBaseTransportAmbientAlgebra B.symm Ω
    let _A : Algebra (RatFunc κ) Ω := rationalConfigurationGeometricAmbientAlgebra E κ s Ω
    let _AK : Algebra κ Ω := rationalConfigurationConstantAmbientAlgebra E κ s Ω
    let _hV : IsScalarTower (RatFunc κ) V.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    let _hF : IsScalarTower (RatFunc κ) U.functionField Ω :=
      sameModelIso_chart_scalarTower M B jV hV
        (rationalConfigurationGeometricFunctionFieldEquiv_hfield E κ s)
    let _hK : IsScalarTower κ (RatFunc κ) Ω := IsScalarTower.of_algebraMap_eq' rfl
    let _charV : CharZero V.functionField :=
      Algebra.charZero_of_charZero (R := κ) (A := V.functionField)
    let _hAlg : IsAlgClosure (RatFunc κ) Ω :=
      rationalConfigurationAmbient_isAlgClosure_geometric E κ s Ω
    let _hSepF : IsSepClosure (RatFunc κ) Ω := inferInstance
    let _hSepV : IsSepClosure V.functionField Ω := inferInstance
    let _hSepU : IsSepClosure U.functionField Ω := namedBaseTransport_isSepClosure B.symm Ω
    let E₀ := Set.equivOfEq (openBoundaryPlaces_comp_iso M B jV)
    let QV := M.boundaryNormalizationPrimes (Ω := Ω) jV
    let _hQV : ∀ v, (QV v).IsMaximal :=
      M.boundaryNormalizationPrimes_isMaximal (Ω := Ω) jV
    let Q : ∀ w : M.openBoundaryPlaces j,
        Ideal (normalizationCommAlgCat w.val.toValuationSubring Ω) :=
      fun w => QV (E₀ w)
    let _hQ : ∀ w, (Q w).IsMaximal := fun w => _hQV (E₀ w)
    let u := U.genericExtensionMorphism Ω
    let v := V.genericExtensionMorphism Ω
    let t := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f
    let q := arithmeticFundamentalGroupHom k κ f (u ≫ t)
    let qV := rationalConfigurationArithmeticProjection E κ s Ω
    let A := geometricProPMetabelianKernelEquiv k κ X f u ell
    let C := rationalConfigurationRetainedKernelEquiv E κ s Ω ell
    ∀ (huv : u ≫ B.hom = v)
      (m : ArithmeticProPMetabelianQuotient ell qV → ArithmeticProPMetabelianQuotient ell q)
      (d : ArithmeticProPMetabelianQuotient ell q),
    (∀ z : π₁ᵉᵗ(u),
      m (arithmeticProPMetabelianMk ell qV (rationalConfigurationGeometricInclusion E κ s Ω
        (namedModelPointedGroupEquiv B u v huv z))) =
          d * arithmeticProPMetabelianMk ell q (fundamentalGroupHom t u z) * d⁻¹) →
    ∀ (w : M.openBoundaryPlaces j)
      (a : (primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit),
      let b := (curveMetabelianBoundaryParameter M j hj rfl Q ell w).val
      let c := (rationalConfigurationMetabelianBoundaryParameter E κ s hs Ω ell (E₀ w)).val
      m (C (c a)).val = d * (A (b a)).val * d⁻¹ := by
  intro U V hP M jV hVopen j hjopen hj hV AFV AKV AFU AU AF AK hFV hFU hK charV hAlg
    hSepF hSepV hSepU
    E₀ QV hQV Q hQ u v t q qV A C huv m d hm w a b c
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ a
  let hf := rationalConfigurationGeometricFunctionFieldEquiv_hfield E κ s
  let zU := boundaryPlaceInertiaLift M j hj rfl Q w z
  let zV := boundaryPlaceInertiaLift M jV hV hf QV (E₀ w) z
  have hB : namedModelPointedGroupEquiv B u v huv zU = zV :=
    sameModelIso_boundaryInertiaLift M B jV hV hf QV w z
  have hU : (A (b (QuotientGroup.mk' _ z))).val =
      arithmeticProPMetabelianMk ell q (fundamentalGroupHom t u zU) := by
    rw [show b (QuotientGroup.mk' _ z) = proPMetabelianMk ell _ zU from rfl]
    exact geometricProPMetabelianKernelEquiv_apply_mk k κ X f u ell zU
  have hV' : (C (c (QuotientGroup.mk' _ z))).val =
      arithmeticProPMetabelianMk ell qV (rationalConfigurationGeometricInclusion E κ s Ω zV) :=
    rationalConfigurationMetabelianBoundaryParameter_arithmetic_mk E κ s hs Ω ell (E₀ w) z
  rw [hV', hU, ← hB]
  exact hm zU

end AnabelianGeometry.WeightFiltration
