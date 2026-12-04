module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedRationalModelBoundaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SameOriginalPrimaryBoundaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelPrimaryParameterReflection
public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryRangeByRetainedComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitCuspidalParameterCyclotomic
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalModelClosedCuspDecomposition

/-! # Corrected primary parameter at the original curve and the normalized model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms
open AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc markedCuspSourceCurve
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactAlignedPrimaryParameterKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

private theorem alignedRationalModel_primaryParameter_sameChart
    (k E κ : Type) [Field k] [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [Algebra E κ] [Infinite E] [IsSepClosure k κ] [IsSepClosure E κ]
    [IsAlgClosure E κ]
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
    let _hFV : IsScalarTower (RatFunc κ) V.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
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
    let bNorm := fun w => (curveMetabelianBoundaryParameter M j hj rfl Q ell w).val
    let u := U.genericExtensionMorphism Ω
    let v := V.genericExtensionMorphism Ω
    let t := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f
    let q := arithmeticFundamentalGroupHom k κ f (u ≫ t)
    let qV := rationalConfigurationArithmeticProjection E κ s Ω
    let A := geometricProPMetabelianKernelEquiv k κ X f u ell
    let C := rationalConfigurationRetainedKernelEquiv E κ s Ω ell
    let Z := (primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    let p := arithmeticProPMetabelianProjection ell q
    let r := rationalConfigurationRetainedProjection E κ s Ω ell
    ∀ (I : Subgroup Gal(κ/k)) (i : Gal(κ/E) →* Gal(κ/k))
      (hi : Function.Injective i) (S : MarkedModelPreimage p r.toMonoidHom I i)
      (d : ArithmeticProPMetabelianQuotient ell q) (δ : Gal(κ/E)) (_hd : p d = i δ)
      (huv : u ≫ B.hom = v),
    (∀ z : π₁ᵉᵗ(u),
      (S.equiv (arithmeticProPMetabelianMk ell qV (rationalConfigurationGeometricInclusion E κ s Ω
        (namedModelPointedGroupEquiv B u v huv z)))).val =
          d * arithmeticProPMetabelianMk ell q (fundamentalGroupHom t u z) * d⁻¹) →
    ∀ (e : Multiplicative ℤ_[ell] ≃ₜ* Z) (w : M.openBoundaryPlaces j) (z : ℤ_[ell]),
      let b := bNorm w
      let wNative : (projectiveLineRatFuncModel κ).openBoundaryPlaces
          (rationalConfigurationBaseChangeChart E κ s) := E₀ w
      let c := (rationalConfigurationMetabelianBoundaryParameter E κ s hs Ω ell wNative).val
      let χ := cyclotomicCharacter κ ell δ.toRingEquiv
      TopologicalAbelianization.mk _ (S.geometricKernelEquiv p r.toMonoidHom I i hi
        (C (c (e (Multiplicative.ofAdd z))))) =
        TopologicalAbelianization.mk _ (A (b (e (Multiplicative.ofAdd (χ.val * z))))) := by
  intro U V hP M jV hVopen j hjopen hj hV AFV AKV AFU AU AF AK hFV hFU hK charV hAlg
    hSepF hSepV hSepU E₀ QV hQV Q hQ bNorm u v t q qV A C Z p r I i hi S d δ hd huv hm
    e w z b wNative c χ
  let m := (I.comap p.toMonoidHom).subtype.comp S.equiv.toMonoidHom
  have hmk := alignedRationalModel_boundaryParameter_mk k E κ f s hs B Ω ell huv m d hm w
  let : IsAlgClosure E κ := ⟨inferInstance, IsSepClosure.separable.isAlgebraic⟩
  let f' := fun a : ℤ_[ell] => C (c (e (Multiplicative.ofAdd a)))
  let g' := fun a : ℤ_[ell] => A (b (e (Multiplicative.ofAdd a)))
  have hAction : ∃ γ, r γ = δ ∧ ∀ a : ℤ_[ell],
      γ * (f' a).val * γ⁻¹ = (f' (χ.val * a)).val :=
    rationalConfiguration_cusp_parameter_cyclotomic E κ s hs Ω ell wNative δ e
  obtain ⟨d', hd', hact⟩ := hAction
  exact markedModelPreimage_primary_parameter_of_correction p r.toMonoidHom I i hi S
    f' g' (fun a => χ.val * a) d d' (hd.trans (congrArg i hd').symm)
    (fun a => hmk (e (Multiplicative.ofAdd a))) hact z

/-- For the same original geometric point, the native model parameter
is the original one reindexed by the actual arithmetic correction. -/
theorem alignedRationalModel_primaryParameter_of_coordinateChange
    (k E κ : Type) [Field k] [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [Algebra E κ] [Infinite E] [IsSepClosure k κ] [IsSepClosure E κ]
    [IsAlgClosure E κ]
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
    let _hFV : IsScalarTower (RatFunc κ) V.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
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
    let _bNorm := fun w => (curveMetabelianBoundaryParameter M j hj rfl Q ell w).val
    ∀ (Aold : Algebra U.functionField Ω) (Kold : Algebra κ Ω)
      (_hSameAmbient : _AU = Aold) (_hSameConstants : _AK = Kold),
    let _Aold : Algebra U.functionField Ω := Aold
    let _Kold : Algebra κ Ω := Kold
    let u := U.genericExtensionMorphism Ω
    let v := V.genericExtensionMorphism Ω
    let t := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f
    let q := arithmeticFundamentalGroupHom k κ f (u ≫ t)
    let qV := rationalConfigurationArithmeticProjection E κ s Ω
    let A := geometricProPMetabelianKernelEquiv k κ X f u ell
    let C := rationalConfigurationRetainedKernelEquiv E κ s Ω ell
    ∀ [hAux : Module.IsTorsionFree U.functionField Ω]
      [hClosure : IsAlgClosure U.functionField Ω]
      (j₀ : U ⟶ M.C) [IsOpenImmersion j₀]
      (H : M.C ≅ M.C) (_hH : H.hom ≫ M.toBase = M.toBase) (hJ : j = j₀ ≫ H.hom),
    let h₀ := j₀.denseRange_of_isOpenImmersion
    let e₀ := M.ffEquiv.trans j₀.functionFieldRingEquivOfIsOpenImmersion
    let A₀ : Algebra (RatFunc κ) U.functionField := e₀.toRingHom.toAlgebra
    let _charU : CharZero U.functionField :=
      Algebra.charZero_of_charZero (R := RatFunc κ) (A := U.functionField)
    let _hSepOld : IsSepClosure U.functionField Ω := inferInstance
    let B₀ : Algebra (RatFunc κ) Ω :=
      ((algebraMap U.functionField Ω).comp e₀.toRingHom).toAlgebra
    let _t₀ : IsScalarTower (RatFunc κ) U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (hBase : j₀ ≫ M.toBase = pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f)
      (hPoint : u ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k κ))) f = ξ κ Ω),
    let _c₀ : IsScalarTower κ (RatFunc κ) Ω :=
      modelFieldChart_coefficient_scalarTower M j₀ h₀ rfl _ hBase hPoint
    let _hF₀ : IsAlgClosure (RatFunc κ) Ω :=
      modelFieldChart_isAlgClosure e₀
    let _hS₀ : IsSepClosure (RatFunc κ) Ω := inferInstance
    ∀ (Q₀ : ∀ w : M.openBoundaryPlaces j₀,
      Ideal (normalizationCommAlgCat w.val.toValuationSubring Ω))
      (hQ₀ : ∀ w, (Q₀ w).IsMaximal),
    let K₀ := boundaryPlaceEquivOfModelIso M M j₀ j H (Iso.refl U)
      ((Category.id_comp j).trans hJ)
    let ρ := K₀.trans E₀
    let Z := (primeToRootsSystem κ κ).inverseLimit ⧸
      proCResidualCore (FiniteGroupClass.pGroup ell) (primeToRootsSystem κ κ).inverseLimit
    let p := arithmeticProPMetabelianProjection ell q
    let r := rationalConfigurationRetainedProjection E κ s Ω ell
    ∀ (I : Subgroup Gal(κ/k)) (i : Gal(κ/E) →* Gal(κ/k))
      (hi : Function.Injective i) (S : MarkedModelPreimage p r.toMonoidHom I i)
      (d : ArithmeticProPMetabelianQuotient ell q) (δ : Gal(κ/E)) (_hd : p d = i δ)
      (huv : u ≫ B.hom = v),
    (∀ z : π₁ᵉᵗ(u),
      (S.equiv (arithmeticProPMetabelianMk ell qV (rationalConfigurationGeometricInclusion E κ s Ω
        (namedModelPointedGroupEquiv B u v huv z)))).val =
          d * arithmeticProPMetabelianMk ell q (fundamentalGroupHom t u z) * d⁻¹) →
    let _aOld : ∀ w : M.openBoundaryPlaces j₀, Algebra w.val.toValuationSubring Ω :=
      fun w => ((algebraMap (RatFunc κ) Ω).comp
        (algebraMap w.val.toValuationSubring (RatFunc κ))).toAlgebra
    let _tOld : ∀ w : M.openBoundaryPlaces j₀,
        IsScalarTower w.val.toValuationSubring (RatFunc κ) Ω :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    let _cOld : ∀ w : M.openBoundaryPlaces j₀, IsScalarTower κ w.val.toValuationSubring Ω :=
      fun w => IsScalarTower.to₁₂₄ κ w.val.toValuationSubring (RatFunc κ) Ω
    ∀ (e : Multiplicative ℤ_[ell] ≃ₜ* Z) (w : M.openBoundaryPlaces j₀) (z : ℤ_[ell]),
      let b := (@curveMetabelianBoundaryParameter κ (RatFunc κ) _ _ _ _ _ _ M U _ _
        j₀ _ h₀ A₀ rfl Ω _ Aold B₀ _t₀ _ _hSepOld _hS₀ _aOld _tOld Kold _cOld
        Q₀ hQ₀ ell _ w).val
      let c := (rationalConfigurationMetabelianBoundaryParameter E κ s hs Ω ell (ρ w)).val
      let χ := cyclotomicCharacter κ ell δ.toRingEquiv
      TopologicalAbelianization.mk _ (S.geometricKernelEquiv p r.toMonoidHom I i hi
        (C (c (e (Multiplicative.ofAdd z))))) =
        TopologicalAbelianization.mk _ (A (b (e (Multiplicative.ofAdd (χ.val * z))))) := by
  intro U V hP M jV hVopen j hjopen hj hV AFV AKV AFU AU AF AK hFV hFU hK charV hAlg
    hSepF hSepV hSepU E₀ QV hQV Q hQ bNorm Aold Kold hSameAmbient hSameConstants
  subst Aold
  subst Kold
  intro Aold Kold u v t q qV A C hAux hClosure j₀ hJ₀ H hH hJ
    h₀ e₀ A₀ charU sepU₀ B₀ t₀ hBase hPoint c₀ cl₀ sep₀ Q₀ hQ₀
    K₀ ρ Z p r I i hi S d δ hd huv hm aOld tOld cOld e w z b c χ
  have hn := alignedRationalModel_primaryParameter_sameChart k E κ f s hs B Ω ell
    I i hi S d δ hd huv hm e (K₀ w) z
  let aNew (w : M.openBoundaryPlaces j) : Algebra w.val.toValuationSubring Ω :=
    ((@algebraMap (RatFunc κ) Ω _ _ AF).comp
      (algebraMap w.val.toValuationSubring (RatFunc κ))).toAlgebra
  let tNew (w : M.openBoundaryPlaces j) :
      let := AF; let := aNew w; IsScalarTower w.val.toValuationSubring (RatFunc κ) Ω := by
    let : Algebra (RatFunc κ) Ω := AF
    let : Algebra w.val.toValuationSubring Ω := aNew w
    exact IsScalarTower.of_algebraMap_eq' rfl
  let cNew (w : M.openBoundaryPlaces j) :
      let := aNew w; IsScalarTower κ w.val.toValuationSubring Ω := by
    let : Algebra (RatFunc κ) Ω := AF
    let : IsScalarTower κ (RatFunc κ) Ω := hK
    let : IsScalarTower w.val.toValuationSubring (RatFunc κ) Ω := tNew w
    exact IsScalarTower.to₁₂₄ κ w.val.toValuationSubring (RatFunc κ) Ω
  have hfOld : @algebraMap (RatFunc κ) U.functionField _ _ A₀ =
      (j₀.functionFieldMap h₀).comp M.ffEquiv.toRingHom := rfl
  let hfNew := RingHom.algebraMap_toAlgebra ((j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
  let compare := @curveMetabelianBoundaryParameter_abelian_eq_of_coordinateChange κ
    (RatFunc κ) (RatFunc κ) Ω ‹Field κ› ‹CharZero κ› ‹IsAlgClosed κ›
    inferInstance inferInstance ‹Field Ω› inferInstance inferInstance
    (AlgebraicCurve.instIsCurveOverRatFunc κ) (AlgebraicCurve.instIsCurveOverRatFunc κ)
  let compareOnOpen := @compare M M U ‹IsIntegral U› inferInstance ‹CompactSpace U›
  let compareOnCharts := @compareOnOpen j₀ j hJ₀ hjopen h₀ hj
  let compareCoordinates := @compareOnCharts A₀ AFU
  let compareFields := @compareCoordinates hfOld hfNew
  let compareAlgebras := @compareFields AU B₀ AF t₀ hFU AK c₀ hK
  let compareClosures := @compareAlgebras ‹IsSepClosed Ω› hAux hClosure hSepU sep₀ hSepF
  let compareAmbient := @compareClosures aOld tOld cOld aNew tNew cNew
  let z₀ := e (Multiplicative.ofAdd (χ.val * z))
  have hp : metabelianAbelianProjection _ (b z₀) =
      metabelianAbelianProjection _ (bNorm (K₀ w) z₀) :=
    @compareAmbient Q₀ Q hQ₀ hQ H hH hJ ell ‹Fact ell.Prime› w z₀
  let F := metabelianPrimaryKernelComparison A
  exact hn.trans ((metabelianPrimaryKernelComparison_projection A (bNorm (K₀ w) z₀)).symm.trans
    ((congrArg F hp.symm).trans (metabelianPrimaryKernelComparison_projection A (b z₀))))

end AnabelianGeometry.WeightFiltration
