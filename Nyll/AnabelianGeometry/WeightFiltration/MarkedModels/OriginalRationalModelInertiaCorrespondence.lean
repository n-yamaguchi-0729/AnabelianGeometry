module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedRationalModelBoundaryParameter
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GeometricModelInertiaNaturality
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalFiniteModelInertiaCorrespondence
public import Nyll.ProCGroups.Abelian.ConjugationDifferenceIntersection

/-! # The original geometric inertia subgroups at the finite rational models -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open AlgebraicGeometry.ProjSpace AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients
open ProCGroups.Abelian
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  markedCuspSourceSMulRatFunc markedCuspSourceCurve
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactOriginalRationalModelKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (q : P →ₜ* Γ) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

private theorem range_membership_of_eq {A B : Type*} [Group A] [Group B]
    (f : A →* B) (I : Subgroup B) (h : f.range = I) (x : B) :
    x ∈ I ↔ ∃ t, f t = x := h ▸ Iff.rfl

private theorem map_inertia_conjugate_at_prime
    {K F Ω : Type} {G : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Group G]
    (U : Scheme) [IsIntegral U] [Algebra F U.functionField]
    [Algebra U.functionField Ω] [Algebra F Ω] [IsScalarTower F U.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure U.functionField Ω] [IsSepClosure F Ω]
    (p : Place K F) [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    (Q R : Ideal (normalizationCommAlgCat p.toValuationSubring Ω))
    [Q.IsMaximal] [R.IsMaximal] (h : Function.Surjective (algebraMap F U.functionField))
    (m : Aut (fiber (U.genericExtensionMorphism Ω)) →* G) :
    ∃ a : G, (genericPlaceInertia U p R).map m =
      ((genericPlaceInertia U p Q).map m).map (MulAut.conj a).toMonoidHom := by
  obtain ⟨a, hQ⟩ := genericPlaceInertia_conjugate_of_maximal U p Q R h
  exact ⟨m a, (congrArg (fun I => I.map m) hQ).trans (subgroup_map_conj_comm _ m a)⟩

private theorem exists_matched_conjugates
    {G K : Type*} [Group G] [Group K] (f : G →* K) (I I' : Subgroup G) (J J' : Subgroup K)
    (hi : ∃ a : G, I' = I.map (MulAut.conj a).toMonoidHom)
    (hj : ∃ b : K, J' = J.map (MulAut.conj b).toMonoidHom)
    (h : ∃ d : K, (I.map f).map (MulAut.conj d).toMonoidHom = J) :
    ∃ d : K, (I'.map f).map (MulAut.conj d).toMonoidHom = J' := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, rfl⟩ := hj
  obtain ⟨d, hd⟩ := h
  exact ⟨_, subgroup_map_match_of_conjugates f I J d a b hd⟩

/-- The finite-model comparison of original geometric lifts yields the
permutation and conjugacy of the original geometric inertia subgroups. -/
theorem originalRationalModel_inertiaCorrespondence
    (k E κ : Type) [Field k] [Field E] [CharZero E] [Field.FG E]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [Algebra E κ]
    [IsSepClosure k κ] [IsAlgClosure E κ]
    {X₁ X₂ : Scheme} [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    [GeometricallyConnected f₁] [GeometricallyConnected f₂]
    [IsIntegral (pullback (specMap k κ) f₁)] [IsIntegral (pullback (specMap k κ) f₂)]
    [CompactSpace ↑(pullback (specMap k κ) f₁)] [CompactSpace ↑(pullback (specMap k κ) f₂)]
    (s₁ s₂ : Finset (Projectivization E (E × E))) (hs₁ : 3 ≤ s₁.card) (hs₂ : 3 ≤ s₂.card)
    (B₁ : pullback (specMap k κ) f₁ ≅ originalFieldGeometricScheme E κ s₁)
    (B₂ : pullback (specMap k κ) f₂ ≅ originalFieldGeometricScheme E κ s₂)
    (Ω₁ Ω₂ : Type) [Field Ω₁] [Field Ω₂] [IsAlgClosed Ω₁] [IsAlgClosed Ω₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra (originalFieldGeometricScheme E κ s₁).functionField Ω₁]
    [Algebra (originalFieldGeometricScheme E κ s₂).functionField Ω₂]
    [IsAlgClosure (originalFieldGeometricScheme E κ s₁).functionField Ω₁]
    [IsAlgClosure (originalFieldGeometricScheme E κ s₂).functionField Ω₂]
    (ell : ℕ) [Fact ell.Prime]
    (H : Subgroup Gal(κ/k)) (i : Gal(κ/E) →* Gal(κ/k)) (hi : Function.Injective i) :
    let M := projectiveLineRatFuncModel κ
    let _hM : IsIntegral (projectiveLineScheme κ) := projectiveSpace_isIntegral κ 1
    let U₁ := pullback (specMap k κ) f₁
    let V₁ := originalFieldGeometricScheme E κ s₁
    let jV₁ : V₁ ⟶ M.C := rationalConfigurationBaseChangeChart E κ s₁
    let _hjV₁ : IsOpenImmersion jV₁ := rationalConfigurationBaseChangeChart_isOpenImmersion E κ s₁
    let j₁ : U₁ ⟶ M.C := B₁.hom ≫ jV₁
    let _hOpen₁ : IsOpenImmersion j₁ := by
      change IsOpenImmersion (B₁.hom ≫ jV₁)
      infer_instance
    let hj₁ := j₁.denseRange_of_isOpenImmersion
    let hV₁ := rationalConfigurationBaseChangeChart_denseRange E κ s₁
    let _AFV₁ : Algebra (RatFunc κ) V₁.functionField :=
      rationalConfigurationGeometricFieldAlgebra E κ s₁
    let _AKV₁ : Algebra κ V₁.functionField := rationalConfigurationGeometricConstantAlgebra E κ s₁
    let _AFU₁ : Algebra (RatFunc κ) U₁.functionField :=
      ((j₁.functionFieldMap hj₁).comp M.ffEquiv.toRingHom).toAlgebra
    let _AV₁ : Algebra U₁.functionField Ω₁ := namedBaseTransportAmbientAlgebra B₁.symm Ω₁
    let _A₁ : Algebra (RatFunc κ) Ω₁ := rationalConfigurationGeometricAmbientAlgebra E κ s₁ Ω₁
    let _AK₁ : Algebra κ Ω₁ := rationalConfigurationConstantAmbientAlgebra E κ s₁ Ω₁
    let _hVΩ₁ : IsScalarTower (RatFunc κ) V₁.functionField Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let _hUΩ₁ : IsScalarTower (RatFunc κ) U₁.functionField Ω₁ :=
      sameModelIso_chart_scalarTower M B₁ jV₁ hV₁
        (rationalConfigurationGeometricFunctionFieldEquiv_hfield E κ s₁)
    let _hKΩ₁ : IsScalarTower κ (RatFunc κ) Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let _cV₁ : CharZero V₁.functionField :=
      Algebra.charZero_of_charZero (R := κ) (A := V₁.functionField)
    let _hAlg₁ : IsAlgClosure (RatFunc κ) Ω₁ :=
      rationalConfigurationAmbient_isAlgClosure_geometric E κ s₁ Ω₁
    let _hSepU₁ : IsSepClosure U₁.functionField Ω₁ := namedBaseTransport_isSepClosure B₁.symm Ω₁
    let lab₁ := Set.equivOfEq (openBoundaryPlaces_comp_iso M B₁ jV₁)
    let QV₁ := M.boundaryNormalizationPrimes (Ω := Ω₁) jV₁
    let _hQV₁ : ∀ w, (QV₁ w).IsMaximal :=
      M.boundaryNormalizationPrimes_isMaximal (Ω := Ω₁) jV₁
    let Q₁ : ∀ w : M.openBoundaryPlaces j₁,
        Ideal (normalizationCommAlgCat w.val.toValuationSubring Ω₁) := fun w => QV₁ (lab₁ w)
    let _hQ₁ : ∀ w, (Q₁ w).IsMaximal := fun w => _hQV₁ (lab₁ w)
    let u₁ := U₁.genericExtensionMorphism Ω₁
    let v₁ := V₁.genericExtensionMorphism Ω₁
    let t₁ := pullback.snd (specMap k κ) f₁
    let q₁ := arithmeticFundamentalGroupHom k κ f₁ (u₁ ≫ t₁)
    let r₁ := arithmeticProPMetabelianProjection ell q₁
    let qV₁ := rationalConfigurationArithmeticProjection E κ s₁ Ω₁
    let F₁ := (rationalConfigurationRetainedProjection E κ s₁ Ω₁ ell).toMonoidHom
    let A₁ := geometricProPMetabelianKernelEquiv k κ X₁ f₁ u₁ ell
    let _J₁ := fun w : M.openBoundaryPlaces j₁ =>
      (genericPlaceInertia U₁ w.val (Q₁ w)).map
        (proPMetabelianMk ell (Aut (fiber u₁))).toMonoidHom
    let _b₁ := fun w : M.openBoundaryPlaces j₁ =>
      curveMetabelianBoundaryParameter M j₁ hj₁ rfl Q₁ ell w
    let U₂ := pullback (specMap k κ) f₂
    let V₂ := originalFieldGeometricScheme E κ s₂
    let jV₂ : V₂ ⟶ M.C := rationalConfigurationBaseChangeChart E κ s₂
    let _hjV₂ : IsOpenImmersion jV₂ := rationalConfigurationBaseChangeChart_isOpenImmersion E κ s₂
    let j₂ : U₂ ⟶ M.C := B₂.hom ≫ jV₂
    let _hOpen₂ : IsOpenImmersion j₂ := by
      change IsOpenImmersion (B₂.hom ≫ jV₂)
      infer_instance
    let hj₂ := j₂.denseRange_of_isOpenImmersion
    let hV₂ := rationalConfigurationBaseChangeChart_denseRange E κ s₂
    let _AFV₂ : Algebra (RatFunc κ) V₂.functionField :=
      rationalConfigurationGeometricFieldAlgebra E κ s₂
    let _AKV₂ : Algebra κ V₂.functionField := rationalConfigurationGeometricConstantAlgebra E κ s₂
    let _AFU₂ : Algebra (RatFunc κ) U₂.functionField :=
      ((j₂.functionFieldMap hj₂).comp M.ffEquiv.toRingHom).toAlgebra
    let _AV₂ : Algebra U₂.functionField Ω₂ := namedBaseTransportAmbientAlgebra B₂.symm Ω₂
    let _A₂ : Algebra (RatFunc κ) Ω₂ := rationalConfigurationGeometricAmbientAlgebra E κ s₂ Ω₂
    let _AK₂ : Algebra κ Ω₂ := rationalConfigurationConstantAmbientAlgebra E κ s₂ Ω₂
    let _hVΩ₂ : IsScalarTower (RatFunc κ) V₂.functionField Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let _hUΩ₂ : IsScalarTower (RatFunc κ) U₂.functionField Ω₂ :=
      sameModelIso_chart_scalarTower M B₂ jV₂ hV₂
        (rationalConfigurationGeometricFunctionFieldEquiv_hfield E κ s₂)
    let _hKΩ₂ : IsScalarTower κ (RatFunc κ) Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let _cV₂ : CharZero V₂.functionField :=
      Algebra.charZero_of_charZero (R := κ) (A := V₂.functionField)
    let _hAlg₂ : IsAlgClosure (RatFunc κ) Ω₂ :=
      rationalConfigurationAmbient_isAlgClosure_geometric E κ s₂ Ω₂
    let _hSepU₂ : IsSepClosure U₂.functionField Ω₂ := namedBaseTransport_isSepClosure B₂.symm Ω₂
    let lab₂ := Set.equivOfEq (openBoundaryPlaces_comp_iso M B₂ jV₂)
    let QV₂ := M.boundaryNormalizationPrimes (Ω := Ω₂) jV₂
    let _hQV₂ : ∀ w, (QV₂ w).IsMaximal :=
      M.boundaryNormalizationPrimes_isMaximal (Ω := Ω₂) jV₂
    let Q₂ : ∀ w : M.openBoundaryPlaces j₂,
        Ideal (normalizationCommAlgCat w.val.toValuationSubring Ω₂) := fun w => QV₂ (lab₂ w)
    let _hQ₂ : ∀ w, (Q₂ w).IsMaximal := fun w => _hQV₂ (lab₂ w)
    let u₂ := U₂.genericExtensionMorphism Ω₂
    let v₂ := V₂.genericExtensionMorphism Ω₂
    let t₂ := pullback.snd (specMap k κ) f₂
    let q₂ := arithmeticFundamentalGroupHom k κ f₂ (u₂ ≫ t₂)
    let r₂ := arithmeticProPMetabelianProjection ell q₂
    let qV₂ := rationalConfigurationArithmeticProjection E κ s₂ Ω₂
    let F₂ := (rationalConfigurationRetainedProjection E κ s₂ Ω₂ ell).toMonoidHom
    let A₂ := geometricProPMetabelianKernelEquiv k κ X₂ f₂ u₂ ell
    let _J₂ := fun w : M.openBoundaryPlaces j₂ =>
      (genericPlaceInertia U₂ w.val (Q₂ w)).map
        (proPMetabelianMk ell (Aut (fiber u₂))).toMonoidHom
    let _b₂ := fun w : M.openBoundaryPlaces j₂ =>
      curveMetabelianBoundaryParameter M j₂ hj₂ rfl Q₂ ell w
    ∀ (hp₁ : u₁ ≫ B₁.hom = v₁) (hp₂ : u₂ ≫ B₂.hom = v₂)
      (S₁ : MarkedModelPreimage r₁ F₁ H i) (S₂ : MarkedModelPreimage r₂ F₂ H i)
      (c₁ : ArithmeticProPMetabelianQuotient ell q₁) (c₂ : ArithmeticProPMetabelianQuotient ell q₂)
      (δ₁ δ₂ : Gal(κ/E)) (_hc₁ : r₁ c₁ = i δ₁) (_hc₂ : r₂ c₂ = i δ₂),
      (∀ z : π₁ᵉᵗ(u₁),
        (S₁.equiv (arithmeticProPMetabelianMk ell qV₁
          (rationalConfigurationGeometricInclusion E κ s₁ Ω₁
            (namedModelPointedGroupEquiv B₁ u₁ v₁ hp₁ z)))).val =
            c₁ * arithmeticProPMetabelianMk ell q₁ (fundamentalGroupHom t₁ u₁ z) * c₁⁻¹) →
      (∀ z : π₁ᵉᵗ(u₂),
        (S₂.equiv (arithmeticProPMetabelianMk ell qV₂
          (rationalConfigurationGeometricInclusion E κ s₂ Ω₂
            (namedModelPointedGroupEquiv B₂ u₂ v₂ hp₂ z)))).val =
            c₂ * arithmeticProPMetabelianMk ell q₂ (fundamentalGroupHom t₂ u₂ z) * c₂⁻¹) →
      ∀ Φ : OverQuotientEquiv r₁.toMonoidHom r₂.toMonoidHom,
      let Ψ := (A₁.trans (kernelContinuousMulEquiv Φ.val r₁.toMonoidHom r₂.toMonoidHom
        Φ.property)).trans A₂.symm
      ∃ τ : M.openBoundaryPlaces j₁ ≃ M.openBoundaryPlaces j₂,
        ∀ (C₁ : Algebra (RatFunc κ) Ω₁) (hC₁ : C₁ = _A₁)
          (C₂ : Algebra (RatFunc κ) Ω₂) (hC₂ : C₂ = _A₂),
        let : Algebra (RatFunc κ) Ω₁ := C₁
        let : Algebra (RatFunc κ) Ω₂ := C₂
        let : IsScalarTower (RatFunc κ) U₁.functionField Ω₁ := by
          subst C₁
          exact _hUΩ₁
        let : IsScalarTower (RatFunc κ) U₂.functionField Ω₂ := by
          subst C₂
          exact _hUΩ₂
        let : IsSepClosure (RatFunc κ) Ω₁ := by
          subst C₁
          infer_instance
        let : IsSepClosure (RatFunc κ) Ω₂ := by
          subst C₂
          infer_instance
        ∀ (R₁ : ∀ w : M.openBoundaryPlaces j₁,
              Ideal (normalizationCommAlgCat w.val.toValuationSubring Ω₁))
          (_hR₁ : ∀ w, (R₁ w).IsMaximal)
          (R₂ : ∀ w : M.openBoundaryPlaces j₂,
              Ideal (normalizationCommAlgCat w.val.toValuationSubring Ω₂))
          (_hR₂ : ∀ w, (R₂ w).IsMaximal) (w : M.openBoundaryPlaces j₁),
          let I₁ := (genericPlaceInertia U₁ w.val (R₁ w)).map
            (proPMetabelianMk ell (Aut (fiber u₁))).toMonoidHom
          let I₂ := (genericPlaceInertia U₂ (τ w).val (R₂ (τ w))).map
            (proPMetabelianMk ell (Aut (fiber u₂))).toMonoidHom
          ∃ d, (I₁.map Ψ.toMonoidHom).map (MulAut.conj d).toMonoidHom = I₂ := by
  intro M hM
    U₁ V₁ jV₁ hjV₁ j₁ hOpen₁ hj₁ hV₁ AFV₁ AKV₁ AFU₁ AV₁ A₁' AK₁ hVΩ₁ hUΩ₁ hKΩ₁ cV₁
    hAlg₁ hSepU₁ lab₁ QV₁ hQV₁ Q₁ hQ₁ u₁ v₁ t₁ q₁ r₁ qV₁ F₁ A₁ J₁ b₁
    U₂ V₂ jV₂ hjV₂ j₂ hOpen₂ hj₂ hV₂ AFV₂ AKV₂ AFU₂ AV₂ A₂' AK₂ hVΩ₂ hUΩ₂ hKΩ₂ cV₂
    hAlg₂ hSepU₂ lab₂ QV₂ hQV₂ Q₂ hQ₂ u₂ v₂ t₂ q₂ r₂ qV₂ F₂ A₂ J₂ b₂
    hp₁ hp₂ S₁ S₂ c₁ c₂ δ₁ δ₂ hc₁ hc₂ hmk₁ hmk₂ Φ Ψ
  have h₁ := alignedRationalModel_boundaryParameter_mk k E κ f₁ s₁ hs₁ B₁ Ω₁ ell
    hp₁ (fun x => (S₁.equiv x).val) c₁ hmk₁
  have h₂ := alignedRationalModel_boundaryParameter_mk k E κ f₂ s₂ hs₂ B₂ Ω₂ ell
    hp₂ (fun x => (S₂.equiv x).val) c₂ hmk₂
  obtain ⟨τ, hτ⟩ := markedModelPreimage_original_inertiaCorrespondence E κ s₁ s₂ hs₁ hs₂ Ω₁ Ω₂ ell
    r₁ r₂ H i hi Φ A₁ A₂ S₁ S₂ lab₁ lab₂ (fun w => (b₁ w).val) (fun w => (b₂ w).val)
    J₁ J₂ c₁ c₂ δ₁ δ₂ hc₁ hc₂
    (fun w => range_membership_of_eq (b₁ w).val.toMonoidHom (J₁ w) (b₁ w).property)
    (fun w => range_membership_of_eq (b₂ w).val.toMonoidHom (J₂ w) (b₂ w).property) h₁ h₂
  refine ⟨τ, ?_⟩
  intro C₁ hC₁ C₂ hC₂ AC₁ AC₂ cTower₁ cTower₂ sepC₁ sepC₂ R₁ hR₁ R₂ hR₂ w I₁ I₂
  subst C₁ C₂
  let w' := τ w
  let : (R₁ w).IsMaximal := hR₁ w
  let : (R₂ w').IsMaximal := hR₂ w'
  let m₁ := proPMetabelianMk ell (Aut (fiber u₁))
  let m₂ := proPMetabelianMk ell (Aut (fiber u₂))
  have hsurj₁ : Function.Surjective (algebraMap (RatFunc κ) U₁.functionField) :=
    j₁.functionFieldRingEquivOfIsOpenImmersion.surjective.comp M.ffEquiv.surjective
  have hsurj₂ : Function.Surjective (algebraMap (RatFunc κ) U₂.functionField) :=
    j₂.functionFieldRingEquivOfIsOpenImmersion.surjective.comp M.ffEquiv.surjective
  apply exists_matched_conjugates Ψ.toMonoidHom (J₁ w) I₁ (J₂ w') I₂
  · exact map_inertia_conjugate_at_prime U₁ w.val (Q₁ w) (R₁ w) hsurj₁ m₁.toMonoidHom
  · exact map_inertia_conjugate_at_prime U₂ w'.val (Q₂ w') (R₂ w') hsurj₂ m₂.toMonoidHom
  · exact hτ w

end AnabelianGeometry.WeightFiltration
