module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicRecoveryInputs

/-! # Original inertia parameters on the matched cyclic covers -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicCurve AlgebraicCurve.RationalFunctionField AlgebraicCurve.CurveModel.OpenKummer
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.WeightFiltration
open AnabelianGeometry.ArithmeticIsomorphisms
open AnabelianGeometry.GeometricFundamentalGroup
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open SchemeTheory
open scoped RatFunc Pointwise

namespace AnabelianGeometry.KummerTheory

attribute [local instance] Classical.decEq Classical.propDecidable
  MvPolynomial.gradedAlgebra Polynomial.algebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj
  rationalConfigurationGeometricFieldAlgebra rationalConfigurationGeometricConstantAlgebra
  normalizationCommAlgGaloisAction
  rationalConfigurationOriginalFieldAlgebra rationalConfigurationOriginalConstantAlgebra
  rationalConfigurationOriginalFieldExtensionAlgebra placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower absolutePlaceNormalizationAction
  Place.instIsFractionRingIntegralClosureAt Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  Place.placeOfPrimeAlgebra Place.placeOfPrimeIsScalarTower
  Place.placeOfPrimeIsLocalization finiteNormalizationPlaceAmbientTower

attribute [local instance] splitCompleteGeometricOpen compactSplitCompleteKernel

private theorem retainedRepresentative_eq_of_geometric
    {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Group G₂] [Group H₁] [Group H₂]
    (Φ : H₁ ≃* H₂) (e : G₁ ≃* G₂)
    (ι₁ : G₁ →* H₁) (ι₂ : G₂ →* H₂) (hι : ∀ g, Φ (ι₁ g) = ι₂ (e g))
    {g₁ : G₁} {g₂ : G₂} {x : H₁} {y : H₂}
    (hG : e g₁ = g₂) (hx : x = ι₁ g₁) (hy : y = ι₂ g₂) : Φ x = y :=
  (congrArg Φ hx).trans ((hι g₁).trans ((congrArg ι₂ hG).trans hy.symm))

private theorem cyclicCover_pullback_square
    {X Y : Scheme} (b : Y ⟶ X) (A : FiniteEtale X) (G : FiniteEtale Y)
    (J : G ≅ (FiniteEtale.pullback b).obj A) :
    G.hom ≫ b = (J.hom.left ≫ pullback.fst A.hom b) ≫ A.hom := by
  have h : J.hom.left ≫ pullback.snd A.hom b = G.hom := J.hom.w
  exact (congrArg (· ≫ b) h.symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (J.hom.left ≫ ·) (pullback.condition (f := A.hom) (g := b)).symm).trans
        (Category.assoc _ _ _).symm))

private theorem nativeCyclic_inertiaRepresentatives_of_prime
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [IsAlgClosed Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s S : Finset (Projectivization k (k × k))) (hs : 3 ≤ S.card)
    (p : ℕ) [Fact p.Prime] (n : ℕ+)
    (A : FiniteEtale (rationalConfigurationOpen s : Scheme)) [IsConnected A]
    (G : FiniteEtale (originalFieldGeometricScheme k κ s)) [IsConnected G]
    (J : A.left ≅ (rationalConfigurationOpen S : Scheme)) :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let F := (rationalConfigurationOpen s).ι ≫ π k 1
    let Φ := Spec.map (CommRingCat.ofHom (algebraMap k κ))
    let b := pullback.snd Φ F
    ∀ (Jg : G ≅ (FiniteEtale.pullback b).obj A),
    let q : G.left ⟶ A.left := Jg.hom.left ≫ pullback.fst A.hom b
    let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    let : Algebra κ G.left.functionField :=
      ((algebraMap Y.functionField G.left.functionField).comp
        (algebraMap κ Y.functionField)).toAlgebra
    let : Algebra Y.functionField Ω := rationalConfigurationCyclicBaseAmbientAlgebra k κ Ω s n n.pos
    let : IsAlgClosure Y.functionField Ω := rationalConfigurationCyclicBaseAmbient_isAlgClosure
      k κ Ω s n n.pos
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ S Ω
    let : IsAlgClosure (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure k κ S Ω
    let : CharZero Y.functionField := Algebra.charZero_of_charZero (R := κ) (A := Y.functionField)
    let : IsSepClosure Y.functionField Ω := inferInstance
    let η := rationalConfigurationArithmeticBasePoint k κ s Ω
    let ηS := rationalConfigurationArithmeticBasePoint k κ S Ω
    let proj := rationalConfigurationArithmeticProjection k κ s Ω
    let mA := (arithmeticProPMetabelianMk p proj).toMonoidHom
    let mG := (proPMetabelianMk p (rationalConfigurationGeometricGroup k κ s Ω)).toMonoidHom
    let mAbs := mG.comp (absoluteGenericGaloisToFundamentalGroup Y Ω)
    let Eg := rationalConfigurationRetainedKernelEquiv k κ s Ω p
    let ι := (rationalConfigurationRetainedProjection k κ s Ω p).toMonoidHom.ker.subtype.comp
      Eg.toMonoidHom
    ∀ (hq : DenseRange q) (C₀ : RatFunc k ≃+* A.left.functionField)
      (C : RatFunc κ ≃ₐ[κ] G.left.functionField),
    let : Algebra A.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀
    let : Algebra G.left.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C.toRingEquiv
    let x := A.left.genericExtensionMorphism Ω
    let xG := G.left.genericExtensionMorphism Ω
    ∀ [IsScalarTower Y.functionField G.left.functionField Ω] [IsSepClosure G.left.functionField Ω]
      (_hOver : J.hom ≫ ((rationalConfigurationOpen S).ι ≫ ProjSpace.π k 1) = A.hom ≫ F)
      (_hCoeff : C.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) =
        (q.denseFieldMap hq).comp C₀.toRingHom)
      (hx : x ≫ A.hom = η) (hz : x ≫ J.hom = ηS)
      (_hGPoint : xG ≫ G.hom = Y.genericExtensionMorphism Ω)
      (a₀ a : (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart k κ S)) (_ha : a₀ = a)
      (w : Place κ G.left.functionField)
      (_hw : w = Place.congrRingEquiv C.toRingEquiv C.commutes a₀.val)
      (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)) [_maxR : R.IsMaximal]
      (b' : (primeToRootsSystem κ κ).inverseLimit)
      (c : (primeToRootsSystem κ κ).inverseLimit ⧸
        proCResidualCore (FiniteGroupClass.pGroup p) (primeToRootsSystem κ κ).inverseLimit)
      (_hc : (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) _) b') = c),
    let _γ := actualNormalizationInertiaElement w.toValuationSubring G.left.functionField Ω R
      (placeInertiaConstantRootsEquiv κ G.left.functionField Ω w R b')
    let iA := (pointedFundamentalGroupHom A.hom x η hx).toMonoidHom
    let fRaw := (pointedFundamentalGroupHom J.hom x ηS hz).toMonoidHom
    ∃ (θ : π₁ᵉᵗ(x)) (v : rationalConfigurationGeometricGroup k κ S Ω),
      mA (iA θ) = ι (mAbs
        (coverInertiaParameterRestriction κ Y.functionField G.left.functionField Ω w R b')) ∧
      fRaw θ = rationalConfigurationGeometricInclusion k κ S Ω v ∧
      TopologicalAbelianization.mk _ (rationalConfigurationProPProjection k κ S Ω p v) =
        rationalConfigurationPrimaryBoundaryHom k κ S Ω p a c := by
  intro X Y F Φ b Jg q intA intG algA algG constG ambientY closeY ambientX ambientS closeS
    charY sepY η ηS proj mA mG mAbs Eg ι hq C₀ C ambientA ambientG x xG towerG sepG
    hOver hCoeff hx hz hGPoint a₀ a ha w hw R maxR b' c hc γ iA fRaw
  subst a₀
  let : Algebra A.left.functionField G.left.functionField := (q.denseFieldMap hq).toAlgebra
  have hqPoint := geometricCyclicCoverAmbient_arithmetic_point k κ Ω q hq C₀ C.toRingEquiv hCoeff
  let : IsScalarTower A.left.functionField G.left.functionField Ω := hqPoint.1
  obtain ⟨Jκ, hJκ, hJκconst⟩ := exists_commonCover_model_baseChange Φ F _ A G Jg J hOver
  have hIts := rationalConfiguration_sharedCyclicGeometricModel_point k κ Ω s S n n.pos
    G J q Jκ xG x hqPoint.2 hJκ hJκconst hz hGPoint
  let supp := rationalConfigurationOriginalField_suppliers k κ s Ω
  let : Algebra k A.left.functionField :=
    ((algebraMap X.functionField A.left.functionField).comp
      (algebraMap k X.functionField)).toAlgebra
  let : IsAlgClosure X.functionField Ω := supp.2.2.2.1
  have hy : X.genericExtensionMorphism Ω = η := supp.2.2.2.2.2.1.symm
  let : IsScalarTower X.functionField A.left.functionField Ω :=
    finiteEtale_ambientTower_of_point A Ω (hx.trans hy.symm)
  let : IsSepClosure A.left.functionField Ω :=
    isSepClosure_of_algebraicAmbientTower (k := k) (F := X.functionField)
  let θ := absoluteGenericGaloisToFundamentalGroup A.left Ω
    (γ.restrictScalars A.left.functionField)
  let v := pointedFundamentalGroupHom Jκ.hom xG _ hIts
    (absoluteGenericGaloisToFundamentalGroup G.left Ω γ)
  have hChart := (geometricCyclicCoverAmbient_map κ Ω C.toRingEquiv).trans
    (rationalConfigurationSharedAmbient_map k κ S Ω).symm
  have hRep := rationalConfiguration_nativeCyclicRawInertia_of_commonChart
    k κ S hs Ω p a (G := G.left) (A := A.left) q Jκ J C
      hJκ hIts hz hqPoint.2 hChart w hw R b'
  have hSq : G.hom ≫ b = q ≫ A.hom := cyclicCover_pullback_square b A G Jg
  have hBase := nativeCyclicCover_absoluteRepresentative_into_base Ω
    (G := G.left) (A := A.left) (X := Y) (Y := X)
    q G.hom A.hom b hSq η hqPoint.2 hGPoint hx rfl γ
  let incl := rationalConfigurationGeometricInclusion k κ s Ω
  have hι (g) : ι (mG g) = mA (incl g) :=
    geometricProPMetabelianKernelEquiv_apply_mk k κ X F (Y.genericExtensionMorphism Ω) p g
  have hc' := congrArg (fun z => rationalConfigurationPrimaryBoundaryHom k κ S Ω p a z) hc
  exact ⟨θ, v, (congrArg mA hBase).trans (hι _).symm, hRep.1, hRep.2.trans hc'⟩

private theorem markedCoverInertia_of_fiberCenters
    (k F₁ F₂ L₁ L₂ Ω₁ Ω₂ : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Field F₁] [Field F₂] [Field L₁] [Field L₂] [Field Ω₁] [Field Ω₂]
    [Algebra k F₁] [Algebra k F₂] [Algebra k L₁] [Algebra k L₂]
    [Algebra k Ω₁] [Algebra k Ω₂] [Algebra F₁ L₁] [Algebra F₂ L₂]
    [IsScalarTower k F₁ L₁] [IsScalarTower k F₂ L₂]
    [FiniteDimensional F₁ L₁] [FiniteDimensional F₂ L₂]
    [Algebra.IsSeparable F₁ L₁] [Algebra.IsSeparable F₂ L₂]
    [Algebra F₁ Ω₁] [Algebra F₂ Ω₂] [Algebra L₁ Ω₁] [Algebra L₂ Ω₂]
    [IsScalarTower F₁ L₁ Ω₁] [IsScalarTower F₂ L₂ Ω₂]
    [IsScalarTower k F₁ Ω₁] [IsScalarTower k F₂ Ω₂]
    [IsScalarTower k L₁ Ω₁] [IsScalarTower k L₂ Ω₂]
    [IsSepClosure F₁ Ω₁] [IsSepClosure F₂ Ω₂] [IsSepClosure L₁ Ω₁] [IsSepClosure L₂ Ω₂]
    [_root_.IsGalois F₁ L₁] [_root_.IsGalois F₂ L₂]
    [IsCurveOver k F₁] [IsCurveOver k F₂] [IsCurveOver k L₁] [IsCurveOver k L₂]
    (v₁ : Place k F₁) (v₂ : Place k F₂)
    (μ : Gal(L₁/F₁) ≃* Gal(L₂/F₂))
    (τ : Place.galoisPlaceFiber (L := L₁) v₁ ≃ Place.galoisPlaceFiber (L := L₂) v₂)
    (w : Place.galoisPlaceFiber (L := L₁) v₁)
    (Q₁ : Ideal (normalizationCommAlgCat v₁.toValuationSubring Ω₁))
    (Q₂ : Ideal (normalizationCommAlgCat v₂.toValuationSubring Ω₂))
    [Q₁.IsMaximal] [Q₂.IsMaximal]
    (σ₁ : Gal(Ω₁/F₁)) (σ₂ : Gal(Ω₂/F₂)) :
    let P₁ := Place.fiberCenter L₁ v₁ w.property
    let P₂ := Place.fiberCenter L₂ v₂ (τ w).property
    let Q₁raw : Ideal (integralClosure v₁.toValuationSubring Ω₁) := Q₁
    let Q₂raw : Ideal (integralClosure v₂.toValuationSubring Ω₂) := Q₂
    let : IsScalarTower v₁.toValuationSubring L₁ Ω₁ := IsScalarTower.to₁₃₄ _ F₁ L₁ Ω₁
    let : IsScalarTower v₂.toValuationSubring L₂ Ω₂ := IsScalarTower.to₁₃₄ _ F₂ L₂ Ω₂
    ∀ (_hCenter₁ : P₁.asIdeal = absoluteNormalizationPrimeContraction (L := L₁) (σ₁ • Q₁raw))
      (_hCenter₂ : P₂.asIdeal = absoluteNormalizationPrimeContraction (L := L₂) (σ₂ • Q₂raw)),
    ∀ {H₁ H₂ R : Type*} [Group H₁] [Group H₂] [Group R]
    (m₁ : Gal(Ω₁/F₁) →* H₁) (m₂ : Gal(Ω₂/F₂) →* H₂)
    (e : H₁ ≃* H₂) (d : H₂) (_hs : m₂ σ₂ = e (m₁ σ₁) * d⁻¹)
    (q : (primeToRootsSystem k k).inverseLimit →* R) (u : R ≃* R)
    (a₁ : R → H₁) (a₂ : R → H₂)
    (_h₁ : ∀ b, m₁ (actualNormalizationInertiaElement v₁.toValuationSubring F₁ Ω₁ Q₁
      (placeInertiaConstantRootsEquiv k F₁ Ω₁ v₁ Q₁ b)) = a₁ (q b))
    (_h₂ : ∀ b, m₂ (actualNormalizationInertiaElement v₂.toValuationSubring F₂ Ω₂ Q₂
      (placeInertiaConstantRootsEquiv k F₂ Ω₂ v₂ Q₂ b)) = a₂ (q b))
    (_hu : ∀ b, d * e (a₁ b) * d⁻¹ = a₂ (u b)),
    let w₁ := Place.placeOfPrime P₁
    let w₂ := Place.placeOfPrime P₂
    let R₁ := translatedCoverNormalizationPrime v₁ P₁ Q₁ σ₁
    let R₂ := translatedCoverNormalizationPrime v₂ P₂ Q₂ σ₂
    ∃ (hR₁ : R₁.IsMaximal) (hR₂ : R₂.IsMaximal),
      let : R₁.IsMaximal := hR₁
      let : R₂.IsMaximal := hR₂
      ∀ b₁ b₂ : (primeToRootsSystem k k).inverseLimit, u (q b₁) = q b₂ →
        e (m₁ (coverInertiaParameterRestriction k F₁ L₁ Ω₁ w₁ R₁ b₁)) =
        m₂ (coverInertiaParameterRestriction k F₂ L₂ Ω₂ w₂ R₂ b₂) := by
  intro P₁ P₂ Q₁raw Q₂raw tower₁ tower₂ hCenter₁ hCenter₂
    H₁ H₂ R grp₁ grp₂ grpR m₁ m₂ e d hs q u a₁ a₂ h₁ h₂ hu w₁ w₂ R₁ R₂
  let center₁ : Place.galoisPlaceFiber (L := L₁) v₁ :=
    ⟨w₁, Place.restrict_placeOfPrime P₁⟩
  let center₂ : Place.galoisPlaceFiber (L := L₂) v₂ :=
    ⟨w₂, Place.restrict_placeOfPrime P₂⟩
  have hram := markedCoverPlaceFiber_ramificationIndex_eq v₁ v₂ μ τ center₁ center₂
  let contract₁ := absoluteNormalizationPrimeContraction (A := v₁.toValuationSubring)
    (L := L₁) (Omega := Ω₁)
  let contract₂ := absoluteNormalizationPrimeContraction (A := v₂.toValuationSubring)
    (L := L₂) (Omega := Ω₂)
  have hP₁ := hCenter₁.trans
    (congrArg contract₁ (nativeNormalizationPrime_smul_eq_fractionField_smul v₁ Q₁ σ₁)).symm
  have hP₂ := hCenter₂.trans
    (congrArg contract₂ (nativeNormalizationPrime_smul_eq_fractionField_smul v₂ Q₂ σ₂)).symm
  exact markedNormalizationCoverInertia_parameter k F₁ F₂ L₁ L₂ Ω₁ Ω₂
    v₁ v₂ P₁ P₂ Q₁ Q₂ σ₁ σ₂ hP₁ hP₂ hram m₁ m₂ e d hs q u a₁ a₂ h₁ h₂ hu

/-- The same matched cover primes yield the raw arithmetic
representatives of the corresponding inertia parameters. -/
theorem splitCyclic_inertia_of_matched_covers
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (τ : s ≃ t) (a b c : s)
    (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint) (hc : c.val = affinePoint 1)
    (p r : ℕ) [Fact p.Prime] (hm : 2 < p ^ r) [HasEnoughRootsOfUnity k (p ^ r)] :
    MatchedCyclicCovers k κ Ω s t τ a b c p r (fun _ I _ => I) := by
  unfold MatchedCyclicCovers
  intro n closedΩ geom₁ geom₂ close₁ close₂ Φ hΦ I r₁ roots Z R top
    X₁ X₂ Y₁ Y₂ F₁ F₂ M M₀ yA₁ yA₂ πA₁ πA₂ j₁ j₂ hj₁ hj₂ u₁ u₂ w₁ w₂ A₁ A₂
    χ₁ χ₂ T₁ T₂ hact₁ hact₂ e u hμ hχ S T J₁ J₂ hJ₁ hJ₂
    connA₁ connA₂ intA₁ intA₂ i₁ i₂ C₀₁ C₀₂ ambA₁ ambA₂ algA₁ algA₂ x₁ x₂
    ϕ b₁ b₂ hUnit G₁ G₂ hPower₁ hPower₂ hx₁ hx₂ E₁ E₂ hS hroots₁ Jg₁ Jg₂ hg₁ hg₂
    galG₁ galG₂ intG₁ intG₂ algG₁ algG₂ constG₁ constG₂ towerG₁ towerG₂
    finG₁ finG₂ fldGalG₁ fldGalG₂ ambX₁ ambX₂ q₁ q₂ e₁ e₂ p₁ p₂ W₁ W₂
    curveY₁ curveY₂ charY₁ charY₂ sepY₁ sepY₂ y₁ y₂ mG₁ mG₂ eG nz power
    hq₁ hq₂ z₁ z₂ v₁ v₂ C₁ C₂ modelAmb₁ modelAmb₂
    hz₁ hz₂ hzA₁ hzA₂ hCoeff₁ hCoeff₂ hGPower₁ hGPower₂ hGΩ₁ hGΩ₂ labels N hNative hFinite hInfinite
    closureS closureT ηS ηT iA₁ iA₂ fRaw gRaw τY εS εT τB decomp inertia
  have hAff₁ (i : I) : i.val.val = affinePoint (r₁ i) :=
    rationalConfiguration_normalizedLabel_eq_affinePoint_crossRatio s a b c ha hb hc
      i.val i.property
  let : IsCurveOver κ G₁.left.functionField :=
    nativeCyclic_isCurveOver_of_coverChart C₁
  let : IsCurveOver κ G₂.left.functionField :=
    nativeCyclic_isCurveOver_of_coverChart C₂
  let : Algebra G₁.left.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C₁.toRingEquiv
  let : Algebra G₂.left.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C₂.toRingEquiv
  let coverPoint₁ := finiteEtale_ambientPoint_of_fiberAlgebra G₁ Ω v₁
  let coverPoint₂ := finiteEtale_ambientPoint_of_fiberAlgebra G₂ Ω v₂
  let hGPoint₁ := coverPoint₁ hGΩ₁
  let hGPoint₂ := coverPoint₂ hGΩ₂
  let : IsScalarTower Y₁.functionField G₁.left.functionField Ω := hGPoint₁.1
  let : IsScalarTower Y₂.functionField G₂.left.functionField Ω := hGPoint₂.1
  let : IsSepClosure G₁.left.functionField Ω :=
    isSepClosure_of_algebraicAmbientTower (k := κ) (F := Y₁.functionField)
  let : IsSepClosure G₂.left.functionField Ω :=
    isSepClosure_of_algebraicAmbientTower (k := κ) (F := Y₂.functionField)
  have hBase₁ (d : I) : W₁ d.val = Place.congrRingEquiv e₁.toRingEquiv e₁.commutes
      (placeOfPoint κ (algebraMap k κ (r₁ d))) :=
    rationalConfiguration_reparametrizedBoundaryPlace_of_affineLabel k k κ s d.val (r₁ d) (hAff₁ d)
  have hBaseInf : W₁ b = Place.congrRingEquiv e₁.toRingEquiv e₁.commutes (placeInfty κ) := by
    change Place.congrRingEquiv e₁.toRingEquiv e₁.commutes (p₁ b).val = _
    exact congrArg (Place.congrRingEquiv e₁.toRingEquiv e₁.commutes)
      (rationalConfiguration_boundaryPlace_of_infinityLabel k κ s b hb)
  have hSelected (a : S) := matchedNativeCyclicPlace_of_coverLabel s S T b E₁ E₂
    labels.matching labels.projective n ((u : ℤ_[p]).toZModPow r).val r₁
    e₁ C₁ C₂ hGPower₁ W₁ W₂ N hS hroots₁ hBase₁ hBaseInf hFinite
    (fun w => (hInfinite w).2) a
  let aG₁ := absoluteGenericGaloisToFundamentalGroup Y₁ Ω
  let aG₂ := absoluteGenericGaloisToFundamentalGroup Y₂ Ω
  let mAbs₁ := mG₁.comp aG₁
  let mAbs₂ := mG₂.comp aG₂
  have hSurj₁ : Function.Surjective mAbs₁ :=
    ((continuousToMaxSolvQuot_surjective _ 2).comp (QuotientGroup.mk'_surjective _)).comp
      (absoluteGenericGaloisToFundamentalGroup_surjective Y₁ Ω)
  have hSurj₂ : Function.Surjective mAbs₂ :=
    ((continuousToMaxSolvQuot_surjective _ 2).comp (QuotientGroup.mk'_surjective _)).comp
      (absoluteGenericGaloisToFundamentalGroup_surjective Y₂ Ω)
  let mA₁ := (arithmeticProPMetabelianMk p πA₁).toMonoidHom
  let mA₂ := (arithmeticProPMetabelianMk p πA₂).toMonoidHom
  let Eg₁ := rationalConfigurationRetainedKernelEquiv k κ s Ω p
  let Eg₂ := rationalConfigurationRetainedKernelEquiv k κ t Ω p
  let ι₁ := (rationalConfigurationRetainedProjection k κ s Ω p).toMonoidHom.ker.subtype.comp
    Eg₁.toMonoidHom
  let ι₂ := (rationalConfigurationRetainedProjection k κ t Ω p).toMonoidHom.ker.subtype.comp
    Eg₂.toMonoidHom
  have hIntertwine (g) : Φ (ι₁ g) = ι₂ (eG g) :=
    (congrArg Subtype.val (Eg₂.apply_symm_apply
      (kernelContinuousMulEquiv Φ (rationalConfigurationRetainedProjection k κ s Ω p).toMonoidHom
        (rationalConfigurationRetainedProjection k κ t Ω p).toMonoidHom hΦ (Eg₁ g)))).symm
  let hCoeffΩ := (algebraMap (RatFunc κ) Ω).comp (algebraMap κ (RatFunc κ))
  let : Algebra κ Ω := hCoeffΩ.toAlgebra
  let : IsScalarTower κ Y₁.functionField Ω :=
    IsScalarTower.of_algebraMap_eq'
      (rationalConfigurationCyclicBaseAmbient_constants k κ Ω s n n.pos).symm
  let : IsScalarTower κ Y₂.functionField Ω :=
    IsScalarTower.of_algebraMap_eq'
      (rationalConfigurationCyclicBaseAmbient_constants k κ Ω t n n.pos).symm
  let : IsScalarTower κ G₁.left.functionField Ω := IsScalarTower.to₁₃₄ κ Y₁.functionField _ Ω
  let : IsScalarTower κ G₂.left.functionField Ω := IsScalarTower.to₁₃₄ κ Y₂.functionField _ Ω
  dsimp only [inertia]
  unfold NativeCyclicRawInertia
  intro a z
  let aS := εS.symm a
  have haS : εS aS = a := εS.apply_symm_apply a
  obtain ⟨d, w, hw, hwt⟩ := hSelected aS
  let w' := (N d).placeMatching w
  obtain ⟨Q₁, Q₂, hMax₁, hMax₂, hQ₁, hQ₂, δ, hδ, hTrack⟩ := hNative d
  let : Q₁.IsMaximal := hMax₁
  let : Q₂.IsMaximal := hMax₂
  let lifts := nativeCyclic_primeLifts_of_fixedMatching (k := κ) G₁ G₂ hg₁ hg₂ v₁ v₂ mG₁ mG₂
    (rationalConfigurationNamedKummerCharacter k κ s Ω n w₁)
    (rationalConfigurationNamedKummerCharacter k κ t Ω n w₂) eG power
  let atPrimes := lifts (W₁ d) (W₂ d) Q₁ Q₂ δ
  let atAmbient := atPrimes hGΩ₁ hGΩ₂ hSurj₁ hSurj₂
  let atMatching := atAmbient (N d).placeMatching
  obtain ⟨μ, σ₁, σ₂, hσ, hCenter₁, hCenter₂⟩ := atMatching hTrack w
  let : IsScalarTower (W₁ d).toValuationSubring G₁.left.functionField Ω :=
    IsScalarTower.to₁₃₄ _ Y₁.functionField _ Ω
  let : IsScalarTower (W₂ d).toValuationSubring G₂.left.functionField Ω :=
    IsScalarTower.to₁₃₄ _ Y₂.functionField _ Ω
  let P₁' := Place.fiberCenter G₁.left.functionField (W₁ d) w.property
  let P₂' := Place.fiberCenter G₂.left.functionField (W₂ d) w'.property
  let w₁' := Place.placeOfPrime P₁'
  let w₂' := Place.placeOfPrime P₂'
  have hW₁ : w₁' = w.val :=
    Place.eq_of_fiberCenter_eq (Place.restrict_placeOfPrime P₁') w.property
      (Place.fiberCenter_placeOfPrime P₁')
  have hW₂ : w₂' = w'.val :=
    Place.eq_of_fiberCenter_eq (Place.restrict_placeOfPrime P₂') w'.property
      (Place.fiberCenter_placeOfPrime P₂')
  let Q₁' : Ideal (normalizationCommAlgCat (W₁ d).toValuationSubring Ω) := Q₁
  let Q₂' : Ideal (normalizationCommAlgCat (W₂ d).toValuationSubring Ω) := Q₂
  let : Q₁'.IsMaximal := hMax₁
  let : Q₂'.IsMaximal := hMax₂
  let roots := (primeToRootsSystem κ κ).inverseLimit
  let q := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) roots)
  let u' := primaryRootsPadicUnitMulEquiv κ p e u
  let B₁ := (rationalConfigurationMetabelianBoundaryParameter k κ s hs Ω p (p₁ d)).val
  let B₂ := (rationalConfigurationMetabelianBoundaryParameter k κ t ht Ω p (p₂ d)).val
  let cyclicUnit := rationalConfiguration_originalCyclicBoundaryUnit_of_primary k κ s t hs ht Ω Ω p
  let forPhi := cyclicUnit Φ hΦ
  let atBoundary := forPhi (p₁ d) (p₂ d) δ
  let withInertia := atBoundary hδ
  let withParameter := withInertia e u
  have hUnit := withParameter (hμ d)
  have hBasePar₁ := rationalConfigurationMetabelianBoundaryParameter_eq_actual_parameter
    k κ s hs Ω p (p₁ d) Q₁' hMax₁ hQ₁
  have hBasePar₂ := rationalConfigurationMetabelianBoundaryParameter_eq_actual_parameter
    k κ t ht Ω p (p₂ d) Q₂' hMax₂ hQ₂
  let compareInertia := markedCoverInertia_of_fiberCenters
    κ Y₁.functionField Y₂.functionField G₁.left.functionField G₂.left.functionField Ω Ω
  let atPrimes := compareInertia (W₁ d) (W₂ d) μ (N d).placeMatching w Q₁' Q₂' σ₁ σ₂
  let atCenters := atPrimes hCenter₁ hCenter₂ mAbs₁ mAbs₂ eG δ hσ q u'
  let atParameters := atCenters B₁ B₂ hBasePar₁ hBasePar₂
  obtain ⟨hR₁, hR₂, hIn⟩ := atParameters hUnit
  let R₁ := translatedCoverNormalizationPrime (W₁ d) P₁' Q₁' σ₁
  let R₂ := translatedCoverNormalizationPrime (W₂ d) P₂' Q₂' σ₂
  let : R₁.IsMaximal := hR₁
  let : R₂.IsMaximal := hR₂
  obtain ⟨b₁', b₂', hb₁', hb₂', hPair⟩ := exists_primaryRoots_parameter_pair κ p e u z
  let pT := τB a
  have hcard := labels.card_ge_three hm
  let local₁ := nativeCyclic_inertiaRepresentatives_of_prime k κ Ω s S hcard.1 p n A₁ G₁ J₁ Jg₁
  let local₂ := nativeCyclic_inertiaRepresentatives_of_prime k κ Ω t T hcard.2 p n A₂ G₂ J₂ Jg₂
  let withChart₁ := local₁ hq₁ C₀₁ C₁ hJ₁ hCoeff₁ hx₁ hz₁ hGPoint₁.2
  let withChart₂ := local₂ hq₂ C₀₂ C₂ hJ₂ hCoeff₂ hx₂ hz₂ hGPoint₂.2
  let pS := εS aS
  let pT' := εT (τY aS)
  have hpT : pT' = pT := rfl
  obtain ⟨θ₁, v₁', hBase₁, hRep₁, hPar₁⟩ :=
    withChart₁ pS a haS w₁' (hW₁.trans hw) R₁ (_maxR := hR₁) b₁'
      (e (Multiplicative.ofAdd z)) hb₁'
  obtain ⟨θ₂, v₂', hBase₂, hRep₂, hPar₂⟩ :=
    withChart₂ pT' pT hpT w₂' (hW₂.trans hwt) R₂ (_maxR := hR₂) b₂'
      (e (Multiplicative.ofAdd ((u : ℤ_[p]) * z))) hb₂'
  refine ⟨θ₁, θ₂, v₁', v₂', ?_, hRep₁, hRep₂, hPar₁, ?_⟩
  swap
  · with_reducible exact hPar₂
  · exact retainedRepresentative_eq_of_geometric Φ.toMulEquiv eG ι₁ ι₂ hIntertwine
      (hIn b₁' b₂' hPair) hBase₁ hBase₂

end AnabelianGeometry.KummerTheory
