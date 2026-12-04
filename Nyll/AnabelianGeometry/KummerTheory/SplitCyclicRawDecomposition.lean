module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.SplitCyclicRecoveryInputs

/-! # Arithmetic decomposition on the matched cyclic covers -/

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
  MvPolynomial.gradedAlgebra Polynomial.algebra projectiveSpace_isIntegral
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

private theorem samePlace_map_conj {G H : Type*} [Group G] [Group H]
    (f : G →* H) (D : Subgroup G) (x : G) :
    (D.map (MulAut.conj x).toMonoidHom).map f =
      (D.map f).map (MulAut.conj (f x)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  apply congrArg (fun h => D.map h)
  apply MonoidHom.ext
  intro z
  change f (x * z * x⁻¹) = f x * f z * (f x)⁻¹
  rw [map_mul, map_mul, map_inv]

private def nativeCyclic_arithmeticBoundaryPlace
    (k κ : Type) [Field k] [CharZero k] [Field κ] [IsAlgClosed κ]
    [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k))) (d : s) :
    Place k (rationalConfigurationOpen s : Scheme).functionField :=
  let c : RatFunc k ≃ₐ[k] (rationalConfigurationOpen s : Scheme).functionField :=
    AlgEquiv.ofRingEquiv (f := rationalConfigurationArithmeticFunctionFieldEquiv k s) (fun _ => rfl)
  let v := rationalConfigurationBoundaryPlace k κ s d
  let w := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s v).choose
  Place.congrRingEquiv c.toRingEquiv c.commutes w

private def nativeCyclic_arithmeticDecomposition
    (k κ Ω : Type) [Field k] [CharZero k] [Field κ] [CharZero κ]
    [Algebra k κ] [IsAlgClosed κ] [IsAlgClosure k κ] [Field Ω] [IsAlgClosed Ω]
    (s : Finset (Projectivization k (k × k))) (d : s)
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω] :
    let X := (rationalConfigurationOpen s : Scheme)
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    Ideal (normalizationCommAlgCat
      (nativeCyclic_arithmeticBoundaryPlace k κ s d).toValuationSubring Ω) →
      Subgroup (rationalConfigurationArithmeticGroup k κ s Ω) := by
  intro X ambientX Q
  let supp := rationalConfigurationOriginalField_suppliers k κ s Ω
  let : IsSepClosure X.functionField Ω := supp.2.2.2.2.1
  let x := X.genericExtensionMorphism Ω
  let y := rationalConfigurationArithmeticBasePoint k κ s Ω
  let hy : x = y := supp.2.2.2.2.2.1.symm
  let t := (pointedFundamentalGroupHom (𝟙 X) x y ((Category.comp_id x).trans hy)).toMonoidHom
  exact ((MulAction.stabilizer Gal(Ω/X.functionField) Q).map
    (absoluteGenericGaloisToFundamentalGroup X Ω)).map t

private theorem nativeCyclic_chartDecomposition_of_prime
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [IsAlgClosed Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s S : Finset (Projectivization k (k × k)))
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (n : ℕ+)
    (d : s) (a : S)
    (A : FiniteEtale (rationalConfigurationOpen s : Scheme)) [IsConnected A]
    (G : FiniteEtale (originalFieldGeometricScheme k κ s)) (hG : IsGalois G)
    (J : A.left ≅ (rationalConfigurationOpen S : Scheme)) (q : G.left ⟶ A.left)
    (hq : DenseRange q) :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let : IsGalois G := hG
    let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    let : Algebra κ G.left.functionField :=
      ((algebraMap Y.functionField G.left.functionField).comp
        (algebraMap κ Y.functionField)).toAlgebra
    let : IsScalarTower κ Y.functionField G.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra A.left.functionField G.left.functionField := (q.functionFieldMap hq).toAlgebra
    let : FiniteDimensional Y.functionField G.left.functionField :=
      finiteDimensional_functionField_of_finiteEtale_isConnected G
    let : _root_.IsGalois Y.functionField G.left.functionField :=
      isGalois_functionField_of_isGalois_finiteEtale G hG
    let : Algebra.IsSeparable Y.functionField G.left.functionField :=
      isSeparable_functionField_of_finiteEtale_isConnected G
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ S Ω
    let : IsAlgClosure (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure k κ S Ω
    let : IsCurveOver κ Y.functionField := rationalConfigurationFunctionField_isCurveOver k κ s
    let : CharZero Y.functionField := Algebra.charZero_of_charZero (R := κ) (A := Y.functionField)
    let : IsSepClosure Y.functionField Ω := inferInstance
    let e := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let pBase := rationalConfigurationBoundaryPlace k κ s d
    let pS := rationalConfigurationBoundaryPlace k κ S a
    let W := ((projectiveLineRatFuncModel κ).reparametrizeFieldBoundaryEquiv e
      (rationalConfigurationBaseChangeChart k κ s) pBase).val
    let : Algebra W.toValuationSubring Ω := placeBaseAmbientAlgebra W
    let : IsScalarTower W.toValuationSubring Y.functionField Ω := placeBaseAmbientTower W
    let η := rationalConfigurationArithmeticBasePoint k κ s Ω
    let ηS := rationalConfigurationArithmeticBasePoint k κ S Ω
    let _ca : RatFunc k ≃ₐ[k] X.functionField :=
      AlgEquiv.ofRingEquiv (f := rationalConfigurationArithmeticFunctionFieldEquiv k s)
        (fun _ => rfl)
    let _Vb := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s pBase).choose
    let VbN := nativeCyclic_arithmeticBoundaryPlace k κ s d
    let suppliers := rationalConfigurationOriginalField_suppliers k κ s Ω
    let : IsSepClosure X.functionField Ω := suppliers.2.2.2.2.1
    let yNative := X.genericExtensionMorphism Ω
    let _hy : yNative = η := suppliers.2.2.2.2.2.1.symm
    ∀ (C₀ : RatFunc k ≃+* A.left.functionField)
      (C : RatFunc κ ≃ₐ[κ] G.left.functionField),
    let : Algebra A.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀
    let : Algebra G.left.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C.toRingEquiv
    let x := A.left.genericExtensionMorphism Ω
    ∀ [IsScalarTower Y.functionField G.left.functionField Ω]
      [IsScalarTower A.left.functionField G.left.functionField Ω]
      (_hPower : ∀ z, C₀.symm (algebraMap X.functionField A.left.functionField
        (rationalConfigurationArithmeticFunctionFieldEquiv k s z)) = ratFuncPowerHom k n n.pos z)
      (_hCoeff : C.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) =
        (q.functionFieldMap hq).comp C₀.toRingHom)
      (hx : x ≫ A.hom = η) (hz : x ≫ J.hom = ηS)
      (z : (fiber (X.genericExtensionMorphism Ω)).obj A)
      (_hzA : actualFiberPointLift (X.genericExtensionMorphism Ω) A z = x)
      (w : Place.galoisPlaceFiber (L := G.left.functionField) W)
      (_hw : w.val = Place.congrRingEquiv C.toRingEquiv C.commutes pS.val)
      (R : Ideal (normalizationCommAlgCat W.toValuationSubring Ω))
      (Qa : Ideal (normalizationCommAlgCat VbN.toValuationSubring Ω)) [Qa.IsPrime]
      (_hQa : NormalizationPrimeContractsAlongAmbient Qa R),
    let : IsScalarTower W.toValuationSubring G.left.functionField Ω :=
      IsScalarTower.to₁₃₄ _ Y.functionField _ Ω
    ∀ (_hCenterN : (Place.fiberCenter G.left.functionField W w.property).asIdeal =
        absoluteNormalizationPrimeContraction (L := G.left.functionField) R),
    let iA := (pointedFundamentalGroupHom A.hom x η hx).toMonoidHom
    let fRaw := (pointedFundamentalGroupHom J.hom x ηS hz).toMonoidHom
    let D := nativeCyclic_arithmeticDecomposition k κ Ω s d Qa
    ∃ B : Subgroup π₁ᵉᵗ(x), B.map iA = D ⊓ iA.range ∧
      ∃ c : rationalConfigurationArithmeticGroup k κ S Ω,
        arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen S).ι ≫ ProjSpace.π k 1)
          ηS c = 1 ∧
        B.map fRaw = (rationalConfigurationChosenDecomposition k κ S Ω pS).map
          (MulAut.conj c).toMonoidHom := by
  intro X Y galG intA intG algA algG constG towerG algAG finG fldGalG sepG ambientX ambientS closeS
    curveY charY sepY e pBase pS W ambientW towerW η ηS ca Vb VbN suppliers sepX yNative hy
    C₀ C ambientA ambientG x scalarG scalarAG hPower hCoeff hx hz z hzA w hw R Qa hPrime
    hQa scalarWG hCenterN iA fRaw D
  let : IsScalarTower X.functionField Y.functionField Ω := suppliers.2.1
  let : Algebra k A.left.functionField :=
    ((algebraMap X.functionField A.left.functionField).comp
      (algebraMap k X.functionField)).toAlgebra
  let : IsScalarTower k X.functionField A.left.functionField := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ S Ω
  let Ca := cyclicCoverAlgebraChart n ca C₀ hPower
  let : Algebra (RatFunc k) A.left.functionField := Ca.toRingHom.toAlgebra
  have hSqBase : e.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) =
      (algebraMap X.functionField Y.functionField).comp ca.toRingHom := by
    as_aux_lemma =>
      apply RingHom.ext
      intro z
      let i := algebraMap (RatFunc k) (RatFunc κ)
      let c := ca.toRingEquiv
      change e (i z) = e (i (c.symm (c z)))
      exact (congrArg (fun z => e (i z)) (c.symm_apply_apply z)).symm
  let Va := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace
    k κ S pS).choose
  let VaN := Place.congrRingEquiv Ca.toRingEquiv Ca.commutes Va
  have hOrderBase : ∀ z, W.ord (algebraMap X.functionField Y.functionField z) =
      VbN.ord z :=
    rationalPlace_nativeChart_orders_of_matching ca e hSqBase Vb pBase.val
      (rationalConfiguration_every_boundaryPlace_exists_rationalPlace
        k κ s pBase).choose_spec.2
  have hOrderCover : ∀ z, w.val.ord
      (algebraMap A.left.functionField G.left.functionField z) = VaN.ord z := by
    as_aux_lemma =>
      intro z
      exact (congrArg (fun v : Place κ G.left.functionField =>
        v.ord (algebraMap A.left.functionField G.left.functionField z)) hw).trans
          (rationalPlace_nativeChart_orders_of_matching Ca C hCoeff Va pS.val
            (rationalConfiguration_every_boundaryPlace_exists_rationalPlace
              k κ S pS).choose_spec.2 z)
  let : IsScalarTower X.functionField A.left.functionField Ω :=
    finiteEtale_ambientTower_of_point A Ω (hx.trans hy.symm)
  have hSquareField := coverFieldCoefficientSquare_of_ambient
    X.functionField Y.functionField A.left.functionField G.left.functionField Ω
  let : FiniteDimensional X.functionField A.left.functionField :=
    finiteDimensional_functionField_of_finiteEtale_isConnected A
  have hRestrict : VaN.restrict X.functionField = VbN :=
    Place.restrict_eq_of_coverField_orders VbN W VaN w.val
      hSquareField hOrderBase hOrderCover w.property
  have hEmbed := actualFiberPointAlgebra_eq_of_genericExtension Ω A z hzA
  let : IsScalarTower (RatFunc k) A.left.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' ((congrArg
      (fun f : RatFunc κ →+* Ω => f.comp (algebraMap (RatFunc k) (RatFunc κ)))
      (rationalConfigurationSharedAmbient_map k κ S Ω)).trans
        (arithmeticCyclicCoverAmbient_map k κ Ω C₀).symm)
  exact connectedCover_actualDecomposition_of_sharedGeometricPrime k κ S Ω VbN Qa A
    z pS hEmbed (hx.trans hy.symm) η hy J hz Ca
    W w.val R hQa hRestrict w.property hCenterN hOrderBase hOrderCover

private theorem nativeCyclic_translatedArithmeticPrime
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [IsAlgClosed Ω]
    (s : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (p : ℕ) [Fact p.Prime] (d : s) :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : CharZero Y.functionField := Algebra.charZero_of_charZero (R := κ) (A := Y.functionField)
    let : IsSepClosure Y.functionField Ω := inferInstance
    let supp := rationalConfigurationOriginalField_suppliers k κ s Ω
    let : IsSepClosure X.functionField Ω := supp.2.2.2.2.1
    let e := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let pBase := rationalConfigurationBoundaryPlace k κ s d
    let W := ((projectiveLineRatFuncModel κ).reparametrizeFieldBoundaryEquiv e
      (rationalConfigurationBaseChangeChart k κ s) pBase).val
    let : Algebra W.toValuationSubring Ω := placeBaseAmbientAlgebra W
    let : IsScalarTower W.toValuationSubring Y.functionField Ω := placeBaseAmbientTower W
    let η := rationalConfigurationArithmeticBasePoint k κ s Ω
    let π := rationalConfigurationArithmeticProjection k κ s Ω
    let mA := (arithmeticProPMetabelianMk p π).toMonoidHom
    let mG := (proPMetabelianMk p (rationalConfigurationGeometricGroup k κ s Ω)).toMonoidHom
    let aG := absoluteGenericGaloisToFundamentalGroup Y Ω
    let mAbs := mG.comp aG
    let Eg := rationalConfigurationRetainedKernelEquiv k κ s Ω p
    let ι := (rationalConfigurationRetainedProjection k κ s Ω p).toMonoidHom.ker.subtype.comp
      Eg.toMonoidHom
    let I := rationalConfigurationMetabelianInertia k κ s Ω p pBase
    let VbN := nativeCyclic_arithmeticBoundaryPlace k κ s d
    let yNative := X.genericExtensionMorphism Ω
    let hy : yNative = η := supp.2.2.2.2.2.1.symm
    let _tA := (pointedFundamentalGroupHom (𝟙 X) yNative η
      ((Category.comp_id yNative).trans hy)).toMonoidHom
    ∀ (Q : Ideal (integralClosure W.toValuationSubring Ω)) (_hMax : Q.IsMaximal)
      (_hQ : (Q.inertia Gal(Ω/Y.functionField)).map aG =
        rationalConfigurationChosenInertia k κ s Ω pBase)
      (σ : Gal(Ω/Y.functionField)),
    let Qg : Ideal (normalizationCommAlgCat W.toValuationSubring Ω) := Q
    let Rg := σ • Qg
    ∃ Qa : Ideal (normalizationCommAlgCat VbN.toValuationSubring Ω), Qa.IsMaximal ∧
      NormalizationPrimeContractsAlongAmbient Qa Rg ∧
      let D := nativeCyclic_arithmeticDecomposition k κ Ω s d Qa
      D.map mA = (Subgroup.normalizer (I.map ι : Set _)).map
        (MulAut.conj (ι (mAbs σ))).toMonoidHom := by
  intro X Y ambientX charY sepY supp sepX e pBase W ambientW towerW η π mA mG aG mAbs Eg ι I
    VbN yNative hy tA Q hMax hQ σ Qg Rg
  let : Qg.IsMaximal := hMax
  have hRmax : Rg.IsMaximal := by
    change (σ • Qg).IsMaximal
    rw [Ideal.pointwise_smul_eq_comap]
    let eσ := MulSemiringAction.toRingAut Gal(Ω/Y.functionField)
      (normalizationCommAlgCat W.toValuationSubring Ω) σ
    exact Ideal.comap_isMaximal_of_surjective _ eσ.symm.surjective
  have hGeoOrig : (Qg.inertia Gal(Ω/Y.functionField)).map mAbs = I := by
    rw [normalizationCommAlg_inertia_eq_fractionFieldInertia, ← Subgroup.map_map]
    exact congrArg (fun H => H.map mG) hQ
  have hGeoTr : (Rg.inertia Gal(Ω/Y.functionField)).map mAbs =
      I.map (MulAut.conj (mAbs σ)).toMonoidHom :=
    (inertia_smul_map Qg σ mAbs).trans
      (congrArg (fun H => H.map (MulAut.conj (mAbs σ)).toMonoidHom) hGeoOrig)
  obtain ⟨Qa, hQam, hQa, _, hDimage⟩ :=
    rationalConfiguration_nativeArithmeticPrime_of_geometric k κ s hs Ω p pBase
      hy Rg hRmax (mAbs σ) hGeoTr
  let D := nativeCyclic_arithmeticDecomposition k κ Ω s d Qa
  have hDN : D.map mA =
      Subgroup.normalizer ((I.map (MulAut.conj (mAbs σ)).toMonoidHom).map ι : Set _) := by
    dsimp only [D, nativeCyclic_arithmeticDecomposition]
    rw [Subgroup.map_map _ mA tA, Subgroup.map_map]
    exact hDimage
  have hD : D.map mA = (Subgroup.normalizer (I.map ι : Set _)).map
      (MulAut.conj (ι (mAbs σ))).toMonoidHom := by
    rw [hDN, samePlace_map_conj, Subgroup.map_equiv_normalizer_eq]
  exact ⟨Qa, hQam, hQa, hD⟩

private theorem nativeCyclic_decomposition_of_prime
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [IsAlgClosed Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s S : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card)
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    (p : ℕ) [Fact p.Prime] (n : ℕ+)
    (d : s) (a : S)
    (A : FiniteEtale (rationalConfigurationOpen s : Scheme)) [IsConnected A]
    (G : FiniteEtale (originalFieldGeometricScheme k κ s)) (hG : IsGalois G)
    (J : A.left ≅ (rationalConfigurationOpen S : Scheme)) (q : G.left ⟶ A.left)
    (hq : DenseRange q) :
    let X := (rationalConfigurationOpen s : Scheme)
    let Y := originalFieldGeometricScheme k κ s
    let : IsGalois G := hG
    let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let : IsIntegral G.left := isIntegral_left_of_isConnected_finiteEtale G
    let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let : Algebra Y.functionField G.left.functionField := finiteEtaleFunctionFieldAlgebra G
    let : Algebra κ G.left.functionField :=
      ((algebraMap Y.functionField G.left.functionField).comp
        (algebraMap κ Y.functionField)).toAlgebra
    let : IsScalarTower κ Y.functionField G.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra A.left.functionField G.left.functionField := (q.functionFieldMap hq).toAlgebra
    let : FiniteDimensional Y.functionField G.left.functionField :=
      finiteDimensional_functionField_of_finiteEtale_isConnected G
    let : _root_.IsGalois Y.functionField G.left.functionField :=
      isGalois_functionField_of_isGalois_finiteEtale G hG
    let : Algebra.IsSeparable Y.functionField G.left.functionField :=
      isSeparable_functionField_of_finiteEtale_isConnected G
    let : Algebra X.functionField Ω := rationalConfigurationOriginalAmbientAlgebra k κ s Ω
    let : Algebra (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbientAlgebra k κ S Ω
    let : IsAlgClosure (originalFieldGeometricScheme k κ S).functionField Ω :=
      rationalConfigurationSharedAmbient_isAlgClosure k κ S Ω
    let : IsCurveOver κ Y.functionField := rationalConfigurationFunctionField_isCurveOver k κ s
    let : CharZero Y.functionField := Algebra.charZero_of_charZero (R := κ) (A := Y.functionField)
    let : IsSepClosure Y.functionField Ω := inferInstance
    let e := rationalConfigurationGeometricFieldAlgEquiv k κ s
    let pBase := rationalConfigurationBoundaryPlace k κ s d
    let pS := rationalConfigurationBoundaryPlace k κ S a
    let W := ((projectiveLineRatFuncModel κ).reparametrizeFieldBoundaryEquiv e
      (rationalConfigurationBaseChangeChart k κ s) pBase).val
    let : Algebra W.toValuationSubring Ω := placeBaseAmbientAlgebra W
    let : IsScalarTower W.toValuationSubring Y.functionField Ω := placeBaseAmbientTower W
    let η := rationalConfigurationArithmeticBasePoint k κ s Ω
    let ηS := rationalConfigurationArithmeticBasePoint k κ S Ω
    let π := rationalConfigurationArithmeticProjection k κ s Ω
    let mA := (arithmeticProPMetabelianMk p π).toMonoidHom
    let mG := (proPMetabelianMk p (rationalConfigurationGeometricGroup k κ s Ω)).toMonoidHom
    let aG := absoluteGenericGaloisToFundamentalGroup Y Ω
    let mAbs := mG.comp aG
    let Eg := rationalConfigurationRetainedKernelEquiv k κ s Ω p
    let ι := (rationalConfigurationRetainedProjection k κ s Ω p).toMonoidHom.ker.subtype.comp
      Eg.toMonoidHom
    let I := rationalConfigurationMetabelianInertia k κ s Ω p pBase
    ∀ (C₀ : RatFunc k ≃+* A.left.functionField)
      (C : RatFunc κ ≃ₐ[κ] G.left.functionField),
    let : Algebra A.left.functionField Ω := arithmeticCyclicCoverAmbientAlgebra k κ Ω C₀
    let : Algebra G.left.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C.toRingEquiv
    let x := A.left.genericExtensionMorphism Ω
    ∀ [IsScalarTower Y.functionField G.left.functionField Ω]
      [IsScalarTower A.left.functionField G.left.functionField Ω]
      (_hPower : ∀ z, C₀.symm (algebraMap X.functionField A.left.functionField
        (rationalConfigurationArithmeticFunctionFieldEquiv k s z)) = ratFuncPowerHom k n n.pos z)
      (_hCoeff : C.toRingHom.comp (algebraMap (RatFunc k) (RatFunc κ)) =
        (q.functionFieldMap hq).comp C₀.toRingHom)
      (hx : x ≫ A.hom = η) (hz : x ≫ J.hom = ηS)
      (z : (fiber (X.genericExtensionMorphism Ω)).obj A)
      (_hzA : actualFiberPointLift (X.genericExtensionMorphism Ω) A z = x)
      (w : Place.galoisPlaceFiber (L := G.left.functionField) W)
      (_hw : w.val = Place.congrRingEquiv C.toRingEquiv C.commutes pS.val)
      (Q : Ideal (integralClosure W.toValuationSubring Ω)) (_hMax : Q.IsMaximal)
      (_hQ : (Q.inertia Gal(Ω/Y.functionField)).map aG =
        rationalConfigurationChosenInertia k κ s Ω pBase)
      (σ : Gal(Ω/Y.functionField)),
    let : IsScalarTower W.toValuationSubring G.left.functionField Ω :=
      IsScalarTower.to₁₃₄ _ Y.functionField _ Ω
    ∀ (_hCenter : (Place.fiberCenter G.left.functionField W w.property).asIdeal =
        absoluteNormalizationPrimeContraction (L := G.left.functionField) (σ • Q)),
    let iA := (pointedFundamentalGroupHom A.hom x η hx).toMonoidHom
    let fRaw := (pointedFundamentalGroupHom J.hom x ηS hz).toMonoidHom
    ∃ (D : Subgroup π₁ᵉᵗ(η)) (B : Subgroup π₁ᵉᵗ(x))
      (c : rationalConfigurationArithmeticGroup k κ S Ω),
      D.map mA = (Subgroup.normalizer (I.map ι : Set _)).map
        (MulAut.conj (ι (mAbs σ))).toMonoidHom ∧
      B.map iA = D ⊓ iA.range ∧
      B.map fRaw = (rationalConfigurationChosenDecomposition k κ S Ω pS).map
        (MulAut.conj c).toMonoidHom := by
  intro X Y galG intA intG algA algG constG towerG algAG finG fldGalG sepG ambientX ambientS closeS
    curveY charY sepY e pBase pS W ambientW towerW η ηS π mA mG aG mAbs Eg ι I
    C₀ C ambientA ambientG x scalarG scalarAG hPower hCoeff hx hz z hzA w hw Q hMax hQ σ
    scalarWG hCenter iA fRaw
  let Qg : Ideal (normalizationCommAlgCat W.toValuationSubring Ω) := Q
  let Rg := σ • Qg
  obtain ⟨Qa, hQam, hQa, hD⟩ :=
    nativeCyclic_translatedArithmeticPrime k κ Ω s hs p d Q hMax hQ σ
  let : Qa.IsMaximal := hQam
  have hCenterN : (Place.fiberCenter G.left.functionField W w.property).asIdeal =
      absoluteNormalizationPrimeContraction (A := W.toValuationSubring)
        (L := G.left.functionField) (Omega := Ω) Rg :=
    hCenter.trans (congrArg _
      (nativeNormalizationPrime_smul_eq_fractionField_smul W Qg σ)).symm
  let atChart := nativeCyclic_chartDecomposition_of_prime k κ Ω s S n d a A G hG J q hq
  let atPoint := atChart C₀ C hPower hCoeff hx hz z hzA
  let atPlace := atPoint w hw
  obtain ⟨B, hB, c, _, hChartD⟩ := atPlace Rg Qa hQa hCenterN
  let D := nativeCyclic_arithmeticDecomposition k κ Ω s d Qa
  exact ⟨D, B, c, hD, hB, hChartD⟩

/-- Compare the original arithmetic decomposition images at the
normalization primes fixed by the cyclic place correspondence. -/
theorem splitCyclic_decomposition_of_matched_covers
    (k κ Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ]
    [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    [Field Ω] [Algebra (RatFunc κ) Ω] [IsAlgClosure (RatFunc κ) Ω]
    (s t : Finset (Projectivization k (k × k))) (hs : 3 ≤ s.card) (ht : 3 ≤ t.card)
    (τ : s ≃ t) (a b c : s)
    (ha : a.val = affinePoint 0) (hb : b.val = infinityPoint) (hc : c.val = affinePoint 1)
    (p r : ℕ) [Fact p.Prime] [HasEnoughRootsOfUnity k (p ^ r)] :
    MatchedCyclicCovers k κ Ω s t τ a b c p r (fun D _ _ => D) := by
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
    closureS closureT π₁ π₂ η₁ η₂ ηS ηT iA₁ iA₂ fRaw gRaw τY εS εT τB decomp inertia
  have hAff₁ (i : I) : i.val.val = affinePoint (r₁ i) :=
    rationalConfiguration_normalizedLabel_eq_affinePoint_crossRatio s a b c ha hb hc
      i.val i.property
  let : IsCurveOver κ G₁.left.functionField :=
    nativeCyclic_isCurveOver_of_coverChart C₁
  let : IsCurveOver κ G₂.left.functionField :=
    nativeCyclic_isCurveOver_of_coverChart C₂
  let : Algebra G₁.left.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C₁.toRingEquiv
  let : Algebra G₂.left.functionField Ω := geometricCyclicCoverAmbientAlgebra κ Ω C₂.toRingEquiv
  let xG₁ := G₁.left.genericExtensionMorphism Ω
  let xG₂ := G₂.left.genericExtensionMorphism Ω
  let : Algebra A₁.left.functionField G₁.left.functionField := (q₁.functionFieldMap hq₁).toAlgebra
  let : Algebra A₂.left.functionField G₂.left.functionField := (q₂.functionFieldMap hq₂).toAlgebra
  let comparePoint₁ := geometricCyclicCoverAmbient_arithmetic_point k κ Ω q₁ hq₁
  let comparePoint₂ := geometricCyclicCoverAmbient_arithmetic_point k κ Ω q₂ hq₂
  let compareChart₁ := comparePoint₁ C₀₁ C₁.toRingEquiv
  let compareChart₂ := comparePoint₂ C₀₂ C₂.toRingEquiv
  let hqPoint₁ := compareChart₁ hCoeff₁
  let hqPoint₂ := compareChart₂ hCoeff₂
  let : IsScalarTower A₁.left.functionField G₁.left.functionField Ω := hqPoint₁.1
  let : IsScalarTower A₂.left.functionField G₂.left.functionField Ω := hqPoint₂.1
  let coverPoint₁ := finiteEtale_ambientPoint_of_fiberAlgebra G₁ Ω v₁
  let coverPoint₂ := finiteEtale_ambientPoint_of_fiberAlgebra G₂ Ω v₂
  let hGPoint₁ := coverPoint₁ hGΩ₁
  let hGPoint₂ := coverPoint₂ hGΩ₂
  let : IsScalarTower Y₁.functionField G₁.left.functionField Ω := hGPoint₁.1
  let : IsScalarTower Y₂.functionField G₂.left.functionField Ω := hGPoint₂.1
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
  let mA₁ := (arithmeticProPMetabelianMk p π₁).toMonoidHom
  let mA₂ := (arithmeticProPMetabelianMk p π₂).toMonoidHom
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
  dsimp only [decomp]
  unfold NativeCyclicRawDecomposition
  intro a
  obtain ⟨d, w, hw, hwt⟩ := hSelected a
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
  let local₁ := nativeCyclic_decomposition_of_prime k κ Ω s S hs p n d a A₁ G₁ hg₁ J₁ q₁ hq₁
  let local₂ := nativeCyclic_decomposition_of_prime k κ Ω t T ht p n
    (τ d) (τY a) A₂ G₂ hg₂ J₂ q₂ hq₂
  let charts₁ := local₁ C₀₁ C₁ hPower₁ hCoeff₁
  let charts₂ := local₂ C₀₂ C₂ hPower₂ hCoeff₂
  let atPoint₁ := charts₁ hx₁ hz₁ z₁ hzA₁
  let atPoint₂ := charts₂ hx₂ hz₂ z₂ hzA₂
  let atPlace₁ := atPoint₁ w hw
  let atPlace₂ := atPoint₂ w' hwt
  obtain ⟨D₁, B₁, c₁, hD₁, hB₁, hChartD₁⟩ := atPlace₁ Q₁ hMax₁ hQ₁ σ₁ hCenter₁
  obtain ⟨D₂, B₂, c₂, hD₂, hB₂, hChartD₂⟩ := atPlace₂ Q₂ hMax₂ hQ₂ σ₂ hCenter₂
  let I₁ := rationalConfigurationMetabelianInertia k κ s Ω p (p₁ d)
  let I₂ := rationalConfigurationMetabelianInertia k κ t Ω p (p₂ d)
  have hConj₁ : Φ.toMulEquiv.toMonoidHom.comp ι₁ = ι₂.comp eG.toMonoidHom :=
    MonoidHom.ext hIntertwine
  have hMaps : (I₁.map ι₁).map Φ.toMonoidHom = (I₁.map eG.toMonoidHom).map ι₂ :=
    (Subgroup.map_map _ _ _).trans
      ((congrArg (fun f => I₁.map f) hConj₁).trans (Subgroup.map_map _ _ _).symm)
  have hConjMap : (((I₁.map ι₁).map Φ.toMonoidHom).map
      (MulAut.conj (ι₂ δ)).toMonoidHom) = I₂.map ι₂ := by
    rw [hMaps, ← samePlace_map_conj]
    exact congrArg (fun H => H.map ι₂) hδ
  have hMatch : ι₂ (mAbs₂ σ₂) = Φ (ι₁ (mAbs₁ σ₁)) * (ι₂ δ)⁻¹ := by
    rw [hσ, map_mul, map_inv, hIntertwine]
  have hD := markedCyclicDecomposition_match_of_translated_images Φ.toMulEquiv
    (I₁.map ι₁) (I₂.map ι₂) (ι₂ δ) hConjMap (ι₁ (mAbs₁ σ₁)) (ι₂ (mAbs₂ σ₂)) hMatch
    (D₁.map mA₁) (D₂.map mA₂) hD₁ hD₂
  exact ⟨D₁, D₂, B₁, B₂, c₁, c₂, hD, hB₁, hB₂, hChartD₁, hChartD₂⟩

end AnabelianGeometry.KummerTheory
