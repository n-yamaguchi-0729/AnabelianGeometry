module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverActualDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.NativeCyclicModelDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationCoverCoefficientContraction

/-! # The same decomposition intersection in the native cover and its model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace SchemeTheory IsDedekindDomain
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open scoped RatFunc Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  RatFunc.algebraSMul
  Place.instIsFractionRingIntegralClosureAt Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  placeBaseAmbientAlgebra placeBaseAmbientTower extendingPlaceAmbientAlgebra
  extendingPlaceAmbientTower Place.placeOfPrimeAlgebra Place.placeOfPrimeIsScalarTower
  Place.placeOfPrimeIsLocalization finiteNormalizationPlaceAmbientTower
  normalizationCommAlgGaloisAction

universe uBase uField

/-- The bundled and unbundled normalization actions fix the same prime. -/
private theorem normalizationStabilizer_eq_integralClosure
    {A : Type uBase} {K Ω : Type uField} [CommRing A] [Field K] [Field Ω]
    [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω]
    [IsScalarTower A K Ω] [Algebra.IsAlgebraic K Ω]
    (Q : Ideal (normalizationCommAlgCat A Ω)) :
    let : MulSemiringAction Gal(Ω/K) (integralClosure A Ω) := inferInstance
    let : MulAction Gal(Ω/K) (Ideal (integralClosure A Ω)) :=
      Ideal.pointwiseDistribMulAction.toMulAction
    let Qraw : Ideal (integralClosure A Ω) := Q
    MulAction.stabilizer Gal(Ω/K) Q = MulAction.stabilizer Gal(Ω/K) Qraw := by
  intro rawAction rawIdealAction Qraw
  apply Subgroup.ext
  intro σ
  change (σ • Q = Q) ↔ (σ • Qraw = Qraw)
  have hEq : (show Ideal (integralClosure A Ω) from σ • Q) = σ • Qraw := by
    ext z
    let zn : normalizationCommAlgCat A Ω := z
    change zn ∈ σ • Q ↔ z ∈ σ • Qraw
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem (S := Q),
      Ideal.mem_pointwise_smul_iff_inv_smul_mem (S := Qraw)]
    have hnative : (show integralClosure A Ω from σ⁻¹ • zn) =
        galRestrict A K Ω (integralClosure A Ω) σ⁻¹ z :=
      normalizationCommAlg_smul_eq_galRestrict (A := A) (F := K) (Ω := Ω) σ⁻¹ zn
    have hraw : galRestrict A K Ω (integralClosure A Ω) σ⁻¹ z = σ⁻¹ • z := by
      apply Subtype.ext
      exact algebraMap_galRestrict_apply A (K := K) (L := Ω) (B := integralClosure A Ω) σ⁻¹ z
    exact Iff.of_eq (congrArg (fun b : integralClosure A Ω => b ∈ Qraw) (hnative.trans hraw))
  exact Iff.of_eq (congrArg (fun I : Ideal (integralClosure A Ω) => I = Qraw) hEq)

/-- Transport the localized prime after identifying its valuation with the
one furnished by the model's rational coordinate. -/
private theorem nativePrimeDecomposition_into_model_of_place_eq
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
    ∀ [IsScalarTower (RatFunc k) X.functionField Ω]
      (a : Place k X.functionField), a = Place.congrRingEquiv C.toRingEquiv C.commutes V →
      ∀ (R : Ideal (normalizationCommAlgCat a.toValuationSubring Ω)), R.IsMaximal →
      let y := rationalConfigurationArithmeticBasePoint k κ s Ω
      let m := (pointedFundamentalGroupHom J.hom (X.genericExtensionMorphism Ω) y hx).toMonoidHom
      ∃ c : π₁ᵉᵗ(y),
        arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1) y c = 1 ∧
        ((MulAction.stabilizer Gal(Ω/X.functionField) R).map
          (absoluteGenericGaloisToFundamentalGroup X Ω)).map m =
          (rationalConfigurationChosenDecomposition k κ s Ω p).map
            (MulAut.conj c).toMonoidHom := by
  intro ambientField V tower a ha R hR
  subst a
  exact rationalConfiguration_nativePrimeDecomposition_into_model k κ s Ω J C hC hx p R hR

/-- The exact original decomposition intersection and the actual named
model image use the same localized arithmetic normalization prime. -/
theorem connectedCover_actualDecomposition_into_model
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U] [ConnectedSpace U]
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    [Algebra k U.functionField] (v : Place k U.functionField)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsPrime]
    (W : FiniteEtale U) [IsConnected W] (w : (fiber (U.genericExtensionMorphism Ω)).obj W)
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L := isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq (fun z => (j.commutes z).symm)
    let : IsSepClosure L Ω :=
      ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let x := W.left.genericExtensionMorphism Ω
    let y := U.genericExtensionMorphism Ω
    let z := rationalConfigurationArithmeticBasePoint k κ s Ω
    let hx : x ≫ W.hom = y := finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
    let i := (pointedFundamentalGroupHom W.hom x y hx).toMonoidHom
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    ∀ (P : HeightOneSpectrum (Place.integralClosureAt L v)),
      P.asIdeal = absoluteNormalizationPrimeContraction
        (A := v.toValuationSubring) (L := L) (Omega := Ω) Q →
      ∀ (J : W.left ≅ (rationalConfigurationOpen s : Scheme)) (hJ : x ≫ J.hom = z)
        (C : RatFunc k ≃ₐ[k] L),
        let : Algebra (RatFunc k) L := C.toRingHom.toAlgebra
        ∀ [IsScalarTower (RatFunc k) L Ω],
          Place.placeOfPrime P = Place.congrRingEquiv C.toRingEquiv C.commutes V →
          let A := (pointedFundamentalGroupHom J.hom x z hJ).toMonoidHom
          let D := (MulAction.stabilizer Gal(Ω/K) Q).map
            (absoluteGenericGaloisToFundamentalGroup U Ω)
          ∃ B : Subgroup π₁ᵉᵗ(x), B.map i = D ⊓ i.range ∧
            ∃ c : π₁ᵉᵗ(z),
              arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1) z c = 1 ∧
              B.map A = (rationalConfigurationChosenDecomposition k κ s Ω p).map
                (MulAut.conj c).toMonoidHom := by
  intro integral K L baseAlgebra finiteExtension sepExtension g j ambientAlgebra ambientTower
    sepClosure coeffAlgebra coeffTower rootAmbient x y z hx i V P hP J hJ C coordAlgebra
    coordTower hPlace A D
  let w₀ := Place.placeOfPrime P
  let RRaw := ((Q.comap (normalizationIntegralBaseRingEquiv v.toValuationSubring
    (Place.integralClosureAt L v) Ω).toRingHom).map
      (normalizationBaseLocalizationRingMap (Place.integralClosureAt L v) w₀.toValuationSubring Ω))
  obtain ⟨hR, hRaw⟩ := placeOfPrime_normalization_decomposition_comap v P Q hP
  let V₀ := w₀.toValuationSubring
  let R : Ideal (normalizationCommAlgCat V₀ Ω) := RRaw
  let abs := absoluteGenericGaloisToFundamentalGroup W.left Ω
  let qL := (fieldSourceAbsoluteGaloisHom L Ω
    (W.left.fromSpecStalk (genericPoint W.left))).toMonoidHom
  let S := MulAction.stabilizer Gal(Ω/K) Q
  let r : Gal(Ω/L) →* Gal(Ω/K) := AlgEquiv.restrictScalarsHom K
  let B := (MulAction.stabilizer Gal(Ω/L) R).map abs
  have hstab : MulAction.stabilizer Gal(Ω/L) R = S.comap r :=
    (normalizationStabilizer_eq_integralClosure
      (A := V₀) (K := L) (Ω := Ω) R).trans hRaw.symm
  have habs : abs = qL := absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom
    W.left Ω
  refine ⟨B, ?_, ?_⟩
  · change ((MulAction.stabilizer Gal(Ω/L) R).map abs).map i = D ⊓ i.range
    rw [hstab, habs]
    exact connectedCover_restrictedSubgroup_image Ω W w S
  · exact nativePrimeDecomposition_into_model_of_place_eq k κ s Ω J C
      (fun _ => rfl) hJ p w₀ hPlace R hR

/-- Contracting the selected geometric prime gives the same original
arithmetic decomposition intersection and its literal cover-model image. -/
theorem connectedCover_actualDecomposition_of_geometricPrime
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U] [ConnectedSpace U]
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsAlgClosure k κ]
    (s : Finset (Projectivization k (k × k)))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω]
    [Algebra (originalFieldGeometricScheme k κ s).functionField Ω]
    [IsAlgClosure (originalFieldGeometricScheme k κ s).functionField Ω]
    [Algebra k U.functionField] (v : Place k U.functionField)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsPrime]
    (W : FiniteEtale U) [IsConnected W] (w : (fiber (U.genericExtensionMorphism Ω)).obj W)
    (p : (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (rationalConfigurationBaseChangeChart k κ s)) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L := isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq (fun z => (j.commutes z).symm)
    let : IsSepClosure L Ω :=
      ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let x := W.left.genericExtensionMorphism Ω
    let y := U.genericExtensionMorphism Ω
    let z := rationalConfigurationArithmeticBasePoint k κ s Ω
    let hx : x ≫ W.hom = y := finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
    let i := (pointedFundamentalGroupHom W.hom x y hx).toMonoidHom
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    ∀ (J : W.left ≅ (rationalConfigurationOpen s : Scheme)) (hJ : x ≫ J.hom = z)
      (C : RatFunc k ≃ₐ[k] L),
      let : Algebra (RatFunc k) L := C.toRingHom.toAlgebra
      ∀ [IsScalarTower (RatFunc k) L Ω]
        {E M : Type} [Field E] [Field M] [Algebra κ E] [Algebra κ M]
        [Algebra K E] [Algebra E M] [Algebra L M] [IsScalarTower κ E M]
        [Algebra E Ω] [Algebra M Ω] [IsScalarTower K E Ω]
        [IsScalarTower E M Ω] [IsScalarTower L M Ω]
        [FiniteDimensional E M] [Algebra.IsSeparable E M]
        (q : Place κ E) (u : Place κ M)
        (R : Ideal (normalizationCommAlgCat q.toValuationSubring Ω))
        (_hR : NormalizationPrimeContractsAlongAmbient Q R)
        (_hV : (Place.congrRingEquiv C.toRingEquiv C.commutes V).restrict K = v)
        (hu : u.restrict E = q),
        let : IsScalarTower q.toValuationSubring M Ω :=
          IsScalarTower.of_algebraMap_eq (fun a =>
            (IsScalarTower.algebraMap_apply q.toValuationSubring E Ω a).trans
              (IsScalarTower.algebraMap_apply E M Ω a.val))
        (Place.fiberCenter M q hu).asIdeal = absoluteNormalizationPrimeContraction
          (A := q.toValuationSubring) (L := M) (Omega := Ω) R →
        (∀ a : K, q.ord (algebraMap K E a) = v.ord a) →
        (∀ a : L, u.ord (algebraMap L M a) =
          (Place.congrRingEquiv C.toRingEquiv C.commutes V).ord a) →
          let A := (pointedFundamentalGroupHom J.hom x z hJ).toMonoidHom
          let D := (MulAction.stabilizer Gal(Ω/K) Q).map
            (absoluteGenericGaloisToFundamentalGroup U Ω)
          ∃ B : Subgroup π₁ᵉᵗ(x), B.map i = D ⊓ i.range ∧
            ∃ c : π₁ᵉᵗ(z),
              arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1) z c = 1 ∧
              B.map A = (rationalConfigurationChosenDecomposition k κ s Ω p).map
                (MulAut.conj c).toMonoidHom := by
  intro integral K L baseAlgebra finiteExtension sepExtension g j ambientAlgebra ambientTower
    sepClosure coeffAlgebra coeffTower rootAmbient x y z hx i V J hJ C coordAlgebra
    coordTower E M fieldE fieldM coeffE coeffM algKE algEM algLM coeffEM
    ambientE ambientM towerKE towerEM towerLM finiteEM sepEM q u R hR hV hu
    localTower hContr hOrdBase hOrdCover A D
  let vW := Place.congrRingEquiv C.toRingEquiv C.commutes V
  let P := Place.fiberCenter L v hV
  have hSquare := coverFieldCoefficientSquare_of_ambient K E L M Ω
  have hP : P.asIdeal = absoluteNormalizationPrimeContraction
      (A := v.toValuationSubring) (L := L) (Omega := Ω) Q :=
    arithmeticCoverPlace_contraction_of_fieldSquare hSquare v q Q R hR vW u hV hu
      hOrdBase hOrdCover hContr
  have hPlace : Place.placeOfPrime P = vW :=
    Place.eq_of_fiberCenter_eq (Place.restrict_placeOfPrime P) hV
      (Place.fiberCenter_placeOfPrime P)
  exact connectedCover_actualDecomposition_into_model k κ s Ω v Q W w p P hP J hJ C hPlace

end AnabelianGeometry.WeightFiltration
