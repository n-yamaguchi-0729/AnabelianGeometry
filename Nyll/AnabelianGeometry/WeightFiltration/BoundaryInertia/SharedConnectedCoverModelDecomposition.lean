module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ConnectedCoverModelDecomposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.NativeCyclicDecompositionRepointing
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.NativeCyclicArithmeticLiftField

/-! # The original arithmetic cover decomposition at its shared ambient lift -/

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

/-- The chosen common ambient algebra and the original marked arithmetic
point compute the exact cover decomposition from the same geometric prime. -/
theorem connectedCover_actualDecomposition_of_sharedGeometricPrime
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
    ∀ [ambient : Algebra L Ω] [IsScalarTower K L Ω],
      (j.toRingHom.toAlgebra = ambient) →
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra (RatFunc k) Ω := rationalConfigurationArithmeticAmbientAlgebra k κ s Ω
    let x := W.left.genericExtensionMorphism Ω
    let y := U.genericExtensionMorphism Ω
    let z := rationalConfigurationArithmeticBasePoint k κ s Ω
    let V := (rationalConfiguration_every_boundaryPlace_exists_rationalPlace k κ s p).choose
    ∀ (hx : x ≫ W.hom = y) (η : Spec (.of Ω) ⟶ U) (hy : y = η)
      (J : W.left ≅ (rationalConfigurationOpen s : Scheme)) (hJ : x ≫ J.hom = z)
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
          let i := (pointedFundamentalGroupHom W.hom x η (hx.trans hy)).toMonoidHom
          let t := (pointedFundamentalGroupHom (𝟙 U) y η
            ((Category.comp_id y).trans hy)).toMonoidHom
          ∃ B : Subgroup π₁ᵉᵗ(x), B.map i = D.map t ⊓ i.range ∧
            ∃ c : π₁ᵉᵗ(z),
              arithmeticFundamentalGroupHom k κ ((rationalConfigurationOpen s).ι ≫ π k 1) z c = 1 ∧
              B.map A = (rationalConfigurationChosenDecomposition k κ s Ω p).map
                (MulAut.conj c).toMonoidHom := by
  intro integral K L baseAlgebra finiteExtension sepExtension g j ambient ambientTower hEmbed
    coeffAlgebra coeffTower rootAmbient x y z V hx η hy J hJ C coordAlgebra
    coordTower E M fieldE fieldM coeffE coeffM algKE algEM algLM coeffEM
    ambientE ambientM towerKE towerEM towerLM finiteEM sepEM q u R hR hV hu
    localTower hContr hOrdBase hOrdCover A D i t
  subst ambient
  obtain ⟨B, hB, c, hc, hC⟩ := connectedCover_actualDecomposition_of_geometricPrime
    k κ s Ω v Q W w p J hJ C q u R hR hV hu hContr hOrdBase hOrdCover
  exact ⟨B, pointedCover_decomposition_map_at_equal_target (X := U) (W := W.left)
    W.hom x y η hx hy B D hB, c, hc, hC⟩

end AnabelianGeometry.WeightFiltration
