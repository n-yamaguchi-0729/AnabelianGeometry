/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverActualInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeHeightOne
public import Mathlib.Algebra.CharP.Algebra

/-! # Wild inertia images in a connected finite étale cover -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Inertia

universe u

open AlgebraicCurve IsDedekindDomain
open AnabelianGeometry.WeightFiltration

attribute [local instance]
  Place.instIsFractionRingIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  placeBaseAmbientAlgebra placeBaseAmbientTower
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  Place.placeOfPrimeAlgebra Place.placeOfPrimeIsScalarTower
  Place.placeOfPrimeIsLocalization finiteNormalizationPlaceAmbientTower
  originalPlaceNormalizationAction extendingPlaceNormalizationAction

attribute [local instance]
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring

/-- If the original full place inertia lies in the actual cover image,
the corresponding original wild image comes from a native upstairs wild
group at an actual extending place. The place and normalization prime are
constructed from the prescribed downstairs prime. In particular, no wild
image comparison is an input. -/
theorem connectedCover_exists_actualPlaceWild_image
    {U : Scheme.{u}} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U]
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    {k : Type u} [Field k] [Algebra k U.functionField]
    (pchar : ℕ) [Fact pchar.Prime] [CharP k pchar]
    (v : Place k U.functionField)
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal]
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L :=
      finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L :=
      isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := by
      apply IsScalarTower.of_algebraMap_eq'
      ext z
      exact (j.commutes z).symm
    let : IsSepClosure L Ω :=
      ⟨IsSepClosure.sep_closed K,
        Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let jL := W.left.fromSpecStalk (genericPoint W.left)
    let hpoint : (ξ L Ω ≫ jL) ≫ W.hom = U.genericExtensionMorphism Ω :=
      finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
    let i := pointedFundamentalGroupHom W.hom (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
    let _ : (show Ideal (normalizationCommAlgCat v.toValuationSubring Ω) from Q).IsMaximal :=
      inferInstanceAs Q.IsMaximal
    genericPlaceInertia U v Q ≤ i.toMonoidHom.range →
      ∃ (v' : Place k L) (Q' : Ideal (normalizationCommAlgCat v'.toValuationSubring Ω))
        (hQ' : Q'.IsMaximal),
        let _ : Q'.IsMaximal := hQ'
        v'.restrict K = v ∧
          ((actualNormalizationWildSubgroup v'.toValuationSubring L Ω Q').map
            ((fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom.comp
              (actualNormalizationInertiaInclusion v'.toValuationSubring L Ω Q').hom')).map
                i.toMonoidHom =
            (actualNormalizationWildSubgroup v.toValuationSubring K Ω Q).map
              ((fieldSourceAbsoluteGaloisHom K Ω
                (U.fromSpecStalk (genericPoint U))).toMonoidHom.comp
                  (actualNormalizationInertiaInclusion v.toValuationSubring K Ω Q).hom') := by
  intro hIntegral K L algKL finKL sepKL g jField algLΩ towerKLΩ sepClosureL jL hpoint i
    algkL towerkKL hQNative hfull
  obtain ⟨P, hP⟩ :=
    exists_heightOneSpectrum_absoluteNormalizationPrimeContraction (L := L) v Q
  let R := (Place.placeOfPrime P).toValuationSubring
  let QB := Q.comap (normalizationIntegralBaseRingEquiv
    v.toValuationSubring (Place.integralClosureAt L v) Ω).toRingHom
  let q := QB.map (normalizationBaseLocalizationRingMap (Place.integralClosureAt L v) R Ω)
  have hactual : q.IsMaximal ∧
      (genericPlaceInertia W.left (Place.placeOfPrime P) q).map i.toMonoidHom =
        genericPlaceInertia U v Q ⊓ i.toMonoidHom.range :=
    connectedCover_actualPlaceInertia_image Ω v Q W w P hP
  have : q.IsMaximal := hactual.1
  have : (show Ideal (normalizationCommAlgCat R Ω) from q).IsMaximal := hactual.1
  have : CharP (IsLocalRing.ResidueField v.toValuationSubring) pchar :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue v.toValuationSubring).comp
        (algebraMap k v.toValuationSubring)).injective
      pchar
  have : CharP (IsLocalRing.ResidueField R) pchar :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue R).comp (algebraMap k R)).injective pchar
  let : TopologicalSpace (actualNormalizationInertiaGroup v.toValuationSubring K Ω Q).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace v.toValuationSubring K Ω Q
  let : TopologicalSpace (actualNormalizationInertiaGroup R L Ω q).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace R L Ω q
  let fA : (actualNormalizationInertiaGroup v.toValuationSubring K Ω Q).carrier →ₜ*
      π₁ᵉᵗ(U.genericExtensionMorphism Ω) :=
    { toMonoidHom := (fieldSourceAbsoluteGaloisHom K Ω
        (U.fromSpecStalk (genericPoint U))).toMonoidHom.comp
          (actualNormalizationInertiaInclusion v.toValuationSubring K Ω Q).hom'
      continuous_toFun := (fieldSourceAbsoluteGaloisHom K Ω
        (U.fromSpecStalk (genericPoint U))).continuous.comp continuous_subtype_val }
  let fR : (actualNormalizationInertiaGroup R L Ω q).carrier →ₜ* π₁ᵉᵗ(ξ L Ω ≫ jL) :=
    { toMonoidHom := (fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom.comp
        (actualNormalizationInertiaInclusion R L Ω q).hom'
      continuous_toFun := (fieldSourceAbsoluteGaloisHom L Ω jL).continuous.comp
        continuous_subtype_val }
  have hA : fA.toMonoidHom.range = genericPlaceInertia U v Q := by
    rw [genericPlaceInertia_eq_absoluteInertiaImage U v Q,
      absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
    apply Subgroup.ext
    intro a
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.val, σ.property, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨⟨σ, hσ⟩, rfl⟩
  have hR : fR.toMonoidHom.range = genericPlaceInertia W.left (Place.placeOfPrime P) q := by
    rw [genericPlaceInertia_eq_absoluteInertiaImage W.left (Place.placeOfPrime P) q,
      absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
    apply Subgroup.ext
    intro a
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.val, σ.property, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨⟨σ, hσ⟩, rfl⟩
  have hmap : fR.toMonoidHom.range.map i.toMonoidHom = fA.toMonoidHom.range := by
    rw [hR, hA]
    exact hactual.2.trans (inf_eq_left.mpr hfull)
  refine ⟨Place.placeOfPrime P, q, hactual.1, Place.restrict_placeOfPrime P, ?_⟩
  exact actualNormalizationWildSubgroup_map_map_eq_of_inertiaRange_map
    R L Ω q pchar v.toValuationSubring K Ω Q fR fA i hmap

end EtaleFundamentalGroups.Inertia
