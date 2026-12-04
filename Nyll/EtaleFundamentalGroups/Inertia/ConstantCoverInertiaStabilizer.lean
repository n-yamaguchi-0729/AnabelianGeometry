/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.EtaleFundamentalGroups.Inertia.PlaceNormalizationInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryInertiaConstants
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantFieldInclusionFiberPoint

/-! # Place inertia fixes the constant-cover point -/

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

/-- Full native place inertia fixes the specified point of the actual
constant cover. The pointwise constant fixing is proved through the original
arithmetic projection, so no inertia-containment assumption is required. -/
theorem genericPlaceInertia_le_constantCover_stabilizer
    (k E κ : Type u) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra E κ] [Algebra k κ] [IsScalarTower k E κ]
    [IsAlgClosure k κ] [IsSepClosure k κ] [IsSepClosed κ]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    {U : Scheme.{u}} [IsIntegral U] [Algebra k U.functionField]
    (f : U ⟶ Spec (.of k))
    (hbase : U.fromSpecStalk (genericPoint U) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k U.functionField)))
    (Ω : Type u) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (v : Place k U.functionField)
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsPrime] :
    genericPlaceInertia U v Q ≤
      MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω)
        (arithmeticConstantFieldFiberPoint k E κ f (U.genericExtensionMorphism Ω)) := by
  let F := U.functionField
  let p := U.fromSpecStalk (genericPoint U)
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let a : κ →ₐ[k] Ω := IsSepClosed.lift
  let : Algebra κ Ω := a.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω :=
    IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
  have : IsScalarTower k v.toValuationSubring Ω := placeConstantAmbientTower v
  have hpoint : (ξ F Ω ≫ p) ≫ f = ξ k Ω := by
    rw [Category.assoc, hbase, ← Spec.map_comp]
    rfl
  rw [genericPlaceInertia_eq_absoluteInertiaImage U v Q,
    absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
  rintro γ ⟨σ, hσ, rfl⟩
  apply (arithmeticConstantFieldFiberPoint_fixed_iff k E κ f
    (U.genericExtensionMorphism Ω) (fieldSourceAbsoluteGaloisHom F Ω p σ)).mpr
  intro b
  have : (show Ideal (normalizationCommAlgCat v.toValuationSubring Ω) from Q).IsPrime :=
    inferInstanceAs Q.IsPrime
  have h := normalizationInertia_fieldSource_arithmetic_eq_one k v.toValuationSubring
    F κ Ω Q f p hpoint σ hσ
  change arithmeticFundamentalGroupHom k κ f (ξ F Ω ≫ p)
    (fieldSourceAbsoluteGaloisHom F Ω p σ) (algebraMap E κ b) = algebraMap E κ b
  exact congrArg (fun a : Gal(κ/k) => a (algebraMap E κ b)) h

end EtaleFundamentalGroups.Inertia
