/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.ChosenExtendingInertiaProjection
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.WildImageMonotonicity
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Topology.Algebra.Group.Basic

/-! # Wild inertia at a prescribed extending place -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
namespace EtaleFundamentalGroups.Inertia

universe u
open AlgebraicCurve IsDedekindDomain
open scoped Pointwise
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

/-- Every prescribed upstairs wild inertia image maps into a conjugate of
original downstairs wild inertia. The full-inertia comparison comes from
the same actual connected cover and chosen lift; wild containment follows
from the common residue characteristic. -/
theorem connectedCover_chosenExtendingPlaceWild_projection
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
    let _ : (show Ideal (SchemeTheory.normalizationCommAlgCat
        v.toValuationSubring Ω) from Q).IsMaximal := inferInstanceAs Q.IsMaximal
    ∀ (r : Place k L), r.restrict K = v →
      ∀ (R : Ideal (integralClosure r.toValuationSubring Ω)) (hR : R.IsMaximal),
        let _ : (show Ideal (SchemeTheory.normalizationCommAlgCat
          r.toValuationSubring Ω) from R).IsMaximal := hR
        ∃ a : π₁ᵉᵗ(U.genericExtensionMorphism Ω),
          ((actualNormalizationWildSubgroup r.toValuationSubring L Ω R).map
            ((fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom.comp
              (actualNormalizationInertiaInclusion r.toValuationSubring L Ω R).hom')).map
                i.toMonoidHom ≤
            ((actualNormalizationWildSubgroup v.toValuationSubring K Ω Q).map
              ((fieldSourceAbsoluteGaloisHom K Ω
                (U.fromSpecStalk (genericPoint U))).toMonoidHom.comp
                  (actualNormalizationInertiaInclusion v.toValuationSubring K Ω Q).hom')).map
                    (MulAut.conj a).toMonoidHom := by
  intro hIntegral K L algKL finKL sepKL g jField algLΩ towerKLΩ sepClosureL jL hpoint i
    algkL towerkKL hQNative r hr R hR hRNative
  have : R.IsMaximal := hR
  obtain ⟨a, hI⟩ : ∃ a : π₁ᵉᵗ(U.genericExtensionMorphism Ω),
      (genericPlaceInertia W.left r R).map i.toMonoidHom ≤
        (genericPlaceInertia U v Q).map (MulAut.conj a).toMonoidHom :=
    connectedCover_chosenExtendingPlaceInertia_projection Ω v Q W w r hr R hR
  have : CharP (IsLocalRing.ResidueField v.toValuationSubring) pchar :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue v.toValuationSubring).comp
        (algebraMap k v.toValuationSubring)).injective pchar
  have : CharP (IsLocalRing.ResidueField r.toValuationSubring) pchar :=
    charP_of_injective_ringHom
      ((IsLocalRing.residue r.toValuationSubring).comp
        (algebraMap k r.toValuationSubring)).injective pchar
  let : TopologicalSpace (actualNormalizationInertiaGroup v.toValuationSubring K Ω Q).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace v.toValuationSubring K Ω Q
  let : TopologicalSpace (actualNormalizationInertiaGroup r.toValuationSubring L Ω R).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace r.toValuationSubring L Ω R
  let fA : (actualNormalizationInertiaGroup v.toValuationSubring K Ω Q).carrier →ₜ*
      π₁ᵉᵗ(U.genericExtensionMorphism Ω) :=
    { toMonoidHom := (fieldSourceAbsoluteGaloisHom K Ω
        (U.fromSpecStalk (genericPoint U))).toMonoidHom.comp
          (actualNormalizationInertiaInclusion v.toValuationSubring K Ω Q).hom'
      continuous_toFun := (fieldSourceAbsoluteGaloisHom K Ω
        (U.fromSpecStalk (genericPoint U))).continuous.comp continuous_subtype_val }
  let fR : (actualNormalizationInertiaGroup r.toValuationSubring L Ω R).carrier →ₜ*
      π₁ᵉᵗ(ξ L Ω ≫ jL) :=
    { toMonoidHom := (fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom.comp
        (actualNormalizationInertiaInclusion r.toValuationSubring L Ω R).hom'
      continuous_toFun := (fieldSourceAbsoluteGaloisHom L Ω jL).continuous.comp
        continuous_subtype_val }
  have hA : fA.toMonoidHom.range = genericPlaceInertia U v Q := by
    rw [genericPlaceInertia_eq_absoluteInertiaImage U v Q,
      absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
    change ((fieldSourceAbsoluteGaloisHom K Ω
      (U.fromSpecStalk (genericPoint U))).toMonoidHom.comp
        (Q.inertia Gal(Ω/K)).subtype).range = _
    exact (MonoidHom.range_comp _ _).trans (congrArg
      (Subgroup.map (fieldSourceAbsoluteGaloisHom K Ω
        (U.fromSpecStalk (genericPoint U))).toMonoidHom)
      (Subgroup.range_subtype (Q.inertia Gal(Ω/K))))
  have hRrange : fR.toMonoidHom.range = genericPlaceInertia W.left r R := by
    rw [genericPlaceInertia_eq_absoluteInertiaImage W.left r R,
      absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom]
    change ((fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom.comp
      (R.inertia Gal(Ω/L)).subtype).range = _
    exact (MonoidHom.range_comp _ _).trans (congrArg
      (Subgroup.map (fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom)
      (Subgroup.range_subtype (R.inertia Gal(Ω/L))))
  let conj : π₁ᵉᵗ(U.genericExtensionMorphism Ω) →ₜ*
      π₁ᵉᵗ(U.genericExtensionMorphism Ω) :=
    { toMonoidHom := (MulAut.conj a).toMonoidHom
      continuous_toFun := IsTopologicalGroup.continuous_conj a }
  have hRange : (i.comp fR).toMonoidHom.range ≤ (conj.comp fA).toMonoidHom.range := by
    change (i.toMonoidHom.comp fR.toMonoidHom).range ≤
      (conj.toMonoidHom.comp fA.toMonoidHom).range
    rw [MonoidHom.range_comp, MonoidHom.range_comp, hRrange, hA]
    exact hI
  have hWild := actualNormalizationWildSubgroup_map_le_of_inertiaRange_le
    r.toValuationSubring L Ω R pchar v.toValuationSubring K Ω Q
      (i.comp fR) (conj.comp fA) hRange
  refine ⟨a, ?_⟩
  rintro _ ⟨τ, ⟨σ, hσ, rfl⟩, rfl⟩
  obtain ⟨ρ, hρ, hρσ⟩ := hWild ⟨σ, hσ, rfl⟩
  exact ⟨fA ρ, ⟨ρ, hρ, rfl⟩, hρσ⟩

end EtaleFundamentalGroups.Inertia
