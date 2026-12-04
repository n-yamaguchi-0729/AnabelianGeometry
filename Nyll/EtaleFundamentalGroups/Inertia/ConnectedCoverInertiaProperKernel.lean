/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.OpenPlaceInertiaProperKernel
public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverActualInertia
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeHeightOne

/-!
# Actual cover inertia lies in the proper-extension kernel

The native actual inertia-intersection theorem is applied at the contracted
prime of the prescribed absolute normalization prime. The upper place and
its normalization prime are constructed internally. Full upper inertia dies
on the original proper curve by strict-local naturality. Thus the original
intersection is contained in the image of the actual proper-extension kernel.
No matching of inertia subgroups or vanishing assumption is supplied.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicCurve IsDedekindDomain
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Inertia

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

/-- At the native original pointed covering map, base inertia intersected
with the actual cover image comes from the proper compactification kernel. -/
theorem connectedCover_actualPlaceInertia_le_proper_kernel
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U]
    (Ω : Type) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    {k : Type} [Field k] [Algebra k U.functionField]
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
    let i := (pointedFundamentalGroupHom W.hom (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint).toMonoidHom
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
    ∀ {Y : Scheme} [IsIntegral Y] [IsNormalIntegral Y]
      (c : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
      (j : W.left ⟶ Y) [IsOpenImmersion j]
      (_hbase : (jL ≫ j) ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k L))),
      genericPlaceInertia U v Q ⊓ i.range ≤
        (fundamentalGroupHom j (ξ L Ω ≫ jL)).toMonoidHom.ker.map i := by
  intro hIntegral K L algKL finKL sepKL g jField algLΩ towerKLΩ sepClosureL jL hpoint i
    algkL towerkKL Y hY hYnormal c hc hproper j hj hbase
  obtain ⟨P, hP⟩ :=
    exists_heightOneSpectrum_absoluteNormalizationPrimeContraction (L := L) v Q
  let R := (Place.placeOfPrime P).toValuationSubring
  let QB := Q.comap (normalizationIntegralBaseRingEquiv
    v.toValuationSubring (Place.integralClosureAt L v) Ω).toRingHom
  let q := QB.map (normalizationBaseLocalizationRingMap (Place.integralClosureAt L v) R Ω)
  have hactual : q.IsMaximal ∧
      (genericPlaceInertia W.left (Place.placeOfPrime P) q).map i =
        genericPlaceInertia U v Q ⊓ i.range :=
    connectedCover_actualPlaceInertia_image Ω v Q W w P hP
  have hkillAll := genericPlaceInertia_le_proper_open_kernel
    (Ω := Ω) c j hbase (Place.placeOfPrime P)
  have hkill : genericPlaceInertia W.left (Place.placeOfPrime P) q ≤
      (fundamentalGroupHom j (ξ L Ω ≫ jL)).toMonoidHom.ker :=
    @hkillAll q hactual.1
  rw [← hactual.2]
  exact Subgroup.map_mono hkill

end EtaleFundamentalGroups.Inertia
