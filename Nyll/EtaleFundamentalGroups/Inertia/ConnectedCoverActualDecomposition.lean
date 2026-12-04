/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverActualInertia
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationDecompositionBaseLocalization
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseDecomposition
public import Mathlib.RingTheory.Ideal.Pointwise

/-!
# Actual decomposition intersections above a fixed boundary prime

The finite normalization center and its local prime are the same ones used
for inertia. Restriction and localization compare the actual decomposition
stabilizers, so the cover's image is the subgroup intersection at that prime.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open AlgebraicCurve IsDedekindDomain AnabelianGeometry.WeightFiltration
open scoped Pointwise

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
  normalizationCommAlgGaloisAction

universe u

/-- Decomposition at the literal localized prime is the restriction comap
of decomposition at the original normalization prime. -/
theorem placeOfPrime_normalization_decomposition_comap
    {k F L Ω : Type u} [Field k] [Field F] [Field L] [Field Ω]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [Algebra.IsAlgebraic F Ω] [IsGalois L Ω]
    (v : Place k F)
    (P : HeightOneSpectrum (Place.integralClosureAt L v))
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsPrime]
    (hP : P.asIdeal = absoluteNormalizationPrimeContraction
      (A := v.toValuationSubring) (L := L) (Omega := Ω) Q) :
    let R := (Place.placeOfPrime P).toValuationSubring
    let : MulAction Gal(Ω/L) (Ideal (integralClosure R Ω)) :=
      let : MulSemiringAction Gal(Ω/L) (integralClosure R Ω) :=
        inferInstance
      Ideal.pointwiseDistribMulAction.toMulAction
    let QB := Q.comap (normalizationIntegralBaseRingEquiv
      v.toValuationSubring (Place.integralClosureAt L v) Ω).toRingHom
    let q := QB.map (normalizationBaseLocalizationRingMap (Place.integralClosureAt L v) R Ω)
    q.IsMaximal ∧
      (MulAction.stabilizer Gal(Ω/F) Q).comap (AlgEquiv.restrictScalarsHom F) =
        MulAction.stabilizer Gal(Ω/L) q := by
  intro R idealAction QB q
  let B := Place.integralClosureAt L v
  have : P.asIdeal.IsPrime := P.isPrime
  let QB' : Ideal (normalizationCommAlgCat B Ω) := QB
  let : QB'.IsPrime := Ideal.IsPrime.comap _
  have hQover : (Q.comap
      (normalizationIntegralBaseRingEquiv v.toValuationSubring B Ω).toRingHom).LiesOver
        P.asIdeal := by
    let Qraw : Ideal (integralClosure v.toValuationSubring Ω) := Q
    exact ⟨hP.trans (normalizationIntegralBase_contraction_eq
      (A := v.toValuationSubring) (L := L) (Ω := Ω) Qraw).symm⟩
  let : QB'.LiesOver P.asIdeal := hQover
  have hlocal := normalizationDecomposition_eq_of_primeLocalization B R L Ω P.asIdeal QB'
  refine ⟨hlocal.1, ?_⟩
  have hB : (MulAction.stabilizer Gal(Ω/F) Q).comap (AlgEquiv.restrictScalarsHom F) =
      MulAction.stabilizer Gal(Ω/L) QB' := by
    ext σ
    have hQB : QB' =
        Q.comap (normalizationIntegralBaseNativeRingEquiv v.toValuationSubring B Ω).toRingHom :=
      rfl
    have hσ : (AlgEquiv.restrictScalarsHom F) σ = σ.restrictScalars F := rfl
    rw [Subgroup.mem_comap, hσ, hQB]
    exact (normalizationIntegralBase_decomposition_iff v.toValuationSubring B Ω F L Q σ).symm
  exact hB.trans hlocal.2

/-- At the same actual localized prime, decomposition inside the actual
connected-cover fundamental group has the exact intersection image. -/
theorem connectedCover_actualPlaceDecomposition_image
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U]
    (Ω : Type) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    {k : Type} [Field k] [Algebra k U.functionField]
    (v : Place k U.functionField)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsPrime]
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
      ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let jL := W.left.fromSpecStalk (genericPoint W.left)
    let hpoint : (ξ L Ω ≫ jL) ≫ W.hom = U.genericExtensionMorphism Ω :=
      finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
    let i := (pointedFundamentalGroupHom W.hom (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint).toMonoidHom
    let qL := (fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (P : HeightOneSpectrum (Place.integralClosureAt L v)),
      P.asIdeal = absoluteNormalizationPrimeContraction
        (A := v.toValuationSubring) (L := L) (Omega := Ω) Q →
      let R := (Place.placeOfPrime P).toValuationSubring
      let : MulAction Gal(Ω/L) (Ideal (integralClosure R Ω)) :=
        let : MulSemiringAction Gal(Ω/L) (integralClosure R Ω) :=
          inferInstance
        Ideal.pointwiseDistribMulAction.toMulAction
      let QB := Q.comap (normalizationIntegralBaseRingEquiv
        v.toValuationSubring (Place.integralClosureAt L v) Ω).toRingHom
      let q := QB.map
        (normalizationBaseLocalizationRingMap (Place.integralClosureAt L v) R Ω)
      q.IsMaximal ∧
        ((MulAction.stabilizer Gal(Ω/L) q).map qL).map i =
          (MulAction.stabilizer Gal(Ω/K) Q).map
            (absoluteGenericGaloisToFundamentalGroup U Ω) ⊓ i.range := by
  intro integral K L baseAlgebra finiteExtension separableExtension g j ambientAlgebra
    ambientTower sepClosure jL hpoint i qL coefficientAlgebra coefficientTower P hP R
    idealAction QB q
  let D := MulAction.stabilizer Gal(Ω/K) Q
  let r : Gal(Ω/L) →* Gal(Ω/K) := AlgEquiv.restrictScalarsHom K
  have hlocal := placeOfPrime_normalization_decomposition_comap v P Q hP
  have hD : D.comap r = MulAction.stabilizer Gal(Ω/L) q := hlocal.2
  have hcover := connectedCover_restrictedSubgroup_image Ω W w D
  exact ⟨hlocal.1, (congrArg (fun S : Subgroup Gal(Ω/L) => (S.map qL).map i) hD).symm.trans
    hcover⟩

end EtaleFundamentalGroups.Inertia
