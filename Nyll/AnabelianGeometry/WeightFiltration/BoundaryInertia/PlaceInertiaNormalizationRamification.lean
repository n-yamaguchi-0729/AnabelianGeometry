module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.PlaceNormalizationInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PlaceInertiaParameterRamification

/-! # The common inertia parameter at the actual localized prime -/

public section

noncomputable section

open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia IsDedekindDomain
open scoped Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] Place.instIsFractionRingIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  placeBaseAmbientAlgebra placeBaseAmbientTower
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  Place.placeOfPrimeAlgebra Place.placeOfPrimeIsScalarTower
  Place.placeOfPrimeIsLocalization finiteNormalizationPlaceAmbientTower
  originalPlaceNormalizationAction extendingPlaceNormalizationAction
  normalizationCommAlgGaloisAction

local instance localizedPlaceConstantAmbientTower
    {k F Ω : Type} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    (v : Place k F) : IsScalarTower k v.toValuationSubring Ω :=
  IsScalarTower.of_algebraMap_eq (IsScalarTower.algebraMap_apply k F Ω)

/-- For the finite place selected by a contraction, the common inertia
parameter at the actual localized prime gains exactly the ramification-index
power after scalar restriction. -/
theorem placeOfPrime_inertiaConstantRootsEquiv_restrictScalars
    (k F L Ω : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Field L] [Field Ω]
    [Algebra k F] [Algebra k L] [Algebra k Ω] [Algebra F L]
    [IsScalarTower k F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsScalarTower k F Ω] [IsScalarTower k L Ω]
    [IsSepClosure F Ω] [IsSepClosure L Ω]
    (v : Place k F) (P : HeightOneSpectrum (Place.integralClosureAt L v))
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [hQ : Q.IsMaximal]
    (hP : P.asIdeal = absoluteNormalizationPrimeContraction
      (A := v.toValuationSubring) (L := L) (Omega := Ω) Q) :
    let w := Place.placeOfPrime P
    let R := (Place.placeOfPrime P).toValuationSubring
    let QB := Q.comap (normalizationIntegralBaseRingEquiv
      v.toValuationSubring (Place.integralClosureAt L v) Ω).toRingHom
    let q : Ideal (normalizationCommAlgCat R Ω) := QB.map
      (normalizationBaseLocalizationRingMap (Place.integralClosureAt L v) R Ω)
    ∃ hq : q.IsMaximal,
      let : q.IsMaximal := hq
      ∀ b : (primeToRootsSystem k k).inverseLimit,
        (actualNormalizationInertiaElement w.toValuationSubring L Ω q
          (placeInertiaConstantRootsEquiv k L Ω w q b)).restrictScalars F =
        actualNormalizationInertiaElement v.toValuationSubring F Ω Q
          (placeInertiaConstantRootsEquiv k F Ω v Q (b ^ w.ramificationIndex F)) := by
  intro w R QB q
  let Qraw : Ideal (integralClosure v.toValuationSubring Ω) := Q
  let qraw : Ideal (integralClosure w.toValuationSubring Ω) := q
  let : Qraw.IsMaximal := hQ
  let : Qraw.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  let : IsGalois L Ω := inferInstance
  have hloc := placeOfPrime_normalization_inertia_comap v P Qraw hP
  let hq : q.IsMaximal := hloc.1
  refine ⟨hq, ?_⟩
  intro maxq b
  let eb := placeInertiaConstantRootsEquiv k L Ω w q
  let σ := actualNormalizationInertiaElement w.toValuationSubring L Ω q (eb b)
  have hσ : σ ∈ q.inertia Gal(Ω/L) := (eb b).property
  have hσraw : σ ∈ qraw.inertia Gal(Ω/L) :=
    (congrArg (fun I : Subgroup Gal(Ω/L) => σ ∈ I)
      (normalizationCommAlg_inertia_eq_fractionFieldInertia (F := L) q)).mp hσ
  have hloc' : (Qraw.inertia Gal(Ω/F)).comap (AlgEquiv.restrictScalarsHom F) =
      qraw.inertia Gal(Ω/L) := hloc.2
  have hbaseRaw : σ.restrictScalars F ∈ Qraw.inertia Gal(Ω/F) := by
    change σ ∈ (Qraw.inertia Gal(Ω/F)).comap (AlgEquiv.restrictScalarsHom F)
    exact (congrArg (fun I : Subgroup Gal(Ω/L) => σ ∈ I) hloc').mpr hσraw
  have hbase : σ.restrictScalars F ∈ Q.inertia Gal(Ω/F) :=
    (congrArg (fun I : Subgroup Gal(Ω/F) => σ.restrictScalars F ∈ I)
      (normalizationCommAlg_inertia_eq_fractionFieldInertia (F := F) Q)).mpr hbaseRaw
  let τ : (actualNormalizationInertiaGroup v.toValuationSubring F Ω Q).carrier :=
    ⟨σ.restrictScalars F, hbase⟩
  let e := placeInertiaConstantRootsEquiv k F Ω v Q
  let t := e.symm τ
  have ht : actualNormalizationInertiaElement v.toValuationSubring F Ω Q (e t) =
      σ.restrictScalars F :=
    congrArg (actualNormalizationInertiaElement v.toValuationSubring F Ω Q) (e.apply_symm_apply τ)
  have hor (x : F) : w.ord (algebraMap F L x) = (w.ramificationIndex F : ℤ) * v.ord x := by
    rw [w.ord_restrict, Place.restrict_placeOfPrime P]
  have hparam : t = b ^ w.ramificationIndex F :=
    placeInertiaConstantRootsEquiv_compare_parameter k F L Ω Ω v w Q q
      (IsScalarTower.toAlgHom k F L) (AlgHom.id k Ω)
      (fun x => IsScalarTower.algebraMap_apply F L Ω x) (w.ramificationIndex F) hor t b
      (fun z => congrArg (fun a : Gal(Ω/F) => a z) ht)
  exact (congrArg (fun b' => actualNormalizationInertiaElement v.toValuationSubring F Ω Q (e b'))
    hparam.symm).trans ht |>.symm

end AnabelianGeometry.WeightFiltration
