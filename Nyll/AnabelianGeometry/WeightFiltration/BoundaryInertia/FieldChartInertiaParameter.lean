module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.FieldChartBoundaryPrimeTransport
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationActionComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PlaceInertiaParameterRamification

/-! # The common inertia parameter in the literal function-field chart -/

public section

noncomputable section

open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open scoped Pointwise

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower
  normalizationCommAlgGaloisAction

local instance fieldChartConstantAmbientTower
    {k F Ω : Type} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
    (v : Place k F) : IsScalarTower k v.toValuationSubring Ω :=
  IsScalarTower.of_algebraMap_eq (IsScalarTower.algebraMap_apply k F Ω)

/-- The normalization prime transported by a coefficient-compatible field
coordinate identifies the original absolute inertia parameters pointwise. -/
theorem exists_fieldChart_normalizationPrime_same_parameter
    (k F L Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field L] [Field Ω]
    [Algebra k F] [Algebra k L] [Algebra k Ω] [Algebra F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsScalarTower k F Ω] [IsScalarTower k L Ω] [IsSepClosure F Ω] [IsSepClosure L Ω]
    (e : F ≃ₐ[k] L) (he : ∀ a, e a = algebraMap F L a)
    (p : Place k F)
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [hQ : Q.IsMaximal] :
    let w := Place.congrRingEquiv e.toRingEquiv e.commutes p
    ∃ (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)) (hR : R.IsMaximal),
      let : R.IsMaximal := hR
      ∀ b : (primeToRootsSystem k k).inverseLimit,
        (actualNormalizationInertiaElement w.toValuationSubring L Ω R
          (placeInertiaConstantRootsEquiv k L Ω w R b)).restrictScalars F =
        actualNormalizationInertiaElement p.toValuationSubring F Ω Q
          (placeInertiaConstantRootsEquiv k F Ω p Q b) := by
  intro w
  let eV : p.toValuationSubring ≃+* w.toValuationSubring :=
    Place.congrValuationSubringEquiv e.toRingEquiv e.commutes p
  let : Algebra p.toValuationSubring w.toValuationSubring := eV.toRingHom.toAlgebra
  let : IsScalarTower p.toValuationSubring w.toValuationSubring Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    calc
      algebraMap p.toValuationSubring Ω x = algebraMap F Ω (x : F) :=
        IsScalarTower.algebraMap_apply p.toValuationSubring F Ω x
      _ = algebraMap L Ω (algebraMap F L (x : F)) :=
        IsScalarTower.algebraMap_apply F L Ω (x : F)
      _ = algebraMap L Ω (e (x : F)) := congrArg (algebraMap L Ω) (he (x : F)).symm
      _ = algebraMap w.toValuationSubring Ω (eV x) :=
        (IsScalarTower.algebraMap_apply w.toValuationSubring L Ω (eV x)).symm
  let : Algebra.IsIntegral p.toValuationSubring w.toValuationSubring := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := eV.surjective x
    exact isIntegral_algebraMap
  let eN := normalizationIntegralBaseRingEquiv p.toValuationSubring w.toValuationSubring Ω
  let R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω) := Q.comap eN.toRingHom
  have hR : R.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective eN.toRingHom eN.surjective (K := Q) (H := hQ)
  refine ⟨R, hR, ?_⟩
  intro maxR b
  let eB := placeInertiaConstantRootsEquiv k L Ω w R
  let σ := actualNormalizationInertiaElement w.toValuationSubring L Ω R (eB b)
  have hI : (Q.inertia Gal(Ω/F)).comap (AlgEquiv.restrictScalarsHom F) = R.inertia Gal(Ω/L) :=
    normalizationCommAlg_integralBase_inertia_comap (F := F) (L := L) Q
  have hσ : σ ∈ R.inertia Gal(Ω/L) := (eB b).property
  have hbase : σ.restrictScalars F ∈ Q.inertia Gal(Ω/F) := by
    change σ ∈ (Q.inertia Gal(Ω/F)).comap (AlgEquiv.restrictScalarsHom F)
    exact (congrArg (fun I : Subgroup Gal(Ω/L) => σ ∈ I) hI).mpr hσ
  let τ : (actualNormalizationInertiaGroup p.toValuationSubring F Ω Q).carrier :=
    ⟨σ.restrictScalars F, hbase⟩
  let eA := placeInertiaConstantRootsEquiv k F Ω p Q
  let t := eA.symm τ
  have ht : actualNormalizationInertiaElement p.toValuationSubring F Ω Q (eA t) =
      σ.restrictScalars F :=
    congrArg (actualNormalizationInertiaElement p.toValuationSubring F Ω Q) (eA.apply_symm_apply τ)
  have ht' : t = b := by
    simpa only [pow_one] using
      placeInertiaConstantRootsEquiv_compare_parameter k F L Ω Ω p w Q R e.toAlgHom (AlgHom.id k Ω)
        (fun x => (IsScalarTower.algebraMap_apply F L Ω x).trans
          (congrArg (algebraMap L Ω) (he x).symm))
        1 (fun x => (Place.ord_congrRingEquiv e.toRingEquiv e.commutes p x).trans (one_mul _).symm)
        t b (fun z => congrArg (fun a : Gal(Ω/F) => a z) ht)
  exact (congrArg (fun b' => actualNormalizationInertiaElement p.toValuationSubring F Ω Q (eA b'))
    ht'.symm).trans ht |>.symm

end AnabelianGeometry.WeightFiltration
