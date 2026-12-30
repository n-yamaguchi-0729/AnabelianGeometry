module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.FieldChartPeripheralImages
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedCuspAmbientContraction
public import Nyll.AnabelianGeometry.WeightFiltration.FieldChartBoundaryPrimeTransport

/-! # The original native inertia and decomposition in a chart -/

public section

noncomputable section

open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

/-- Composite contractions refer to the same normalization values in Ω. -/
theorem NormalizationPrimeContractsAlongAmbient.trans
    {A B C Ω : Type*} [CommRing A] [CommRing B] [CommRing C] [Field Ω]
    [Algebra A Ω] [Algebra B Ω] [Algebra C Ω]
    {P : Ideal (normalizationCommAlgCat A Ω)}
    {Q : Ideal (normalizationCommAlgCat B Ω)}
    {R : Ideal (normalizationCommAlgCat C Ω)}
    (h₁ : NormalizationPrimeContractsAlongAmbient P Q)
    (h₂ : NormalizationPrimeContractsAlongAmbient Q R)
    (h₃ : NormalizationPrimeContractsAlongAmbient R Q) :
    NormalizationPrimeContractsAlongAmbient P R := by
  intro a
  constructor
  · intro h
    obtain ⟨b, hb, hv⟩ := (h₁ a).mp h
    obtain ⟨c, hc, hw⟩ := (h₂ b).mp hb
    exact ⟨c, hc, hw.trans hv⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨b, hb, hv⟩ := (h₃ c).mp hc
    exact (h₁ a).mpr ⟨b, hb, hv.trans h⟩

end EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction
  placeBaseAmbientAlgebra placeBaseAmbientTower

/-- The specified field-coordinate equivalence preserves ambient values and
both peripheral images through the original scalar restriction. -/
theorem exists_fieldCoordinate_normalizationPrime_same_peripheral
    {k F L Ω : Type} [Field k] [Field F] [Field L] [Field Ω]
    [Algebra k F] [Algebra k L] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F L Ω] [IsSepClosure F Ω] [IsSepClosure L Ω]
    (e : F ≃ₐ[k] L) (he : ∀ a : F, e a = algebraMap F L a)
    (p : Place k F) (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω))
    [Q.IsMaximal] {G : Type*} [Group G]
    (mF : Gal(Ω/F) →* G) (mL : Gal(Ω/L) →* G)
    (hm : mF.comp (AlgEquiv.restrictScalarsHom F) = mL) :
    let w := Place.congrRingEquiv e.toRingEquiv e.commutes p
    ∃ R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω),
      R.IsMaximal ∧ NormalizationPrimeContractsAlongAmbient R Q ∧
      (Q.inertia Gal(Ω/F)).map mF = (R.inertia Gal(Ω/L)).map mL ∧
      (MulAction.stabilizer Gal(Ω/F) Q).map mF = (MulAction.stabilizer Gal(Ω/L) R).map mL := by
  intro w
  let eV : p.toValuationSubring ≃+* w.toValuationSubring :=
    Place.congrValuationSubringEquiv e.toRingEquiv e.commutes p
  let : Algebra p.toValuationSubring w.toValuationSubring := eV.toRingHom.toAlgebra
  let : IsScalarTower p.toValuationSubring w.toValuationSubring Ω :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (IsScalarTower.algebraMap_apply p.toValuationSubring F Ω a).trans
        ((IsScalarTower.algebraMap_apply F L Ω (a : F)).trans
          ((congrArg (algebraMap L Ω) (he (a : F)).symm).trans
            (IsScalarTower.algebraMap_apply w.toValuationSubring L Ω (eV a)).symm))
  let : Algebra.IsIntegral p.toValuationSubring w.toValuationSubring := by
    refine ⟨fun a => ?_⟩
    obtain ⟨b, rfl⟩ := eV.surjective a
    exact isIntegral_algebraMap
  let E := normalizationIntegralBaseNativeRingEquiv
    p.toValuationSubring w.toValuationSubring Ω
  let R := Q.comap E.toRingHom
  have hR : R.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective E.toRingHom E.surjective (K := Q)
  have hsurj : Function.Surjective (algebraMap F L) := fun a => by
    obtain ⟨b, hb⟩ := e.surjective a
    exact ⟨b, (he b).symm.trans hb⟩
  have hdata := fieldChart_normalizationPeripheral_images
    p.toValuationSubring w.toValuationSubring F L Ω hsurj Q mF mL hm
  exact ⟨R, hR, normalizationPrimeContractsAlongAmbient_comap E.toRingHom
    (normalizationIntegralBaseRingEquiv_toAmbient
      p.toValuationSubring w.toValuationSubring Ω) Q, hdata⟩

/-- Recover the coordinate-field prime of a specified native prime. Both
ambient contractions refer to the unchanged native prime. -/
theorem exists_fieldCoordinate_originalPrime_ambient
    {k F L Ω : Type} [Field k] [Field F] [Field L] [Field Ω]
    [Algebra k F] [Algebra k L] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F L Ω]
    (e : F ≃ₐ[k] L) (he : ∀ a : F, e a = algebraMap F L a)
    (p : Place k F) :
    let w := Place.congrRingEquiv e.toRingEquiv e.commutes p
    ∀ (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)), R.IsMaximal →
      ∃ Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω),
        Q.IsMaximal ∧ NormalizationPrimeContractsAlongAmbient Q R ∧
        NormalizationPrimeContractsAlongAmbient R Q := by
  intro w R hR
  let eV := Place.congrValuationSubringEquiv e.toRingEquiv e.commutes p
  let : Algebra p.toValuationSubring w.toValuationSubring := eV.toRingHom.toAlgebra
  let : IsScalarTower p.toValuationSubring w.toValuationSubring Ω :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (IsScalarTower.algebraMap_apply p.toValuationSubring F Ω a).trans
        ((IsScalarTower.algebraMap_apply F L Ω (a : F)).trans
          ((congrArg (algebraMap L Ω) (he (a : F)).symm).trans
            (IsScalarTower.algebraMap_apply w.toValuationSubring L Ω (eV a)).symm))
  let : Algebra.IsIntegral p.toValuationSubring w.toValuationSubring := by
    refine ⟨fun a => ?_⟩
    obtain ⟨b, rfl⟩ := eV.surjective a
    exact isIntegral_algebraMap
  let E := normalizationIntegralBaseNativeRingEquiv
    p.toValuationSubring w.toValuationSubring Ω
  let Q := R.comap E.symm.toRingHom
  have hQ : Q.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective E.symm.toRingHom E.symm.surjective (H := hR)
  have hE : ∀ a, normalizationCommAlgInclusion p.toValuationSubring Ω (E a) =
      normalizationCommAlgInclusion w.toValuationSubring Ω a :=
    normalizationIntegralBaseRingEquiv_toAmbient p.toValuationSubring w.toValuationSubring Ω
  have hEi (a : normalizationCommAlgCat p.toValuationSubring Ω) :
      normalizationCommAlgInclusion w.toValuationSubring Ω (E.symm a) =
        normalizationCommAlgInclusion p.toValuationSubring Ω a :=
    (hE (E.symm a)).symm.trans
      (congrArg (normalizationCommAlgInclusion p.toValuationSubring Ω) (E.apply_symm_apply a))
  have hQR : Q.comap E.toRingHom = R := by
    ext z
    change E.symm (E z) ∈ R ↔ z ∈ R
    rw [E.symm_apply_apply]
  exact ⟨Q, hQ, normalizationPrimeContractsAlongAmbient_comap E.symm.toRingHom hEi R,
    hQR ▸ normalizationPrimeContractsAlongAmbient_comap E.toRingHom hE Q⟩

end AnabelianGeometry.WeightFiltration
