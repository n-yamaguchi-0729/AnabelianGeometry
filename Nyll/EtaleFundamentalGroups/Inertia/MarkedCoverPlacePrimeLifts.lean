module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPlaceConjugatePrime
public import Nyll.EtaleFundamentalGroups.Inertia.MarkedNormalizationPlaceFiber

/-! # Actual absolute lifts at a matched pair of extending places -/

public section

noncomputable section

open AlgebraicCurve IsDedekindDomain
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] Place.instIsPrimeCenter Place.instIsFractionRingIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt

universe u

local instance markedCoverPrimeRawAction
    {k F Ω : Type u} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra F Ω] [Algebra.IsAlgebraic F Ω]
    (v : Place k F) [Algebra v.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω] :
    MulSemiringAction Gal(Ω/F) (integralClosure v.toValuationSubring Ω) :=
  IsIntegralClosure.MulSemiringAction v.toValuationSubring F Ω _

section OnePlace

variable {k F L Ω : Type u} [Field k] [IsAlgClosed k] [Field F] [Field L] [Field Ω]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [IsCurveOver k F] [FiniteDimensional F L] [IsGalois F L]
  [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsSepClosure F Ω]
  (v : Place k F) [Algebra v.toValuationSubring Ω]
  [IsScalarTower v.toValuationSubring F Ω] [IsScalarTower v.toValuationSubring L Ω]

/-- A translate of the selected extending place contracts the translated
original normalization prime under the same deck restriction. -/
theorem normalizationPlaceFiber_smul_fiberCenter
    {G : Type*} [Group G] (q : Gal(Ω/F) →* G) (ρ : G →* Gal(L/F))
    (hρ : Function.Surjective ρ)
    (hcomp : ρ.comp q = AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L)
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsPrime]
    (P : HeightOneSpectrum (Place.integralClosureAt L v))
    (hP : P.asIdeal = absoluteNormalizationPrimeContraction
      (A := v.toValuationSubring) (L := L) (Omega := Ω) Q)
    (σ : Gal(Ω/F))
    (w : Place.galoisPlaceFiber (L := L) v)
    (hw : ρ (q σ) • (⟨Place.placeOfPrime P, Place.restrict_placeOfPrime P⟩ :
      Place.galoisPlaceFiber (L := L) v) = w) :
    (Place.fiberCenter L v w.property).asIdeal =
      absoluteNormalizationPrimeContraction (A := v.toValuationSubring)
        (L := L) (Omega := Ω) (σ • Q) := by
  have h := normalizationPlaceDoubleCosetEquiv_mk_fiberCenter v q ρ hρ hcomp Q P hP σ
  dsimp only at h
  rw [normalizationPlaceDoubleCosetEquiv_mk, hw] at h
  exact h

end OnePlace

/-- For a given matched place, choose literal absolute lifts of its two
retained representatives. The same lift selects each actual local prime,
and their relation retains the original geometric conjugator. -/
theorem markedNormalizationPlaceFiber_exists_primeLifts
    {k F₁ F₂ L₁ L₂ Ω₁ Ω₂ : Type u}
    [Field k] [IsAlgClosed k] [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    [Field Ω₁] [Field Ω₂]
    [Algebra k F₁] [Algebra k F₂] [Algebra k L₁] [Algebra k L₂]
    [Algebra F₁ L₁] [Algebra F₂ L₂] [IsScalarTower k F₁ L₁] [IsScalarTower k F₂ L₂]
    [IsCurveOver k F₁] [IsCurveOver k F₂]
    [FiniteDimensional F₁ L₁] [FiniteDimensional F₂ L₂] [IsGalois F₁ L₁] [IsGalois F₂ L₂]
    [Algebra F₁ Ω₁] [Algebra F₂ Ω₂] [Algebra L₁ Ω₁] [Algebra L₂ Ω₂]
    [IsScalarTower F₁ L₁ Ω₁] [IsScalarTower F₂ L₂ Ω₂]
    [IsSepClosure F₁ Ω₁] [IsSepClosure F₂ Ω₂]
    (v₁ : Place k F₁) (v₂ : Place k F₂)
    [Algebra v₁.toValuationSubring Ω₁] [Algebra v₂.toValuationSubring Ω₂]
    [IsScalarTower v₁.toValuationSubring F₁ Ω₁] [IsScalarTower v₂.toValuationSubring F₂ Ω₂]
    [IsScalarTower v₁.toValuationSubring L₁ Ω₁] [IsScalarTower v₂.toValuationSubring L₂ Ω₂]
    (Q₁ : Ideal (integralClosure v₁.toValuationSubring Ω₁)) [Q₁.IsPrime]
    (Q₂ : Ideal (integralClosure v₂.toValuationSubring Ω₂)) [Q₂.IsPrime]
    (P₁ : HeightOneSpectrum (Place.integralClosureAt L₁ v₁))
    (P₂ : HeightOneSpectrum (Place.integralClosureAt L₂ v₂))
    (hP₁ : P₁.asIdeal = absoluteNormalizationPrimeContraction
      (A := v₁.toValuationSubring) (L := L₁) (Omega := Ω₁) Q₁)
    (hP₂ : P₂.asIdeal = absoluteNormalizationPrimeContraction
      (A := v₂.toValuationSubring) (L := L₂) (Omega := Ω₂) Q₂)
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (q₁ : Gal(Ω₁/F₁) →* G₁) (q₂ : Gal(Ω₂/F₂) →* G₂)
    (hq₁ : Function.Surjective q₁) (hq₂ : Function.Surjective q₂)
    (ρ₁ : G₁ →* Gal(L₁/F₁)) (ρ₂ : G₂ →* Gal(L₂/F₂))
    (hρ₁ : Function.Surjective ρ₁) (hρ₂ : Function.Surjective ρ₂)
    (hcomp₁ : ρ₁.comp q₁ = AlgEquiv.restrictNormalHom (F := F₁) (K₁ := Ω₁) L₁)
    (hcomp₂ : ρ₂.comp q₂ = AlgEquiv.restrictNormalHom (F := F₂) (K₁ := Ω₂) L₂)
    (e : G₁ ≃* G₂) (d : G₂)
    (τ : Place.galoisPlaceFiber (L := L₁) v₁ ≃ Place.galoisPlaceFiber (L := L₂) v₂) :
    let z₁ : Place.galoisPlaceFiber (L := L₁) v₁ :=
      ⟨Place.placeOfPrime P₁, Place.restrict_placeOfPrime P₁⟩
    let z₂ : Place.galoisPlaceFiber (L := L₂) v₂ :=
      ⟨Place.placeOfPrime P₂, Place.restrict_placeOfPrime P₂⟩
    (∀ x : G₁, τ (ρ₁ x • z₁) = ρ₂ (e x * d⁻¹) • z₂) →
    ∀ w : Place.galoisPlaceFiber (L := L₁) v₁,
      ∃ (σ₁ : Gal(Ω₁/F₁)) (σ₂ : Gal(Ω₂/F₂)),
        q₂ σ₂ = e (q₁ σ₁) * d⁻¹ ∧
        (Place.fiberCenter L₁ v₁ w.property).asIdeal =
          absoluteNormalizationPrimeContraction
            (A := v₁.toValuationSubring) (L := L₁) (Omega := Ω₁) (σ₁ • Q₁) ∧
        (Place.fiberCenter L₂ v₂ (τ w).property).asIdeal =
          absoluteNormalizationPrimeContraction
            (A := v₂.toValuationSubring) (L := L₂) (Omega := Ω₂) (σ₂ • Q₂) := by
  intro z₁ z₂ hτ w
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq Gal(L₁/F₁) z₁ w
  obtain ⟨σ₁, hσ₁⟩ := (hρ₁.comp hq₁) γ
  obtain ⟨σ₂, hσ₂⟩ := hq₂ (e (q₁ σ₁) * d⁻¹)
  have hw : ρ₁ (q₁ σ₁) • z₁ = w := (congrArg (· • z₁) hσ₁).trans hγ
  have hv : ρ₂ (q₂ σ₂) • z₂ = τ w :=
    (congrArg (fun g => ρ₂ g • z₂) hσ₂).trans ((hτ _).symm.trans (congrArg τ hw))
  exact ⟨σ₁, σ₂, hσ₂,
    normalizationPlaceFiber_smul_fiberCenter v₁ q₁ ρ₁ hρ₁ hcomp₁ Q₁ P₁ hP₁ σ₁ w hw,
    normalizationPlaceFiber_smul_fiberCenter v₂ q₂ ρ₂ hρ₂ hcomp₂ Q₂ P₂ hP₂ σ₂ (τ w) hv⟩

end EtaleFundamentalGroups.Inertia
