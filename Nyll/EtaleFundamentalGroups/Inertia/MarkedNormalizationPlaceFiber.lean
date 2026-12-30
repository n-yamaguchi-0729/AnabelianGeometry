/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPlaceDoubleCoset
public import Nyll.EtaleFundamentalGroups.Inertia.MarkedCoverFiberAction

/-!
# Equivariant transport of the actual finite normalization place fibres

The specified normalization primes determine the original extending places.
The finite field restriction, inertia group and deck action are retained
through the given group comparison.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve IsDedekindDomain

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] Place.instIsPrimeCenter Place.instIsFractionRingIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  absolutePlaceNormalizationAction finitePlaceNormalizationAction

universe u

/-- The image of the original inertia in the deck group is the stabilizer
of the extending place selected by the same normalization prime. -/
theorem normalizationPlaceFiber_stabilizer_eq_inertia_image
    {k F L Ω : Type u} [Field k] [IsAlgClosed k] [Field F] [Field L] [Field Ω]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [IsCurveOver k F] [FiniteDimensional F L] [IsGalois F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsSepClosure F Ω]
    (v : Place k F) [Algebra v.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω] [IsScalarTower v.toValuationSubring L Ω]
    {G : Type*} [Group G] (q : Gal(Ω/F) →* G) (ρ : G →* Gal(L/F))
    (hcomp : ρ.comp q = AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L)
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsPrime]
    (P : HeightOneSpectrum (Place.integralClosureAt L v))
    (hP : P.asIdeal = absoluteNormalizationPrimeContraction
      (A := v.toValuationSubring) (L := L) (Omega := Ω) Q) :
    ((Q.inertia Gal(Ω/F)).map q).map ρ =
      MulAction.stabilizer Gal(L/F)
        (⟨Place.placeOfPrime P, Place.restrict_placeOfPrime P⟩ :
          Place.galoisPlaceFiber (L := L) v) := by
  rw [Subgroup.map_map, hcomp, absoluteNormalizationPrime_inertia_map_eq_contraction,
    Place.galoisPlaceFiber_stabilizer_eq_inertia]
  change (absoluteNormalizationPrimeContraction
    (A := v.toValuationSubring) (L := L) (Omega := Ω) Q).inertia Gal(L/F) =
      (Place.fiberCenter L v (Place.restrict_placeOfPrime P)).asIdeal.inertia Gal(L/F)
  rw [Place.fiberCenter_placeOfPrime, hP]

/-- The actual normalization place fibres above matched cusps are transported
with their deck actions by the original marked group equivalence. -/
theorem exists_markedNormalizationPlaceFiber_equiv
    {k F₁ F₂ L₁ L₂ Ω₁ Ω₂ : Type u}
    [Field k] [IsAlgClosed k] [Field F₁] [Field F₂] [Field L₁] [Field L₂]
    [Field Ω₁] [Field Ω₂]
    [Algebra k F₁] [Algebra k F₂] [Algebra k L₁] [Algebra k L₂]
    [Algebra F₁ L₁] [Algebra F₂ L₂] [IsScalarTower k F₁ L₁] [IsScalarTower k F₂ L₂]
    [IsCurveOver k F₁] [IsCurveOver k F₂]
    [FiniteDimensional F₁ L₁] [FiniteDimensional F₂ L₂] [IsGalois F₁ L₁] [IsGalois F₂ L₂]
    [Algebra F₁ Ω₁] [Algebra F₂ Ω₂] [Algebra L₁ Ω₁] [Algebra L₂ Ω₂]
    [IsScalarTower F₁ L₁ Ω₁] [IsScalarTower F₂ L₂ Ω₂] [IsSepClosure F₁ Ω₁] [IsSepClosure F₂ Ω₂]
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
    (ρ₁ : G₁ →* Gal(L₁/F₁)) (ρ₂ : G₂ →* Gal(L₂/F₂))
    (hρ₁ : Function.Surjective ρ₁) (hρ₂ : Function.Surjective ρ₂)
    (hcomp₁ : ρ₁.comp q₁ = AlgEquiv.restrictNormalHom (F := F₁) (K₁ := Ω₁) L₁)
    (hcomp₂ : ρ₂.comp q₂ = AlgEquiv.restrictNormalHom (F := F₂) (K₁ := Ω₂) L₂)
    (e : G₁ ≃* G₂) (μ : Gal(L₁/F₁) ≃* Gal(L₂/F₂))
    (hρ : ∀ g, ρ₂ (e g) = μ (ρ₁ g)) (d : G₂)
    (hI : (((Q₁.inertia Gal(Ω₁/F₁)).map q₁).map e.toMonoidHom).map
          (MulAut.conj d).toMonoidHom =
        (Q₂.inertia Gal(Ω₂/F₂)).map q₂) :
    let w₁ : Place.galoisPlaceFiber (L := L₁) v₁ :=
      ⟨Place.placeOfPrime P₁, Place.restrict_placeOfPrime P₁⟩
    let w₂ : Place.galoisPlaceFiber (L := L₂) v₂ :=
      ⟨Place.placeOfPrime P₂, Place.restrict_placeOfPrime P₂⟩
    ∃ h : Place.galoisPlaceFiber (L := L₁) v₁ ≃ Place.galoisPlaceFiber (L := L₂) v₂,
      (∀ g : G₁, h (ρ₁ g • w₁) = ρ₂ (e g * d⁻¹) • w₂) ∧
      ∀ (ζ : Gal(L₁/F₁)) (w : Place.galoisPlaceFiber (L := L₁) v₁),
        h (ζ • w) = μ ζ • h w := by
  intro w₁ w₂
  exact exists_markedCoverFiber_equiv ρ₁ ρ₂ hρ₁ hρ₂ e μ hρ
    ((Q₁.inertia Gal(Ω₁/F₁)).map q₁) ((Q₂.inertia Gal(Ω₂/F₂)).map q₂) d hI w₁ w₂
    (normalizationPlaceFiber_stabilizer_eq_inertia_image v₁ q₁ ρ₁ hcomp₁ Q₁ P₁ hP₁)
    (normalizationPlaceFiber_stabilizer_eq_inertia_image v₂ q₂ ρ₂ hcomp₂ Q₂ P₂ hP₂)

end EtaleFundamentalGroups.Inertia
