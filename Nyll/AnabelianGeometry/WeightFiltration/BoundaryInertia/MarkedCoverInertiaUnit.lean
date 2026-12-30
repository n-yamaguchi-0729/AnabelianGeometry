module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TranslatedCoverInertiaParameter

/-! # The common unit on the matched original extending cusp parameters -/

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
  normalizationCommAlgGaloisAction

local instance markedCoverInertiaConstantTower
    {k F Ω : Type} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
    (v : Place k F) : IsScalarTower k v.toValuationSubring Ω :=
  IsScalarTower.of_algebraMap_eq (IsScalarTower.algebraMap_apply k F Ω)

/-- The retained group gives the same unit on the actual local cover inertia
at the selected translates. It is computed after genuine scalar restriction
from the two same-prime localized normalizations. -/
theorem markedNormalizationCoverInertia_parameter
    (k F₁ F₂ L₁ L₂ Ω₁ Ω₂ : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Field F₁] [Field F₂] [Field L₁] [Field L₂] [Field Ω₁] [Field Ω₂]
    [Algebra k F₁] [Algebra k F₂] [Algebra k L₁] [Algebra k L₂]
    [Algebra k Ω₁] [Algebra k Ω₂] [Algebra F₁ L₁] [Algebra F₂ L₂]
    [IsScalarTower k F₁ L₁] [IsScalarTower k F₂ L₂]
    [FiniteDimensional F₁ L₁] [FiniteDimensional F₂ L₂]
    [Algebra.IsSeparable F₁ L₁] [Algebra.IsSeparable F₂ L₂]
    [Algebra F₁ Ω₁] [Algebra F₂ Ω₂] [Algebra L₁ Ω₁] [Algebra L₂ Ω₂]
    [IsScalarTower F₁ L₁ Ω₁] [IsScalarTower F₂ L₂ Ω₂]
    [IsScalarTower k F₁ Ω₁] [IsScalarTower k F₂ Ω₂]
    [IsScalarTower k L₁ Ω₁] [IsScalarTower k L₂ Ω₂]
    [IsSepClosure F₁ Ω₁] [IsSepClosure F₂ Ω₂] [IsSepClosure L₁ Ω₁] [IsSepClosure L₂ Ω₂]
    (v₁ : Place k F₁) (v₂ : Place k F₂)
    (P₁ : HeightOneSpectrum (Place.integralClosureAt L₁ v₁))
    (P₂ : HeightOneSpectrum (Place.integralClosureAt L₂ v₂))
    (Q₁ : Ideal (normalizationCommAlgCat v₁.toValuationSubring Ω₁))
    (Q₂ : Ideal (normalizationCommAlgCat v₂.toValuationSubring Ω₂))
    [Q₁.IsMaximal] [Q₂.IsMaximal]
    (σ₁ : Gal(Ω₁/F₁)) (σ₂ : Gal(Ω₂/F₂))
    (hP₁ : P₁.asIdeal = absoluteNormalizationPrimeContraction
      (A := v₁.toValuationSubring) (L := L₁) (Omega := Ω₁) (σ₁ • Q₁))
    (hP₂ : P₂.asIdeal = absoluteNormalizationPrimeContraction
      (A := v₂.toValuationSubring) (L := L₂) (Omega := Ω₂) (σ₂ • Q₂))
    (hram : (Place.placeOfPrime P₁).ramificationIndex F₁ =
      (Place.placeOfPrime P₂).ramificationIndex F₂)
    {H₁ H₂ R : Type*} [Group H₁] [Group H₂] [Group R]
    (m₁ : Gal(Ω₁/F₁) →* H₁) (m₂ : Gal(Ω₂/F₂) →* H₂)
    (e : H₁ ≃* H₂) (d : H₂) (hs : m₂ σ₂ = e (m₁ σ₁) * d⁻¹)
    (q : (primeToRootsSystem k k).inverseLimit →* R) (u : R ≃* R)
    (a₁ : R → H₁) (a₂ : R → H₂)
    (h₁ : ∀ b, m₁ (actualNormalizationInertiaElement v₁.toValuationSubring F₁ Ω₁ Q₁
      (placeInertiaConstantRootsEquiv k F₁ Ω₁ v₁ Q₁ b)) = a₁ (q b))
    (h₂ : ∀ b, m₂ (actualNormalizationInertiaElement v₂.toValuationSubring F₂ Ω₂ Q₂
      (placeInertiaConstantRootsEquiv k F₂ Ω₂ v₂ Q₂ b)) = a₂ (q b))
    (hu : ∀ b, d * e (a₁ b) * d⁻¹ = a₂ (u b)) :
    let w₁ := Place.placeOfPrime P₁
    let w₂ := Place.placeOfPrime P₂
    let R₁ := translatedCoverNormalizationPrime v₁ P₁ Q₁ σ₁
    let R₂ := translatedCoverNormalizationPrime v₂ P₂ Q₂ σ₂
    ∃ (hR₁ : R₁.IsMaximal) (hR₂ : R₂.IsMaximal),
      let : R₁.IsMaximal := hR₁
      let : R₂.IsMaximal := hR₂
      ∀ b₁ b₂ : (primeToRootsSystem k k).inverseLimit, u (q b₁) = q b₂ →
        e (m₁ (coverInertiaParameterRestriction k F₁ L₁ Ω₁ w₁ R₁ b₁)) =
        m₂ (coverInertiaParameterRestriction k F₂ L₂ Ω₂ w₂ R₂ b₂) := by
  intro w₁ w₂ R₁ R₂
  obtain ⟨hR₁, hLoc₁⟩ := placeOfPrime_translated_inertiaParameter_image
    k F₁ L₁ Ω₁ v₁ P₁ Q₁ σ₁ hP₁ m₁
  obtain ⟨hR₂, hLoc₂⟩ := placeOfPrime_translated_inertiaParameter_image
    k F₂ L₂ Ω₂ v₂ P₂ Q₂ σ₂ hP₂ m₂
  refine ⟨hR₁, hR₂, ?_⟩
  intro maxR₁ maxR₂ b₁ b₂ hb
  let r := w₁.ramificationIndex F₁
  have hpower : u (q (b₁ ^ r)) = q (b₂ ^ w₂.ramificationIndex F₂) := by
    rw [map_pow, map_pow, map_pow, hb, ← hram]
  let z₁ := a₁ (q (b₁ ^ r))
  let z₂ := a₂ (q (b₂ ^ w₂.ramificationIndex F₂))
  have hz : d * e z₁ * d⁻¹ = z₂ :=
    (hu (q (b₁ ^ r))).trans (congrArg a₂ hpower)
  have hlocal₁ := (hLoc₁ b₁).trans
    (congrArg (fun x => m₁ σ₁ * x * (m₁ σ₁)⁻¹) (h₁ (b₁ ^ r)))
  have hlocal₂ := (hLoc₂ b₂).trans
    (congrArg (fun x => m₂ σ₂ * x * (m₂ σ₂)⁻¹) (h₂ (b₂ ^ w₂.ramificationIndex F₂)))
  exact (congrArg e hlocal₁).trans
    ((markedInertia_conjugate_of_related_representatives e d (m₁ σ₁) z₁
      (m₂ σ₂) z₂ hs hz).trans hlocal₂.symm)

end AnabelianGeometry.WeightFiltration
