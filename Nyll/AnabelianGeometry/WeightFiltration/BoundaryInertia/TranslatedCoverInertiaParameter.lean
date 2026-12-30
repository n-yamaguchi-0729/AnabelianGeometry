module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PlaceInertiaNormalizationRamification
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PlaceInertiaParameterTranslate

/-! # The marked inertia parameter of the same extending cover place -/

@[expose] public section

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

local instance translatedCoverConstantTower
    {k F Ω : Type} [Field k] [Field F] [Field Ω]
    [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
    (v : Place k F) : IsScalarTower k v.toValuationSubring Ω :=
  IsScalarTower.of_algebraMap_eq (IsScalarTower.algebraMap_apply k F Ω)

/-- Localize the specified translate of the normalization prime at the
chosen finite-cover place. -/
def translatedCoverNormalizationPrime
    {k F L Ω : Type} [Field k] [Field F] [Field L] [Field Ω]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsSepClosure F Ω]
    (v : Place k F) (P : HeightOneSpectrum (Place.integralClosureAt L v))
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω))
    (σ : Gal(Ω/F)) :
    Ideal (normalizationCommAlgCat (Place.placeOfPrime P).toValuationSubring Ω) :=
  ((σ • Q).comap (normalizationIntegralBaseRingEquiv
    v.toValuationSubring (Place.integralClosureAt L v) Ω).toRingHom).map
      (normalizationBaseLocalizationRingMap (Place.integralClosureAt L v)
        (Place.placeOfPrime P).toValuationSubring Ω)

/-- Restrict the local inertia element with the given roots parameter to
the original base function field. -/
def coverInertiaParameterRestriction
    (k F L Ω : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Field L] [Field Ω] [Algebra k L]
    [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsSepClosure L Ω] (w : Place k L)
    [Algebra w.toValuationSubring Ω] [IsScalarTower w.toValuationSubring L Ω]
    (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)) [R.IsMaximal]
    (b : (primeToRootsSystem k k).inverseLimit) : Gal(Ω/F) :=
  (actualNormalizationInertiaElement w.toValuationSubring L Ω R
    (placeInertiaConstantRootsEquiv k L Ω w R b)).restrictScalars F

/-- The normalized parameter at the selected actual extending place maps to
its ramification-index power in the conjugate original base inertia. This uses
precisely the translate selecting that extending place. -/
theorem placeOfPrime_translated_inertiaParameter_image
    (k F L Ω : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Field L] [Field Ω]
    [Algebra k F] [Algebra k L] [Algebra k Ω] [Algebra F L]
    [IsScalarTower k F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsScalarTower k F Ω] [IsScalarTower k L Ω]
    [IsSepClosure F Ω] [IsSepClosure L Ω]
    (v : Place k F) (P : HeightOneSpectrum (Place.integralClosureAt L v))
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal]
    (σ : Gal(Ω/F))
    (hP : P.asIdeal = absoluteNormalizationPrimeContraction
      (A := v.toValuationSubring) (L := L) (Omega := Ω) (σ • Q))
    {H : Type*} [Group H] (m : Gal(Ω/F) →* H) :
    let w := Place.placeOfPrime P
    let R := translatedCoverNormalizationPrime v P Q σ
    ∃ hR : R.IsMaximal,
      let : R.IsMaximal := hR
      ∀ b : (primeToRootsSystem k k).inverseLimit,
        m ((actualNormalizationInertiaElement w.toValuationSubring L Ω R
          (placeInertiaConstantRootsEquiv k L Ω w R b)).restrictScalars F) =
        m σ * m (actualNormalizationInertiaElement v.toValuationSubring F Ω Q
          (placeInertiaConstantRootsEquiv k F Ω v Q (b ^ w.ramificationIndex F))) * (m σ)⁻¹ := by
  intro w R
  let Q' : Ideal (normalizationCommAlgCat v.toValuationSubring Ω) := σ • Q
  obtain ⟨hQ', htrans⟩ := placeInertiaConstantRootsEquiv_smul k F Ω v Q σ
  let : Q'.IsMaximal := hQ'
  obtain ⟨hR, hrestrict⟩ := placeOfPrime_inertiaConstantRootsEquiv_restrictScalars
    k F L Ω v P Q' hP
  refine ⟨hR, ?_⟩
  intro maxR b
  exact (congrArg m (hrestrict b)).trans
    ((congrArg m (htrans (b ^ w.ramificationIndex F))).trans (by simp only [map_mul, map_inv]))

/-- The two cover translations associated to the same marked place preserve
the parameter whenever the base signatures agree at the common power. -/
theorem markedInertia_conjugate_of_related_representatives
    {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) (d : H₂) (g₁ x₁ : H₁) (g₂ x₂ : H₂)
    (hg : g₂ = e g₁ * d⁻¹) (hx : d * e x₁ * d⁻¹ = x₂) :
    e (g₁ * x₁ * g₁⁻¹) = g₂ * x₂ * g₂⁻¹ := by
  rw [hg, ← hx, map_mul, map_mul, map_inv, mul_inv_rev, inv_inv]
  simp only [mul_assoc, inv_mul_cancel_left]

end AnabelianGeometry.WeightFiltration
