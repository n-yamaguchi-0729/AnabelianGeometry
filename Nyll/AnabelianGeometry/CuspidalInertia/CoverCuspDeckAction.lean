/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.RetainedCoverCuspBoundaryOrbits

/-! # Geometric deck transformations of the actual covering boundary -/

@[expose] public section

noncomputable section

open AlgebraicCurve IsDedekindDomain
open EtaleFundamentalGroups.Inertia
open scoped Pointwise

namespace AnabelianGeometry.CuspidalInertia

attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  normalizationInertiaImageAction

/-- Translating a retained geometric cusp orbit by an absolute lift
induces the original deck transformation of the finite covering place. -/
theorem coverCuspOrbit_place_deck_action
    {κ K L Ω : Type} [Field κ] [IsAlgClosed κ] [Field K] [Field L] [Field Ω]
    [Algebra κ K] [Algebra κ L] [Algebra K L] [IsScalarTower κ K L]
    [IsCurveOver κ K] [FiniteDimensional K L] [IsGalois K L]
    [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [IsSepClosure K Ω]
    {G S T : Type*} [Group G] [MulAction G T] (H : Subgroup G)
    (q : Gal(Ω/K) →* G) (t : S → T)
    (ht : ∀ x : T, ∃ (s : S) (ρ : Gal(Ω/K)), x = q ρ • t s)
    (v : S → Place κ K) [∀ s, Algebra (v s).toValuationSubring Ω]
    [∀ s, IsScalarTower (v s).toValuationSubring K Ω]
    [∀ s, IsScalarTower (v s).toValuationSubring L Ω]
    (Q : ∀ s, Ideal (integralClosure (v s).toValuationSubring Ω))
    (B : MulAction.orbitRel.Quotient H T → Place κ L)
    (hB : ∀ (s : S) (ρ : Gal(Ω/K)), ∃ P : HeightOneSpectrum (Place.integralClosureAt L (v s)),
      B (Quotient.mk (MulAction.orbitRel H T) (q ρ • t s)) = Place.placeOfPrime P ∧
      P.asIdeal = absoluteNormalizationPrimeContraction
        (A := (v s).toValuationSubring) (L := L) (Omega := Ω) (ρ • Q s))
    (γ : Gal(Ω/K)) (hγ : q γ ∈ Subgroup.normalizer (H : Set G))
    (x : MulAction.orbitRel.Quotient H T) :
    B (cuspOrbitTranslate H (q γ) hγ x) =
      AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L γ • B x := by
  refine Quotient.inductionOn x ?_
  intro z
  obtain ⟨s, ρ, rfl⟩ := ht z
  obtain ⟨P, hP, hQ⟩ := hB s ρ
  obtain ⟨P', hP', hQ'⟩ := hB s (γ * ρ)
  change B (Quotient.mk (MulAction.orbitRel H T) (q γ • (q ρ • t s))) =
    AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L γ •
      B (Quotient.mk (MulAction.orbitRel H T) (q ρ • t s))
  rw [← mul_smul, ← map_mul, hP, hP']
  rw [mul_smul] at hQ'
  exact placeOfPrime_absoluteContraction_deck (v s) (ρ • Q s) γ P P' hQ hQ'

end AnabelianGeometry.CuspidalInertia
