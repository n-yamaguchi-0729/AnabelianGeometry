/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.AbelianCoverCuspFiber
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPlaceDoubleCoset

/-! # Geometric cusp places on a retained abelian cover -/

@[expose] public section

noncomputable section

open AlgebraicCurve IsDedekindDomain EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.CuspidalInertia

attribute [local instance] Place.instIsPrimeCenter Place.instIsFractionRingIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt

universe u

variable {k F L Ω : Type u} [Field k] [IsAlgClosed k] [Field F] [Field L] [Field Ω]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [IsCurveOver k F] [FiniteDimensional F L] [IsGalois F L]
  [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsSepClosure F Ω]
  (v : Place k F) [Algebra v.toValuationSubring Ω]
  [IsScalarTower v.toValuationSubring F Ω] [IsScalarTower v.toValuationSubring L Ω]

local instance absolutePlaceNormalizationAction :
    MulSemiringAction Gal(Ω/F) (integralClosure v.toValuationSubring Ω) :=
  IsIntegralClosure.MulSemiringAction v.toValuationSubring F Ω _

local instance finitePlaceNormalizationAction :
    MulSemiringAction Gal(L/F) (Place.integralClosureAt L v) :=
  IsIntegralClosure.MulSemiringAction v.toValuationSubring F L _

/-- The actual normalization places above a cusp on a finite abelian
cover are the quotient of the retained abelianization by the covering
subgroup and the original cusp's full inertia line. -/
noncomputable def retainedAbelianCoverCuspPlacesEquiv
    {Δ G : Type*} [Group Δ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (q : Gal(Ω/F) →* Δ) (ρ : Δ →* Gal(L/F)) (hρ : Function.Surjective ρ)
    (hcomp : ρ.comp q = AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L)
    (μ : Δ →* G) (hμ : Function.Surjective μ)
    (U : Subgroup (TopologicalAbelianization G))
    (hker : ρ.ker = (U.comap (TopologicalAbelianization.mk G)).comap μ)
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsPrime]
    (P : HeightOneSpectrum (Place.integralClosureAt L v))
    (hP : P.asIdeal = absoluteNormalizationPrimeContraction
      (A := v.toValuationSubring) (L := L) (Omega := Ω) Q) :
    Place.galoisPlaceFiber (L := L) v ≃
      TopologicalAbelianization G ⧸
        (U ⊔ ((Q.inertia Gal(Ω/F)).map (μ.comp q)).map (TopologicalAbelianization.mk G)) := by
  let H := U.comap (TopologicalAbelianization.mk G)
  let I := (Q.inertia Gal(Ω/F)).map q
  have e : DoubleCoset.Quotient (H.comap μ : Set Δ) (I : Set Δ) ≃
      Place.galoisPlaceFiber (L := L) v := by
    simpa only [hker] using normalizationPlaceDoubleCosetEquiv v q ρ hρ hcomp Q P hP
  have hI : I.map μ = (Q.inertia Gal(Ω/F)).map (μ.comp q) := Subgroup.map_map _ _ _
  rw [← hI]
  exact e.symm.trans ((retainedCoverDoubleCosetEquiv μ hμ H I).trans
    (abelianCoverCuspFiberEquiv U (I.map μ)))

end AnabelianGeometry.CuspidalInertia
