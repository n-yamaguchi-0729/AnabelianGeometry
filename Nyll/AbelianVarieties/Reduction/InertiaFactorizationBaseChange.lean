/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Reduction.InvariantTateFactorization
public import Nyll.AbelianVarieties.Reduction.ScalarTowerSpecialization

/-! # Descent of the Tate comparison from the strict local base -/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable {R S K E Ω : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsDomain S] [IsDiscreteValuationRing S] [CharZero S]
variable [Field K] [Algebra R K] [Field E] [CharZero E] [Algebra S E] [IsFractionRing S E]
variable [Algebra K E] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
variable [Algebra R Ω] [Algebra S Ω] [Algebra K Ω] [Algebra E Ω]
variable [IsScalarTower R S Ω] [IsScalarTower R K Ω] [IsScalarTower S E Ω]
variable [IsScalarTower K E Ω] [IsGalois E Ω]
variable (V : ValuationSubring Ω) [Algebra R V] [Algebra S V] [IsScalarTower R S V]
variable [IsScalarTower R V Ω] [IsScalarTower S V Ω] [IsLocalHom (algebraMap S V)]
variable [Algebra R (IsLocalRing.ResidueField V)] [Algebra S (IsLocalRing.ResidueField V)]
variable [IsScalarTower R S (IsLocalRing.ResidueField V)]
variable [IsScalarTower R V (IsLocalRing.ResidueField V)]
variable [IsScalarTower S V (IsLocalRing.ResidueField V)]
variable {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of R)} [IsProper f]
variable (G : RelativeGroupLaw R f) (hc : G.IsCommutative) (p : ℕ) [Fact p.Prime]

/-- Invariant functionals descend along the original valuation specialization
once a mixed-characteristic DVR extension realizes the specified Galois actions as inertia. -/
theorem valuationInertiaFunctional_factors_of_baseChange
    (hA : AbelianSchemePropertyBundle R f) (hp : (p : S) ∈ IsLocalRing.maximalIdeal S)
    (hI : ∀ τ : Ω ≃ₐ[E] Ω, ∃ d : V.inertiaSubgroup K,
      ((d : V.decompositionSubgroup K) : Ω ≃ₐ[K] Ω) = τ.restrictScalars K)
    (F : TateModule p (G.AlgPoints hc Ω) →ₗ[ℤ_[p]] ℤ_[p])
    (hF : ∀ d : V.inertiaSubgroup K,
      F.comp (valuationInertiaTateRepresentation V G hc K p d) = F) :
    ∃ F' : TateModule p (G.AlgPoints hc (IsLocalRing.ResidueField V)) →ₗ[ℤ_[p]] ℤ_[p],
      F'.comp (valuationTateSpecialization V G hc p) = F := by
  let ι := Spec.algebraMap R S
  let Gₛ := G.baseChange ι
  have : IsProper (baseChangeStr ι f) := inferInstanceAs (IsProper (Limits.pullback.snd f ι))
  have hcₛ : Gₛ.IsCommutative := IsCommutative.baseChange ι hc
  let ePoint : Gₛ.AlgPoints hcₛ Ω ≃+ G.AlgPoints hc Ω :=
    G.algPointsBaseChangeEquivOfTower (S := S) hc
  let eΩ := TateModule.congr p ePoint
  let eκ := TateModule.congr p (G.algPointsBaseChangeEquivOfTower (S := S)
    (T := IsLocalRing.ResidueField V) hc)
  let Fₛ := F.comp eΩ.toLinearMap
  have hFₛ (τ : Ω ≃ₐ[E] Ω) (x : TateModule p (Gₛ.AlgPoints hcₛ Ω)) :
      Fₛ (TateModule.rep p (Gₛ.AlgPoints hcₛ Ω) (Ω ≃ₐ[S] Ω) (τ.restrictScalars S) x) = Fₛ x := by
    obtain ⟨d, hd⟩ := hI τ
    let dK : Ω ≃ₐ[K] Ω := (d : V.decompositionSubgroup K)
    let dR := dK.restrictScalars R
    let τS := (τ.restrictScalars S).toAlgHom
    have hmap : τS.restrictScalars R = dR.toAlgHom := by
      apply AlgHom.ext
      intro a
      change τ a = dK a
      rw [show dK = τ.restrictScalars K from hd]
      rfl
    have hRep : eΩ (TateModule.rep p (Gₛ.AlgPoints hcₛ Ω) (Ω ≃ₐ[S] Ω)
          (τ.restrictScalars S) x) = valuationInertiaTateRepresentation V G hc K p d (eΩ x) := by
      apply Subtype.ext
      funext n
      change ePoint (AlgPoints.map τS ((x : ℕ → Gₛ.AlgPoints hcₛ Ω) n)) =
        AlgPoints.map dR.toAlgHom (ePoint ((x : ℕ → Gₛ.AlgPoints hcₛ Ω) n))
      rw [G.algPointsBaseChangeEquivOfTower_map (S := S) hc τS, hmap]
    change F (eΩ (TateModule.rep p (Gₛ.AlgPoints hcₛ Ω) (Ω ≃ₐ[S] Ω)
      (τ.restrictScalars S) x)) = F (eΩ x)
    rw [hRep]
    exact LinearMap.congr_fun (hF d) (eΩ x)
  obtain ⟨F'ₛ, hF'ₛ, _⟩ := valuationTateFunctional_factors_of_galoisInvariant (K := E)
    V Gₛ hcₛ p (hA.baseChange_algebra (S := S)) hp Fₛ hFₛ
  refine ⟨F'ₛ.comp eκ.symm.toLinearMap, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := eΩ.surjective x
  have hSpec := valuationTateSpecialization_baseChangeOfTower (S := S) V G hc p y
  change eκ (valuationTateSpecialization V Gₛ hcₛ p y) =
    valuationTateSpecialization V G hc p (eΩ y) at hSpec
  change F'ₛ (eκ.symm (valuationTateSpecialization V G hc p (eΩ y))) = F (eΩ y)
  rw [← hSpec, eκ.symm_apply_apply]
  exact LinearMap.congr_fun hF'ₛ y

end GoodReductionJacobian.RelativeGroupLaw
