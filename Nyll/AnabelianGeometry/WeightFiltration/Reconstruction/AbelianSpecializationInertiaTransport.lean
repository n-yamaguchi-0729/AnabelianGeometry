/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.InertiaQuotientFunctoriality
public import Nyll.ProCGroups.Abelian.RelativeAbelianSpecialization

/-! # Transporting the abelian specialization kernel by inertia equivariance -/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u v

variable {A A' B B' : Type u} [CommGroup A] [CommGroup A'] [CommGroup B] [CommGroup B']
  [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B']
  [IsTopologicalGroup A] [IsTopologicalGroup A'] [IsTopologicalGroup B] [IsTopologicalGroup B']
  [CompactSpace A] [CompactSpace A'] [CompactSpace B] [CompactSpace B']
  [T2Space A] [T2Space A'] [T2Space B] [T2Space B']
  [TotallyDisconnectedSpace B] [TotallyDisconnectedSpace B']
  (p : ℕ) [Fact p.Prime] {I : Type v} [Monoid I]

local notation "P" => FiniteGroupClass.pGroup p
local notation "A₁" => A ⧸ proCResidualCore P A
local notation "A₂" => A' ⧸ proCResidualCore P A'

/-- The full abelian specialization kernels agree under an isomorphism
of the original abelian groups that respects their inertia actions. -/
theorem ker_eq_comap_abelianSpecialization_of_inertia
    [Module ℤ_[p] (Additive A₁)] [Module ℤ_[p] (Additive A₂)]
    (e : A ≃ₜ* A') (f : A →ₜ* B) (g : A' →ₜ* B')
    (hf : f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A)
    (hg : g.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ) A')
    (ρ : Representation ℤ_[p] I (Additive A₁)) (τ : Representation ℤ_[p] I (Additive A₂))
    (eₚ : Additive A₁ ≃ₗ[ℤ_[p]] Additive A₂)
    (he : ∀ a : A, eₚ (Additive.ofMul (QuotientGroup.mk' (proCResidualCore P A) a)) =
      Additive.ofMul (QuotientGroup.mk' (proCResidualCore P A') (e a)))
    (heq : ∀ i z, eₚ (ρ i z) = τ i (eₚ z))
    (hfρ : ∀ a, primaryQuotientMap p f (QuotientGroup.mk' (proCResidualCore P A) a) = 1 ↔
      inertiaTorsionFreeProjection p ρ
        (Additive.ofMul (QuotientGroup.mk' (proCResidualCore P A) a)) = 0)
    (hgτ : ∀ a, primaryQuotientMap p g (QuotientGroup.mk' (proCResidualCore P A') a) = 1 ↔
      inertiaTorsionFreeProjection p τ
        (Additive.ofMul (QuotientGroup.mk' (proCResidualCore P A') a)) = 0) :
    f.ker = g.ker.comap e.toMulEquiv.toMonoidHom := by
  apply ker_eq_comap_abelianSpecialization_of_primary p e f g hf hg
  intro a
  have h := inertiaTorsionFreeProjection_eq_zero_of_equivariantEquiv p ρ τ eₚ heq
    (Additive.ofMul (QuotientGroup.mk' (proCResidualCore P A) a))
  rw [he a] at h
  exact (hfρ a).trans (h.symm.trans (hgτ (e a)).symm)

end AnabelianGeometry.WeightFiltration
