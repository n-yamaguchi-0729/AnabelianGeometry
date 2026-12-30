/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.IntrinsicBoundaryWeight
public import Nyll.ProCGroups.Abelian.PrimaryQuotientSplitting

/-!
# Intrinsic cyclotomic weight in the actual primary quotient

The proved primary product decomposition supplies a canonical equivariant section of the
original primary quotient. Consequently the intrinsic weight subgroup maps onto the
intrinsic weight in that quotient. This applies to the actual abelian pro-ell group, defined
as the primary quotient of the full topological abelianization. No assertion about arbitrary
quotients is used.
-/

@[expose] public section

noncomputable section

open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

/-- An equivariant retraction identifies the intrinsic cyclotomic spans. -/
theorem openCyclotomicSpan_map_of_equivariant_retraction
    {Γ R A B : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group R] [Group A] [Group B]
    (a : Γ → R → R) (ρ : Γ → A → A) (ρ' : Γ → B → B)
    (q : A →* B) (s : B →* A)
    (hq : ∀ σ x, q (ρ σ x) = ρ' σ (q x))
    (hs : ∀ σ x, s (ρ' σ x) = ρ σ (s x))
    (hqs : ∀ x, q (s x) = x) :
    (openCyclotomicSpan a ρ).map q = openCyclotomicSpan a ρ' := by
  apply le_antisymm (openCyclotomicSpan_map_le a ρ ρ' q hq)
  intro x hx
  exact ⟨s x, openCyclotomicSpan_map_le a ρ' ρ s hs ⟨x, hx, rfl⟩, hqs x⟩

/-- The original primary quotient carries exactly the image of the original
intrinsic weight. Its equivariant section is supplied by the proved primary
product equivalence and is not an extra hypothesis. -/
theorem openCyclotomicSpan_map_primaryQuotient
    (p : ℕ) [Fact p.Prime]
    (A : Type*) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {Γ R : Type*} [Group Γ] [TopologicalSpace Γ] [Group R]
    (a : Γ → R → R) (ρ : Γ → A ≃ₜ* A) :
    (openCyclotomicSpan a (fun σ x => ρ σ x)).map
        (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A)) =
      openCyclotomicSpan a (fun σ x =>
        residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) (ρ σ) x) := by
  let B := A ⧸ proCResidualCore (FiniteGroupClass.pGroup p) A
  let C := A ⧸ proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ : Set ℕ)) A
  let E := primaryQuotientPairEquiv p A
  let q : A →* B := QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p) A)
  let ι : B →* B × C := (MonoidHom.id B).prod (1 : B →* C)
  let s : B →* A := E.symm.toMonoidHom.comp ι
  let ρB := fun σ =>
    residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p) (ρ σ)
  have hs (x : B) : primaryQuotientPair p A (s x) = (x, 1) :=
    E.apply_symm_apply (x, 1)
  have hq (σ : Γ) (x : A) : q (ρ σ x) = ρB σ (q x) := by
    exact (residualQuotientContinuousMulEquiv_apply_mk
      (FiniteGroupClass.pGroup_hereditary p) (ρ σ) x).symm
  have hequiv (σ : Γ) (x : B) : s (ρB σ x) = ρ σ (s x) := by
    apply E.injective
    change primaryQuotientPair p A (s (ρB σ x)) = primaryQuotientPair p A (ρ σ (s x))
    rw [primaryQuotientPair_equivariant, hs, hs]
    apply Prod.ext
    · rfl
    · exact (map_one (residualQuotientContinuousMulEquiv
        (FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ : Set ℕ)).hereditary (ρ σ))).symm
  have hqs (x : B) : q (s x) = x := congrArg Prod.fst (hs x)
  exact openCyclotomicSpan_map_of_equivariant_retraction
    a (fun σ x => ρ σ x) (fun σ x => ρB σ x) q s hq hequiv hqs

end AnabelianGeometry.WeightFiltration
