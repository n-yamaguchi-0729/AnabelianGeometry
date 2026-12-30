/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.PrimaryArithmeticWeight

/-!
# Primary weight at the original recovered cover point

The already proved full integral weight identification passes through the canonical primary
retraction. This formulation accepts the actual recovered point and its original action
directly, so finite coefficient refinement does not require a second generic-point or
function-field identification.
-/

public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

universe u v w

/-- Any proved full arithmetic weight equality yields the exact primary
weight equality for the original quotient and action. -/
theorem primary_kernel_eq_openCyclotomicSpan_of_full_kernel
    (p : ℕ) [Fact p.Prime]
    {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [T2Space H]
    {Γ : Type v} [Group Γ] [TopologicalSpace Γ] {R : Type w} [Group R]
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (a : Γ → R → R)
    (rho : Γ → TopologicalAbelianization G ≃ₜ* TopologicalAbelianization G)
    (hweight : (TopologicalAbelianization.map f).toMonoidHom.ker =
      openCyclotomicSpan a (fun σ x => rho σ x)) :
    (AbelianProPQuotient.map p f).toMonoidHom.ker =
      openCyclotomicSpan a (fun σ x =>
        residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
          (rho σ) x) := by
  rw [AbelianProPQuotient.ker_map_eq_primary_image p f hf, hweight]
  let : TotallyDisconnectedSpace (TopologicalAbelianization G) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  exact openCyclotomicSpan_map_primaryQuotient p (TopologicalAbelianization G) a rho

end AnabelianGeometry.WeightFiltration
