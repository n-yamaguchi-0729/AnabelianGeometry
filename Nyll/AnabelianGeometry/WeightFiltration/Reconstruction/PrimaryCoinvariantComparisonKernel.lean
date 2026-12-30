/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimarySpecializationCoinvariantKernel

/-! # The kernel of a specialization through torsion-free coinvariants -/

public section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

/-- A specialization identified by its coinvariant linear isomorphism has
the inertia projection kernel on the original primary representatives. -/
theorem primarySpecializationKernel_iff_of_coinvariantEquiv
    (p : ℕ) [Fact p.Prime] {I G H T : Type*} [Monoid I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [T2Space H] [TotallyDisconnectedSpace H]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
    [T2Space T] [TotallyDisconnectedSpace T]
    (ρ : Representation ℤ_[p] I (Additive (AbelianProPQuotient p T)))
    (d : AbelianProPQuotient p G ≃ₜ* AbelianProPQuotient p T)
    (f : TopologicalAbelianization G →ₜ* TopologicalAbelianization H)
    (e : (ρ.Coinvariants ⧸ Submodule.torsion ℤ_[p] ρ.Coinvariants) ≃ₗ[ℤ_[p]]
      Additive (AbelianProPQuotient p H)) :
    let _ : TotallyDisconnectedSpace (TopologicalAbelianization H) :=
      ProCGroups.totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator H)
        (Subgroup.isClosed_closedCommutator H)
    (∀ z : G, e (inertiaTorsionFreeProjection p ρ
      (Additive.ofMul (d (AbelianProPQuotient.mk p G z)))) =
        Additive.ofMul (primaryQuotientMap p f (AbelianProPQuotient.mk p G z))) →
    ∀ z : G, primaryQuotientMap p f (AbelianProPQuotient.mk p G z) = 1 ↔
      inertiaTorsionFreeProjection p ρ
        (Additive.ofMul (d (AbelianProPQuotient.mk p G z))) = 0 := by
  intro hDisc h z
  let : TotallyDisconnectedSpace (TopologicalAbelianization H) := hDisc
  rw [← Additive.ofMul.injective.eq_iff, ← h z]
  exact map_eq_zero_iff e e.injective

end AnabelianGeometry.WeightFiltration
