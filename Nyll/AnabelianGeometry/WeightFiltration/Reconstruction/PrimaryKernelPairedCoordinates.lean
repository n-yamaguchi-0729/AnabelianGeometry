/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AbelianSpecializationKernelTransport
public import Nyll.ProCGroups.Abelian.MaximalAbelianProP

/-! # The primary kernel in paired specialization coordinates -/

@[expose] public section

open ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The residue-primary kernel in a common abelian specialization square is
measured on the original geometric representatives. -/
theorem primarySpecialization_eq_one_iff_of_pointComparisons
    {G G' H H' : Type u} [Group G] [Group G'] [Group H] [Group H']
    [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
    [IsTopologicalGroup G] [IsTopologicalGroup G'] [IsTopologicalGroup H] [IsTopologicalGroup H']
    [CompactSpace H] [CompactSpace H'] [T2Space H] [T2Space H']
    [TotallyDisconnectedSpace H] [TotallyDisconnectedSpace H']
    (p : ℕ) [Fact p.Prime] (E : G' ≃ₜ* G) (B : H ≃ₜ* H')
    (f : TopologicalAbelianization G →ₜ* TopologicalAbelianization H)
    (f' : TopologicalAbelianization G' →ₜ* TopologicalAbelianization H')
    (h : ∀ z, f' z = TopologicalAbelianization.congr B (f (TopologicalAbelianization.congr E z)))
    (z : G') :
    let _ : TotallyDisconnectedSpace (TopologicalAbelianization H) :=
      totallyDisconnectedSpace_quotient_closedNormal _ (Subgroup.isClosed_closedCommutator H)
    let _ : TotallyDisconnectedSpace (TopologicalAbelianization H') :=
      totallyDisconnectedSpace_quotient_closedNormal _ (Subgroup.isClosed_closedCommutator H')
    primaryQuotientMap p f' (AbelianProPQuotient.mk p G' z) = 1 ↔
      primaryQuotientMap p f (AbelianProPQuotient.mk p G (E z)) = 1 := by
  intro hH hH'
  let : TotallyDisconnectedSpace (TopologicalAbelianization H) := hH
  let : TotallyDisconnectedSpace (TopologicalAbelianization H') := hH'
  let F := f.comp (ContinuousMonoidHom.toContinuousMonoidHom (TopologicalAbelianization.congr E))
  have hF : f' = (ContinuousMonoidHom.toContinuousMonoidHom
      (TopologicalAbelianization.congr B)).comp F :=
    ContinuousMonoidHom.ext h
  rw [hF, primaryQuotientMap_postcomp_equiv_eq_one_iff]
  change primaryQuotientMap p F (QuotientGroup.mk' _ (TopologicalAbelianization.mk G' z)) = 1 ↔
    primaryQuotientMap p f (QuotientGroup.mk' _ (TopologicalAbelianization.mk G (E z))) = 1
  rw [primaryQuotientMap_apply_mk, primaryQuotientMap_apply_mk]
  rfl

end AnabelianGeometry.WeightFiltration
