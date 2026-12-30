/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Completion.ActualPrimitiveInertiaLines

/-!
# Comparing the original abelian images of primitive inertia groups

Continuous images of closed cyclic subgroups in compact groups are the closed cyclic
subgroups of the original image elements. Consequently the proved primitive-line
intersection theorem identifies the entire original inertia images, once their generators
have been supplied by actual free bases. The geometric caller constructs those bases from
the original curve.
-/

@[expose] public section

noncomputable section

namespace ContinuousMonoidHom

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]
variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

/-- A continuous homomorphism from a compact group commutes with subgroup closure. -/
theorem map_subgroup_topologicalClosure (f : G →ₜ* H) (S : Subgroup G) :
    S.topologicalClosure.map f.toMonoidHom =
      (S.map f.toMonoidHom).topologicalClosure := by
  apply SetLike.coe_injective
  change f '' closure (S : Set G) = closure (f '' (S : Set G))
  exact image_closure_of_isCompact isClosed_closure.isCompact f.continuous.continuousOn

/-- The original continuous image of a closed cyclic subgroup has its original generator. -/
theorem map_closure_zpowers (f : G →ₜ* H) (x : G) :
    (Subgroup.zpowers x).topologicalClosure.map f.toMonoidHom =
      (Subgroup.zpowers (f x)).topologicalClosure := by
  rw [map_subgroup_topologicalClosure, MonoidHom.map_zpowers]
  rfl

end ContinuousMonoidHom

namespace ProCGroups.FreeProC

open ProCGroups.Abelian

universe u

variable {p : ℕ} [Fact p.Prime]
variable {P Q : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
variable {I J : Type u} [Finite I] [Finite J] {μ : I → P} {ν : J → Q}
variable (hμ : IsEpimorphicallyFreeProCGroupOnConvergingSet
  (C := FiniteGroupClass.pGroup p) I P μ)
variable (hν : IsEpimorphicallyFreeProCGroupOnConvergingSet
  (C := FiniteGroupClass.pGroup p) J Q ν)

include hμ hν in
/-- Nontrivial intersection identifies the original abelian inertia images when
actual marked free bases generate the two original inertia groups. -/
theorem actual_primitive_inertia_images_eq_of_intersection
    (α : TopologicalAbelianization P ≃ₜ* TopologicalAbelianization Q)
    (S : Subgroup P) (T : Subgroup Q) (i : I) (j : J)
    (hS : (Subgroup.zpowers (μ i)).topologicalClosure = S)
    (hT : (Subgroup.zpowers (ν j)).topologicalClosure = T)
    (z : TopologicalAbelianization Q)
    (hzS : z ∈ (S.map (TopologicalAbelianization.mk P)).map α.toMonoidHom)
    (hzT : z ∈ T.map (TopologicalAbelianization.mk Q)) (hz : z ≠ 1) :
    (S.map (TopologicalAbelianization.mk P)).map α.toMonoidHom =
      T.map (TopologicalAbelianization.mk Q) := by
  have hSAb : S.map (TopologicalAbelianization.mk P) =
      (Subgroup.zpowers (TopologicalAbelianization.mk P (μ i))).topologicalClosure := by
    rw [← hS]
    exact ContinuousMonoidHom.map_closure_zpowers (TopologicalAbelianization.mkₜ P) (μ i)
  have hTAb : T.map (TopologicalAbelianization.mk Q) =
      (Subgroup.zpowers (TopologicalAbelianization.mk Q (ν j))).topologicalClosure := by
    rw [← hT]
    exact ContinuousMonoidHom.map_closure_zpowers (TopologicalAbelianization.mkₜ Q) (ν j)
  have hαS : (S.map (TopologicalAbelianization.mk P)).map α.toMonoidHom =
      (Subgroup.zpowers (α (TopologicalAbelianization.mk P (μ i)))).topologicalClosure := by
    rw [hSAb]
    exact ContinuousMonoidHom.map_closure_zpowers
      (ContinuousMonoidHom.ofClass α) (TopologicalAbelianization.mk P (μ i))
  have hline := actualFreeProPAbelian_primitive_lines_eq_of_intersection
    hμ hν α i j z (hαS ▸ hzS) (hTAb ▸ hzT) hz
  exact hαS.trans (hline.trans hTAb.symm)

end ProCGroups.FreeProC
