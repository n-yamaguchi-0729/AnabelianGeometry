/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.SmallSubgroups
import Nyll.ProCGroups.Completion.DenseQuotients

/-!
# Recognition of a geometric kernel by the total group

When the quotient has no nontrivial small closed normal subgroup,
a topologically finitely generated kernel can be singled out using
only the topology and group law of the total group.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups ProCGroups.FiniteGeneration

variable {G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]

/-- The family of topologically finitely generated closed normal subgroups. -/
def finitelyGeneratedClosedNormals (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Set (Subgroup G) :=
  {N | N.Normal ∧ IsClosed (N : Set G) ∧ TopologicallyFinitelyGenerated N}

variable [IsTopologicalGroup Q] (π : G →ₜ* Q) (hπ : DenseRange π)

include hπ

section Small

variable (hQ : ∀ N : Subgroup Q, N.Normal → IsClosed (N : Set Q) →
    HasFiniteOpenSubgroupsOfIndex N → N = ⊥)

include hQ

/-- A dense homomorphism into a group with no nontrivial small closed
normal subgroup annihilates every small normal subgroup. -/
theorem le_ker_of_small {N : Subgroup G} [N.Normal] (hs : HasFiniteOpenSubgroupsOfIndex N) :
    N ≤ π.toMonoidHom.ker := by
  have he := hQ _ (Completion.normal_closure_map π.toMonoidHom hπ N)
    (Subgroup.isClosed_topologicalClosure _) (small_topologicalClosure (small_map π hs))
  intro x hx
  exact Subgroup.mem_bot.mp (he.le ((N.map π.toMonoidHom).le_topologicalClosure ⟨x, hx, rfl⟩))

/-- A dense homomorphism with small kernel into a group with no
nontrivial small closed normal subgroup singles out the largest small
closed normal subgroup of the source. -/
theorem isGreatest_ker_of_small [T2Space Q]
    (hker : HasFiniteOpenSubgroupsOfIndex π.toMonoidHom.ker) :
    IsGreatest {N : Subgroup G | N.Normal ∧ IsClosed (N : Set G) ∧
      HasFiniteOpenSubgroupsOfIndex N} π.toMonoidHom.ker := by
  refine ⟨⟨inferInstance, ContinuousMonoidHom.isClosed_ker π, hker⟩, ?_⟩
  intro N hN
  have : N.Normal := hN.1
  exact le_ker_of_small π hπ hQ hN.2.2

end Small

section FinitelyGenerated

variable [IsTopologicalGroup G] (hQ : ∀ N ∈ finitelyGeneratedClosedNormals Q, N = ⊥)

include hQ

/-- A dense homomorphism into a group with no nontrivial topologically
finitely generated closed normal subgroup annihilates every topologically
finitely generated normal subgroup, including nonclosed ones. -/
theorem le_ker_of_finitelyGenerated {N : Subgroup G} [N.Normal]
    (hg : TopologicallyFinitelyGenerated N) : N ≤ π.toMonoidHom.ker := by
  have he := hQ _ ⟨Completion.normal_closure_map π.toMonoidHom hπ N,
    Subgroup.isClosed_topologicalClosure _,
    finitelyGenerated_topologicalClosure (topologicallyFinitelyGenerated_of_continuousSurjective
      _ (subgroupImage_surjective π N) hg)⟩
  intro x hx
  exact Subgroup.mem_bot.mp (he.le ((N.map π.toMonoidHom).le_topologicalClosure ⟨x, hx, rfl⟩))

/-- The kernel is the largest topologically finitely generated closed
normal subgroup when it is itself topologically finitely generated. -/
theorem isGreatest_ker_of_finitelyGenerated [T2Space Q]
    (hker : TopologicallyFinitelyGenerated π.toMonoidHom.ker) :
    IsGreatest (finitelyGeneratedClosedNormals G) π.toMonoidHom.ker := by
  refine ⟨⟨inferInstance, ContinuousMonoidHom.isClosed_ker π, hker⟩, ?_⟩
  intro N hN
  have : N.Normal := hN.1
  exact le_ker_of_finitelyGenerated π hπ hQ hN.2.2

end FinitelyGenerated

end HilbertianFields
