/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimeToCharInertiaKernel
public import Nyll.AnabelianGeometry.CuspidalInertia.RelativeAbelianizationRelations

/-!
# Primary compactification kernels imply abelian relative tests

The primary kernel is the image of the actual full kernel. Consequently its image in an
abelian pro-p test group belongs to the closed span of images of the original boundary
relations. This applies directly to an open subgroup of the base abelianization and does not
require the retained candidate to lift to the full cover group.
-/

public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

open ProCGroups ProCGroups.ProC ProCGroups.Abelian

universe u

/-- Relative boundary relations remain true for a candidate in the primary
compactification kernel, after its actual coefficient map to the abelian test group. -/
theorem primaryKernel_image_mem_closed_span_of_relativeRelation
    (p : ℕ) [Fact p.Prime]
    {G H A : Type u} [Group G] [Group H] [CommGroup A]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace A]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup A]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [T2Space H] [T2Space A]
    (f : G →ₜ* H) (hf : Function.Surjective f)
    (S : Set G)
    (hrelative : f.toMonoidHom.ker ≤
      (Subgroup.closure S ⊔ commutator G).topologicalClosure)
    (g : G →ₜ* A) (hA : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) A)
    (T : Set A) (hST : ∀ x ∈ S, g x ∈ T)
    (z : AbelianProPQuotient p G)
    (hz : z ∈ (AbelianProPQuotient.map p f).toMonoidHom.ker) :
    AbelianProPQuotient.lift p g hA z ∈ (Subgroup.closure T).topologicalClosure := by
  rw [AbelianProPQuotient.ker_map_of_surjective p f hf] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  change g x ∈ (Subgroup.closure T).topologicalClosure
  let B := (Subgroup.closure T).topologicalClosure
  have hkill (y : G) (hy : y ∈ commutator G) : g y = 1 := by
    have hm : TopologicalAbelianization.mk G y = 1 :=
      TopologicalAbelianization.mk_eq_one_iff.mpr
        (Subgroup.commutator_le_closedCommutator G hy)
    have he := congrArg (TopologicalAbelianization.lift g) hm
    simpa only [TopologicalAbelianization.lift_apply_mk, map_one] using he
  have hle : Subgroup.closure S ⊔ commutator G ≤ B.comap g.toMonoidHom := by
    apply sup_le
    · apply (Subgroup.closure_le _).mpr
      intro y hy
      exact (Subgroup.closure T).le_topologicalClosure (Subgroup.subset_closure (hST y hy))
    · intro y hy
      change g y ∈ B
      rw [hkill y hy]
      exact B.one_mem
  have hclosed : IsClosed (B.comap g.toMonoidHom : Set G) :=
    (Subgroup.closure T).isClosed_topologicalClosure.preimage g.continuous
  exact (Subgroup.closure S ⊔ commutator G).topologicalClosure_minimal
    hle hclosed (hrelative hx)

end AnabelianGeometry.CuspidalInertia
