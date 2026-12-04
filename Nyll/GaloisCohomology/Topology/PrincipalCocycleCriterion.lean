/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousCrossedHom

/-! # Principal cocycles and scalar multiples of continuous degree-one classes -/

@[expose] public section

noncomputable section

open CategoryTheory TopRep ContRepresentation

namespace ContinuousCohomology

/-- Equality of continuous degree-one classes supplies an actual principal cocycle,
including a prescribed scalar on the second class. -/
theorem exists_principal_of_class_eq_smul
    {R G : Type} [CommRing R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : TopRep.{0} R G) (z w : cocycles A 1) (u : R)
    (h : π A 1 z = u • π A 1 w) :
    ∃ t : A, ∀ g : G,
      ((homogeneousCochains A).iCycles 1 z).val 1 g -
          u • ((homogeneousCochains A).iCycles 1 w).val 1 g =
        A.ρ g t - t := by
  have hz : π A 1 (z - u • w) = 0 := by
    rw [map_sub, map_smul, h, sub_self]
  obtain ⟨b, hb⟩ := exists_boundary_of_π_eq_zero A 0 (z - u • w) hz
  refine ⟨b.val 1, ?_⟩
  intro g
  have hbi := congrArg (fun τ => τ g) (b.property g)
  have hbi' : A.ρ g (b.val 1) = b.val g := by
    simpa only [coind₁_apply_apply, inv_mul_cancel] using hbi
  rw [hbi']
  have hbd := congrArg (fun τ => τ.val 1 g) hb
  have hd := congrArg (fun τ => τ 1 g) (homogeneousCochains.d_apply A 0 b)
  rw [hd] at hbd
  simp only [d_succ, d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply,
    coind₁ι_toFun, coind₁Map_toFun, ConcreteCategory.hom_ofHom,
    ContinuousMap.sub_apply] at hbd
  change b.val g - b.val 1 =
    ((homogeneousCochains A).iCycles 1 (z - u • w)).val 1 g at hbd
  rw [map_sub, map_smul] at hbd
  exact hbd.symm

end ContinuousCohomology
