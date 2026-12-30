/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormal
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent

/-!
# Open normal subgroups across fiber-functor universes

Use the pointed object for the underlying open subgroup, then apply the
Stacks criterion for normality to its actual stabilizer. This keeps the
point fixed across the passage from connected to Galois objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace CategoryTheory.PreGaloisCategory

universe u₁ u₂ w

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
variable (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]

/-- Every open normal subgroup of the automorphism group of an arbitrary
fiber functor is the stabilizer of a point on a Galois object, without a
restriction relating the universe of the fibers to that of the category. -/
theorem exists_galois_object_point_stabilizer_eq_any_universe
    (U : OpenNormalSubgroup (Aut F)) :
    ∃ (X : C) (_ : IsGalois X) (x : F.obj X),
      MulAction.stabilizer (Aut F) x = (U : Subgroup (Aut F)) := by
  obtain ⟨X, conn, x, stab⟩ :=
    exists_connected_object_point_stabilizer_eq_any_universe F U.toOpenSubgroup
  have normal : (MulAction.stabilizer (Aut F) x).Normal := by
    rw [stab]
    exact (inferInstance : (U : Subgroup (Aut F)).Normal)
  exact ⟨X, AlgebraicGeometry.FiniteEtale.isGalois_of_stabilizer_normal F X x normal, x, stab⟩

end CategoryTheory.PreGaloisCategory
