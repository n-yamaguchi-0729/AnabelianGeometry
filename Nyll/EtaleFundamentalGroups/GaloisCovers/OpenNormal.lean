/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Nyll.EtaleFundamentalGroups.GaloisCategories.ConnectedActions
public import Mathlib.CategoryTheory.Galois.Equivalence
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup
import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponent

/-!
# Galois objects attached to open normal subgroups

This file packages the normal-subgroup part of the fundamental equivalence
between a Galois category and finite continuous actions of its fundamental
group.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace CategoryTheory.PreGaloisCategory

universe u₁ u₂

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]
variable (F : C ⥤ FintypeCat.{u₁}) [FiberFunctor F]

/-- An object whose canonical fundamental-group action is an open-normal
quotient is a Galois object. -/
theorem isGalois_of_fiber_iso_quotient_openNormal
    (U : OpenNormalSubgroup (Aut F)) (X : C)
    (e : (functorToAction F).obj X ≅
      Aut F ⧸ₐ (U : Subgroup (Aut F))) :
    IsGalois X := by
  obtain ⟨conn, x, stab⟩ :=
    connected_and_stabilizer_of_quotient_action F U.toOpenSubgroup X e
  exact AlgebraicGeometry.FiniteEtale.isGalois_of_stabilizer_normal F X x
    (by rw [stab]; exact (inferInstance : (U : Subgroup (Aut F)).Normal))

/-- Every open normal subgroup of the fundamental group of a Galois category
is represented by a Galois object whose fiber is the corresponding quotient
action. -/
theorem exists_galois_object_fiber_iso_quotient
    (U : OpenNormalSubgroup (Aut F)) :
    ∃ (X : C) (hX : IsGalois X),
      letI := hX
      Nonempty ((functorToAction F).obj X ≅
        Aut F ⧸ₐ (U : Subgroup (Aut F))) := by
  let : Fintype (Aut F ⧸ (U : Subgroup (Aut F))) :=
    Fintype.ofFinite _
  let V : OpenSubgroup (Aut F) := U.toOpenSubgroup
  obtain ⟨X, ⟨e⟩⟩ :=
    exists_lift_of_quotient_openSubgroup (F := F) V
  have hX : IsGalois X :=
    isGalois_of_fiber_iso_quotient_openNormal F U X e
  exact ⟨X, hX, ⟨e⟩⟩

/-- Every open normal subgroup is the stabilizer of a point on the fiber of
a Galois object.  The point is the inverse image of the identity coset under
the quotient-action presentation of the fiber. -/
theorem exists_galois_object_point_stabilizer_eq
    (U : OpenNormalSubgroup (Aut F)) :
    ∃ (X : C) (_ : IsGalois X) (x : F.obj X),
      MulAction.stabilizer (Aut F) x = (U : Subgroup (Aut F)) := by
  obtain ⟨X, hX, he⟩ := exists_galois_object_fiber_iso_quotient F U
  obtain ⟨e⟩ := he
  obtain ⟨_, x, stab⟩ :=
    connected_and_stabilizer_of_quotient_action F U.toOpenSubgroup X e
  exact ⟨X, hX, x, stab⟩

end CategoryTheory.PreGaloisCategory
