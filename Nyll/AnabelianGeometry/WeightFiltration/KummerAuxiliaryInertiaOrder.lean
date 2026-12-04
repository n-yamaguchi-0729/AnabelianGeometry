/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-! # The precise order of cyclic inertia in a product of roots groups -/

@[expose] public section

namespace AnabelianGeometry.WeightFiltration

/-- A cyclic image in the roots product has precisely the order of the
roots group when one original coordinate is surjective. -/
theorem natCard_eq_of_cyclic_rootsProduct_with_surjective_coordinate
    {K I : Type*} [Field K] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (J : Subgroup (I → rootsOfUnity n K)) [IsCyclic J] (i : I)
    (hi : Function.Surjective (fun x : J ↦ x.val i)) :
    Nat.card J = n := by
  let ev := (Pi.evalMonoidHom (fun _ : I ↦ rootsOfUnity n K) i).comp J.subtype
  have hcard := HasEnoughRootsOfUnity.natCard_rootsOfUnity K n
  have hd : n ∣ Nat.card J :=
    (congrArg (fun d : ℕ ↦ d ∣ Nat.card J) hcard).mp
      (Subgroup.card_dvd_of_surjective (f := ev) hi)
  obtain ⟨z, hz⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic J)
  have hp : z ^ n = 1 := by
    apply Subtype.ext
    funext k
    change (z.val k) ^ n = 1
    exact Subtype.ext ((mem_rootsOfUnity n (z.val k).val).mp (z.val k).property)
  have hu : Nat.card J ∣ n := (orderOf_eq_card_of_zpowers_eq_top hz) ▸
    (orderOf_dvd_iff_pow_eq_one.mpr hp)
  exact Nat.dvd_antisymm hu hd

end AnabelianGeometry.WeightFiltration
