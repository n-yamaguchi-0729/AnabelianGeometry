/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Branches.Separation
public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Branches.FiniteReduction

/-!
# Automorphisms for the two branches of a diamond

Choose a point moved by an automorphism fixing the first field. Adjoining
the finite Galois closure of the point gives two cases. Either the closure
can serve as the second branch, or the first branch still has a nontrivial
automorphism fixing the point. In both cases we obtain a point moved by
exactly one of two automorphisms, then separate the three actions by a
primitive element.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.Diamond

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- If an intermediate field is not contained in a second one, some
automorphism fixing the second moves an element of the first. -/
theorem exists_moving_of_not_le (M A : IntermediateField K Ω) (h : ¬ M ≤ A) :
    ∃ (u : Gal(Ω/K)) (x : M), u ∈ A.fixingSubgroup ∧ (x : Ω) ≠ u x := by
  by_contra! hf
  apply h
  rw [← InfiniteGalois.fixedField_fixingSubgroup A]
  intro x hx
  exact (mem_fixedField_iff _ _).mpr fun u hu ↦ (hf u ⟨x, hx⟩ hu).symm

private theorem exists_asymmetric_branches (M A B : IntermediateField K Ω)
    [IsGalois K A] [IsGalois K B] (hsub : M ≤ A ⊔ B) (hA : ¬ M ≤ A) (hB : ¬ M ≤ B)
    (hinf : ¬ FiniteDimensional K M) :
    ∃ (E F : IntermediateField K Ω) (u v : Gal(Ω/K)) (x y : M),
      IsGalois K E ∧ IsGalois K F ∧ M ≤ E ⊔ F ∧
      u ∈ E.fixingSubgroup ∧ v ∈ F.fixingSubgroup ∧
      (x : Ω) ≠ u x ∧ v x = x ∧ (y : Ω) ≠ v y := by
  obtain ⟨u, x, hu, hx⟩ := exists_moving_of_not_le M A hA
  let D := (FiniteGaloisIntermediateField.adjoin K {(x : Ω)}).toIntermediateField
  have hxD : (x : Ω) ∈ D := FiniteGaloisIntermediateField.subset_adjoin K {(x : Ω)} rfl
  by_cases hD : M ≤ A ⊔ D
  · obtain ⟨v, y, hv, hy⟩ := exists_moving_of_not_le M D (not_le_of_infinite_degree M D hinf)
    exact ⟨A, D, u, v, x, y, inferInstance, inferInstance, hD, hu, hv, hx,
      (mem_fixingSubgroup_iff D v).mp hv x hxD, hy⟩
  obtain ⟨v, y, hv, hy⟩ := exists_moving_of_not_le M B hB
  by_cases h : v x = x
  · exact ⟨A, B, u, v, x, y, inferInstance, inferInstance, hsub, hu, hv, hx, h, hy⟩
  obtain ⟨w, z, hw, hz⟩ := exists_moving_of_not_le M (A ⊔ D) hD
  rw [fixingSubgroup_sup] at hw
  exact ⟨B, A, v, w, x, z, inferInstance, inferInstance, by rw [sup_comm]; exact hsub,
    hv, hw.1, Ne.symm h, (mem_fixingSubgroup_iff D w).mp hw.2 x hxD, hz⟩

/-- Normal subgroups and automorphisms for the diamond argument. Their
intersection fixes `M` and a single element of `M` is moved by both chosen
automorphisms and by their product. No infinitude assumption on the ground
field is needed. -/
theorem exists_branch_automorphisms (M A B : IntermediateField K Ω)
    [IsGalois K A] [IsGalois K B] (hsub : M ≤ A ⊔ B) (hA : ¬ M ≤ A) (hB : ¬ M ≤ B)
    (hinf : ¬ FiniteDimensional K M) :
    ∃ (H J : Subgroup Gal(Ω/K)) (u v : Gal(Ω/K)) (m : M),
      H.Normal ∧ J.Normal ∧ H ⊓ J ≤ M.fixingSubgroup ∧ u ∈ H ∧ v ∈ J ∧
      (m : Ω) ≠ u m ∧ (m : Ω) ≠ v m ∧ (m : Ω) ≠ u (v m) := by
  obtain ⟨E, F, u, v, x, y, hE, hF, hM, hu, hv, hx, hvx, hy⟩ :=
    exists_asymmetric_branches M A B hsub hA hB hinf
  obtain ⟨m, hm⟩ := exists_moved_by_product M hx hvx hy
  refine ⟨E.fixingSubgroup, F.fixingSubgroup, u, v, m, inferInstance, inferInstance,
    ?_, hu, hv, hm⟩
  rw [← fixingSubgroup_sup]
  exact fixingSubgroup_le hM

end HilbertianFields.Diamond
