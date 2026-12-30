/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.CenterFreeExtension

/-! # Extending centralizers of the outer arithmetic action -/

public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- A continuous automorphism of a center-free geometric kernel extends
uniquely over the arithmetic quotient if its outer class centralizes the
outer conjugation action of the arithmetic group. -/
theorem existsUnique_overQuotientEquiv_of_centralizes_outer_action
    {P Γ : Type*} [Group P] [Group Γ] [TopologicalSpace P] [TopologicalSpace Γ]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [T2Space Γ]
    (π : P →ₜ* Γ) (hπ : Function.Surjective π)
    (hcenter : Subgroup.center π.toMonoidHom.ker = ⊥)
    (e : π.toMonoidHom.ker ≃ₜ* π.toMonoidHom.ker)
    (he : ∀ a : P, Commute (MulAut.toOuter _ e.toMulEquiv)
      (MulAut.toOuter _ (MulAut.conjNormal a : MulAut π.toMonoidHom.ker))) :
    ∃! E : OverQuotientEquiv π.toMonoidHom π.toMonoidHom,
      ∀ x : π.toMonoidHom.ker, E.val x = (e x : P) := by
  apply existsUnique_overQuotientEquiv_of_centerFree_kernels π π hπ hcenter hcenter e
  intro a
  obtain ⟨d, hd⟩ := (MulAut.commute_toOuter_iff _ _).mp (he a)
  refine ⟨d.val * a, ?_, fun x => ?_⟩
  · rw [map_mul, show π d.val = 1 from d.property, one_mul]
  · have h : (e (MulAut.conjNormal a x) : P) = d.val * (a * (e x : P) * a⁻¹) * d.val⁻¹ :=
      congrArg Subtype.val (hd x)
    exact h.trans (by group)

end AnabelianGeometry.ArithmeticIsomorphisms
