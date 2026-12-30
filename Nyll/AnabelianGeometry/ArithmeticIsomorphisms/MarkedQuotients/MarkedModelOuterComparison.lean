module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.GeometricInnerRestriction

/-! # Geometric inner comparison through identified finite models -/

public section

open ProCGroups

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- If the two comparisons with finite model groups preserve the arithmetic
labels after the same injective embedding, inner equivalence between the
model maps implies inner equivalence between the original maps. -/
theorem geometricInnerRelated_of_finiteModel_comparison
    {P Q A B Γ Λ : Type*}
    [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    [Group Γ] [TopologicalSpace Γ] [Group Λ]
    (p : P →ₜ* Γ) (q : Q →ₜ* Γ) (H : Subgroup Γ)
    (a : A →* Λ) (b : B →* Λ) (i : Λ →* Γ)
    (s : A ≃ₜ* H.comap p.toMonoidHom) (t : B ≃ₜ* H.comap q.toMonoidHom)
    (ht : ∀ x, q (t x).val = i (b x))
    (e f : OverQuotientEquiv p.toMonoidHom q.toMonoidHom)
    (eL fL : OverQuotientEquiv a b)
    (he : ∀ x, (t (eL.val x)).val = e.val (s x).val)
    (hf : ∀ x, (t (fL.val x)).val = f.val (s x).val)
    (hc : Subgroup.center q.toMonoidHom.ker = ⊥)
    (hL : GeometricInnerRelated eL fL) : GeometricInnerRelated e f := by
  apply (geometricInnerRelated_restrictPreimage_iff p q H e f hc).mp
  obtain ⟨c, hc, hconj⟩ := hL
  refine ⟨t c, Subtype.ext ?_, ?_⟩
  · change q (t c).val = 1
    rw [ht, hc, map_one]
  · intro x
    obtain ⟨y, rfl⟩ := s.surjective x
    apply Subtype.ext
    change f.val (s y).val = (t c).val * e.val (s y).val * ((t c).val)⁻¹
    rw [← hf, ← he, hconj, map_mul, map_mul, map_inv]
    rfl

end AnabelianGeometry.ArithmeticIsomorphisms
