module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.OpenCyclotomicSpanRestriction

/-! # Reparametrizing the cyclotomic weight by the actual finite constant subgroup -/

public section

namespace AnabelianGeometry.WeightFiltration

open ProCGroups

/-- A continuous isomorphism of acting groups does not change the intrinsic
cyclotomic span when both actions are pulled back along that isomorphism. -/
theorem openCyclotomicSpan_reparametrize
    {Γ Δ R A : Type*} [Group Γ] [TopologicalSpace Γ] [Group Δ] [TopologicalSpace Δ]
    [Group R] [Group A] (e : Δ ≃ₜ* Γ) (a : Γ → R → R) (ρ : Γ → A → A) :
    openCyclotomicSpan (fun s : Δ => a (e s)) (fun s : Δ => ρ (e s)) =
      openCyclotomicSpan a ρ := by
  unfold openCyclotomicSpan
  apply le_antisymm
  · apply iSup_le
    intro H
    apply iSup_le
    intro φ
    apply iSup_le
    intro hφ
    let H' := H.comap e.symm.toMonoidHom e.symm.continuous_toFun
    have hφ' : ∀ s ∈ H', ∀ t, φ (a s t) = ρ s (φ t) := by
      intro s hs t
      have h := hφ (e.symm s) hs t
      change φ (a (e (e.symm s)) t) = ρ (e (e.symm s)) (φ t) at h
      rw [e.apply_symm_apply] at h
      exact h
    exact le_iSup_of_le H' (le_iSup_of_le φ (le_iSup_of_le hφ' le_rfl))
  · apply iSup_le
    intro H
    apply iSup_le
    intro φ
    apply iSup_le
    intro hφ
    let H' := H.comap e.toMonoidHom e.continuous_toFun
    have hφ' : ∀ s ∈ H', ∀ t, φ (a (e s) t) = ρ (e s) (φ t) := by
      intro s hs t
      exact hφ (e s) hs t
    exact le_iSup_of_le H' (le_iSup_of_le φ (le_iSup_of_le hφ' le_rfl))

/-- The intrinsic primary calculation can use the labels of any arithmetic
open subgroup, via the specified continuous comparison of its labels. -/
theorem openCyclotomicSpan_reparametrize_openSubgroup
    {Γ Δ R A : Type*} [Group Γ] [TopologicalSpace Γ] [Group Δ] [TopologicalSpace Δ]
    [Group R] [Group A] (H : OpenSubgroup Γ) (e : Δ ≃ₜ* H)
    (a : Γ → R → R) (ρ : Γ → A → A) :
    openCyclotomicSpan (fun s : Δ => a (e s).val) (fun s : Δ => ρ (e s).val) =
      openCyclotomicSpan a ρ :=
  (openCyclotomicSpan_reparametrize e (fun s : H => a s.val) (fun s : H => ρ s.val)).trans
    (openCyclotomicSpan_restrict_openSubgroup a ρ H)

end AnabelianGeometry.WeightFiltration
