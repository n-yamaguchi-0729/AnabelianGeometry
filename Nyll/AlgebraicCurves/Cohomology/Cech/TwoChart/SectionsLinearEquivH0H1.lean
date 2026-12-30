/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Cohomology of isomorphic two-chart complexes -/

public section

universe u v v' w w'

namespace TwoChartCech.Sections

/-- Equivalences of the three section modules that respect the restrictions induce cohomology
equivalences. -/
theorem nonempty_linearEquiv_H0_and_H1_of_linearEquiv
    {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} {𝒰' : Cover.{u, v'} R}
    (S : Sections.{u, v, w} 𝒰) (S' : Sections.{u, v', w'} 𝒰')
    (e₀ : S.M0 ≃ₗ[R] S'.M0) (e₁ : S.M1 ≃ₗ[R] S'.M1) (e₀₁ : S.M01 ≃ₗ[R] S'.M01)
    (h₀ : ∀ m : S.M0, e₀₁ (S.r0 m) = S'.r0 (e₀ m)) (h₁ : ∀ m : S.M1, e₀₁ (S.r1 m) = S'.r1 (e₁ m)) :
    (Nonempty (↥S.H0 ≃ₗ[R] ↥S'.H0) ∧ Nonempty (S.H1 ≃ₗ[R] S'.H1)) ∧
      Module.finrank R ↥S.H0 = Module.finrank R ↥S'.H0 ∧ (Subsingleton S.H1 ↔ Subsingleton S'.H1)
        := by
  let e := e₀.prodCongr e₁
  have comm : e₀₁.toLinearMap ∘ₗ S.cechDiff = S'.cechDiff ∘ₗ e.toLinearMap := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change e₀₁ (S.cechDiff (a, b)) = S'.cechDiff (e₀ a, e₁ b)
    rw [S.cechDiff_apply, S'.cechDiff_apply, map_sub, h₀, h₁]
  have hker : S.H0.map e.toLinearMap = S'.H0 := by
    rw [Submodule.map_equiv_eq_comap_symm, ← LinearMap.ker_comp, ← LinearEquiv.ker_comp e₀₁]
    apply congrArg LinearMap.ker
    apply LinearMap.ext
    intro y
    exact (LinearMap.congr_fun comm (e.symm y)).trans (congrArg S'.cechDiff (e.apply_symm_apply y))
  have himage : (LinearMap.range S.cechDiff).map e₀₁.toLinearMap = LinearMap.range S'.cechDiff := by
    rw [← LinearMap.range_comp, comm]
    exact LinearMap.range_comp_of_range_eq_top _ e.range
  let kerEquiv := e.ofSubmodules _ _ hker
  let cokerEquiv : S.H1 ≃ₗ[R] S'.H1 := Submodule.Quotient.equiv _ _ e₀₁ himage
  exact ⟨⟨⟨kerEquiv⟩, ⟨cokerEquiv⟩⟩, kerEquiv.finrank_eq, cokerEquiv.toEquiv.subsingleton_congr⟩

end TwoChartCech.Sections
