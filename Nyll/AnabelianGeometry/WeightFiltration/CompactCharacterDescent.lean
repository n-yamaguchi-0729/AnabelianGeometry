/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Separation.Hausdorff
import Nyll.ProCGroups.Abelian.FiniteQuotientDescent

/-!
# Continuous character descent through compact quotients

A continuous homomorphism descends through a continuous surjection from a
compact group to a Hausdorff group exactly when it kills the kernel.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

/-- Kernel containment is the exact criterion for continuous character descent. -/
theorem exists_continuousHom_factor_iff_ker_le
    {G H A : Type*} [Group G] [Group H] [Group A]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace A]
    [CompactSpace G] [T2Space H]
    (f : G →ₜ* H) (hf : Function.Surjective f) (χ : G →ₜ* A) :
    (∃ ψ : H →ₜ* A, ψ.comp f = χ) ↔ f.toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
  constructor
  · rintro ⟨ψ, hψ⟩ g hg
    change f g = 1 at hg
    change χ g = 1
    have he := congrArg (fun q : G →ₜ* A => q g) hψ
    change ψ (f g) = χ g at he
    rw [← he, hg, map_one]
  · intro hker
    exact (ProCGroups.Abelian.existsUnique_continuous_factor_of_ker_le f hf χ hker).exists

/-- A descended continuous character is unique for a surjective quotient map. -/
theorem continuousHom_factor_unique
    {G H A : Type*} [Monoid G] [Monoid H] [Monoid A]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace A]
    (f : G →ₜ* H) (hf : Function.Surjective f) {ψ₁ ψ₂ : H →ₜ* A}
    (h : ψ₁.comp f = ψ₂.comp f) : ψ₁ = ψ₂ := by
  apply ContinuousMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact congrArg (fun q : G →ₜ* A => q x) h

end AnabelianGeometry.WeightFiltration
