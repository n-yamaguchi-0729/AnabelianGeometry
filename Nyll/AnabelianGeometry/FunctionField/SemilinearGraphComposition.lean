/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.SemilinearTwistValues

/-! # Composing a linear graph identification with a change of constants -/

public section

universe u

open AlgebraicCurve Filter

namespace AnabelianGeometry.FunctionField

/-- Transport the recovered coordinate and all normalized orders through the
inverse target twist. -/
theorem exists_semilinear_of_twisted_graph
    {K F G H : Type u} [Field K] [Field F] [Algebra K F] [Field G] [Algebra K G]
    [Field H] [Algebra K H] (σ : K ≃+* K) (e : Place K F ≃ Place K G)
    (τ : G ≃+* H) (v : Place K G ≃ Place K H)
    (ht : ∀ a, τ (algebraMap K G a) = algebraMap K H (σ.symm a))
    (ho : ∀ Q z, (v Q).ord (τ z) = Q.ord z)
    {x : F} {y : G} (u : F ≃ₐ[K] H) (hxy : u x = τ y)
    (hu : ∀ᶠ P in cofinite, ∀ z, (e.trans v P).ord (u z) = P.ord z) :
    ∃ ψ : F ≃+* G, (∀ a, ψ (algebraMap K F a) = algebraMap K G (σ a)) ∧
      ψ x = y ∧ ∀ᶠ P in cofinite, ∀ z, (e P).ord (ψ z) = P.ord z := by
  refine ⟨u.toRingEquiv.trans τ.symm, ?_, ?_, ?_⟩
  · intro a
    change τ.symm (u (algebraMap K F a)) = algebraMap K G (σ a)
    apply τ.injective
    rw [τ.apply_symm_apply, ht, σ.symm_apply_apply, u.commutes]
  · change τ.symm (u x) = y
    rw [hxy, τ.symm_apply_apply]
  · filter_upwards [hu] with P hP
    intro z
    change (e P).ord (τ.symm (u z)) = P.ord z
    rw [← ho, τ.apply_symm_apply]
    exact hP z

end AnabelianGeometry.FunctionField
