/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryInertiaSpecializationTransfer

/-! # An equivariant isomorphism preserves the torsion-free inertia kernel -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

universe u v w

/-- An equivariant comparison preserves the actual projection to the
torsion-free inertia coinvariants, including its kernel. -/
theorem inertiaTorsionFreeProjection_eq_zero_of_equivariantEquiv
    (p : ℕ) [Fact p.Prime] {I : Type u} [Monoid I]
    {A : Type v} {B : Type w} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ_[p] A] [Module ℤ_[p] B]
    (ρ : Representation ℤ_[p] I A) (τ : Representation ℤ_[p] I B)
    (e : A ≃ₗ[ℤ_[p]] B) (he : ∀ i a, e (ρ i a) = τ i (e a)) (a : A) :
    inertiaTorsionFreeProjection p τ (e a) = 0 ↔ inertiaTorsionFreeProjection p ρ a = 0 := by
  have hRel : (Representation.Coinvariants.ker ρ).map e.toLinearMap =
      Representation.Coinvariants.ker τ := by
    rw [Representation.Coinvariants.ker, Representation.Coinvariants.ker, Submodule.map_span]
    apply congrArg (Submodule.span ℤ_[p])
    ext y
    constructor
    · rintro ⟨_, ⟨⟨i, x⟩, rfl⟩, rfl⟩
      exact ⟨(i, e x), ((map_sub e _ _).trans (congrArg (· - e x) (he i x))).symm⟩
    · rintro ⟨⟨i, y⟩, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      refine ⟨_, ⟨(i, x), rfl⟩, ?_⟩
      exact (map_sub e _ _).trans (congrArg (· - e x) (he i x))
  let d : ρ.Coinvariants ≃ₗ[ℤ_[p]] τ.Coinvariants := Submodule.Quotient.equiv _ _ e hRel
  have hd : (Submodule.torsion ℤ_[p] ρ.Coinvariants).map d.toLinearMap =
      Submodule.torsion ℤ_[p] τ.Coinvariants := by
    ext y
    constructor
    · rintro ⟨x, ⟨r, hx⟩, rfl⟩
      refine ⟨r, ?_⟩
      change (r : ℤ_[p]) • x = 0 at hx
      change (r : ℤ_[p]) • d x = 0
      rw [← map_smul, hx, map_zero]
    · rintro ⟨r, hr⟩
      obtain ⟨x, rfl⟩ := d.surjective y
      refine ⟨x, ⟨r, ?_⟩, rfl⟩
      change (r : ℤ_[p]) • x = 0
      apply d.injective
      rw [map_smul, map_zero]
      exact hr
  let D := Submodule.Quotient.equiv _ _ d hd
  have hD : D (inertiaTorsionFreeProjection p ρ a) =
      inertiaTorsionFreeProjection p τ (e a) := rfl
  rw [← hD]
  exact (map_eq_zero_iff D D.injective)

end AnabelianGeometry.WeightFiltration
