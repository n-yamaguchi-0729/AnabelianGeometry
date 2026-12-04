/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.PrimaryInertiaSpecializationTransfer

/-! # Inertia coinvariants with a different parametrization of the same inertia group -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.WeightFiltration

universe u v w x

/-- A surjective reparametrization of an inertia action preserves its relations. -/
theorem inertiaCoinvariantsKer_comp_eq
    (p : ℕ) [Fact p.Prime] {I : Type u} {J : Type v} [Monoid I] [Monoid J]
    {A : Type w} [AddCommGroup A] [Module ℤ_[p] A]
    (ρ : Representation ℤ_[p] J A) (φ : I →* J) (hφ : Function.Surjective φ) :
    Representation.Coinvariants.ker (ρ.comp φ) = Representation.Coinvariants.ker ρ := by
  apply congrArg (Submodule.span ℤ_[p])
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i, a⟩, rfl⟩
    exact ⟨(φ i, a), rfl⟩
  · rintro _ ⟨⟨j, a⟩, rfl⟩
    obtain ⟨i, rfl⟩ := hφ j
    exact ⟨(i, a), rfl⟩

/-- Surjectively changing the parameters of inertia preserves bijectivity
of the descent of the same specialization map. -/
theorem inertiaTorsionFreeDescent_bijective_of_surjective_reindex
    (p : ℕ) [Fact p.Prime] {I : Type u} {J : Type v} [Monoid I] [Monoid J]
    {A : Type w} [AddCommGroup A] [Module ℤ_[p] A]
    {B : Type x} [AddCommGroup B] [Module ℤ_[p] B] [Module.IsTorsionFree ℤ_[p] B]
    (ρ : Representation ℤ_[p] J A) (φ : I →* J) (hφ : Function.Surjective φ)
    (s : A →ₗ[ℤ_[p]] B) (hs : ∀ i, s.comp ((ρ.comp φ) i) = s)
    (h : Function.Bijective (inertiaTorsionFreeDescent p (ρ.comp φ) s hs)) :
    ∃ hs' : ∀ j, s.comp (ρ j) = s,
      Function.Bijective (inertiaTorsionFreeDescent p ρ s hs') := by
  let Q (S : Submodule ℤ_[p] A) := (A ⧸ S) ⧸ Submodule.torsion ℤ_[p] (A ⧸ S)
  let π (S : Submodule ℤ_[p] A) : A →ₗ[ℤ_[p]] Q S :=
    (Submodule.mkQ (Submodule.torsion ℤ_[p] (A ⧸ S))).comp (Submodule.mkQ S)
  have eqv {S T : Submodule ℤ_[p] A} (hST : S = T) :
      ∃ e : Q S ≃ₗ[ℤ_[p]] Q T, ∀ a, e (π S a) = π T a := by
    subst T
    exact ⟨LinearEquiv.refl _ _, fun _ ↦ rfl⟩
  obtain ⟨e, he⟩ := eqv (inertiaCoinvariantsKer_comp_eq p ρ φ hφ)
  have hs' (j : J) : s.comp (ρ j) = s := by
    obtain ⟨i, rfl⟩ := hφ j
    exact hs i
  refine ⟨hs', ?_⟩
  let hEqL := inertiaTorsionFreeDescent p ρ s hs'
  let hEqR := inertiaTorsionFreeDescent p (ρ.comp φ) s hs
  have heq : (fun a ↦ hEqL (e a)) = hEqR := by
    funext v
    obtain ⟨a, rfl⟩ := inertiaTorsionFreeProjection_surjective p (ρ.comp φ) v
    change hEqL (e (π _ a)) = s a
    rw [he]
    exact inertiaTorsionFreeDescent_projection p ρ s hs' a
  have hcomp : Function.Bijective (hEqL ∘ e) := by
    change Function.Bijective (fun a ↦ hEqL (e a))
    rw [heq]
    exact h
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp hcomp

end AnabelianGeometry.WeightFiltration
