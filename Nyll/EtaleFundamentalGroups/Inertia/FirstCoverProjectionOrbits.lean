/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Actions.KernelOrbitAction
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Map

/-! # Geometric orbits detected on an arithmetic quotient of the first cover -/

public section

noncomputable section

open ProCGroups

namespace EtaleFundamentalGroups.Inertia

universe u v w l m n t

variable {Γ : Type u} {Δ : Type v} {P : Type w} {Q : Type l} {A : Type m}
  [Group Γ] [Group Δ] [Group P] [Group Q] [Group A]
  {X : Type n} {Y : Type t} [MulAction Γ X] [MulAction Δ Y]
  (s : Γ → Δ) (hs : Function.Surjective s)
  (N : X ≃ Y) (hN : ∀ (σ : Γ) (x : X), N (σ • x) = s σ • N x)
  (a : Γ →* P) (b : Δ →* Q) (r : P →* Q) (hr : ∀ σ, r (a σ) = b (s σ))

include hs hN hr in
/-- Each projected stabilizer image is computed on the same absolute point,
using the transported action and the actual quotient map. -/
theorem projected_stabilizer_image (x : X) :
    ((MulAction.stabilizer Γ x).map a).map r = (MulAction.stabilizer Δ (N x)).map b := by
  ext y
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    refine ⟨s σ, ?_, (hr σ).symm⟩
    exact MulAction.mem_stabilizer_iff.mpr
      ((hN σ x).symm.trans (congrArg N (MulAction.mem_stabilizer_iff.mp hσ)))
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨σ, rfl⟩ := hs τ
    refine ⟨a σ, ⟨σ, ?_, rfl⟩, hr σ⟩
    exact MulAction.mem_stabilizer_iff.mpr
      (N.injective ((hN σ x).trans (MulAction.mem_stabilizer_iff.mp hτ)))

include hs hN hr in
/-- Geometric orbits lift because the arithmetic label is unchanged. In
particular equality on the projected first group suffices for orbit detection. -/
theorem geometricOrbit_eq_of_projected_stabilizer_eq
    (p : P →* A) (q : Q →* A) (hmark : ∀ g, q (r g) = p g) (x y : X)
    (hD : ((MulAction.stabilizer Γ x).map a).map r =
      ((MulAction.stabilizer Γ y).map a).map r)
    (hsep : (MulAction.stabilizer Δ (N x)).map b = (MulAction.stabilizer Δ (N y)).map b →
      (Quotient.mk _ (N x) : KernelOrbit (q.comp b) Y) = Quotient.mk _ (N y)) :
    (Quotient.mk _ x : KernelOrbit (p.comp a) X) = Quotient.mk _ y := by
  rw [projected_stabilizer_image s hs N hN a b r hr x,
    projected_stabilizer_image s hs N hN a b r hr y] at hD
  obtain ⟨τ, hτ⟩ := Quotient.exact (hsep hD)
  obtain ⟨σ, hσ⟩ := hs τ.val
  have hg : σ ∈ (p.comp a).ker := by
    change p (a σ) = 1
    rw [← hmark, hr, hσ]
    exact τ.property
  apply Quotient.sound
  refine ⟨⟨σ, hg⟩, ?_⟩
  change σ • y = x
  apply N.injective
  rw [hN, hσ]
  exact hτ

end EtaleFundamentalGroups.Inertia
