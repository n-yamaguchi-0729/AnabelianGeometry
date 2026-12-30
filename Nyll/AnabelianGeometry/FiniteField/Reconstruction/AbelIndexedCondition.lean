/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndexedSubtuple

/-! # Constructible conditions indexed by a finite set of point coordinates -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {S : Type*}

/-- Constructibility under simultaneous variation of the indicated places. -/
def IndexedCondition (p : (S → Place K F) → Prop) : Prop :=
  ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
    (t : I → S → Place K F), (∀ j, PointFamily x (fun i => t i j)) →
      Family x (fun i => p (t i))

variable [DecidableEq S] {p : (S → Place K F) → Prop}

/-- Updating one entry by a moving point preserves constructibility. -/
theorem IndexedCondition.update (h : IndexedCondition p) (a : S)
    {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
    {t : I → S → Place K F} (ht : ∀ j, PointFamily x (fun i => t i j))
    {P : I → Place K F} (hp : PointFamily x P) :
    Family x (fun i => p (Function.update (t i) a (P i))) := by
  refine h (fun i => Function.update (t i) a (P i)) ?_
  intro b
  by_cases hb : b = a
  · subst b
    simp only [Function.update_self]
    exact hp
  · simp only [Function.update_of_ne hb]
    exact ht b

variable [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]

/-- A generic quantifier in a coordinate preserves constructibility of the
remaining condition, even if that coordinate is present in the parameter list. -/
theorem IndexedCondition.generalize_update (h : IndexedCondition p)
    (R : Place K F) (a : S) :
    IndexedCondition (fun t => ∀ᶠ P in cofinite, p (Function.update t a P)) := by
  intro I A _ _ x t ht
  apply Family.eventually_point R
  intro J B _ _ y v P hv hp
  exact h.update a (t := fun j => t (v j)) (fun b => (ht b).subst hv) hp

/-- Adding a dummy first coordinate and exchanging it with another
coordinate preserves genericity for each constructible test. -/
theorem eventually_tuple_swap_iff (R : Place K F) {n : ℕ} (i j : Fin n)
    {q : (Fin n → Place K F) → Prop} (h : IndexedCondition q) :
    (∀ᶠ t in tupleCofinite n, q (t ∘ Equiv.swap i j)) ↔ ∀ᶠ t in tupleCofinite n, q t := by
  refine ⟨?_, eventually_tuple_permute R (Equiv.swap i j) h⟩
  intro hp
  have ht := eventually_tuple_permute R (Equiv.swap i j)
    (p := fun t => q (t ∘ Equiv.swap i j)) (fun t ht =>
      h (fun a => t a ∘ Equiv.swap i j) (fun b => ht (Equiv.swap i j b))) hp
  refine ht.mono ?_
  intro t h₀
  have he : (t ∘ Equiv.swap i j) ∘ Equiv.swap i j = t :=
    funext fun a => congrArg t (Equiv.swap_apply_self i j a)
  change q ((t ∘ Equiv.swap i j) ∘ Equiv.swap i j) at h₀
  rwa [he] at h₀

end AlgebraicCurve.Constructible
