/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.FiniteType
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenericCharacters

/-! # General choices of affine coordinates -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter MvPolynomial

/-- The character of the polynomial algebra determined by a tuple of scalars. -/
noncomputable def tuple (K I : Type*) [Field K] :
    (I → K) → MvPolynomial I K →ₐ[K] K :=
  fun x => aeval x

theorem tuple_surjective (K I : Type*) [Field K] : Function.Surjective (tuple K I) := by
  intro z
  exact ⟨fun i => z (X i), algHom_ext fun i => aeval_X _ i⟩

theorem tuple_X {K I : Type*} [Field K] (x : I → K) (i : I) :
    tuple K I x (X i) = x i :=
  aeval_X _ i

/-- Conditions holding off a polynomial hypersurface in the space of free coordinates. -/
noncomputable def general (K I : Type*) [Field K] : Filter (I → K) where
  sets := {s | ∃ f : MvPolynomial I K, f ≠ 0 ∧ ∀ x, tuple K I x f ≠ 0 → x ∈ s}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨f, h, hf⟩ hst
    exact ⟨f, h, fun x hx => hst (hf x hx)⟩
  inter_sets := by
    rintro s t ⟨f, h, hf⟩ ⟨g, k, hg⟩
    refine ⟨f * g, mul_ne_zero h k, fun x hx => ?_⟩
    rw [map_mul] at hx
    exact ⟨hf x (left_ne_zero_of_mul hx), hg x (right_ne_zero_of_mul hx)⟩

theorem eventually_general_iff {K I : Type*} [Field K] {p : (I → K) → Prop} :
    (∀ᶠ x in general K I, p x) ↔ ∃ f : MvPolynomial I K, f ≠ 0 ∧ ∀ x, tuple K I x f ≠ 0 → p x :=
  Iff.rfl

instance general_neBot (K I : Type*) [Field K] [Infinite K] : (general K I).NeBot := by
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨f, hf, h⟩
  apply hf
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact of_not_not (h x)

theorem tuple_generic (K I : Type*) [Field K] : Generic (tuple K I) (general K I) := by
  intro f x hx
  exact eventually_general_iff.mpr ⟨f, fun e => hx (by rw [e, map_zero]), fun _ h => h⟩

end AlgebraicCurve.Constructible
