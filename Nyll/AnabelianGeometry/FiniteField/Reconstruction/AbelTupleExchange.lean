/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleProjection

/-! # Exchange of a general point and a general tuple -/

@[expose] public section

namespace AlgebraicCurve.Constructible.CurveParameter

open Filter

universe u

variable {K X : Type u} [Field K] (c : CurveParameter K X)

/-- Every constructible condition on tuples is generically constant. -/
theorem dichotomyTuple {n : ℕ} {p : (Fin n → X) → Prop}
    (h : ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
      (P : I → Fin n → X), c.variesTuple x P → Family x (fun i => p (P i))) :
    (∀ᶠ P in tupleCofinite n, p P) ∨ ∀ᶠ P in tupleCofinite n, ¬p P := by
  induction n with
  | zero =>
    rw [eventually_tuple_zero, eventually_tuple_zero]
    exact Classical.em _
  | succ n ih =>
    rw [eventually_tuple_succ, eventually_tuple_succ]
    have hr : (∀ᶠ t in cofinite, ∀ᶠ P in tupleCofinite n, p (Fin.cons t P)) ∨
        ∀ᶠ t in cofinite, ¬∀ᶠ P in tupleCofinite n, p (Fin.cons t P) := by
      refine c.dichotomy (p := fun t => ∀ᶠ P in tupleCofinite n, p (Fin.cons t P)) ?_
      intro I A _ _ x t ht
      refine c.generalizeTuple (p := fun i P => p (Fin.cons (t i) P)) ?_
      intro J B _ _ y v P hv hP
      exact h _ (c.cons (c.subst ht hv) hP)
    rcases hr with h' | h'
    · exact Or.inl h'
    refine Or.inr (h'.mono fun t ht => Or.resolve_left ?_ ht)
    refine ih (p := fun P => p (Fin.cons t P)) ?_
    intro I A _ _ x P hP
    exact h _ (c.cons (c.fixed x t) hP)

variable {Y : Type u} (d : CurveParameter K Y)

/-- Order independence for one general choice of either kind. -/
def exchanges : Prop :=
  ∀ {p : Y → X → Prop},
    (∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
      (t : I → Y) (u : I → X), d.varies x t → c.varies x u →
        Family x (fun i => p (t i) (u i))) →
    ((∀ᶠ t in cofinite, ∀ᶠ u in cofinite, p t u) ↔
      ∀ᶠ u in cofinite, ∀ᶠ t in cofinite, p t u)

theorem exchanges_self : c.exchanges c := fun {_} h => c.swap h

/-- One can reverse the order of these two generic choices for constructible conditions. -/
theorem swapTupleWith (ex : c.exchanges d) {n : ℕ} {p : Y → (Fin n → X) → Prop}
    (h : ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
      (t : I → Y) (P : I → Fin n → X), d.varies x t → c.variesTuple x P →
        Family x (fun i => p (t i) (P i))) :
    (∀ᶠ t in cofinite, ∀ᶠ P in tupleCofinite n, p t P) ↔
      ∀ᶠ P in tupleCofinite n, ∀ᶠ t in cofinite, p t P := by
  induction n with
  | zero =>
    rw [eventually_tuple_zero]
    exact eventually_congr (Eventually.of_forall fun _ => eventually_tuple_zero)
  | succ n ih =>
    rw [eventually_tuple_succ]
    refine (eventually_congr (Eventually.of_forall fun _ => eventually_tuple_succ)).trans ?_
    have he := ex (p := fun t u => ∀ᶠ P in tupleCofinite n, p t (Fin.cons u P))
    refine (he ?_).trans (eventually_congr (Eventually.of_forall fun u =>
      ih (p := fun t P => p t (Fin.cons u P)) ?_))
    · intro I A _ _ x t u ht hu
      refine c.generalizeTuple (p := fun i P => p (t i) (Fin.cons (u i) P)) ?_
      intro J B _ _ y v P hv hP
      exact h _ _ (d.subst ht hv) (c.cons (c.subst hu hv) hP)
    · intro I A _ _ x t P ht hP
      exact h _ _ ht (c.cons (c.fixed x u) hP)

end AlgebraicCurve.Constructible.CurveParameter
