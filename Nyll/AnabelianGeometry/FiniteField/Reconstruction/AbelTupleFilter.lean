/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Curry

/-! # Iterated general choice of points on a curve -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter

variable {X : Type*}

/-- Choose the coordinates in increasing order, omitting a finite set at each step.
The omitted set may depend on all the preceding coordinates. -/
def tupleCofinite {X : Type*} : (n : ℕ) → Filter (Fin n → X)
  | 0 => pure Fin.elim0
  | n + 1 =>
    map (fun v : X × (Fin n → X) => Fin.cons v.1 v.2) (cofinite.curry (tupleCofinite n))

theorem eventually_tuple_zero {p : (Fin 0 → X) → Prop} :
    (∀ᶠ x in tupleCofinite 0, p x) ↔ p Fin.elim0 := by
  rw [tupleCofinite, eventually_pure]

theorem eventually_tuple_succ {n : ℕ} {p : (Fin (n + 1) → X) → Prop} :
    (∀ᶠ x in tupleCofinite (n + 1), p x) ↔
      ∀ᶠ t in cofinite, ∀ᶠ x in tupleCofinite n, p (Fin.cons t x) := by
  rw [tupleCofinite, eventually_map, eventually_curry_iff]

instance tupleCofinite_neBot [Infinite X] (n : ℕ) :
    (tupleCofinite (X := X) n).NeBot := by
  induction n with
  | zero =>
    rw [tupleCofinite]
    infer_instance
  | succ n ih =>
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    intro h
    change ∀ᶠ _ in tupleCofinite (X := X) (n + 1), False at h
    rw [eventually_tuple_succ] at h
    obtain ⟨_, ht⟩ := h.exists
    exact ht.exists.elim fun _ hh => hh

theorem eventually_tuple_coord {n : ℕ} (i : Fin n) {p : X → Prop}
    (h : ∀ᶠ t in cofinite, p t) : ∀ᶠ x in tupleCofinite n, p (x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [eventually_tuple_succ]
    cases i using Fin.cases with
    | zero =>
      exact h.mono fun t ht => Eventually.of_forall fun x => by rwa [Fin.cons_zero]
    | succ i =>
      exact Eventually.of_forall fun t =>
        (ih i).mono fun x hx => by rwa [Fin.cons_succ]

end AlgebraicCurve.Constructible
