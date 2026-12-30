/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleFilter

/-!
# Omitting a finite-valued coordinate of an exceptional tuple

At a tuple satisfying a generically false condition, stop where the
condition first ceases to be generically false in the remaining variables.
Recording that index allows its coordinate to be omitted with finite fibers.
-/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter

variable {X : Type*}

/-- The first coordinate after which the condition ceases to be
generically false in the remaining coordinates. -/
def ExceptionalCoordinate :
    {n : ℕ} → ((Fin n → X) → Prop) → (Fin n → X) → Fin n → Prop
  | 0, _, _, i => Fin.elim0 i
  | n + 1, p, t, i =>
    let q := fun u : Fin n → X => p (Fin.cons (t 0) u)
    Fin.cases (¬ ∀ᶠ u in tupleCofinite n, ¬ q u)
      (fun j => (∀ᶠ u in tupleCofinite n, ¬ q u) ∧
        ExceptionalCoordinate q (Fin.tail t) j) i

theorem exceptionalCoordinate_zero {n : ℕ} (p : (Fin (n + 1) → X) → Prop)
    (t : Fin (n + 1) → X) :
    ExceptionalCoordinate p t 0 ↔ ¬ ∀ᶠ u in tupleCofinite n, ¬ p (Fin.cons (t 0) u) :=
  Iff.rfl

theorem exceptionalCoordinate_succ {n : ℕ} (p : (Fin (n + 1) → X) → Prop)
    (t : Fin (n + 1) → X) (i : Fin n) :
    ExceptionalCoordinate p t i.succ ↔
      (∀ᶠ u in tupleCofinite n, ¬ p (Fin.cons (t 0) u)) ∧
        ExceptionalCoordinate (fun u => p (Fin.cons (t 0) u)) (Fin.tail t) i :=
  Iff.rfl

/-- Every exceptional tuple has a coordinate which can be omitted. -/
theorem exists_exceptionalCoordinate {n : ℕ} {p : (Fin n → X) → Prop}
    (h : ∀ᶠ t in tupleCofinite n, ¬ p t) {t : Fin n → X} (ht : p t) :
    ∃ i, ExceptionalCoordinate p t i := by
  induction n with
  | zero =>
    rw [eventually_tuple_zero, ← Subsingleton.elim t Fin.elim0] at h
    exact (h ht).elim
  | succ n ih =>
    by_cases h₀ : ∀ᶠ u in tupleCofinite n, ¬ p (Fin.cons (t 0) u)
    · obtain ⟨i, hi⟩ := ih h₀ (t := Fin.tail t) (by rwa [Fin.cons_self_tail])
      exact ⟨i.succ, (exceptionalCoordinate_succ p t i).mpr ⟨h₀, hi⟩⟩
    · exact ⟨0, (exceptionalCoordinate_zero p t).mpr h₀⟩

/-- Once all other coordinates are fixed, each recorded index has only
finitely many possible fillings. -/
theorem finite_exceptionalCoordinate {n : ℕ} {p : (Fin n → X) → Prop}
    (h : ∀ᶠ t in tupleCofinite n, ¬ p t) (i : Fin n) (s : Fin n → X) :
    {t | ExceptionalCoordinate p t i ∧ ∀ j, j ≠ i → t j = s j}.Finite := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [eventually_tuple_succ] at h
    cases i using Fin.cases with
    | zero =>
      refine ((eventually_cofinite.mp h).image (fun a => Fin.cons a (Fin.tail s))).subset ?_
      rintro t ⟨ht, he⟩
      have hs : Fin.tail t = Fin.tail s := funext fun j => he j.succ (Fin.succ_ne_zero j)
      refine ⟨t 0, (exceptionalCoordinate_zero p t).mp ht, ?_⟩
      rw [← hs]
      exact Fin.cons_self_tail t
    | succ i =>
      by_cases h₀ : ∀ᶠ u in tupleCofinite n, ¬ p (Fin.cons (s 0) u)
      · refine ((ih h₀ i (Fin.tail s)).image (fun u => Fin.cons (s 0) u)).subset ?_
        rintro t ⟨ht, he⟩
        have hz := he 0 (Fin.succ_ne_zero i).symm
        rw [exceptionalCoordinate_succ, hz] at ht
        refine ⟨Fin.tail t, ⟨ht.2, ?_⟩, ?_⟩
        · exact fun j hj => he j.succ (fun hji => hj (Fin.succ_injective _ hji))
        · rw [← hz]
          exact Fin.cons_self_tail t
      · refine Set.finite_empty.subset ?_
        rintro t ⟨ht, he⟩
        rw [exceptionalCoordinate_succ, he 0 (Fin.succ_ne_zero i).symm] at ht
        exact (h₀ ht.1).elim

/-- The corresponding projection to the remaining ordered tuple has
finite fibers. This form also handles the projection to the empty tuple. -/
theorem finite_succAbove_exceptionalCoordinate {n : ℕ} {p : (Fin (n + 1) → X) → Prop}
    (h : ∀ᶠ t in tupleCofinite (n + 1), ¬ p t) (i : Fin (n + 1)) (s : Fin n → X) :
    {t | ExceptionalCoordinate p t i ∧ t ∘ i.succAbove = s}.Finite := by
  rcases (Set.eq_empty_or_nonempty {t | ExceptionalCoordinate p t i ∧ t ∘ i.succAbove = s})
    with he | ⟨b, -, hb⟩
  · rw [he]
    exact Set.finite_empty
  refine (finite_exceptionalCoordinate h i b).subset ?_
  rintro t ⟨ht, he⟩
  refine ⟨ht, ?_⟩
  intro j hj
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  exact congrFun (he.trans hb.symm) k

end AlgebraicCurve.Constructible
