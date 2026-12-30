/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleFilter
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fintype

/-! # Iterated general choices with an arbitrary finite index set -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter

variable {X : Type*} {S : Type*} [Fintype S] {n m : ℕ}

/-- Ordered general choices in the enumeration given by the standard
finite equivalence. For constructible conditions every enumeration works. -/
noncomputable def indexedCofinite (S : Type*) [Fintype S] {X : Type*} :
    Filter (S → X) :=
  map (fun t : Fin (Fintype.card S) → X => t ∘ Fintype.equivFin S)
    (tupleCofinite (Fintype.card S))

instance indexedCofinite_neBot [Infinite X] : (indexedCofinite S (X := X)).NeBot := by
  unfold indexedCofinite
  infer_instance

theorem eventually_indexed_iff {p : (S → X) → Prop} :
    (∀ᶠ t in indexedCofinite S, p t) ↔
      ∀ᶠ t in tupleCofinite (Fintype.card S), p (t ∘ Fintype.equivFin S) :=
  eventually_map

theorem eventually_indexed_coord (i : S) {p : X → Prop} (h : ∀ᶠ x in cofinite, p x) :
    ∀ᶠ t in indexedCofinite S, p (t i) :=
  eventually_indexed_iff.mpr (eventually_tuple_coord (Fintype.equivFin S i) h)

/-- An initial segment of any generally chosen ordered tuple is general. -/
theorem eventually_tuple_prefix (hm : m ≤ n) {p : (Fin m → X) → Prop}
    (h : ∀ᶠ t in tupleCofinite m, p t) :
    ∀ᶠ t in tupleCofinite n, p (t ∘ Fin.castLE hm) := by
  induction n generalizing m with
  | zero =>
    have hm' : m = 0 := Nat.eq_zero_of_le_zero hm
    subst m
    rw [eventually_tuple_zero] at h ⊢
    exact Eq.mp (congrArg p (Subsingleton.elim _ _)) h
  | succ n ih =>
    cases m with
    | zero =>
      rw [eventually_tuple_zero] at h
      exact Eventually.of_forall fun _ =>
        Eq.mp (congrArg p (Subsingleton.elim _ _)) h
    | succ m =>
      rw [eventually_tuple_succ] at h ⊢
      refine h.mono fun P hP => ?_
      refine (ih (Nat.le_of_succ_le_succ hm) (p := fun t => p (Fin.cons P t)) hP).mono ?_
      intro t ht
      have he : Fin.cons P t ∘ Fin.castLE hm =
          Fin.cons P (t ∘ Fin.castLE (Nat.le_of_succ_le_succ hm)) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl
      rwa [he]

end AlgebraicCurve.Constructible
