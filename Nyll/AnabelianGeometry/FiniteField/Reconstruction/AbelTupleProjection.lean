/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCurveParameter

/-! # Quantifying over constructible tuples -/

public section

namespace AlgebraicCurve.Constructible.CurveParameter

open Filter

universe u

variable {K X I A : Type u} [Field K] [CommRing A] [Algebra K A] (c : CurveParameter K X)
  {x : I → A →ₐ[K] K}

theorem projectTuple {n : ℕ} {p : I → (Fin n → X) → Prop}
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (P : J → Fin n → X), Coordinates y x v → c.variesTuple y P →
        Family y (fun j => p (v j) (P j))) :
    Family x (fun i => ∃ P, p i P) := by
  induction n generalizing I A with
  | zero =>
    refine (h id (fun _ => Fin.elim0) (Coordinates.identity x)
      (c.fixedTuple x Fin.elim0)).congr fun i => ?_
    exact ⟨fun hi => ⟨_, hi⟩, fun ⟨P, hp⟩ => Subsingleton.elim P Fin.elim0 ▸ hp⟩
  | succ n ih =>
    have he : Family x (fun i => ∃ t, ∃ Q : Fin n → X, p i (Fin.cons t Q)) := by
      refine c.project (p := fun i t => ∃ Q : Fin n → X, p i (Fin.cons t Q)) ?_
      intro J B _ _ y v t hv ht
      refine ih (x := y) (p := fun j Q => p (v j) (Fin.cons (t j) Q)) ?_
      intro U D _ _ z w Q hw hQ
      exact h _ _ (hv.comp hw) (c.cons (c.subst ht hw) hQ)
    refine he.congr fun i => ?_
    constructor
    · rintro ⟨t, Q, hQ⟩
      exact ⟨Fin.cons t Q, hQ⟩
    · rintro ⟨P, hP⟩
      exact ⟨P 0, Fin.tail P, by rwa [Fin.cons_self_tail]⟩

theorem generalizeTuple {n : ℕ} {p : I → (Fin n → X) → Prop}
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (P : J → Fin n → X), Coordinates y x v → c.variesTuple y P →
        Family y (fun j => p (v j) (P j))) :
    Family x (fun i => ∀ᶠ P in tupleCofinite n, p i P) := by
  induction n generalizing I A with
  | zero =>
    exact (h id (fun _ => Fin.elim0) (Coordinates.identity x)
      (c.fixedTuple x Fin.elim0)).congr fun _ => eventually_tuple_zero.symm
  | succ n ih =>
    refine Family.congr ?_ fun _ => eventually_tuple_succ.symm
    refine c.generalizePoint (p := fun i t =>
      ∀ᶠ Q in tupleCofinite n, p i (Fin.cons t Q)) ?_
    intro J B _ _ y v t hv ht
    refine ih (x := y) (p := fun j Q => p (v j) (Fin.cons (t j) Q)) ?_
    intro U D _ _ z w Q hw hQ
    exact h _ _ (hv.comp hw) (c.cons (c.subst ht hw) hQ)

end AlgebraicCurve.Constructible.CurveParameter
