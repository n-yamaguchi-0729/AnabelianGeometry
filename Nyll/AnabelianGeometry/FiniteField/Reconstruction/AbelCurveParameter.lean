/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelScalarCoordinates
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleFilter

/-! # Constructible parameters of dimension one -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter

universe u

/-- A parameter varying in a curve, for which projection and general choice are constructible.
The last two properties are tested on the curve and its square. -/
structure CurveParameter (K X : Type u) [Field K] where
  /-- Constructible variation over a family of characters. -/
  varies : {I A : Type u} → [CommRing A] → [Algebra K A] →
    (I → A →ₐ[K] K) → (I → X) → Prop
  /-- Constant families. -/
  fixed {I A : Type u} [CommRing A] [Algebra K A] (x : I → A →ₐ[K] K) (P : X) :
    varies x (fun _ => P)
  /-- Substitution in a parameter. -/
  subst {I A J B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K} {P : I → X} {v : J → I} :
    varies x P → Coordinates y x v → varies y (fun j => P (v j))
  /-- Existential quantification over the curve. -/
  project {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
    {p : I → X → Prop}
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (P : J → X), Coordinates y x v → varies y P →
        Family y (fun j => p (v j) (P j))) :
    Family x (fun i => ∃ P, p i P)
  /-- Quantification at all but finitely many points. -/
  generalizePoint {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
    {p : I → X → Prop}
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (P : J → X), Coordinates y x v → varies y P →
        Family y (fun j => p (v j) (P j))) :
    Family x (fun i => ∀ᶠ P in cofinite, p i P)
  /-- A constructible subset of the curve is finite or cofinite. -/
  dichotomy {p : X → Prop}
    (h : ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
      (P : I → X), varies x P → Family x (fun i => p (P i))) :
    (∀ᶠ P in cofinite, p P) ∨ ∀ᶠ P in cofinite, ¬p P
  /-- Two successive general choices on the curve commute on constructible conditions. -/
  swap {p : X → X → Prop}
    (h : ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
      (P Q : I → X), varies x P → varies x Q → Family x (fun i => p (P i) (Q i))) :
    (∀ᶠ P in cofinite, ∀ᶠ Q in cofinite, p P Q) ↔
      ∀ᶠ Q in cofinite, ∀ᶠ P in cofinite, p P Q

namespace CurveParameter

variable {K X I A : Type u} [Field K] [CommRing A] [Algebra K A] (c : CurveParameter K X)
  {x : I → A →ₐ[K] K}

/-- Coordinatewise constructible tuples. -/
def variesTuple (x : I → A →ₐ[K] K) {n : ℕ} (P : I → Fin n → X) : Prop :=
  ∀ i, c.varies x (fun j => P j i)

theorem cons {n : ℕ} {P : I → X} {Q : I → Fin n → X}
    (hP : c.varies x P) (hQ : c.variesTuple x Q) :
    c.variesTuple x (fun i => Fin.cons (P i) (Q i)) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hP
  | succ i => simpa only [Fin.cons_succ] using hQ i

theorem substTuple {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
    {v : J → I} {n : ℕ} {P : I → Fin n → X} (h : c.variesTuple x P)
    (hv : Coordinates y x v) : c.variesTuple y (fun j => P (v j)) :=
  fun i => c.subst (h i) hv

theorem fixedTuple {n : ℕ} (x : I → A →ₐ[K] K) (P : Fin n → X) :
    c.variesTuple x (fun _ => P) :=
  fun i => c.fixed x (P i)

end CurveParameter

end AlgebraicCurve.Constructible
