/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelExceptionalCoordinate
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleProjection

/-! # Constructibility of the index of a finite-valued coordinate -/

public section

namespace AlgebraicCurve.Constructible.CurveParameter

open Filter

universe u

variable {K X I A : Type u} [Field K] [CommRing A] [Algebra K A] (c : CurveParameter K X)
  {x : I → A →ₐ[K] K}

/-- The index where the suffix first ceases to be generically excluded
is a constructible condition, even in the presence of varying parameters. -/
theorem exceptionalCoordinate {n : ℕ} {p : I → (Fin n → X) → Prop}
    {t : I → Fin n → X} (ht : c.variesTuple x t) (i : Fin n)
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (P : J → Fin n → X), Coordinates y x v → c.variesTuple y P →
        Family y (fun j => p (v j) (P j))) :
    Family x (fun a => ExceptionalCoordinate (p a) (t a) i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let q (a : I) (P : Fin n → X) := p a (Fin.cons (t a 0) P)
    have hq : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
        (v : J → I) (P : J → Fin n → X), Coordinates y x v → c.variesTuple y P →
          Family y (fun j => q (v j) (P j)) := by
      intro J B _ _ y v P hv hP
      exact h v _ hv (c.cons (c.subst (ht 0) hv) hP)
    have hg : Family x (fun a => ∀ᶠ P in tupleCofinite n, ¬ q a P) :=
      c.generalizeTuple (fun v P hv hP => (hq v P hv hP).compl)
    cases i using Fin.cases with
    | zero => exact hg.compl.congr fun a => (exceptionalCoordinate_zero (p a) (t a)).symm
    | succ i =>
      have ht' : c.variesTuple x (fun a => Fin.tail (t a)) := fun j => ht j.succ
      exact (hg.inter (ih ht' i hq)).congr fun a =>
        (exceptionalCoordinate_succ (p a) (t a) i).symm

end AlgebraicCurve.Constructible.CurveParameter
