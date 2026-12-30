/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
import StacksFrontier.RingTheory.GradedAlgebra.SymmetricAway.DegreeOneChart

/-! # Evaluation on a normalized projective chart -/

@[expose] public section

namespace AlgebraicGeometry.ProjSpace

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In the polynomial coordinates of the Stacks chart only the coordinates
different from the distinguished one need to be evaluated. -/
theorem exists_algHom_away_apply_ratio_eq
    (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1))
    {B : Type v} [CommRing B] [Algebra R B] (b : Fin (n + 1) → B) (hb : b i = 1) :
    ∃ φ : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) →ₐ[R] B,
      ∀ k, φ (ProjSpace.ratio R n i k) = b k := by
  let e := Stacks.SymmetricAway.chartAlgEquiv (R := R) i
  let eval := MvPolynomial.aeval (R := R) (fun j : {j // j ≠ i} => b j.val)
  refine ⟨eval.comp e.symm.toAlgHom, fun j => ?_⟩
  by_cases h : j = i
  · subst j
    rw [ratio_self, map_one, hb]
  · let t : {j // j ≠ i} := ⟨j, h⟩
    have image : e (MvPolynomial.X t) = ratio R n i j :=
      Stacks.SymmetricAway.toChart_X i t
    rw [← image, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]
    exact MvPolynomial.aeval_X _ t

end AlgebraicGeometry.ProjSpace
