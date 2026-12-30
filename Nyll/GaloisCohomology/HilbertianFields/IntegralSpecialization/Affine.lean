/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Affine changes of parameters over a coefficient ring

We substitute an affine grid in the parameters and a polynomial in the
last variable. Both the original ring and its fraction field will serve
as target rings.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

open Polynomial

variable {ι : Type} {R : Type*} [CommRing R]
variable {S : Type*} [CommRing S]

/-- A grid with origin `c`, spacing `t`, and index `n`. -/
def latticePoint (c : ι → R) (t : R) (n : ι → R) : ι → R :=
  fun i ↦ c i + t * n i

/-- The univariate polynomial at a parameter value. -/
def fibre (F : Polynomial (MvPolynomial ι R)) (v : ι → R) : Polynomial R :=
  F.map (MvPolynomial.eval v)

/-- Change parameters by the affine grid, allowing a change of coefficient ring. -/
def affineSubstitution (c : ι → R) (t : R) (φ : R →+* S) :
    MvPolynomial ι R →+* MvPolynomial ι S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
    fun i ↦ MvPolynomial.C (φ (c i)) + MvPolynomial.C (φ t) * MvPolynomial.X i

/-- Substitute a polynomial in the grid indices into the last variable. -/
def substitute (c : ι → R) (t : R) (φ : R →+* S) (g : MvPolynomial ι S) :
    Polynomial (MvPolynomial ι R) →+* MvPolynomial ι S :=
  eval₂RingHom (affineSubstitution c t φ) g

variable (c : ι → R) (t : R) (φ : R →+* S)

/-- Evaluation after the affine change of parameters. -/
theorem eval_comp_affineSubstitution (n : ι → R) :
    (MvPolynomial.eval (φ ∘ n)).comp (affineSubstitution c t φ) =
      φ.comp (MvPolynomial.eval (latticePoint c t n)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, affineSubstitution, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      MvPolynomial.eval_C, RingHom.comp_apply, MvPolynomial.eval_C]
  intro i
  rw [RingHom.comp_apply, affineSubstitution, MvPolynomial.eval₂Hom_X', map_add, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_C, MvPolynomial.eval_X, RingHom.comp_apply,
    MvPolynomial.eval_X, latticePoint, map_add, map_mul, Function.comp_apply]

/-- A substitution evaluated at a grid index agrees with the corresponding
evaluation of the specialized univariate polynomial. -/
theorem eval_substitute (g : MvPolynomial ι S) (F : Polynomial (MvPolynomial ι R))
    (n : ι → R) :
    MvPolynomial.eval (φ ∘ n) (substitute c t φ g F) =
      eval₂ φ (MvPolynomial.eval (φ ∘ n) g) (fibre F (latticePoint c t n)) := by
  rw [substitute, coe_eval₂RingHom, hom_eval₂, eval_comp_affineSubstitution, fibre, eval₂_map]

/-- Evaluation after substitution without changing the coefficient ring. -/
theorem eval_substitute_self (g : MvPolynomial ι R) (F : Polynomial (MvPolynomial ι R))
    (n : ι → R) :
    MvPolynomial.eval n (substitute c t (RingHom.id R) g F) =
      (fibre F (latticePoint c t n)).eval (MvPolynomial.eval n g) := by
  simpa only [RingHom.id_apply, Function.comp_def, eval₂_id] using
    eval_substitute c t (RingHom.id R) g F n

end HilbertianFields.IntegralSpecialization
