/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import StacksFrontier.RingTheory.Kaehler.KerCotangentToTensor

/-!
# The derivative criterion for a monogenic etale algebra

For an adjoined-root algebra, formal unramifiedness forces the derivative of
the defining polynomial at the distinguished root to be a unit.
By the conormal sequence (Stacks 00RU), the differential of some multiple
of the defining equation maps to the class of dX. Reading the coefficient
of dX gives an inverse to the derivative value.
-/

@[expose] public section

namespace EtaleFundamentalGroups.Kummer

open Polynomial TensorProduct KaehlerDifferential

universe u

/--
If `AdjoinRoot f` is formally unramified over its coefficient ring, then the
derivative of `f` at the distinguished root is a unit.

No monicity hypothesis is needed for this direction.
-/
theorem isUnit_aeval_derivative_of_formallyUnramified
    {R : Type u} [CommRing R] (f : R[X])
    [Algebra.FormallyUnramified R (AdjoinRoot f)] :
    IsUnit (aeval (AdjoinRoot.root f) f.derivative) := by
  let B := AdjoinRoot f
  let : Algebra R[X] B := (AdjoinRoot.mk f).toAlgebra
  have : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsurj : Function.Surjective (algebraMap R[X] B) := AdjoinRoot.mk_surjective
  have hexact := Stacks.KaehlerDifferential.Conormal.conormalSequence_exact R R[X] B hsurj
  obtain ⟨c, hc⟩ := (hexact (1 ⊗ₜ[R[X]] D R R[X] X)).mp (Subsingleton.elim _ _)
  obtain ⟨p, rfl⟩ := Ideal.toCotangent_surjective _ c
  rw [Stacks.KaehlerDifferential.Conormal.kerCotangentToTensor_class] at hc
  have hp : AdjoinRoot.mk f (p : R[X]) = 0 := p.property
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_eq_zero.mp hp
  let coeff : B ⊗[R[X]] Ω[R[X]⁄R] ≃ₗ[B] B :=
    (AlgebraTensorModule.congr (LinearEquiv.refl B B) (polynomialEquiv R)).trans
      (AlgebraTensorModule.rid R[X] B B)
  have hinv := congrArg coeff hc
  simp only [coeff, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, polynomialEquiv_D, AlgebraTensorModule.rid_tmul,
    Algebra.smul_def, mul_one, derivative_X, map_one] at hinv
  change AdjoinRoot.mk f (derivative (p : R[X])) = 1 at hinv
  rw [hg, derivative_mul, map_add, map_mul, map_mul, AdjoinRoot.mk_self,
    zero_mul, add_zero] at hinv
  rw [AdjoinRoot.aeval_eq]
  exact isUnit_of_dvd_one ⟨AdjoinRoot.mk f g, hinv.symm⟩

end EtaleFundamentalGroups.Kummer
