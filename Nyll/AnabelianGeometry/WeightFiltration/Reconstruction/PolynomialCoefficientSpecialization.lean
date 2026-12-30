/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # The equations of marked isomorphisms under coefficient specialization -/

@[expose] public section

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace AnabelianGeometry.WeightFiltration

variable {R S D A V : Type*} [CommRing R] [CommRing S] [CommRing D] [CommRing A]
  [Algebra R D] [Algebra R A] [Algebra S A]

/-- Evaluate a polynomial in the marked-isomorphism parameters with coefficients
in a curve algebra, using the test algebra for the parameter scalars. -/
def markedParameterEvaluation (g : D →ₐ[R] A) (x : V → S) : MvPolynomial V D →+* A :=
  eval₂Hom g.toRingHom (algebraMap S A ∘ x)

@[simp] theorem markedParameterEvaluation_C (g : D →ₐ[R] A) (x : V → S) (a : D) :
    markedParameterEvaluation g x (C a) = g a :=
  eval₂Hom_C _ _ _

@[simp] theorem markedParameterEvaluation_X (g : D →ₐ[R] A) (x : V → S) (v : V) :
    markedParameterEvaluation g x (X v) = algebraMap S A (x v) :=
  eval₂Hom_X' _ _ _

variable [Algebra R S] [IsScalarTower R S A]

theorem markedParameterEvaluation_map (g : D →ₐ[R] A) (x : V → S)
    (p : MvPolynomial V R) :
    markedParameterEvaluation g x (MvPolynomial.map (algebraMap R D) p) =
      algebraMap S A (aeval x p) := by
  have hcoeff : g.toRingHom.comp (algebraMap R D) = (algebraMap S A).comp (algebraMap R S) := by
    apply RingHom.ext
    intro r
    exact (g.commutes r).trans (IsScalarTower.algebraMap_apply R S A r)
  have heval : eval₂Hom ((algebraMap S A).comp (algebraMap R S)) (algebraMap S A ∘ x) =
      (algebraMap S A).comp (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [eval₂Hom_C, RingHom.comp_apply]
      change (algebraMap S A) ((algebraMap R S) r) = (algebraMap S A) (aeval x (C r))
      rw [aeval_C]
    · intro v
      simp only [eval₂Hom_X', Function.comp_apply, RingHom.comp_apply]
      change (algebraMap S A) (x v) = (algebraMap S A) (aeval x (X v))
      rw [aeval_X]
  rw [markedParameterEvaluation, eval₂Hom_map_hom, hcoeff]
  exact DFunLike.congr_fun heval p

/-- After passing to a coefficient algebra where this bounded family is
linearly independent, the scalar equations detect exactly the vanishing
of the original polynomial identity in the curve algebra. -/
theorem markedParameterEvaluation_eq_zero_iff {E : Type*} [Fintype E]
    (g : D →ₐ[R] A) (x : V → S) (b : E → D) (polys : E → MvPolynomial V R)
    (w : MvPolynomial V D)
    (hw : w = ∑ i, C (b i) * MvPolynomial.map (algebraMap R D) (polys i))
    (hlinear : LinearIndependent S (g ∘ b)) :
    markedParameterEvaluation g x w = 0 ↔ ∀ i, aeval x (polys i) = 0 := by
  have hsum : markedParameterEvaluation g x w = ∑ i, aeval x (polys i) • g (b i) := by
    rw [hw, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, markedParameterEvaluation_C, markedParameterEvaluation_map,
      Algebra.smul_def, mul_comm]
  rw [hsum]
  constructor
  · intro h
    exact Fintype.linearIndependent_iff.mp hlinear (fun i => aeval x (polys i)) h
  · intro h
    simp only [h, zero_smul, Finset.sum_const_zero]

/-- Specializing an algebra-valued presentation polynomial substitutes the
actual generator images into the same presentation over the test algebra. -/
theorem markedParameterEvaluation_substitution {I : Type*}
    (g : D →ₐ[R] A) (x : V → S) (y : I → MvPolynomial V D) (r : MvPolynomial I R) :
    markedParameterEvaluation g x (eval₂Hom (C.comp (algebraMap R D)) y r) =
      aeval (fun i => markedParameterEvaluation g x (y i))
        (MvPolynomial.map (algebraMap R S) r) := by
  have h : (markedParameterEvaluation g x).comp (eval₂Hom (C.comp (algebraMap R D)) y) =
      (aeval (fun i => markedParameterEvaluation g x (y i))).toRingHom.comp
        (MvPolynomial.map (algebraMap R S)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, eval₂Hom_C, markedParameterEvaluation_C, map_C]
      change g (algebraMap R D a) =
        aeval (fun i => markedParameterEvaluation g x (y i)) (C (algebraMap R S a))
      rw [aeval_C]
      exact (g.commutes a).trans (IsScalarTower.algebraMap_apply R S A a)
    · intro i
      simp only [RingHom.comp_apply, eval₂Hom_X', map_X]
      change markedParameterEvaluation g x (y i) =
        aeval (fun j => markedParameterEvaluation g x (y j)) (X i)
      rw [aeval_X]
  exact DFunLike.congr_fun h r

end AnabelianGeometry.WeightFiltration
