/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalFamily
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAuxiliarySource

/-! # Constructible tests on the rows of the cyclic theta fiber -/

public section

namespace AlgebraicCurve.Constructible.DivisorFamily

open Divisor Divisor.ThetaCycle

universe u

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
  {D : I → Divisor K F} {k n : ℕ}

theorem multiple (h : DivisorFamily x D) (m : ℕ) :
    DivisorFamily x (fun i => m • D i) := by
  induction m with
  | zero =>
    simp only [zero_smul]
    exact const x 0
  | succ m ih =>
    simp only [succ_nsmul]
    exact ih.add h

theorem finite_sum {S : Type*} [Fintype S] {E : I → S → Divisor K F}
    (h : ∀ s, DivisorFamily x (fun i => E i s)) :
    DivisorFamily x (fun i => ∑ s, E i s) := by
  classical
  generalize (Finset.univ : Finset S) = t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const x 0
  | insert s t hs ih =>
    simp only [Finset.sum_insert hs]
    exact (h s).add ih

variable [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]

theorem on_theta (R : Place K F) (hd : DivisorFamily x D) :
    Family x (fun i => OnTheta (D i)) :=
  (hd.degree_eq R ((genusFF K F : ℤ) - 1)).inter (hd.ell_lower R 1)

theorem reduced_star (R : Place K F) (hd : DivisorFamily x D) :
    Family x (fun i => ReducedStar (D i)) := by
  refine (hd.theta_star R).inter ?_
  apply Family.forall_point R
  intro J B _ _ y v P hv hp
  exact ((hd.subst hv).sub ((point R hp).multiple 2)).ell_eq R 0

theorem good_tuple (R : Place K F) {t : I → Fin (k + 1) → Place K F}
    (ht : ∀ j, PointFamily x (fun i => t i j)) :
    Family x (fun i => GoodTuple (t i)) := by
  refine ((ordered_divisor R ht).ell_eq R 1).inter ?_
  unfold Function.Injective
  refine Family.all fun j => Family.all fun l => ?_
  exact (((ht j).equal R (ht l)).compl.union (Family.const x (j = l))).congr
    fun _ => imp_iff_not_or.symm

theorem auxiliary_sum (R : Place K F) {Z : I → Cells n → Place K F}
    (hz : ∀ j, PointFamily x (fun i => Z i j)) (j : Fin 3) :
    DivisorFamily x (fun i => auxiliarySum (Z i) j) := by
  unfold auxiliarySum
  apply finite_sum
  intro a
  apply finite_sum
  intro b
  exact point R (hz (a, j, b))

end AlgebraicCurve.Constructible.DivisorFamily
