/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMovingDegree
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaFiber

/-! # Constructibility of the theta and Gauss conditions -/

public section

universe u

namespace AlgebraicCurve.Constructible.DivisorFamily

open Divisor

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  {D E : I → Divisor K F}

theorem canonical (R : Place K F) (h : DivisorFamily x D) :
    Family x (fun i => IsCanonicalClass (D i)) :=
  (h.degree_eq R (2 * (genusFF K F : ℤ) - 2)).inter (h.ell_eq R (genusFF K F))

theorem theta_star (R : Place K F) (h : DivisorFamily x D) :
    Family x (fun i => IsThetaStar (D i)) :=
  (h.degree_eq R ((genusFF K F : ℤ) - 1)).inter (h.ell_eq R 1)

theorem outside_theta (R : Place K F) (h : DivisorFamily x D) :
    Family x (fun i => OutsideTheta (D i)) :=
  (h.degree_eq R ((genusFF K F : ℤ) - 1)).inter (h.ell_eq R 0)

theorem gauss_incidence (R : Place K F) (h : DivisorFamily x D) (he : DivisorFamily x E) :
    Family x (fun i => GaussIncidence (D i) (E i)) :=
  (h.theta_star R).inter ((h.nonneg R).inter ((he.canonical R).inter (h.le R he)))

theorem pencil (R : Place K F) (h : DivisorFamily x D) :
    Family x (fun i => IsBasePointFreePencil (D i)) := by
  change Family x (fun i => ell (D i) = 2 ∧ ∀ P, ell (D i - Finsupp.single P 1) = 1)
  refine (h.ell_eq R 2).inter ?_
  apply Family.forall_point R
  intro J B _ _ y v P hv hp
  exact ((h.subst hv).sub (point R hp)).ell_eq R 1

theorem theta_fiber (R : Place K F) (h : DivisorFamily x D) (he : DivisorFamily x E)
    {P Q : I → Place K F} (hp : PointFamily x P) (hq : PointFamily x Q) :
    Family x (fun i => (P i, Q i) ∈ thetaFiber (D i) (E i)) :=
  (((h.sub (point R hp)).sub (point R hq)).ell_lower R 1).inter
    (((he.sub (point R hp)).add (point R hq)).ell_lower R 1)

end AlgebraicCurve.Constructible.DivisorFamily
