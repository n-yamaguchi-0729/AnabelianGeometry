/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaAlternativeCoordinates
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCellFamilies
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelExceptionalFamily
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPlaceParameter

/-! # Constructibility of retained and unreserved cells -/

public section

namespace AlgebraicCurve.Constructible

open Divisor Divisor.ThetaCycle

universe u

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K} {k : ℕ}

/-- A fixed condition on the chosen labels can be used as a premise. -/
theorem Family.fixed_imp (b : Prop) {p : I → Prop} (h : Family x p) :
    Family x (fun i => b → p i) :=
  ((Family.const x (¬ b)).union h).congr fun _ => imp_iff_not_or.symm

namespace DivisorFamily

variable [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  {Q : I → Place K F} {t u : I → Fin (k + 2) → Place K F}

theorem cell_agreement (R P : Place K F) (hQ : PointFamily x Q)
    (ht : ∀ j, PointFamily x (fun i => t i j)) (hu : ∀ j, PointFamily x (fun i => u i j)) :
    Family x (fun i => CellAgreement P (Q i) (t i) (u i)) := by
  have he := ((ordered_divisor R ht).add (const x (Finsupp.single P 1))).sub (point R hQ)
  exact ((ordered_divisor R hu).sub he).principal R

/-- Exceptional coordinates are tested before being discarded. The test
depends on both distinguished points in the cell. -/
theorem retained (R P : Place K F) (hQ : PointFamily x Q)
    (ht : ∀ j, PointFamily x (fun i => t i j)) (hu : ∀ j, PointFamily x (fun i => u i j))
    (o : Fin (k + 1)) : Family x (fun i => Retained P (Q i) (t i) (u i) o) := by
  let D (i : I) := cellShift P (Q i) (t i 0) (u i 0)
  have hd : DivisorFamily x D :=
    (((const x (Finsupp.single P 1)).sub (point R hQ)).add (point R (ht 0))).sub
      (point R (hu 0))
  refine (hd.principal R).compl.inter (Family.inter ?_ ?_)
  · refine (placeParameter R).exceptionalCoordinate
      (p := fun i z => OnTheta (tupleDivisor z + D i)) (t := fun i => Fin.tail (t i))
      (fun j => ht j.succ) o ?_
    intro J B _ _ y v z hv hz
    exact ((ordered_divisor R (t := z) hz).add (hd.subst hv)).on_theta R
  · exact Family.all fun a : Fin (k + 1) =>
      ((ht a.succ).equal R (hu a.succ)).fixed_imp (a ≠ o)

end DivisorFamily

end AlgebraicCurve.Constructible
