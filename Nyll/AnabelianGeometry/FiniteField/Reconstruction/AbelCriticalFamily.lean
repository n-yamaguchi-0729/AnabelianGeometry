/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalFiber
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMovingCritical

/-! # Constructible coordinates of critical fibres -/

public section

universe u

namespace AlgebraicCurve.Constructible.DivisorFamily

open Divisor Divisor.CriticalTuple Divisor.ThetaCycle

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  {D E : I → Divisor K F} {P Q : I → Place K F} {m : ℕ}

theorem critical_data (R : Place K F) (W : Divisor K F)
    (hd : DivisorFamily x D) (he : DivisorFamily x E) (hp : PointFamily x P)
    (hq : PointFamily x Q) : Family x (fun i => CriticalData W (D i) (E i) (P i) (Q i)) := by
  have h₁ := (hd.add (point R hp)).add (point R hq)
  have h₂ := (he.add (point R hp)).sub (point R hq)
  have hv := (h₁.pencil R).inter ((h₂.outside_theta R).inter (h₁.critical R W h₂ hp hq))
  exact (hd.nonneg R).inter ((he.nonneg R).inter ((hd.theta_star R).inter
    ((he.theta_star R).inter ((hp.equal R hq).compl.inter hv))))

theorem ordered_divisor (R : Place K F) {t : I → Fin m → Place K F}
    (ht : ∀ j, PointFamily x (fun i => t i j)) :
    DivisorFamily x (fun i => tupleDivisor (t i)) := by
  classical
  unfold tupleDivisor
  generalize (Finset.univ : Finset (Fin m)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const x 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (point R (ht j)).add ih

variable {t : I → Fin (m + m + 1) → Place K F}

theorem first_tuple (R : Place K F) (ht : ∀ j, PointFamily x (fun i => t i j)) :
    DivisorFamily x (fun i => first (t i)) :=
  ordered_divisor R (t := fun i => left (t i)) fun j => ht (Fin.castAdd m j).castSucc

theorem second_tuple (R : Place K F) (ht : ∀ j, PointFamily x (fun i => t i j)) :
    DivisorFamily x (fun i => second (t i)) :=
  ordered_divisor R (t := fun i => right (t i)) fun j => ht (Fin.natAdd m j).castSucc

theorem same_classes (R : Place K F)
    {D' E' : I → Divisor K F} {P' Q' : I → Place K F} (hd : DivisorFamily x D)
    (he : DivisorFamily x E) (hp : PointFamily x P) (hq : PointFamily x Q)
    (hd' : DivisorFamily x D') (he' : DivisorFamily x E') (hp' : PointFamily x P')
    (hq' : PointFamily x Q') :
    Family x (fun i => SameClasses (D i) (E i) (P i) (Q i) (D' i) (E' i) (P' i) (Q' i)) := by
  have h₁ := (hd.add (point R hp)).add (point R hq)
  have h₂ := (he.add (point R hp)).sub (point R hq)
  have h₁' := (hd'.add (point R hp')).add (point R hq')
  have h₂' := (he'.add (point R hp')).sub (point R hq')
  exact ((h₁.sub h₁').principal R).inter ((h₂.sub h₂').principal R)

end AlgebraicCurve.Constructible.DivisorFamily
