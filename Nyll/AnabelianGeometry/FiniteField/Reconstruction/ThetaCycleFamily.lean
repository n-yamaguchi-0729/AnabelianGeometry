/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCellFamilies

/-! # Constructibility of the cyclic conormal determinant test -/

public section

namespace AlgebraicCurve.Constructible.DivisorFamily

open Divisor LSpace

universe u

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]

/-- The three sections may be quantified together as one vector in a finite
dimensional space. Each term of the determinant is a product of three values. -/
theorem critical_cycle (R : Place K F) (W : Divisor K F)
    {D : I → Fin 3 → Divisor K F} {P : I → Fin 3 → Place K F}
    (hd : ∀ j, DivisorFamily x (fun i => D i j))
    (hp : ∀ j, PointFamily x (fun i => P i j)) :
    Family x (fun i => IsCriticalCycle W (D i) (P i)) := by
  have : Module.Finite K (LSpace W) := finite_sections R W
  unfold IsCriticalCycle
  apply Family.exists_vector
  intro J B _ _ y v a hv ha
  have h (j : Fin 3) : LinearFamily y (fun i => a i j) :=
    ha.map (LinearMap.proj j)
  have he (j l : Fin 3) : Scalar y (fun i => evalAtPoint W (P (v i) j) (a i l)) :=
    (h l).evalAtPoint ((hp j).subst hv)
  refine (Family.all (fun j => ((hd j).subst hv).gauss_section R (h j))).inter ?_
  simp only [cyclicConormal_det]
  exact ((((he 0 0).mul (he 1 1)).mul (he 2 2)).sub
    (((he 1 0).mul (he 2 1)).mul (he 0 2))).zero

end AlgebraicCurve.Constructible.DivisorFamily
