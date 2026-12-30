/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMovingDimension

/-! # Degree conditions for moving divisors -/

public section

universe u

namespace AlgebraicCurve.Constructible.DivisorFamily

open Divisor

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  {D : I → Divisor K F}

/-- A single fixed translate puts the entire family in the nonspecial range. -/
theorem degree_eq (R : Place K F) (h : DivisorFamily x D) (n : ℤ) :
    Family x (fun i => degree (D i) = n) := by
  obtain ⟨m, hm⟩ := h.bound
  let T : Divisor K F := Finsupp.single R (2 * (genusFF K F : ℤ) + m)
  have ht : T.degree = 2 * (genusFF K F : ℤ) + m := by
    unfold T
    rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  refine ((h.add (const x T)).ell_eq R (n + T.degree + 1 - genusFF K F).toNat).congr ?_
  intro i
  obtain ⟨U, hu, hd⟩ := hm i
  have hp : 0 ≤ D i + U := by
    have hh : D i + -D i ≤ D i + U := add_le_add le_rfl ((abs_le'.mp hu).2)
    rwa [add_neg_cancel] at hh
  have hn := degree_nonneg_of_nonneg hp
  rw [map_add] at hn
  have he := ell_of_canonical_formula hw (D i + T) (by rw [map_add]; omega)
  rw [map_add] at he
  change ell (D i + T) = _ ↔ degree (D i) = n
  omega

end AlgebraicCurve.Constructible.DivisorFamily
