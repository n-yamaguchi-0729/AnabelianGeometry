/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensFinsetSubsetEllSubSumSingleEqZero

/-! Vanishing for divisors of degree genus minus one. -/

public section

namespace AlgebraicCurve.RROpens

universe u v w

theorem exists_degree_eq_sub_one_and_ell_eq_zero
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    [IsCurveOver K F] [Nonempty (Place K F)] (Kc : Divisor K F) (g : ℕ)
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g) :
    ∃ D : Divisor K F, Divisor.degree D = (g : ℤ) - 1 ∧ ell D = 0 := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Place K F))
  have : Infinite (Place K F) := IsCurveOver.infinite_places P
  let E : Divisor K F := Finsupp.single P (2 * (g : ℤ))
  have degree : E.degree = 2 * (g : ℤ) := by
    unfold E
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  have dim := ell_of_canonical_formula hRR E (by omega)
  obtain ⟨T, _, card, zero⟩ := exists_finset_subset_ell_sub_sum_single_eq_zero
    Kc g hRR E Set.univ Set.infinite_univ
  refine ⟨_, ?_, zero⟩
  rw [map_sub, degree_points T (fun v _ => IsCurveOver.deg_eq_one_of_isAlgClosed v), card]
  omega

end AlgebraicCurve.RROpens
