/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Ramification.EqFinrankLtTwoMulRamificationIndex
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic

/-! # The point above infinity in a quadratic extension -/

public section

noncomputable section

open AlgebraicCurve.RationalFunctionField

namespace AlgebraicCurve

/-- A quadratic extension obtained by taking a square root of a polynomial
of odd degree has exactly one place above infinity, and this place is rational. -/
theorem existsUnique_rationalPlace_over_infty_of_square_root_odd_degree
    {K F : Type*} [Field K] [Field F] [Algebra K F] [Algebra (RatFunc K) F]
    [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra.IsSeparable (RatFunc K) F] (hdeg : Module.finrank (RatFunc K) F = 2)
    (f : Polynomial K) (hf : f.natDegree % 2 = 1) (y : F)
    (hy : y ^ 2 = algebraMap (RatFunc K) F (algebraMap (Polynomial K) (RatFunc K) f)) :
    let _ : DecidableEq (RatFunc K) := Classical.decEq _
    ∃ w : Place K F, w.restrict (RatFunc K) = placeInfty K ∧ w.IsRational ∧
      w.ramificationIndex (RatFunc K) = 2 ∧
      ∀ w' : Place K F, w'.restrict (RatFunc K) = placeInfty K → w' = w := by
  intro hDec
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp only [Polynomial.natDegree_zero, Nat.zero_mod, zero_ne_one] at hf
  have hEven (w : Place K F) (hw : w.restrict (RatFunc K) = placeInfty K) :
      2 ≤ w.ramificationIndex (RatFunc K) := by
    have hp := w.ramificationIndex_pos (F := RatFunc K)
    by_contra! hl
    have he : w.ramificationIndex (RatFunc K) = 1 := by omega
    have hord := congrArg w.ord hy
    rw [← zpow_natCast, w.ord_zpow, w.ord_restrict, he, hw,
      ord_placeInfty_algebraMap hf0, Nat.cast_one, one_mul] at hord
    have hodd : (f.natDegree : ℤ) % 2 = 1 := by exact_mod_cast hf
    norm_num at hord
    omega
  obtain ⟨w, hw⟩ := Place.exists_restrict_eq (K := K) (M := F) (placeInfty K)
  have hle := Place.sum_ramificationIndex_mul_inertiaDeg_le_finrank (placeInfty K) {w} (by
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact hw)
  rw [Finset.sum_singleton, hdeg] at hle
  have he₀ : (2 : ℤ) ≤ w.ramificationIndex (RatFunc K) := by exact_mod_cast hEven w hw
  have hf₀ : (1 : ℤ) ≤ w.inertiaDeg (RatFunc K) := by
    exact_mod_cast w.inertiaDeg_pos_of_finiteDimensional (F := RatFunc K)
  have hfnonneg : (0 : ℤ) ≤ w.inertiaDeg (RatFunc K) := by omega
  have hfi := (mul_le_mul_of_nonneg_right he₀ hfnonneg).trans hle
  have hrf : w.inertiaDeg (RatFunc K) = 1 := by omega
  have he : w.ramificationIndex (RatFunc K) = 2 := by
    rw [hrf, Nat.cast_one, mul_one] at hle
    omega
  have hrat : w.IsRational := by
    apply w.isRational_iff_deg_eq_one.mpr
    rw [← w.deg_restrict_mul_inertiaDeg (F := RatFunc K), hw, deg_placeInfty, hrf, mul_one]
  refine ⟨w, hw, hrat, he, fun w' hw' => ?_⟩
  apply Place.eq_of_finrank_lt_two_mul_ramificationIndex (hw.trans hw'.symm)
    (m := 2) (by rw [hdeg]; decide) (hEven w' hw') (hEven w hw)

end AlgebraicCurve
