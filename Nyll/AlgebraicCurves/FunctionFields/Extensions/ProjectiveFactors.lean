/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ProjectiveInterpolation
public import Mathlib.RingTheory.Algebraic.Basic

/-! # Nonconstant factors determined by projective product values -/

public section

namespace AlgebraicCurve

open Polynomial

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]

/-- Two products with scalar-proportional values at sufficiently
many scalar inputs have the same transcendental roots. No
pointwise invariance of the coefficients under an automorphism
is required. The factors are written with the variable last. -/
theorem factor_of_projective_values (s : Finset ι) (z w : ι → E)
    (t : Finset K) (ht : 2 * s.card < t.card)
    (h : ∀ c ∈ t, ∃ u : K, (∏ i ∈ s, (w i - algebraMap K E c)) =
      u • (∏ i ∈ s, (z i - algebraMap K E c)))
    {i : ι} (hi : i ∈ s) (hw : Transcendental K (w i)) : ∃ j ∈ s, w i = z j := by
  let P (a : ι → E) := ∏ j ∈ s, (X - C (a j))
  have hd (a : ι → E) : (P a).natDegree = s.card := by
    unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp only [natDegree_sub_C, natDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
  have he (a : ι → E) (x : E) : (P a).eval x =
      (-1) ^ s.card * ∏ i ∈ s, (a i - x) := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    rw [← Finset.prod_neg]
    exact Finset.prod_congr rfl fun j _ ↦ (neg_sub _ _).symm
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  have hp := projective_interpolation f (P := P z) (Q := P w) t
    (by rw [hd, hd, ← two_mul]; exact ht) (by
      intro c hc
      obtain ⟨u, hu⟩ := h c hc
      refine ⟨u, ?_⟩
      rw [he, he, hu, Algebra.smul_def, Algebra.smul_def, mul_left_comm])
  have hn : ((projectCoefficients f (P w)).map (algebraMap K E)).eval (w i) ≠ 0 := by
    intro hz
    apply hw
    refine ⟨projectCoefficients f (P w),
      (Polynomial.Monic.projectCoefficients hf (monic_prod_X_sub_C w s)).ne_zero, ?_⟩
    rwa [aeval_def, eval₂_eq_eval_map]
  have hz : (P w).eval (w i) = 0 := by
    rw [he, Finset.prod_eq_zero hi (by rw [sub_self]), mul_zero]
  have hr := congrArg (eval (w i)) hp
  rw [eval_mul, eval_mul, hz, zero_mul] at hr
  have hroot := (mul_eq_zero.mp hr).resolve_right hn
  simpa only [P, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
    using hroot

end AlgebraicCurve
