/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero

/-!
# Principal multiples of torsion divisor classes
-/

public section

namespace AlgebraicCurve.Pic0

/-- A natural multiple that kills the divisor class is the divisor of a nonzero function. -/
theorem exists_ord_eq_mul_of_nsmul_mk_eq_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Divisor.degZero (K := K) (F := F)) (n : ℕ) (h : n • Pic0.mk D = 0) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F, v.ord f = (n : ℤ) * (D : Divisor K F) v := by
  have hmul : Pic0.mk ((n : ℤ) • D) = 0 := by
    rw [← Pic0.zsmul_mk, natCast_zsmul]
    exact h
  obtain ⟨f, hf, hord⟩ := (Pic0.mk_eq_zero_iff _).mp hmul
  refine ⟨f, hf, fun v => ?_⟩
  have hv : v.ord f = ((n : ℤ) • (D : Divisor K F)) v := (hord v).symm
  simpa only [smul_apply, smul_eq_mul] using hv

/-- A representative of an `n`-torsion class has a principal `n`-fold multiple. -/
theorem torsion.exists_forall_ord_eq_mul
    {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}
    (x : Pic0.torsion K F n) (D : Divisor.degZero (K := K) (F := F))
    (hD : Pic0.mk D = (x : Pic0 K F)) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F, v.ord f = n * (D : Divisor K F) v := by
  apply exists_ord_eq_mul_of_nsmul_mk_eq_zero D n
  simpa only [hD, natCast_zsmul] using (Pic0.mem_torsion.mp x.property)

end AlgebraicCurve.Pic0
