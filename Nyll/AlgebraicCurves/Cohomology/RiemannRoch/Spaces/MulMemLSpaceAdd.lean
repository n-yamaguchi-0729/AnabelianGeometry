/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

/-! Multiplication adds the divisor bounds of Riemann--Roch spaces. -/

@[expose] public section

namespace AlgebraicCurve

theorem mul_mem_lSpace_add {K : Type*} {F : Type*} [Field K] [Field F]
  [Algebra K F] {D E : Divisor K F} {f g : F}
    (hf : f ∈ LSpace D) (hg : g ∈ LSpace E) :
    f * g ∈ LSpace (D + E) := by
  refine mem_lSpace_iff.mpr fun v => ?_
  rw [map_mul, add_apply, WithZero.exp_add]
  exact mul_le_mul' (mem_lSpace_iff.mp hf v) (mem_lSpace_iff.mp hg v)

end AlgebraicCurve
