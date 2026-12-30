module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-!
# Semilinear Value
-/

public section

noncomputable section

open IsLocalRing

namespace AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem HasValue.semilinear_smul {v : Place K F} {f : F} {a : K} (g : SemilinearAut K F)
    (h : v.HasValue f a) : (g • v).HasValue (g • f) (SemilinearAut.baseAut g a) := by
  rw [hasValue_iff_mem_and_eq_or_ord_sub_pos] at h ⊢
  rw [← SemilinearAut.smul_algebraMap, ← smul_sub, SemilinearAut.ord_smul]
  refine ⟨?_, h.2.imp (congrArg (fun u : F => g • u)) id⟩
  rw [SemilinearAut.smul_toValuationSubring]
  exact ValuationSubring.smul_mem_pointwise_smul g f v.toValuationSubring h.1

end AlgebraicCurve.Place

end
