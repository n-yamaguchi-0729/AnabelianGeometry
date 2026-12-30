/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Algebraic elements over an algebraically closed field
-/

@[expose] public section

namespace AlgebraicCurve

open scoped IntermediateField

/-- An element algebraic over an algebraically closed base field is in its image. -/
theorem mem_range_algebraMap_of_isAlgebraic {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed K] {x : L} (hx : IsAlgebraic K x) :
    x ∈ (algebraMap K L).range := by
  have : Algebra.IsAlgebraic K K⟮x⟯ := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have hbase : K⟮x⟯ = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  exact IntermediateField.mem_bot.mp (hbase ▸ IntermediateField.mem_adjoin_simple_self K x)

end AlgebraicCurve
