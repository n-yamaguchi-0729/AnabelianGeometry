/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Nat.Basic

/-! # Hyperbolic numerical types away from the once punctured elliptic curve -/

public section

namespace AnabelianGeometry.FiniteField

/-- The three cases of the mixed reconstruction theorem. -/
theorem hyperbolic_types_except_one_one {g r : ℕ}
    (h : 2 < 2 * g + r) (he : (g, r) ≠ (1, 1)) :
    3 ≤ r ∨ (g, r) = (1, 2) ∨ 2 ≤ g := by
  have hn : ¬(g = 1 ∧ r = 1) := fun a => he (Prod.ext a.1 a.2)
  rw [Prod.mk.injEq]
  omega

end AnabelianGeometry.FiniteField
