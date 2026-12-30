/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Nat.Prime.Basic

/-! # The prime-power cyclic degree in the genus-zero reconstruction -/

@[expose] public section

namespace AnabelianGeometry.KummerTheory

/-- The exponent of ℓ in the cyclic cover used for Kummer reconstruction. -/
def cyclicKummerExponent (ell : ℕ) : ℕ := if ell = 2 then 2 else 1

/-- The cyclic cover degree is at least three, including for ℓ = 2. -/
theorem three_le_cyclicKummerDegree (ell : ℕ) (h : ell.Prime) :
    3 ≤ ell ^ cyclicKummerExponent ell := by
  by_cases h₂ : ell = 2
  · subst ell
    decide
  · have hthree : 3 ≤ ell := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h.two_le (Ne.symm h₂))
    simpa [cyclicKummerExponent, h₂] using hthree

end AnabelianGeometry.KummerTheory
