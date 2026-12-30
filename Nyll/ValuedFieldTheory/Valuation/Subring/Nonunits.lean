/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Nonunits of valuation subrings -/

public section

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- The inverse of an element outside the nonunits belongs to the valuation subring. -/
theorem inv_mem_of_not_mem_nonunits (A : ValuationSubring K) {x : K}
    (hx : x ∉ A.nonunits) : x⁻¹ ∈ A := by
  by_contra hinv
  exact hx (A.mem_nonunits_iff_or.mpr (Or.inr hinv))

/-- A valuation subring with a nonzero nonunit is proper. -/
theorem ne_top_of_mem_nonunits (A : ValuationSubring K) {x : K}
    (hx : x ∈ A.nonunits) (hx0 : x ≠ 0) : A ≠ ⊤ := by
  intro hA
  have hinv : x⁻¹ ∈ A := by
    rw [hA]
    exact mem_top _
  exact (A.mem_nonunits_iff_or.mp hx).elim hx0 (fun h ↦ h hinv)

/-- Multiplication by a ring element preserves membership in its ideal of nonunits. -/
theorem mul_mem_nonunits (A : ValuationSubring K) {x y : K}
    (hx : x ∈ A.nonunits) (hy : y ∈ A) : x * y ∈ A.nonunits := by
  let a : A := ⟨x, A.nonunits_le hx⟩
  let b : A := ⟨y, hy⟩
  have ha : a ∈ IsLocalRing.maximalIdeal A := A.coe_mem_nonunits_iff.mp hx
  change ((a * b : A) : K) ∈ A.nonunits
  exact A.coe_mem_nonunits_iff.mpr ((IsLocalRing.maximalIdeal A).mul_mem_right b ha)

end ValuationSubring
