/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CyclicRatioIdentity
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.LinearCombination

/-! # Cyclic products with an arbitrary third observation value -/

public section

open Filter

namespace AnabelianGeometry.FiniteField

variable {K L : Type*} [Field K] [Field L]

private theorem rescale_cyclic_third (x y : K) {m : K} (hm : m ≠ 0) :
    (-m * x) * m / (m - -m * y + -m * x) = -m * (x / (1 + y - x)) := by
  rw [← mul_div_assoc, ← mul_div_mul_right (-m * x) (1 + y - x) hm]
  congr 1
  ring

private theorem rescale_cyclic_relation {a b c n : L} (hn : n ≠ 0)
    (h : a * (n - c) = c * (n - b)) :
    a / -n * (1 + c / -n) = c / -n * (1 + b / -n) := by
  rw [← div_self (neg_ne_zero.mpr hn), ← add_div, ← add_div, div_mul_div_comm,
    div_mul_div_comm]
  exact congrArg (· / (-n * -n)) (by linear_combination -h)

variable [Infinite K]

/-- A single triple of distinct observations forces a semilinear coordinate
outside a finite set. The first two observations have coordinates zero and infinity. -/
theorem exists_fieldEquiv_of_scaled_cyclic_ratio (f : K ≃ L)
    {m : K} {n : L} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ᶠ a in cofinite, ∀ᶠ b in cofinite,
      let c := a * m / (m - b + a)
      f a * (n - f c) = f c * (n - f b)) :
    ∃ (σ : K ≃+* L) (c : L), c ≠ 0 ∧ ∀ᶠ x in cofinite, f x = σ x * c := by
  let A := Equiv.mulLeft₀ (-m) (neg_ne_zero.mpr hm)
  let B := Equiv.divRight₀ (-n) (neg_ne_zero.mpr hn)
  let g := A.trans (f.trans B)
  have ht := A.injective.tendsto_cofinite
  have hg : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite,
      let z := x / (1 + y - x)
      g x * (1 + g z) = g z * (1 + g y) := by
    filter_upwards [ht.eventually h] with x hx
    filter_upwards [ht.eventually hx] with y hy
    change f (-m * x) * (n - f ((-m * x) * m / (m - -m * y + -m * x))) =
      f ((-m * x) * m / (m - -m * y + -m * x)) * (n - f (-m * y)) at hy
    rw [rescale_cyclic_third x y hm] at hy
    exact rescale_cyclic_relation hn hy
  obtain ⟨σ, hs⟩ := exists_fieldEquiv_of_cofinite_cyclic_ratio g hg
  have hs₀ : σ (-m) ≠ 0 := (map_ne_zero σ).mpr (neg_ne_zero.mpr hm)
  refine ⟨σ, -n / σ (-m), div_ne_zero (neg_ne_zero.mpr hn) hs₀, ?_⟩
  filter_upwards [A.symm.injective.tendsto_cofinite.eventually hs] with a ha
  obtain ⟨x, rfl⟩ := A.surjective a
  rw [A.symm_apply_apply] at ha
  change f (-m * x) / -n = σ x at ha
  change f (-m * x) = σ (-m * x) * (-n / σ (-m))
  rw [(div_eq_iff (neg_ne_zero.mpr hn)).mp ha, map_mul, mul_comm (σ (-m)),
    mul_assoc, mul_div_cancel₀ _ hs₀]

end AnabelianGeometry.FiniteField
