/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CofiniteCyclicPencil

/-! # The normalized cyclic ratio identity on a single projective line -/

public section

open Filter

namespace AnabelianGeometry.FiniteField

variable {K L : Type*} [Field K] [Infinite K] [Field L]

omit [Infinite K] in
private theorem cyclic_ratio_parameter (x : K) {v : K} (hv : v ≠ 0) :
    x / (1 + (v⁻¹ - 1) - x) = x * v / (1 - x * v) := by
  rw [add_sub_cancel, ← mul_div_mul_right x (v⁻¹ - x) hv, sub_mul, inv_mul_cancel₀ hv]

omit [Infinite K] in
private theorem cyclic_ratio_division (x y z : L) (hy : 1 + y ≠ 0)
    (h : x * (1 + z) = z * (1 + y)) : x * (1 + y)⁻¹ = z / (1 + z) := by
  have hz : 1 + z ≠ 0 := by
    intro e
    rw [e, mul_zero] at h
    have he : z = 0 := (mul_eq_zero.mp h.symm).resolve_right hy
    exact one_ne_zero (by rw [he, add_zero] at e; exact e)
  rw [← div_eq_mul_inv]
  exact (div_eq_div_iff hy hz).mpr h

/-- Suppose a pencil coordinate bijection respects the cyclic relation
x(1+z) = z(1+y) at the third coordinate z = x/(1+y−x), for all but finitely
many x and then all but finitely many y. It is a field isomorphism away from
finitely many values. No assumption on the characteristic is needed. -/
theorem exists_fieldEquiv_of_cofinite_cyclic_ratio (f : K ≃ L)
    (h : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite,
      let z := x / (1 + y - x)
      f x * (1 + f z) = f z * (1 + f y)) :
    ∃ σ : K ≃+* L, ∀ᶠ x in cofinite, f x = σ x := by
  let g := fun v : K => (1 + f (v⁻¹ - 1))⁻¹
  let k := fun t : K => f (t / (1 - t)) / (1 + f (t / (1 - t)))
  have hi : Function.Injective (fun v : K => v⁻¹ - 1) :=
    fun _ _ e => inv_injective (sub_left_inj.mp e)
  have hj : Function.Injective (fun v : K => 1 + f (v⁻¹ - 1)) :=
    fun _ _ e => hi (f.injective (add_left_cancel e))
  have hn : ∀ᶠ v in cofinite, 1 + f (v⁻¹ - 1) ≠ 0 :=
    hj.tendsto_cofinite.eventually (eventually_cofinite_ne (0 : L))
  refine exists_fieldEquiv_of_cofinite_cycle f g k ?_ ?_ ?_
  · filter_upwards [hn] with v hv
    exact inv_ne_zero hv
  · apply Eventually.of_forall
    intro x
    unfold g
    rw [inv_inv, add_sub_cancel_left]
  · filter_upwards [h] with x hx
    filter_upwards [hi.tendsto_cofinite.eventually hx, hn, eventually_cofinite_ne (0 : K)]
      with v hv hn' hv'
    apply cyclic_ratio_division _ _ _ hn'
    change f x * (1 + f (x / (1 + (v⁻¹ - 1) - x))) =
      f (x / (1 + (v⁻¹ - 1) - x)) * (1 + f (v⁻¹ - 1)) at hv
    rw [cyclic_ratio_parameter x hv'] at hv
    exact hv

end AnabelianGeometry.FiniteField
