/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # An affine translation from one projectivity and scalings -/

@[expose] public section

namespace AnabelianGeometry.FiniteField.Pencil

open Filter

variable {K : Type*} [Field K]

/-- A projectivity interchanging infinity with one and zero with u. -/
noncomputable def switch (u x : K) := (x - u) / (x - 1)

/-- The linear coefficient after three switches. -/
noncomputable def slope (u t : K) := ((u + 1 - t) * t - u) / (t * (1 - u))

/-- The translation coefficient after three switches. -/
noncomputable def shift (u t : K) := u * (1 - (u + 1 - t) * t) / (t * (1 - u))

private theorem switch_div_switch {u t y : K} (hu : u ≠ 1) (ht : t ≠ 1)
    (ht' : t ≠ u) (hy : y ≠ 1) (hy' : y ≠ t) :
    switch u (switch u y / switch u t) = ((u + 1 - t) * y - u) / (y - t) := by
  have ht₁ := sub_ne_zero.mpr ht
  have hy₁ := sub_ne_zero.mpr hy
  have ht₀ : switch u t ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht') (sub_ne_zero.mpr ht)
  have hk : switch u y - switch u t ≠ 0 := by
    have h : switch u y - switch u t = (u - 1) * (y - t) / ((y - 1) * (t - 1)) := by
      unfold switch
      field_simp
      ring
    rw [h]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hy'))
      (mul_ne_zero (sub_ne_zero.mpr hy) (sub_ne_zero.mpr ht))
  have he : switch u (switch u y / switch u t) =
      (switch u y - u * switch u t) / (switch u y - switch u t) := by
    change (switch u y / switch u t - u) / (switch u y / switch u t - 1) = _
    rw [div_sub_one ht₀, div_sub' ht₀, div_div_div_cancel_right₀ ht₀, mul_comm (switch u t) u]
  rw [he, div_eq_div_iff hk (sub_ne_zero.mpr hy')]
  unfold switch
  field_simp
  ring

/-- For all but finitely many inputs, a word in the switch and
scalings is affine. Its formula also works in characteristic two. -/
theorem eventually_switch_affine {u t : K} (hu : u ≠ 1) (ht : t ≠ 1) (ht' : t ≠ u)
    (ht₀ : t ≠ 0) :
    ∀ᶠ x in cofinite, switch u (switch u (t * switch u x) / switch u t) =
      shift u t + slope u t * x := by
  filter_upwards [eventually_cofinite_ne (1 : K),
    eventually_cofinite_ne ((t * u - 1) / (t - 1))] with x hx hx'
  have hy : t * switch u x ≠ 1 := by
    intro h
    apply hx'
    rw [switch, ← mul_div_assoc, div_eq_iff (sub_ne_zero.mpr hx), one_mul] at h
    rw [eq_div_iff (sub_ne_zero.mpr ht)]
    calc
      _ = t * (x - u) - x + t * u := by ring
      _ = _ := by rw [h]; ring
  have hy' : t * switch u x ≠ t := by
    intro h
    have h' := mul_left_cancel₀ ht₀ (h.trans (mul_one t).symm)
    rw [switch, div_eq_iff (sub_ne_zero.mpr hx), one_mul] at h'
    exact hu (sub_right_inj.mp h')
  rw [switch_div_switch hu ht ht' hy hy', div_eq_iff (sub_ne_zero.mpr hy')]
  unfold switch shift slope
  have hn := sub_ne_zero.mpr (Ne.symm hu)
  have hx₁ := sub_ne_zero.mpr hx
  field_simp
  ring

end AnabelianGeometry.FiniteField.Pencil
