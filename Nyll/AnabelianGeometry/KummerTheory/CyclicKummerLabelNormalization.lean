module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.KummerTheory.PrimePowerClassRigidity

/-! # Normalizing the finite cusp coordinates at the root one -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.KummerTheory

variable {L : Type*} [Field L] {E : Finset L} (h : E ↪ L) (b : E) (hb : h b ≠ 0)

/-- Rescale the original injective target labels so that the chosen reference
label becomes one. -/
def normalizeCyclicCuspLabels : E ↪ L where
  toFun x := h x / h b
  inj' := by
    intro x y hxy
    exact h.injective (mul_right_cancel₀ hb ((div_eq_div_iff hb hb).mp hxy))

/-- The reference cusp is sent to one in the normalized labels. -/
theorem normalizeCyclicCuspLabels_reference : normalizeCyclicCuspLabels h b hb b = 1 :=
  div_self hb

/-- Rescaling by a root of unity preserves each base cusp coordinate. -/
theorem normalizeCyclicCuspLabels_pow (m : ℕ) (hm : h b ^ m = 1) (x : E) :
    normalizeCyclicCuspLabels h b hb x ^ m = h x ^ m := by
  change (h x / h b) ^ m = h x ^ m
  rw [div_pow, hm, div_one]

/-- A deck orbit of the reference cusp has the specified normalized powers. -/
theorem normalizeCyclicCuspLabels_of_deck_action (r : ℕ) (x : E)
    (hx : h x = x.val ^ r * h b) : normalizeCyclicCuspLabels h b hb x = x.val ^ r := by
  change h x / h b = x.val ^ r
  rw [hx, mul_div_cancel_right₀ _ hb]

/-- All original affine complement units are unchanged by dividing both
labels by the same nonzero reference label. -/
theorem normalizeCyclicCuspLabels_affineComplementUnit_eq
    (x z : E) (hz : h z ≠ 0) (hxz : h x ≠ h z)
    (hzn : normalizeCyclicCuspLabels h b hb z ≠ 0)
    (hxzn : normalizeCyclicCuspLabels h b hb x ≠ normalizeCyclicCuspLabels h b hb z) :
    affineComplementUnit (normalizeCyclicCuspLabels h b hb x)
      (normalizeCyclicCuspLabels h b hb z) hzn hxzn = affineComplementUnit (h x) (h z) hz hxz := by
  apply Units.ext
  change 1 - (h x / h b) / (h z / h b) = 1 - h x / h z
  rw [div_div_div_cancel_right₀ hb]

end AnabelianGeometry.KummerTheory
