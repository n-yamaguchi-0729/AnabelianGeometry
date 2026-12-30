/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Power.Translates

/-! # A uniform gonality bound for power classes of ratios -/

public section

universe u

open IntermediateField Module

namespace Nyll.NeukirchUchida.Gonality

variable {k : Type u} {ι R : Type*} [Fintype ι] [Field k] [Field R] [Algebra k R]

/-- A common denominator can be absorbed by changing the rational
parameter. Only the exponent must be invertible in the coefficient field. -/
theorem power_ratios (n : ℕ) (hn : 1 < n) (hc : (n : k) ≠ 0)
    {z s : R} (hz : Transcendental k z) [FiniteDimensional k⟮z⟯ R]
    (hs : Transcendental k s) {a : ι → k} (ha : Function.Injective a)
    {b : k} (hb : ∀ i, a i ≠ b)
    (h : ∀ i, ∃ c : k, c ≠ 0 ∧ ∃ y : R,
      y ^ n = algebraMap k R c / ((s - algebraMap k R (a i)) / (s - algebraMap k R b))) :
    Fintype.card ι ≤ 3 * n * finrank k⟮z⟯ R := by
  have ht : Transcendental k (s - algebraMap k R b)⁻¹ := by
    intro he
    apply hs
    simpa only [sub_add_cancel] using
      (IsAlgebraic.inv_iff.mp he).add (isAlgebraic_algebraMap b)
  have h₀ : s - algebraMap k R b ≠ 0 := fun e ↦
    hs ((sub_eq_zero.mp e).symm ▸ isAlgebraic_algebraMap _)
  let u (i : ι) := (a i - b)⁻¹
  have hu : Function.Injective u := fun _ _ he ↦ ha (sub_left_inj.mp (inv_injective he))
  apply power_translates n hn hc hz ht hu
  intro i
  obtain ⟨c, hc, y, hy⟩ := h i
  refine ⟨(b - a i) / c, div_ne_zero (sub_ne_zero.mpr (hb i).symm) hc, y⁻¹, ?_⟩
  have h₁ := (map_ne_zero (algebraMap k R)).mpr hc
  have h₂ := sub_ne_zero.mpr ((algebraMap k R).injective.ne (hb i))
  unfold u
  rw [inv_pow, hy, inv_div, map_div₀, map_sub, map_inv₀, map_sub]
  field_simp
  ring

end Nyll.NeukirchUchida.Gonality
