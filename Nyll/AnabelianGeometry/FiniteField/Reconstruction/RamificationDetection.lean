/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Detecting ramification from sets of points on Jacobians

The fiber calculation and the two affine coordinates of a canonical pencil
in the finite-field argument of *Detecting ramification from sets of points
on Jacobians*.
-/

public section

namespace AnabelianGeometry.FiniteField

open Filter

/-- If the length exceeds the support size by one, the excess is concentrated
at the unique double point. Subtracting the unweighted sum recovers its label. -/
theorem existsUnique_doublePoint_of_length {ι M : Type*} [AddCommGroup M]
    (s : Finset ι) (m : ι → ℕ) (z : ι → M)
    (hpos : ∀ i ∈ s, 0 < m i) (hlen : ∑ i ∈ s, m i = s.card + 1) :
    ∃! i, i ∈ s ∧ m i = 2 ∧
      (∑ j ∈ s, m j • z j) - ∑ j ∈ s, z j = z i := by
  classical
  have excess : ∑ i ∈ s, (m i - 1) = 1 := by
    rw [Finset.sum_tsub_distrib s (f := m) (g := fun _ => 1) hpos, hlen]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, Nat.add_sub_cancel_left]
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := s)
      (f := fun j => m j - 1) (by
        rw [excess]
        exact one_ne_zero)
  have er : ∑ j ∈ s.erase i, (m j - 1) = 0 := by
    rw [← Finset.add_sum_erase _ _ hi] at excess
    omega
  have other (j : ι) (hj : j ∈ s) (hne : j ≠ i) : m j = 1 := by
    have hle := Finset.single_le_sum (f := fun k => m k - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hj⟩)
    rw [er] at hle
    have := hpos j hj
    omega
  have two : m i = 2 := by
    rw [← Finset.add_sum_erase _ _ hi, er] at excess
    omega
  refine ⟨i, ⟨hi, two, ?_⟩, fun j hj => ?_⟩
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi, two, two_nsmul,
      add_sub_cancel_right]
    intro j hj hne
    rw [other j hj hne, one_nsmul, sub_self]
  · by_contra hne
    exact (by decide : (1 : ℕ) ≠ 2) ((other j hj.1 hne).symm.trans hj.2.1)

/-- On a pencil, additive coordinates related by inversion away from finitely
many points determine multiplication after normalization at one. -/
theorem mul_of_cofinite_inverse_coordinates {K L : Type*} [Field K] [Infinite K] [Field L]
    (A B : K →+ L) (hA : Function.Injective A) (ho : (2 : L) ≠ 0)
    (h : ∀ᶠ x in cofinite, B x⁻¹ = (A x)⁻¹) (x y : K) :
    A (x * y) * A 1 = A x * A y := by
  have quad : Tendsto (fun t : K => t * (1 - t)) cofinite cofinite := by
    rw [Filter.Tendsto, le_cofinite_iff_eventually_ne]
    intro z
    change ∀ᶠ t : K in cofinite, t * (1 - t) ≠ z
    by_cases hz : ∃ b : K, b * (1 - b) = z
    · obtain ⟨b, rfl⟩ := hz
      filter_upwards [eventually_cofinite_ne b, eventually_cofinite_ne (1 - b)] with t ht hb
      intro he
      have hp : (t - b) * (t - (1 - b)) = 0 := by
        calc
          _ = b * (1 - b) - t * (1 - t) := by ring
          _ = 0 := sub_eq_zero.mpr he.symm
      exact (mul_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr hb)) hp
    · exact Eventually.of_forall fun t he => hz ⟨t, he⟩
  have nz (a : K) (ha : a ≠ 0) : A a ≠ 0 :=
    fun he => ha (hA (he.trans A.map_zero.symm))
  have inj : Function.Injective (fun t : K => 1 - t) := fun _ _ he => sub_right_inj.mp he
  have sq : ∀ᶠ t in cofinite, A (t * t) * A 1 = A t * A t := by
    filter_upwards [h, inj.tendsto_cofinite.eventually h, quad.eventually h,
      eventually_cofinite_ne 0, eventually_cofinite_ne 1] with t ht hu hv h0 h1
    have hu0 := sub_ne_zero.mpr (Ne.symm h1)
    have eq : (A (t * (1 - t)))⁻¹ = A 1 / (A t * A (1 - t)) := by
      rw [← hv, show (t * (1 - t))⁻¹ = t⁻¹ + (1 - t)⁻¹ by
        rw [inv_add_inv h0 hu0, add_sub_cancel, one_div], map_add, ht, hu,
        inv_add_inv (nz _ h0) (nz _ hu0), ← map_add, add_sub_cancel]
    rw [inv_eq_iff_eq_inv, inv_div] at eq
    have e := (eq_div_iff (nz 1 one_ne_zero)).mp eq
    rw [mul_sub, mul_one, map_sub, map_sub, sub_mul, mul_sub] at e
    exact sub_right_inj.mp e
  have allSq (a : K) : A (a * a) * A 1 = A a * A a := by
    have hi : Function.Injective (fun t => a + t) := fun _ _ e => add_left_cancel e
    have hj : Function.Injective (fun t => a - t) := fun _ _ e => sub_right_inj.mp e
    obtain ⟨t, ht, hp, hm⟩ :=
      (sq.and ((hi.tendsto_cofinite.eventually sq).and (hj.tendsto_cofinite.eventually sq))).exists
    have e := congrArg₂ (fun u v : L => u + v) hp hm
    rw [← add_mul, ← map_add, show (a + t) * (a + t) + (a - t) * (a - t) =
      a * a + a * a + (t * t + t * t) by ring, map_add, map_add, map_add, map_add, map_sub] at e
    apply mul_left_cancel₀ ho
    calc
      _ = (A a + A t) * (A a + A t) + (A a - A t) * (A a - A t) -
          2 * (A t * A t) := by rw [← e, ← ht]; ring
      _ = _ := by ring
  have e := allSq (x + y)
  rw [show (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) by ring,
    map_add, map_add, map_add, map_add, add_mul, add_mul, allSq, allSq] at e
  apply mul_left_cancel₀ ho
  calc
    _ = (A x + A y) * (A x + A y) - (A x * A x + A y * A y) := by rw [← e]; ring
    _ = _ := by ring

end AnabelianGeometry.FiniteField
