/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.OrbitRigidity

/-! # An automorphism with finite orbits fixes a rigid character if it preserves the kernel -/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

open Rigid

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] {f : K → ZMod p}

private theorem smaller (hf : IsLog f) (O : ValuationSubring K)
    (hu : ∀ u ∈ O.unitGroup, f (u : K) = 0)
    (hp : ∀ u ∈ O.principalUnitGroup, f (u : K) = 0)
    {x : K} (hx : f x ≠ 0) : O.valuation x < 1 ↔ f (1 + x) = 0 := by
  have h (z : K) (hz : f z ≠ 0) (hv : O.valuation z < 1) : f (1 + z) = 0 := by
    apply hp (Units.mk0 _ (hf.shift_ne hz))
    rw [O.mem_principalUnitGroup_iff, Units.val_mk0, add_sub_cancel_left]
    exact hv
  refine ⟨h x hx, fun he ↦ lt_of_not_ge fun hge ↦ ?_⟩
  have hgt := hge.lt_of_ne fun h₁ ↦ hx (hu (Units.mk0 _ (hf.ne hx)) h₁.symm)
  have hlt : O.valuation x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  have hh := h x⁻¹ (by rw [hf.inv]; exact neg_ne_zero.mpr hx) hlt
  rw [show 1 + x⁻¹ = (1 + x) * x⁻¹ by
    rw [add_mul, mul_inv_cancel₀ (hf.ne hx), one_mul, add_comm],
    hf.mul (hf.shift_ne hx) (inv_ne_zero (hf.ne hx)), he, zero_add, hf.inv] at hh
  exact hx (neg_eq_zero.mp hh)

private theorem no_drop (O : ValuationSubring K) (σ : K ≃+* K)
    (hor : ∀ x : K, ∃ n : ℕ, 0 < n ∧ (σ^[n]) x = x)
    (x : K) (h : ∀ n : ℕ, O.valuation (σ^[n] (σ x)) < O.valuation (σ^[n] x)) : False := by
  have hanti : StrictAnti (fun n : ℕ ↦ O.valuation (σ^[n] x)) :=
    strictAnti_nat_of_succ_lt fun n ↦ by simpa only [Function.iterate_succ_apply] using h n
  obtain ⟨n, hn, he⟩ := hor x
  exact (hanti hn).ne (congrArg O.valuation he)

theorem invariant_of_rigid (h₂ : (2 : ZMod p) ≠ 0) (hf : IsLog f) (hr : RigidSum f)
    (σ : K ≃+* K) (hor : ∀ x : K, ∃ n : ℕ, 0 < n ∧ (σ^[n]) x = x)
    (hσ : ∀ y, f (σ y) = 0 ↔ f y = 0) (x : K) : f (σ x) = f x := by
  obtain ⟨O, t, ht, hu, hp⟩ := hr.valuation hf
  have ht' : t = 0 := (mul_eq_zero.mp ((two_mul t).trans ht)).resolve_left h₂
  have hu' (u) (h : u ∈ O.unitGroup) : f (u : K) = 0 :=
    (hu u h).elim id (·.trans ht')
  have hv (y) (hy : f y ≠ 0) : O.valuation (σ y) < 1 ↔ O.valuation y < 1 := by
    rw [smaller hf O hu' hp ((hσ y).not.mpr hy), smaller hf O hu' hp hy,
      ← map_one σ, ← map_add, hσ, map_one]
  have bound (y : K) (hy : y ≠ 0) (hd : f (σ y / y) ≠ 0) :
      1 ≤ O.valuation (σ y / y) := by
    by_contra! hn
    apply no_drop O σ hor y
    intro n
    have he : O.valuation ((σ^[n]) (σ y) / (σ^[n]) y) < 1 ∧
        f ((σ^[n]) (σ y) / (σ^[n]) y) ≠ 0 ∧ (σ^[n]) y ≠ 0 := by
      induction n with
      | zero => exact ⟨hn, hd, hy⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_div₀]
        exact ⟨(hv _ ih.2.1).mpr ih.1, (hσ _).not.mpr ih.2.1, (map_ne_zero σ).mpr ih.2.2⟩
    rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.mpr he.2.2)] at he
    exact he.1
  by_contra hn
  have hx : x ≠ 0 := by rintro rfl; exact hn (congrArg f (map_zero σ))
  have hq : f (σ x / x) ≠ 0 := by
    rw [div_eq_mul_inv, hf.mul ((map_ne_zero σ).mpr hx) (inv_ne_zero hx), hf.inv,
      ← sub_eq_add_neg]
    exact sub_ne_zero.mpr hn
  have hq' := bound x hx hq
  have hi : σ x⁻¹ / x⁻¹ = (σ x / x)⁻¹ := by rw [map_inv₀, inv_div_inv, inv_div]
  have hq'' := bound x⁻¹ (inv_ne_zero hx) (by rw [hi, hf.inv]; exact neg_ne_zero.mpr hq)
  rw [hi, map_inv₀] at hq''
  have he := le_antisymm (one_le_inv₀ (O.valuation.pos_iff.mpr (hf.ne hq)) |>.mp hq'') hq'
  exact hq (hu' (Units.mk0 _ (hf.ne hq)) he)

end Nyll.NeukirchUchida.Cyclotomic
