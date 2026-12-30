/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Invariant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniqueness of a rank-one decomposition group for a pro-2 element

A nonidentity pro-2 element cannot fix two distinct maximal proper valuation
rings. An invariant parameter would interpolate between a square and a
nonsquare, forcing incompatible signs on one square root. The factor four
allows either valuation to have residue characteristic two.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic Filter

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ : Gal(A/K)}
    {U V : ValuationSubring A}

private theorem factor_small {a b : A} (h : a * b ∈ U.nonunits) :
    a ∈ U.nonunits ∨ b ∈ U.nonunits := by
  rw [U.mem_nonunits_iff, map_mul] at h
  rw [U.mem_nonunits_iff, U.mem_nonunits_iff]
  by_contra! he
  exact h.not_ge (one_le_mul_of_one_le_of_one_le he.1 he.2)

private theorem fixed_root [CharZero A] (h : σ ∈ U.decompositionSubgroup K)
    {w : A} (hw : σ (w ^ 2) = w ^ 2) (hm : (w ^ 2 - 1) / 4 ∈ U.nonunits) : σ w = w := by
  rw [map_pow] at hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with e | e
  · exact e
  have hp : (w ^ 2 - 1) / 4 = ((w + 1) / 2) * ((w - 1) / 2) := by ring
  have h₁ : (w + 1) / 2 ∈ U.nonunits := by
    rcases factor_small (hp ▸ hm : ((w + 1) / 2) * ((w - 1) / 2) ∈ U.nonunits) with ha | hb
    · exact ha
    have hh := maps_nonunits h hb
    rw [map_div₀, map_sub, map_ofNat, map_one, e, show -w - 1 = -(w + 1) by ring, neg_div] at hh
    exact U.nonunits.neg_mem_iff.mp hh
  have h₂ := maps_nonunits h h₁
  rw [map_div₀, map_add, map_ofNat, map_one, e] at h₂
  have hh := U.nonunits.add_mem h₁ h₂
  rw [show (w + 1) / 2 + (-w + 1) / 2 = (1 : A) by ring, U.mem_nonunits_iff, map_one] at hh
  exact False.elim (lt_irrefl _ hh)

private theorem approx_one [CharZero A] {a : A} (hu : IsCoatom U) (ha : a ∈ U.nonunits)
    (hn : a ≠ 0) (c : A) : ∀ᶠ n : ℕ in atTop,
      ((1 + c * a ^ n) / (1 + a ^ n) - 1) / 4 ∈ U.nonunits := by
  filter_upwards [eventually_mul_pow hu ha hn ((c - 1) / 4),
    eventually_mul_pow hu ha hn 1] with n h₁ h₂
  rw [one_mul] at h₂
  have hu' := U.valuation.map_one_add_of_lt (U.mem_nonunits_iff.mp h₂)
  have hz : 1 + a ^ n ≠ 0 := U.valuation.ne_zero_iff.mp (hu'.trans_ne one_ne_zero)
  rw [show ((1 + c * a ^ n) / (1 + a ^ n) - 1) / 4 =
    ((c - 1) / 4 * a ^ n) / (1 + a ^ n) by field_simp; ring,
    U.mem_nonunits_iff, map_div₀, hu', div_one]
  exact U.mem_nonunits_iff.mp h₁

private theorem no_negated [CharZero A] [IsAlgClosed A] [Algebra.IsIntegral K A]
    (hp : IsPElement 2 σ) (hu : IsCoatom U) (hv : IsCoatom V)
    (hs : σ ∈ U.decompositionSubgroup K) (ht : σ ∈ V.decompositionSubgroup K)
    (hd : U ≠ V) {x : A} (hx : x ≠ 0) (he : σ x = -x) : False := by
  obtain ⟨b, hb, h₁, h₂⟩ := exists_small hu hv hd
  obtain ⟨a, ha, hf, hw⟩ := exists_fixed_parameter hp hb
  obtain ⟨n, hn, hn'⟩ := ((approx_one hu ((hw U hs).1 h₁) ha (x ^ 2)).and
    (approx_one hv ((hw V ht).2 h₂) (inv_ne_zero ha) (x ^ 2)⁻¹)).exists
  obtain ⟨w, h⟩ := IsAlgClosed.exists_pow_nat_eq ((1 + x ^ 2 * a ^ n) / (1 + a ^ n))
    (by decide : 0 < 2)
  have hσ : σ (w ^ 2) = w ^ 2 := by rw [h, map_div₀, map_add, map_add, map_mul, map_one,
    map_pow, map_pow, hf, he, neg_sq]
  have hσw := fixed_root hs hσ (by rwa [h])
  have hσz : σ ((w / x) ^ 2) = (w / x) ^ 2 := by
    rw [div_pow, map_div₀, hσ, map_pow, he, neg_sq]
  have he' : (w / x) ^ 2 = (1 + (x ^ 2)⁻¹ * a⁻¹ ^ n) / (1 + a⁻¹ ^ n) := by
    have hi (c : A) (hc : c ≠ 0) : 1 + c⁻¹ = (1 + c) / c := by
      rw [add_div, div_self hc, one_div, add_comm]
    rw [div_pow, h, inv_pow, ← mul_inv, hi _ (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ ha)),
      hi _ (pow_ne_zero _ ha), div_div_div_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]
  have hz := fixed_root ht hσz (by rwa [he'])
  rw [map_div₀, hσw, he, div_neg] at hz
  have h₀ : w ≠ 0 := by
    intro e
    rw [← h, e, zero_pow two_ne_zero, zero_sub, neg_div] at hn
    have h4 : (4 : A) ∈ U := ofNat_mem U 4
    have h1 := U.mul_mem_nonunits (U.nonunits.neg_mem_iff.mp hn) h4
    rw [div_mul_cancel₀ _ (by norm_num : (4 : A) ≠ 0), U.mem_nonunits_iff, map_one] at h1
    exact (lt_irrefl _ h1)
  exact units_ne_neg_self (Units.mk0 (w / x) (div_ne_zero h₀ hx)) (Units.ext hz.symm)

/-- The stabilizers of distinct rank-one valuations share no nonidentity pro-2 element. -/
theorem coatom_unique [CharZero K] [IsAlgClosure K A] (hp : IsPElement 2 σ)
    (hne : σ ≠ 1) (hu : IsCoatom U) (hv : IsCoatom V)
    (hs : σ ∈ U.decompositionSubgroup K) (ht : σ ∈ V.decompositionSubgroup K) : U = V := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨n, x, hx, he⟩ := exists_negated hp hne
  by_contra hd
  exact no_negated (hp.pow _) hu hv ((U.decompositionSubgroup K).pow_mem hs _)
    ((V.decompositionSubgroup K).pow_mem ht _) hd hx he

end Nyll.NeukirchUchida.Rigid
