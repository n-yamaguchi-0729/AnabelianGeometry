/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Recognition
public import Nyll.NeukirchUchida.Rigid.Invariant

/-! # Fixed prime radicals near one in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic Rigid

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {τ : Gal(A/K)}
    {U V : ValuationSubring A} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

open IsLocalRing Finset

/-- The residue characteristic of a valuation in positive characteristic. -/
theorem residue_charP (U : ValuationSubring A) {p : ℕ} [Fact p.Prime] [CharP A p] :
    CharP (ResidueField U) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  have he : (p : U) = 0 := by
    apply Subtype.ext
    change U.subtype p = U.subtype 0
    rw [map_natCast, map_zero, CharP.cast_eq_zero A p]
  rw [← map_natCast (residue U), he, map_zero]

/-- Integers prime to the characteristic are units at every valuation. -/
theorem cast_not_small {p : ℕ} [Fact p.Prime] [CharP A p] (hne : ℓ ≠ p) :
    (ℓ : A) ∉ U.nonunits := by
  have : CharP (ResidueField U) p := residue_charP U
  intro h
  have h' : residue U (ℓ : U) = 0 := by
    rw [residue_eq_zero_iff, ← U.coe_mem_nonunits_iff]
    change U.subtype (ℓ : U) ∈ U.nonunits
    rwa [map_natCast]
  rw [map_natCast, CharP.cast_eq_zero_iff] at h'
  exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hℓ.out).mp h').symm

open Polynomial in
private theorem small_product {z r : A} (hr : IsPrimitiveRoot r ℓ)
    (he : τ z = r * z) (hf : τ r = r) (h : 1 - z ^ ℓ ∈ U.nonunits) :
    ∃ i : ℕ, (τ ^ i) (1 - z) ∈ U.nonunits := by
  have hp := congrArg (eval 1) (X_pow_sub_C_eq_prod hr hℓ.out.pos (rfl : z ^ ℓ = z ^ ℓ))
  rw [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod] at hp
  have he' : 1 - z ^ ℓ = ∏ i ∈ range ℓ, (τ ^ i) (1 - z) := by
    rw [hp]
    apply prod_congr rfl
    intro i _
    rw [map_sub, map_one, pow_apply_of_fixed_ratio he hf, eval_sub, eval_X, eval_C]
  by_contra! hn
  rw [he', U.mem_nonunits_iff, map_prod] at h
  exact h.not_ge (one_le_prod fun i _ ↦ le_of_not_gt fun hi ↦ hn i (U.mem_nonunits_iff.mpr hi))

/-- If an automorphism preserves the valuation and fixes a prime
power and the roots of unity of that prime order, it fixes the radical
whenever the power is a principal unit. -/
theorem fixes_near_one (ht : τ ∈ U.decompositionSubgroup K) (hf : Fixes τ ℓ)
    (hℓ' : (ℓ : A) ∉ U.nonunits) {z : A} (he : τ (z ^ ℓ) = z ^ ℓ)
    (hz : 1 - z ^ ℓ ∈ U.nonunits) : τ z = z := by
  by_contra hn
  have hn' : z ≠ 0 := fun h ↦ hn (by rw [h, map_zero])
  let r := τ z / z
  have hr : IsPrimitiveRoot r ℓ := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have h : r ^ ℓ = 1 := by
      unfold r
      rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hn')]
    exact ((Nat.dvd_prime hℓ.out).mp (orderOf_dvd_of_pow_eq_one h)).resolve_left
      (fun e ↦ hn ((div_eq_one_iff_eq hn').mp (orderOf_eq_one_iff.mp e)))
  have hx : τ z = r * z := (div_mul_cancel₀ _ hn').symm
  have hy : τ r = r := hf _ hr.pow_eq_one
  obtain ⟨i, hi⟩ := small_product hr hx hy hz
  have h : 1 - z ∈ U.nonunits := by
    have h' := maps_nonunits ((U.decompositionSubgroup K).inv_mem
      ((U.decompositionSubgroup K).pow_mem ht i)) hi
    exact (τ ^ i).symm_apply_apply (1 - z) ▸ h'
  have H : (∑ j ∈ range ℓ, (τ ^ j) (1 - z)) ∈ U.nonunits :=
    U.nonunits.sum_mem fun j _ ↦ maps_nonunits ((U.decompositionSubgroup K).pow_mem ht j) h
  simp only [map_sub, map_one, pow_apply_of_fixed_ratio hx hy, sum_sub_distrib, ← sum_mul,
    hr.geom_sum_eq_zero hℓ.out.one_lt, zero_mul, sub_zero, sum_const, card_range, nsmul_eq_mul,
    mul_one] at H
  exact hℓ' H

end Nyll.NeukirchUchida.Positive
