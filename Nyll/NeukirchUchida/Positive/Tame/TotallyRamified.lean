/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Difference
public import Mathlib.FieldTheory.KummerExtension

/-! # Inertia in a prime cyclic extension with a new value -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {U : ValuationSubring E}
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {u : E} {τ : Gal(E/F)}

private theorem generator_fixes_unit (hu : u ≠ 0) (he : τ (u ^ ℓ) = u ^ ℓ)
    (hn : ∀ b : E, τ b = b → U.valuation b ≠ U.valuation u)
    (z : E) (hz : U.valuation z = 1) (ht : τ (z ^ ℓ) = z ^ ℓ) :
    τ z = z := by
  have hz' := U.valuation.ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hr : (τ z / z) ^ ℓ = 1 := by
    rw [div_pow, ← map_pow, ht, div_self (pow_ne_zero _ hz')]
  by_contra h
  have hp : IsPrimitiveRoot (τ z / z) ℓ := by
    rw [IsPrimitiveRoot.iff_orderOf]
    exact ((Nat.dvd_prime hℓ.out).mp (orderOf_dvd_of_pow_eq_one hr)).resolve_left
      (fun e ↦ h ((div_eq_one_iff_eq hz').mp (orderOf_eq_one_iff.mp e)))
  have hr' : (τ u / u) ^ ℓ = 1 := by
    rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hu)]
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one hr'
  apply hn (u / z ^ i)
  · rw [div_pow] at hi
    rw [map_div₀, map_pow, div_eq_div_iff (pow_ne_zero _ ((map_ne_zero τ).mpr hz'))
      (pow_ne_zero _ hz')]
    have hj := (div_eq_div_iff (pow_ne_zero _ hz') hu).mp hi
    rw [mul_comm u, hj]
  rw [map_div₀, map_pow, hz, one_pow, div_one]

/-- A radical whose value is not the value of any invariant makes
the entire cyclic action trivial after reduction. -/
theorem cyclic_inertia [NeZero (ℓ : E)] {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ)
    (hf : τ ζ = ζ) (ht : τ ^ ℓ = 1) (hu : u ≠ 0) (he : τ (u ^ ℓ) = u ^ ℓ)
    (hn : ∀ b : E, τ b = b → U.valuation b ≠ U.valuation u) :
    ∃ t ∈ U.inertiaSubgroup F, t.val = τ := by
  apply inertia_of_difference
  intro x hx
  have hp : (τ ^ ℓ) x = x := by rw [ht, AlgEquiv.one_apply]
  obtain ⟨v, hv, hv'⟩ := cyclic_resolution hζ (NeZero.ne _) hf hp
  rw [← hv]
  have ha := generator_fixes_unit hu he hn
  have hz : IsPrimitiveRoot ζ (ℓ ^ 1) := by rwa [pow_one]
  have h := integral_difference ha hz (pow_ne_zero _ hℓ.out.ne_zero) hv'
  rw [pow_one] at h
  exact h (by rw [hv, U.valuation_le_one_iff]; exact hx)

variable [IsGalois F E] [FiniteDimensional F E] [IsCyclic Gal(E/F)]

/-- A prime cyclic radical extension with a new value has an inertia
element of prime order moving the radical. -/
theorem ramified_generator [NeZero (ℓ : E)] {ζ : F} (hζ : IsPrimitiveRoot ζ ℓ)
    (hd : Module.finrank F E = ℓ) (hu : u ≠ 0) {a : F} (he : u ^ ℓ = algebraMap F E a)
    (hn : ∀ b : F, U.valuation (algebraMap F E b) ≠ U.valuation u) :
    ∃ t ∈ U.inertiaSubgroup F, t.val ^ ℓ = 1 ∧ t.val u ≠ u := by
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_monoid_generator (α := Gal(E/F))
  have ht : τ ^ ℓ = 1 := by
    rw [← hd, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hv (b : E) (hb : τ b = b) : U.valuation b ≠ U.valuation u := by
    have hfix (g : Gal(E/F)) : g b = b := by
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hτ g)
      induction n with
      | zero => rw [pow_zero, AlgEquiv.one_apply]
      | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hb, ih]
    obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
    exact hn c
  obtain ⟨t, hi, he'⟩ := cyclic_inertia (hζ.map_of_injective (algebraMap F E).injective)
    (τ.commutes ζ) ht hu (by rw [he, τ.commutes]) hv
  exact ⟨t, hi, by rwa [he'], fun e ↦ hv u (he' ▸ e) rfl⟩

end Nyll.NeukirchUchida.Positive
