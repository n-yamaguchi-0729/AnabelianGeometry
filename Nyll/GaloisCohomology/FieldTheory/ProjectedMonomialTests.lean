/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.MonomialTests
public import Nyll.GaloisCohomology.FieldTheory.FrobeniusOrbitVectors
public import Nyll.GaloisCohomology.FieldTheory.FrobeniusUnitOrbits
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusUnits
import Mathlib.Tactic.Ring

/-! # Uniform projection of prime-to-characteristic tests to one Frobenius orbit -/

public section

universe u

open Finset

namespace GaloisCohomology

universe v

variable (Ω : Type u) [Field Ω] (p : ℕ) [hp : Fact p.Prime] [Algebra (ZMod p) Ω]
    [Algebra.IsAlgebraic (ZMod p) Ω]

/-- Every unit in an algebraic extension of a finite field is killed
by a positive integer prime to the characteristic. -/
theorem exists_prime_to_char_level (ζ : Ωˣ) : ∃ n : ℕ, p.Coprime n ∧ ζ ^ n = 1 := by
  obtain ⟨r, hr, he⟩ := FiniteField.exists_frobenius_period (ZMod p) Ω ζ.val
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at he
  have hpos : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.out.pos
  refine ⟨p ^ r - 1, Nat.Coprime.of_dvd_left (dvd_pow_self p hr)
    ((Nat.coprime_self_sub_right hpos).mpr (Nat.coprime_one_right _)), ?_⟩
  suffices ζ ^ (p ^ r - 1) * ζ = 1 * ζ from mul_right_cancel this
  rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact he

variable [Infinite Ω] {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (a : ℕ → M) (ht : ∀ b : M, b ≠ 0 → ∃ (f : M →ₗ[ℤ] ℤ) (w : Ωˣ →* Ωˣ) (k : ℕ),
      f b ≠ 0 ∧ w ∈ automorphismProducts Ω ∧ k ≠ 0 ∧
        ∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 → ζ ^ ((k : ℤ) * f (a n)) = w ζ)

open scoped Classical in
include ht in
/-- The projection to any chosen orbit of field automorphisms has a
common integral vector and a fixed denominator. It is computed by
discarding the other orbits in any monomial expression for any test,
even when the test is given only up to a further multiple. -/
theorem exists_projected_test_vector (e : Ω ≃+* Ω) :
    ∃ (D : ℕ) (b : M), D ≠ 0 ∧ ∀ (f : M →ₗ[ℤ] ℤ) (m : ℤ)
      {ι : Type v} [Fintype ι] (g : ι → Ω ≃+* Ω) (u : ι → ℤ),
      (∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 →
        ζ ^ (m * f (a n)) = ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ u i) →
      ∀ ζ : Ωˣ, Units.map e.toRingHom.toMonoidHom ζ ^ (f b * m) =
        (∏ i : {i // SameFrobeniusOrbit p (g i) e},
          Units.map (g i).toRingHom.toMonoidHom ζ ^ u i) ^ D := by
  obtain ⟨d, r, v, t, hd, hv⟩ := exists_monomial_of_linear_tests Ω p a ht
  obtain ⟨j, b, hb⟩ := exists_frobenius_orbit_vector p e t v
  refine ⟨d * p ^ j, b, mul_ne_zero hd (pow_ne_zero _ hp.out.ne_zero), ?_⟩
  intro f m ι _ g u hu ζ
  have h (x : Ωˣ) :
      (∏ i, Units.map (t i).toRingHom.toMonoidHom x ^ (f (v i) * m)) =
        ∏ i, Units.map (g i).toRingHom.toMonoidHom x ^ (u i * (d : ℤ)) := by
    obtain ⟨n, hn, hx⟩ := exists_prime_to_char_level Ω p x
    simp only [zpow_mul, Finset.prod_zpow]
    rw [← hv f n hn x hx, ← hu n hn x hx, ← zpow_mul, ← zpow_mul]
    congr 1
    ring
  have hζ := unit_prod_eq_on_frobenius_orbit p e t (fun i ↦ f (v i) * m)
    g (fun i ↦ u i * (d : ℤ)) h ζ
  simp only [zpow_mul, Finset.prod_zpow] at hζ
  rw [zpow_natCast] at hζ
  rw [zpow_mul, ← hb f ζ, pow_mul, ← hζ, ← zpow_natCast, ← zpow_mul,
    ← zpow_natCast, ← zpow_mul, mul_comm]

end GaloisCohomology
