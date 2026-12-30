/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.ProjectedMonomialTests
public import Nyll.GaloisCohomology.FieldTheory.FrobeniusWeights

/-! # Frobenius weights of prime-to-characteristic linear tests -/

public section

universe u

open Finset

namespace GaloisCohomology

universe v

variable (Ω : Type u) [Field Ω] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Ω]
    [Algebra.IsAlgebraic (ZMod p) Ω]

variable [Infinite Ω] {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (a : ℕ → M) (ht : ∀ b : M, b ≠ 0 → ∃ (f : M →ₗ[ℤ] ℤ) (w : Ωˣ →* Ωˣ) (k : ℕ),
      f b ≠ 0 ∧ w ∈ automorphismProducts Ω ∧ k ≠ 0 ∧
        ∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 → ζ ^ ((k : ℤ) * f (a n)) = w ζ)

open scoped Classical in
include ht in
/-- Compute the projection to a prescribed Frobenius orbit as an
integer identity on all tests of the system. The vector and denominator
are fixed before the automorphisms used by the test are supplied. -/
theorem exists_weighted_linear_tests (e : Ω ≃+* Ω) :
    ∃ (D : ℕ) (b : M), D ≠ 0 ∧ ∀ {ι : Type v} [Fintype ι] (h : ι → Ω ≃+* Ω),
      ∃ (m : ℕ) (r : ι → ℕ),
        (∀ i, SameFrobeniusOrbit p (h i) e → ∀ x, h i x ^ p ^ m = e x ^ p ^ r i) ∧
        ∀ (f : M →ₗ[ℤ] ℤ) (z : ℤ) (t : ι → ℤ),
          (∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 →
            ζ ^ (z * f (a n)) = ∏ i, Units.map (h i).toRingHom.toMonoidHom ζ ^ t i) →
          f b * z * (p : ℤ) ^ m =
            (∑ i ∈ Finset.univ.filter (fun i ↦ SameFrobeniusOrbit p (h i) e),
              (p : ℤ) ^ r i * t i) * (D : ℤ) := by
  obtain ⟨D, b, hd, hb⟩ := exists_projected_test_vector Ω p a ht e
  refine ⟨D, b, hd, ?_⟩
  intro ι _ h
  obtain ⟨m, r, hr⟩ := exists_orbit_weights p e h 0
  simp only [Nat.zero_add] at hr
  refine ⟨m, r, hr, fun f z t he ↦ ?_⟩
  apply unit_exponent_eq p e
  intro ζ
  rw [zpow_mul, ← Nat.cast_pow, zpow_natCast, hb f z h t he ζ, pow_right_comm,
    frobenius_weighted_product p e h m r hr t ζ, zpow_mul, zpow_natCast]

end GaloisCohomology
