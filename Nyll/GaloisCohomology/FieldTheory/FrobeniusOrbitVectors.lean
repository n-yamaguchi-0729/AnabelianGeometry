/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusOrbits

/-! # Linear forms on one Frobenius component -/

public section

universe u

open Finset

namespace GaloisCohomology

variable {Ω : Type u} {Ω' ι M : Type*} [Field Ω] [Field Ω'] [Fintype ι]
    [AddCommGroup M] (p : ℕ)

private theorem swap_zpow_pow (x : Ω'ˣ) (a : ℤ) (n : ℕ) :
    (x ^ a) ^ n = (x ^ n) ^ a := by
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]

/-- A monomial supported on one orbit of isomorphisms is represented
by one vector, up to one common Frobenius power. The vector works
simultaneously for all integral linear forms. -/
theorem exists_monomial_vector (e : Ω ≃+* Ω') (g : ι → Ω ≃+* Ω') (v : ι → M)
    (hg : ∀ i, SameFrobeniusOrbit p (g i) e) :
    ∃ (j : ℕ) (b : M), ∀ (f : M →ₗ[ℤ] ℤ) (ζ : Ωˣ),
      (∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ f (v i)) ^ p ^ j =
        Units.map e.toRingHom.toMonoidHom ζ ^ f b := by
  classical
  suffices ∀ s : Finset ι, ∃ (j : ℕ) (b : M), ∀ (f : M →ₗ[ℤ] ℤ) (ζ : Ωˣ),
      (∏ i ∈ s, Units.map (g i).toRingHom.toMonoidHom ζ ^ f (v i)) ^ p ^ j =
        Units.map e.toRingHom.toMonoidHom ζ ^ f b from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, fun f ζ ↦ ?_⟩
    rw [Finset.prod_empty, one_pow, map_zero, zpow_zero]
  | @insert i s hi ih =>
    obtain ⟨j, b, hb⟩ := ih
    obtain ⟨l, r, he⟩ := hg i
    refine ⟨l + j, ((p ^ (r + j) : ℕ) : ℤ) • v i + ((p ^ l : ℕ) : ℤ) • b, fun f ζ ↦ ?_⟩
    have hζ : Units.map (g i).toRingHom.toMonoidHom ζ ^ p ^ l =
        Units.map e.toRingHom.toMonoidHom ζ ^ p ^ r := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact he ζ.val
    rw [Finset.prod_insert hi, mul_pow, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, zpow_add]
    apply congrArg₂ (· * ·)
    · rw [swap_zpow_pow, zpow_mul, zpow_natCast, pow_add, pow_mul, pow_add, pow_mul, hζ]
    rw [add_comm l j, pow_add, pow_mul, hb, ← zpow_natCast, ← zpow_mul, mul_comm]

open scoped Classical in
/-- The part of a vector-valued monomial in a specified Frobenius
orbit is itself one integral vector after a common Frobenius power. -/
theorem exists_frobenius_orbit_vector (e : Ω ≃+* Ω') (g : ι → Ω ≃+* Ω') (v : ι → M) :
    ∃ (j : ℕ) (b : M), ∀ (f : M →ₗ[ℤ] ℤ) (ζ : Ωˣ),
      (∏ i : {i // SameFrobeniusOrbit p (g i) e},
        Units.map (g i).toRingHom.toMonoidHom ζ ^ f (v i)) ^ p ^ j =
          Units.map e.toRingHom.toMonoidHom ζ ^ f b :=
  exists_monomial_vector p e (fun i : {i // SameFrobeniusOrbit p (g i) e} ↦ g i)
    (fun i ↦ v i) (fun i ↦ i.property)

end GaloisCohomology
