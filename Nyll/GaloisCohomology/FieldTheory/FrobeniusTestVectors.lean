/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusOrbitVectors
public import Nyll.GaloisCohomology.FieldTheory.FrobeniusUnitOrbits

/-! # Integral vectors representing tests in one Frobenius orbit -/

public section

universe u

open Finset

namespace GaloisCohomology

variable {Ω : Type u} {Ω' ι M : Type*} [Field Ω] [Field Ω'] [Fintype ι]
    [AddCommGroup M] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Ω'] [Infinite Ω']
    [Algebra.IsAlgebraic (ZMod p) Ω']

include p in
/-- Integer exponents on the units of an infinite algebraic field
are determined by their values after any field isomorphism. -/
theorem unit_exponent_eq (e : Ω ≃+* Ω') {a b : ℤ}
    (h : ∀ ζ : Ωˣ, Units.map e.toRingHom.toMonoidHom ζ ^ a =
      Units.map e.toRingHom.toMonoidHom ζ ^ b) : a = b := by
  apply sub_eq_zero.mp
  apply eq_zero_of_separated_frobenius (Ω := Ω') p (fun i : Empty ↦ Empty.elim i)
    (fun i ↦ Empty.elim i) (a - b) (fun _ ↦ 0)
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Fintype.prod_empty, mul_one, zpow_sub₀ hy, div_eq_one_iff_eq (zpow_ne_zero _ hy)]
  have hv := congrArg Units.val (h (Units.mk0 x ((map_ne_zero _).mp hy)))
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at hv
  exact hv

/-- One vector represents every test on which the monomial is a rational
power of a prescribed isomorphism. The denominator common to these tests
is a power of the characteristic. -/
theorem exists_frobenius_test_vector (e : Ω ≃+* Ω') (g : ι → Ω ≃+* Ω') (v : ι → M) :
    ∃ (j : ℕ) (b : M), ∀ (f : M →ₗ[ℤ] ℤ) (m u : ℤ),
      (∀ ζ : Ωˣ, (∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ f (v i)) ^ m =
        Units.map e.toRingHom.toMonoidHom ζ ^ u) → f b * m = u * (p : ℤ) ^ j := by
  classical
  obtain ⟨j, b, hb⟩ := exists_frobenius_orbit_vector p e g v
  refine ⟨j, b, fun f m u hu ↦ ?_⟩
  have hs (x : Ωˣ) :
      (∏ i, Units.map (g i).toRingHom.toMonoidHom x ^ (f (v i) * m)) =
        ∏ _ : Unit, Units.map e.toRingHom.toMonoidHom x ^ u := by
    rw [Fintype.prod_unique (fun _ : Unit ↦ Units.map e.toRingHom.toMonoidHom x ^ u)]
    simp only [zpow_mul, Finset.prod_zpow, hu]
  apply unit_exponent_eq p e
  intro ζ
  have he := unit_prod_eq_on_frobenius_orbit p e g (fun i ↦ f (v i) * m)
    (fun _ : Unit ↦ e) (fun _ ↦ u) hs ζ
  let t : {i : Unit // SameFrobeniusOrbit p e e} := ⟨(), 0, 0, fun _ ↦ rfl⟩
  rw [Fintype.prod_subsingleton _ t] at he
  simp only [zpow_mul, Finset.prod_zpow] at he
  rw [zpow_mul, ← hb f ζ, ← Nat.cast_pow, zpow_mul, zpow_natCast, ← he]
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

end GaloisCohomology
