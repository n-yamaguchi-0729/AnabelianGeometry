/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.Galois.Infinite

/-! # Cyclotomic exponents and fixed Kummer quotients -/

public section

namespace Nyll.NeukirchUchida.KummerAction

variable {K A : Type*} [Field K] [Field A] [IsSepClosed A]

/-- The action on the roots of unity is given by a common unit exponent.
One can use the same exponent on all finite extensions of the base. -/
theorem cyclotomic_exponent (σ : A ≃+* A) (n : ℕ) [NeZero (n : A)] :
    ∃ a : ℕ, a.Coprime n ∧ ∀ ζ : A, ζ ^ n = 1 → σ ζ = ζ ^ a := by
  have : NeZero n := .of_neZero_natCast A
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A n
  obtain ⟨a, -, ha, hζa⟩ := hζ.isPrimitiveRoot_iff.mp (hζ.map_of_injective σ.injective)
  refine ⟨a, ha, fun t ht ↦ ?_⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one ht
  rw [← hi, map_pow, ← hζa, pow_right_comm]

variable [Algebra K A] {n a : ℕ} [NeZero (n : A)]

/-- For a centralizing automorphism the Kummer quotient of a radical and
its image is fixed. This statement works equally in algebraic and separable
closures, including those of imperfect fields. -/
theorem kummer_fixed_witness (σ : A ≃+* A)
    (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))
    (ha : ∀ ζ : A, ζ ^ n = 1 → σ ζ = ζ ^ a)
    {x : K} (hx : x ≠ 0) :
    ∃ z : A, (∀ g : Gal(A/K), g z = z) ∧
      z ^ n = σ (algebraMap K A x) / (algebraMap K A x) ^ a := by
  have : NeZero n := .of_neZero_natCast A
  obtain ⟨u, hu⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K A x) n
  have hu' : u ≠ 0 := fun e ↦ (map_ne_zero _).mpr hx (by rw [← hu, e, zero_pow (NeZero.ne n)])
  refine ⟨σ u / u ^ a, fun g ↦ ?_, ?_⟩
  · have hr := ha (g u / u) (by
      rw [div_pow, ← map_pow, hu, g.commutes, div_self ((map_ne_zero _).mpr hx)])
    rw [map_div₀, map_pow, ← hσ, div_eq_div_iff (pow_ne_zero _ ((map_ne_zero g).mpr hu'))
      (pow_ne_zero _ hu')]
    rw [map_div₀, div_pow, div_eq_div_iff ((map_ne_zero σ).mpr hu') (pow_ne_zero _ hu')] at hr
    exact hr.trans (mul_comm _ _)
  rw [div_pow, ← map_pow, pow_right_comm u, hu]

end Nyll.NeukirchUchida.KummerAction
