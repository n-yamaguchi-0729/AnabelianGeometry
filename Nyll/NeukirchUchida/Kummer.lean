/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Kummer constraint on the centralizer

If σ commutes with every Galois automorphism then it acts on the base modulo
n-th powers by the same exponent as on the n-th roots of unity.
-/

public section

namespace Nyll.NeukirchUchida

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]

/-- An automorphism centralizing the Galois action acts by a unit exponent
on the multiplicative group of the base modulo n-th powers. -/
theorem kummer_centralizer (σ : A ≃+* A) (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))
    (n : ℕ) [NeZero n] :
    ∃ a : ℕ, a.Coprime n ∧ ∀ x : K, x ≠ 0 →
      ∃ z : K, σ (algebraMap K A x) = algebraMap K A (z ^ n * x ^ a) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A n
  obtain ⟨a, -, ha, hζa⟩ := hζ.isPrimitiveRoot_iff.mp (hζ.map_of_injective σ.injective)
  refine ⟨a, ha, fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) (NeZero.pos n)
  have hu' : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hu
    exact hx ((algebraMap K A).injective (hu.symm.trans (map_zero _).symm))
  have fixed (g : Gal(A/K)) : g (σ u / u ^ a) = σ u / u ^ a := by
    have hn : (g u / u) ^ n = 1 := by
      rw [div_pow, ← map_pow, hu, g.commutes, div_self ((map_ne_zero _).mpr hx)]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hn
    have hr : σ (g u / u) = (g u / u) ^ a := by
      rw [← hi, map_pow, ← hζa, pow_right_comm]
    rw [map_div₀, map_pow, ← hσ, div_eq_div_iff (pow_ne_zero _ ((map_ne_zero g).mpr hu'))
      (pow_ne_zero _ hu')]
    rw [map_div₀, div_pow, div_eq_div_iff ((map_ne_zero σ).mpr hu') (pow_ne_zero _ hu')] at hr
    exact hr.trans (mul_comm _ _)
  obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  refine ⟨z, ?_⟩
  rw [map_mul, map_pow, map_pow, hz, ← hu, pow_right_comm u n a, ← mul_pow,
    div_mul_cancel₀ _ (pow_ne_zero _ hu'), map_pow]

end Nyll.NeukirchUchida
