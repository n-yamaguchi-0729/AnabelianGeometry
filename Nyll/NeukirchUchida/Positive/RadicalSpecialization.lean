/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.WeightedOrders
public import Nyll.GaloisCohomology.FieldTheory.SupportedTests

/-! # Specialization to a single Frobenius orbit in a field of finite type -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisCohomology

variable {p : ℕ} [Fact p.Prime] {Ω T ι M : Type*} [Field Ω] [Field T]
    [Algebra (ZMod p) Ω] [IsAlgClosure (ZMod p) Ω]
    [Algebra (ZMod p) T] [Algebra.EssFiniteType (ZMod p) T]
    [Fintype ι] [AddCommGroup M]

open scoped Classical in
/-- Specializing the simultaneous tests and taking all orders removes the
radicals. The surviving coordinate is determined up to algebraic constants. -/
theorem algebraic_of_product_tests (a : ℕ → M) (b : M) (D : ℕ)
    (v : M →ₗ[ℤ] Additive Tˣ) (y : ι → Tˣ) (g : ι → Ω ≃+* Ω) (e : Ω ≃+* Ω)
    (m : ℕ) (r : ι → ℕ)
    (hs : ∀ n : ℕ, p.Coprime n → ∀ u : ι → ℕ,
      (∀ i, ∀ z : Ω, z ^ n = 1 → g i z = z ^ u i) →
      ∃ (s : ℕ) (z : Tˣ), ((∏ i, y i ^ u i) / (v (a n)).toMul) ^ p ^ s = z ^ n)
    (ht : ∀ (f : M →ₗ[ℤ] ℤ) (t : ι → ℤ),
      (∀ n : ℕ, p.Coprime n → ∀ ζ : Ωˣ, ζ ^ n = 1 →
        ζ ^ f (a n) = ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ t i) →
      f b * (p : ℤ) ^ m =
        (∑ i ∈ Finset.univ.filter (fun i ↦ SameFrobeniusOrbit p (g i) e),
          (p : ℤ) ^ r i * t i) * (D : ℤ)) :
    IsAlgebraic (ZMod p)
      (((v b).toMul ^ p ^ m /
        (∏ i ∈ Finset.univ.filter (fun i ↦ SameFrobeniusOrbit p (g i) e),
          y i ^ p ^ r i) ^ D : Tˣ) : T) := by
  apply algebraic_of_orders
  intro f
  have h := ht (f.comp v) (fun i ↦ f (Additive.ofMul (y i)))
    (product_tests g y (fun n ↦ (v (a n)).toMul) hs f)
  simp only [ofMul_div, ofMul_pow, ofMul_toMul, ofMul_prod, map_sub, map_nsmul,
    map_sum, nsmul_eq_mul, Nat.cast_pow, sub_eq_zero]
  rw [mul_comm, mul_comm (D : ℤ)]
  exact h

end Nyll.NeukirchUchida.Positive
