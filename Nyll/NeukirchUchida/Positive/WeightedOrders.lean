/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.OrderTests
public import Nyll.NeukirchUchida.Positive.ConstantWeights
import Nyll.GaloisCohomology.FieldTheory.FrobeniusIndependence
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-! # Conjugate products give partial tests at every integral order -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {p : ℕ} {Ω G ι : Type*} [Field Ω] [CommGroup G] [Fintype ι]
    (g : ι → Ω ≃+* Ω) (y : ι → G)

private theorem product_test {n : ℕ} (hn : p.Coprime n) (x : G)
    (u : ι → ℕ) (hu : ∀ i, ∀ z : Ω, z ^ n = 1 → g i z = z ^ u i)
    (h : ∃ (s : ℕ) (z : G), ((∏ i, y i ^ u i) / x) ^ p ^ s = z ^ n)
    (f : Additive G →ₗ[ℤ] ℤ) (ζ : Ωˣ) (hζ : ζ ^ n = 1) :
    ζ ^ f (Additive.ofMul x) =
      ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ f (Additive.ofMul (y i)) := by
  have he (i : ι) : Units.map (g i).toRingHom.toMonoidHom ζ = ζ ^ u i := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    apply hu i
    rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
  have hd := dvd_order_of_power hn h f
  simp only [ofMul_div, ofMul_prod, ofMul_pow, map_sub, map_sum, map_nsmul,
    nsmul_eq_mul] at hd
  obtain ⟨j, hj⟩ := hd
  simp only [he, ← zpow_natCast ζ, ← zpow_mul]
  have hs : ζ ^ (∑ i, (u i : ℤ) * f (Additive.ofMul (y i))) =
      ζ ^ f (Additive.ofMul x) := by
    apply div_eq_one.mp
    rw [div_eq_mul_inv, ← zpow_sub, hj, zpow_mul, zpow_natCast, hζ, one_zpow]
  rw [← hs]
  apply Units.ext
  simp only [Units.val_zpow_eq_zpow_val, GaloisCohomology.zpow_sum_of_ne_zero ζ.ne_zero,
    Units.coe_prod]

variable [Fact p.Prime] [Algebra (ZMod p) Ω] [IsAlgClosure (ZMod p) Ω]

/-- The prime-to-characteristic tests of an entire sequence are given
by the same product of automorphisms of the algebraic constants. -/
theorem product_tests (a : ℕ → G)
    (h : ∀ n : ℕ, p.Coprime n → ∀ u : ι → ℕ,
      (∀ i, ∀ z : Ω, z ^ n = 1 → g i z = z ^ u i) →
      ∃ (s : ℕ) (z : G), ((∏ i, y i ^ u i) / a n) ^ p ^ s = z ^ n)
    (f : Additive G →ₗ[ℤ] ℤ) (n : ℕ) (hn : p.Coprime n) (ζ : Ωˣ) (hζ : ζ ^ n = 1) :
    ζ ^ f (Additive.ofMul (a n)) =
      ∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ f (Additive.ofMul (y i)) := by
  have : NeZero n := by
    refine ⟨?_⟩
    rintro rfl
    exact (Fact.out (p := p.Prime)).ne_one (by simpa only [Nat.coprime_zero_right] using hn)
  choose j hj using fun i ↦ frobenius_power_on_roots p (g i) n
  exact product_test g y hn _ (fun i ↦ p ^ j i) hj (h n hn _ hj) f ζ hζ

end Nyll.NeukirchUchida.Positive
