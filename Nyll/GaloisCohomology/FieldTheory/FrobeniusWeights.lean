/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusTestVectors

/-! # Simultaneous comparison of Frobenius weights -/

public section

universe u

open Finset

namespace GaloisCohomology

universe v

variable {Ω : Type u} {Ω' ι M : Type*} [Field Ω] [Field Ω']
    [AddCommGroup M] (p : ℕ)

/-- After one shift independent of the exponents of the monomial,
every automorphism in a given orbit is a nonnegative Frobenius
iterate of its representative at the desired level. -/
theorem exists_orbit_weights [Finite ι] (e : Ω ≃+* Ω') (h : ι → Ω ≃+* Ω') (j : ℕ) :
    ∃ (m : ℕ) (a : ι → ℕ), ∀ i, SameFrobeniusOrbit p (h i) e →
      ∀ x, h i x ^ p ^ (j + m) = e x ^ p ^ a i := by
  let := Fintype.ofFinite ι
  have hs (i : ι) : ∃ l r : ℕ, SameFrobeniusOrbit p (h i) e →
      ∀ x, h i x ^ p ^ l = e x ^ p ^ r := by
    by_cases hi : SameFrobeniusOrbit p (h i) e
    · obtain ⟨l, r, hr⟩ := hi
      exact ⟨l, r, fun _ ↦ hr⟩
    exact ⟨0, 0, fun hm ↦ (hi hm).elim⟩
  choose l r he using hs
  let m := Finset.univ.sup l
  refine ⟨m, fun i ↦ r i + (j + m - l i), fun i hi x ↦ ?_⟩
  have hm : l i ≤ m := Finset.le_sup (f := l) (Finset.mem_univ i)
  rw [pow_add p (r i), pow_mul, ← he i hi x, ← pow_mul, ← pow_add,
    Nat.add_sub_of_le (hm.trans (Nat.le_add_left m j))]

variable [Fintype ι]

open scoped Classical in
/-- An integer power product over a specified orbit becomes one power
whose exponent is the weighted sum over exactly that orbit. -/
theorem frobenius_weighted_product (e : Ω ≃+* Ω') (h : ι → Ω ≃+* Ω') (k : ℕ)
    (a : ι → ℕ) (ha : ∀ i, SameFrobeniusOrbit p (h i) e → ∀ x, h i x ^ p ^ k = e x ^ p ^ a i)
    (t : ι → ℤ) (ζ : Ωˣ) :
    (∏ i : {i // SameFrobeniusOrbit p (h i) e},
      Units.map (h i).toRingHom.toMonoidHom ζ ^ t i) ^ p ^ k =
        Units.map e.toRingHom.toMonoidHom ζ ^
          (∑ i ∈ Finset.univ.filter (fun i ↦ SameFrobeniusOrbit p (h i) e),
            (p : ℤ) ^ a i * t i) := by
  let P (i : ι) := SameFrobeniusOrbit p (h i) e
  have hs (i : ι) : i ∈ Finset.univ.filter P ↔ P i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply Units.ext
  rw [Finset.sum_subtype (Finset.univ.filter P) hs, ← Finset.prod_pow, Units.coe_prod,
    Units.val_zpow_eq_zpow_val, zpow_sum_of_ne_zero (Units.map e.toRingHom.toMonoidHom ζ).ne_zero]
  apply Finset.prod_congr rfl
  intro i _
  rw [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, zpow_mul, ← Nat.cast_pow,
    zpow_natCast]
  change (h i ζ.val ^ t i) ^ p ^ k = (e ζ.val ^ p ^ a i) ^ t i
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, ha i i.property]

variable [Fact p.Prime] [Algebra (ZMod p) Ω'] [Infinite Ω']
    [Algebra.IsAlgebraic (ZMod p) Ω']

open scoped Classical in
/-- A vector chosen from the first monomial alone recovers the sum of
Frobenius weights in the same orbit in any second expression. The common
shift and weights for the second expression are independent of both the
linear form on the first expression and the coefficients of the second. -/
theorem exists_frobenius_weights (e : Ω ≃+* Ω') (g : ι → Ω ≃+* Ω') (v : ι → M) :
    ∃ (j : ℕ) (b : M), ∀ {κ : Type v} [Fintype κ] (h : κ → Ω ≃+* Ω'),
      ∃ (m : ℕ) (a : κ → ℕ),
        (∀ l, SameFrobeniusOrbit p (h l) e → ∀ x, h l x ^ p ^ (j + m) = e x ^ p ^ a l) ∧
        ∀ (f : M →ₗ[ℤ] ℤ) (t : κ → ℤ),
          (∀ ζ : Ωˣ, (∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ f (v i)) =
            ∏ l, Units.map (h l).toRingHom.toMonoidHom ζ ^ t l) →
          f b * (p : ℤ) ^ m = ∑ l ∈ Finset.univ.filter (fun l ↦ SameFrobeniusOrbit p (h l) e),
            (p : ℤ) ^ a l * t l := by
  obtain ⟨j, b, hb⟩ := exists_frobenius_orbit_vector p e g v
  refine ⟨j, b, ?_⟩
  intro κ _ h
  obtain ⟨m, a, ha⟩ := exists_orbit_weights p e h j
  refine ⟨m, a, ha, fun f t he ↦ ?_⟩
  apply unit_exponent_eq p e
  intro ζ
  rw [zpow_mul, ← Nat.cast_pow, zpow_natCast, ← hb f ζ, ← pow_mul, ← pow_add,
    unit_prod_eq_on_frobenius_orbit p e g (fun i ↦ f (v i)) h t he ζ]
  exact frobenius_weighted_product p e h (j + m) a ha t ζ

end GaloisCohomology
