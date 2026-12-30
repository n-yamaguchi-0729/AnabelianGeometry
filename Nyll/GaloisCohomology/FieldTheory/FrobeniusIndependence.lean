/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusLevel
public import Nyll.GaloisCohomology.FieldTheory.FrobeniusDigits

/-! # Independence from nonintegral powers of Frobenius -/

public section

universe u

open Module

namespace GaloisCohomology

variable {Ω : Type u} {ι : Type*} [Field Ω] [Fintype ι]

/-- Expand a finite sum of integer exponents at a nonzero field element. -/
theorem zpow_sum_of_ne_zero {x : Ω} (hx : x ≠ 0) (a : ι → ℤ) :
    x ^ (∑ i, a i) = ∏ i, x ^ a i := by
  classical
  suffices ∀ s : Finset ι, x ^ (∑ i ∈ s, a i) = ∏ i ∈ s, x ^ a i from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, zpow_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hx, ih]

variable (p : ℕ) [hp : Fact p.Prime] [Algebra (ZMod p) Ω]
    [Infinite Ω] [Algebra.IsAlgebraic (ZMod p) Ω]

/-- In a monomial relation of automorphisms of an infinite algebraic
extension of the prime field, the identity has coefficient zero if no
other factor is an integral power of Frobenius. -/
theorem eq_zero_of_separated_frobenius (f : ι → Ω ≃+* Ω)
    (hf : ∀ i, ¬SameFrobeniusOrbit p (f i) (RingEquiv.refl Ω)) (b : ℤ) (a : ι → ℤ)
    (h : ∀ x : Ω, x ≠ 0 → x ^ b * (∏ i, f i x ^ a i) = 1) :
    b = 0 := by
  let n := b.natAbs + (∑ i, (a i).natAbs) + 1
  obtain ⟨E, hE, hm, r, hr, he⟩ := exists_separated_frobenius_level p f hf n
  let := Fintype.ofFinite E
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hd : orderOf ζ = p ^ finrank (ZMod p) E - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_units, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  apply eq_zero_of_sparse_congruence hp.out.one_lt hm b a r (Nat.lt_pow_self hp.out.one_lt) hr
  rw [← hd, orderOf_dvd_iff_zpow_eq_one]
  apply Units.ext
  apply (algebraMap E Ω).injective
  rw [Units.val_zpow_eq_zpow_val, Units.val_one, map_zpow₀, map_one]
  let x := algebraMap E Ω (ζ : E)
  have hx : x ≠ 0 := (map_ne_zero (algebraMap E Ω)).mpr ζ.ne_zero
  rw [zpow_add₀ hx, zpow_sum_of_ne_zero hx]
  refine Eq.trans ?_ (h x hx)
  apply congrArg (x ^ b * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [zpow_mul', ← Nat.cast_pow, zpow_natCast]
  exact congrArg (· ^ a i) (he i ζ.val).symm

end GaloisCohomology
