/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Cyclotomic detection over a finite field -/

public section

universe u v

open IntermediateField

namespace KummerTheory

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]

private theorem fixed_root_of_cyclotomicCharacter_eq_one (σ : Ω ≃+* Ω)
    (hσ : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], p ≠ ℓ → cyclotomicCharacter Ω ℓ σ = 1)
    (m : ℕ) (hm : m ≠ 0) (x : Ω) (hx : x ^ m = 1) : σ x = x := by
  induction m using Nat.recOnPrimeCoprime generalizing x with
  | zero => exact False.elim (hm rfl)
  | prime_pow ℓ n hℓ =>
    by_cases h : p = ℓ
    · subst ℓ
      have hx1 : x = 1 := iterateFrobenius_inj Ω p n
        (by rw [map_one, iterateFrobenius_def]; exact hx)
      rw [hx1, map_one]
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have : NeZero (ℓ : Ω) := ⟨CharP.cast_ne_zero_of_ne_of_prime Ω hℓ h⟩
    have (i : ℕ) : HasEnoughRootsOfUnity Ω (ℓ ^ i) := by infer_instance
    have hu := cyclotomicCharacter.spec ℓ σ x hx
    have hv := cyclotomicCharacter.spec ℓ (1 : Ω ≃+* Ω) x hx
    rw [hσ ℓ h] at hu
    rw [map_one] at hv
    exact hu.trans hv.symm
  | coprime m n hm1 hn1 hmn ih ih' =>
    have hm0 := (Nat.zero_lt_one.trans hm1).ne'
    have hn0 := (Nat.zero_lt_one.trans hn1).ne'
    have hx0 : x ≠ 0 := by
      intro hz
      rw [hz, zero_pow hm] at hx
      exact zero_ne_one hx
    have u := ih hm0 (x ^ n) (by rw [← pow_mul, mul_comm]; exact hx)
    have v := ih' hn0 (x ^ m) (by rw [← pow_mul]; exact hx)
    apply (div_eq_one_iff_eq hx0).mp
    apply orderOf_eq_one_iff.mp
    apply Nat.eq_one_of_dvd_coprimes hmn <;> apply orderOf_dvd_of_pow_eq_one
    · rw [div_pow, ← map_pow, v, div_self (pow_ne_zero _ hx0)]
    · rw [div_pow, ← map_pow, u, div_self (pow_ne_zero _ hx0)]

variable {k : Type v} [Field k] [Finite k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]

/-- The prime-to-characteristic cyclotomic characters jointly
detect every element of a finite field's absolute Galois group,
since every nonzero algebraic element is a root of unity. -/
theorem eq_one_of_forall_cyclotomicCharacter (σ : Gal(Ω/k))
    (hσ : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], p ≠ ℓ →
      cyclotomicCharacter Ω ℓ σ.toRingEquiv = 1) : σ = 1 := by
  apply AlgEquiv.ext
  intro x
  by_cases h : x = 0
  · rw [h, map_zero, map_zero]
  let E := k⟮x⟯
  have : FiniteDimensional k E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite E := Module.finite_of_finite k
  let y : E := ⟨x, mem_adjoin_simple_self k x⟩
  have hy : y ≠ 0 := fun e ↦ h (congrArg Subtype.val e)
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (Units.mk0 y hy))
  apply fixed_root_of_cyclotomicCharacter_eq_one p σ.toRingEquiv hσ n hn.ne'
  exact congrArg (fun u : Eˣ ↦ (u.val : Ω)) he

end KummerTheory
