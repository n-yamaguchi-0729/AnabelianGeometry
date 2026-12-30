/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Resolution

/-! # Eigenvectors and prime radicals of a procyclic action -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ τ : Gal(A/K)}
    {ℓ : ℕ}

/-- A pro-ℓ automorphism has ℓ-primary periods on algebraic elements. -/
theorem exists_period [Algebra.IsIntegral K A] (h : IsPElement ℓ τ) (x : A) :
    ∃ n : ℕ, (τ ^ (ℓ ^ n)) x = x :=
  h ⟨MulAction.stabilizer Gal(A/K) x, stabilizer_isOpen_of_isIntegral x⟩

variable [hℓ : Fact ℓ.Prime]

/-- Roots of unity exist at every prime-power level away from the characteristic. -/
theorem primitive_power (A : Type*) [Field A] [IsAlgClosed A] [NeZero (ℓ : A)] (n : ℕ) :
    ∃ ζ : A, IsPrimitiveRoot ζ (ℓ ^ n) := by
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩
  have : NeZero ((ℓ ^ n : ℕ) : A) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot A _

/-- The action of a nonidentity pro-ℓ element fixing all ℓ-power roots
is already nontrivial on prime radicals of its own fixed field. -/
theorem moved_radical [IsAlgClosure K A] [NeZero (ℓ : A)]
    (h : IsPElement ℓ τ) (ht : ∀ n : ℕ, Fixes τ (ℓ ^ n)) (hne : τ ≠ 1) :
    ∃ u : A, τ (u ^ ℓ) = u ^ ℓ ∧ τ u ≠ u := by
  by_contra! hall
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have fix (y : A) (k : ℕ) (hy : τ (y ^ ℓ ^ k) = y ^ ℓ ^ k) : τ y = y := by
    induction k with
    | zero => simpa only [pow_zero, pow_one] using hy
    | succ k ih =>
      rw [pow_succ, pow_mul] at hy
      exact ih (hall _ hy)
  apply hne
  ext x
  obtain ⟨n, hn⟩ := exists_period h x
  obtain ⟨ζ, hζ⟩ := primitive_power (ℓ := ℓ) A n
  have hn' : ((ℓ ^ n : ℕ) : A) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)
  obtain ⟨v, hv, he⟩ := cyclic_resolution hζ hn' (ht n _ hζ.pow_eq_one) hn
  rw [AlgEquiv.one_apply, ← hv, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply fix _ n
  have e := congrArg (· ^ (ℓ ^ n)) (he i)
  rwa [mul_pow, pow_right_comm ζ, hζ.pow_eq_one, one_pow, one_mul, ← map_pow] at e

end Nyll.NeukirchUchida.Positive
