/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination

/-!
# Infinitesimal lifting for semilinear Frobenius differences

The derivative of `A x^p - x` is minus the identity, whether or not `A` is invertible. The
explicit correction below proves unique lifting over every square-zero ideal, including the
zero ring. This is the concrete infinitesimal input for the vector-group proof of
surjectivity over an algebraically closed field.
-/

@[expose] public section

namespace ArtinSchreierTheory

open scoped BigOperators

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

/-- The coordinate form of a semilinear Frobenius map minus the identity. -/
def matrixFrobeniusDifference (p : ℕ) (A : ι → ι → R) (x : ι → R) : ι → R :=
  fun i => ∑ j, A i j * (x j) ^ p - x i

/-- The same coordinate formula commutes with every coefficient homomorphism. -/
theorem matrixFrobeniusDifference_map (p : ℕ) (A : ι → ι → R) (x : ι → R)
    (f : R →+* S) (i : ι) :
    f (matrixFrobeniusDifference p A x i) =
      matrixFrobeniusDifference p (fun i j => f (A i j)) (fun j => f (x j)) i := by
  simp only [matrixFrobeniusDifference, map_sub, map_sum, map_mul, map_pow]

/-- A prime power kills a square-zero infinitesimal in every characteristic. -/
theorem pow_prime_eq_zero_of_mem_squareZero (p : ℕ) [Fact p.Prime]
    (I : Ideal R) (hI : I ^ 2 = ⊥) {a : R} (ha : a ∈ I) : a ^ p = 0 := by
  have hs : a ^ 2 = 0 := hI.le (Ideal.pow_mem_pow ha 2)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
  rw [hm, pow_add, hs, zero_mul]

/-- On square-zero infinitesimals the Frobenius difference is exactly minus the identity. -/
theorem matrixFrobeniusDifference_add_infinitesimal (p : ℕ) [Fact p.Prime]
    (hp : (p : R) = 0) (A : ι → ι → R) (I : Ideal R) (hI : I ^ 2 = ⊥)
    (x ε : ι → R) (hε : ∀ i, ε i ∈ I) (i : ι) :
    matrixFrobeniusDifference p A (x + ε) i =
      matrixFrobeniusDifference p A x i - ε i := by
  have hpow (j : ι) : (x j + ε j) ^ p = (x j) ^ p := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (x j) (ε j)
    rw [hr, hp, zero_mul, zero_mul, zero_mul,
      pow_prime_eq_zero_of_mem_squareZero p I hI (hε j), add_zero, add_zero]
  simp only [matrixFrobeniusDifference, Pi.add_apply, hpow]
  abel

/-- Every solution modulo a square-zero ideal lifts uniquely to an actual solution.
The matrix is arbitrary: no invertibility assumption is used. -/
theorem existsUnique_matrixFrobeniusDifference_lift (p : ℕ) [Fact p.Prime]
    (hp : (p : R) = 0) (A : ι → ι → R) (I : Ideal R) (hI : I ^ 2 = ⊥)
    (b x : ι → R)
    (hx : ∀ i, matrixFrobeniusDifference p A x i - b i ∈ I) :
    ∃! y : ι → R,
      (∀ i, y i - x i ∈ I) ∧ matrixFrobeniusDifference p A y = b := by
  let ε : ι → R := fun i => matrixFrobeniusDifference p A x i - b i
  have hε (i : ι) : ε i ∈ I := hx i
  refine ⟨x + ε, ⟨?_, ?_⟩, ?_⟩
  · intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using hε i
  · funext i
    rw [matrixFrobeniusDifference_add_infinitesimal p hp A I hI x ε hε]
    exact sub_sub_cancel _ _
  · intro y hy
    have hdecomp : x + (y - x) = y := by abel
    have heq (i : ι) : y i = (x + ε) i := by
      have h := matrixFrobeniusDifference_add_infinitesimal p hp A I hI x (y - x)
        hy.1 i
      rw [hdecomp, hy.2] at h
      change b i = matrixFrobeniusDifference p A x i - (y i - x i) at h
      change y i = x i + (matrixFrobeniusDifference p A x i - b i)
      linear_combination h
    exact funext heq

end ArtinSchreierTheory
