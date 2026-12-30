/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.ArithmeticPlaces.AbsoluteEmbedding
public import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Transport of the prime stabilizer condition

Contraction along an equivariant field embedding preserves the rational
prime below an invariant prime, including for infinite extensions.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField
open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- The automorphism fixes some prime above the ideal of absolute norm `n`
in the integers. The prime upstairs is allowed to depend on the automorphism. -/
def FixesPrimeAbove (σ : Gal(A/K)) (n : ℕ) : Prop :=
  ∃ P : Ideal (𝓞 A), P.IsPrime ∧ Ideal.absNorm (P.under ℤ) = n ∧
    σ ∈ MulAction.stabilizer Gal(A/K) P

variable {σ : Gal(A/K)} {τ : Gal(B/L)} {n : ℕ}

/-- An invariant prime contracts to an invariant prime above the same integer. -/
theorem FixesPrimeAbove.comap (h : FixesPrimeAbove τ n) (f : A →+* B)
    (hf : ∀ x : A, f (σ x) = τ (f x)) : FixesPrimeAbove σ n := by
  obtain ⟨P, hP, hprime, hτ⟩ := h
  let F := RingOfIntegers.mapRingHom f
  have hF (x : 𝓞 A) : F (σ • x) = τ • F x := RingOfIntegers.ext (hf x)
  refine ⟨P.comap F, Ideal.IsPrime.comap F, ?_, ?_⟩
  · have he : (P.comap F).under ℤ = P.under ℤ := by
      ext z
      rw [Ideal.mem_under, Ideal.mem_comap, Ideal.mem_under]
      exact iff_of_eq (congrArg (· ∈ P) (map_intCast F z))
    exact he.symm ▸ hprime
  rw [MulAction.mem_stabilizer_iff] at hτ ⊢
  ext x
  rw [← smul_inv_smul σ x, Ideal.smul_mem_pointwise_smul_iff,
    Ideal.mem_comap, Ideal.mem_comap, hF]
  exact (show τ • F (σ⁻¹ • x) ∈ P ↔ F (σ⁻¹ • x) ∈ P by
    simpa only [hτ] using (Ideal.smul_mem_pointwise_smul_iff
      (a := τ) (x := F (σ⁻¹ • x)) (S := P))).symm

/-- Equivariant isomorphisms preserve the prime stabilizer condition. -/
theorem fixesPrimeAbove_iff (e : A ≃+* B) (he : ∀ x, e (σ x) = τ (e x)) :
    FixesPrimeAbove σ n ↔ FixesPrimeAbove τ n := by
  refine ⟨fun h ↦ h.comap e.symm.toRingHom ?_, fun h ↦ h.comap e.toRingHom he⟩
  intro x
  exact e.symm_apply_eq.mpr ((congrArg τ (e.apply_symm_apply x)).symm.trans (he _).symm)

/-- The condition is independent of how a number field is embedded in a
common algebraic closure of the rationals. -/
theorem fixesPrimeAbove_absoluteEmbedding [NumberField K] [CharZero A] [CharZero B]
    (e : A ≃+* B) (σ : Gal(A/K)) (n : ℕ) :
    FixesPrimeAbove (absoluteEmbedding K e σ) n ↔ FixesPrimeAbove σ n := by
  refine (fixesPrimeAbove_iff e ?_).symm
  intro x
  rw [absoluteEmbedding_apply, e.symm_apply_apply]

end Nyll.NeukirchUchida.ArithmeticPlaces
