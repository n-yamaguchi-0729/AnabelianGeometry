/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Divisors.Support
public import Nyll.NeukirchUchida.Horizontal.GenericFamily
import Nyll.NeukirchUchida.Horizontal.Prolongation

/-! # Uniform tests over all prolongations of a family of places -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal Filter Divisors WithZero

variable {A : Type*} [Field A]

/-- If every choice of prolongations eventually satisfies a test, then
eventually every prolongation satisfies it. One may choose a violating
prolongation separately at each index where the test fails. -/
theorem eventually_all_prolongations {ι R : Type*} [Field R] [Algebra R A]
    {l : Filter ι} (v : ι → ValuationSubring R) (P : ValuationSubring A → Prop)
    (h : ∀ U : ι → ValuationSubring A,
      (∀ i, (U i).comap (algebraMap R A) = v i) → ∀ᶠ i in l, P (U i)) :
    ∀ᶠ i in l, ∀ U : ValuationSubring A, U.comap (algebraMap R A) = v i → P U := by
  classical
  have aux (i : ι) : ∃ U : ValuationSubring A, U.comap (algebraMap R A) = v i ∧
      (P U → ∀ V : ValuationSubring A, V.comap (algebraMap R A) = v i → P V) := by
    by_cases hi : ∀ V : ValuationSubring A, V.comap (algebraMap R A) = v i → P V
    · obtain ⟨U, hu⟩ := prolong (A := A) (v i)
      exact ⟨U, hu, fun _ ↦ hi⟩
    push Not at hi
    obtain ⟨U, hu, hn⟩ := hi
    exact ⟨U, hu, fun ht ↦ (hn ht).elim⟩
  choose U hu hp using aux
  exact (h U hu).mono hp

variable (P R : Type*) [CommRing P] [IsDomain P] [UniqueFactorizationMonoid P]
    [NormalizationMonoid P] [Field R] [Algebra P R] [IsFractionRing P R]
    [Algebra R A] [Algebra.IsAlgebraic R A]

/-- Every system of prolongations of prime valuations in a factorial domain
is generic and stays nontrivial. This applies in arbitrary characteristic. -/
theorem generic_primes {U : PrimeIndex P → ValuationSubring A}
    (hu : ∀ q, (U q).comap (algebraMap R A) = (place R q).valuationSubring) :
    GenericFamily cofinite U ∧ ∀ q, U q ≠ ⊤ := by
  constructor
  · apply genericFamily_of_comap (K := R)
    intro x
    by_cases hx : x = 0
    · subst x
      exact Eventually.of_forall fun q ↦ ((U q).comap (algebraMap R A)).zero_mem
    filter_upwards [eventually_one P hx] with q h
    rw [hu, Valuation.mem_valuationSubring_iff, h]
  intro q he
  have h : (algebraMap P R q.val)⁻¹ ∈ (U q).comap (algebraMap R A) := by
    rw [he]
    exact ValuationSubring.mem_top _
  rw [hu, Valuation.mem_valuationSubring_iff, map_inv₀, place_eq,
    ← exp_neg, ← exp_zero, exp_le_exp] at h
  omega

end Nyll.NeukirchUchida.Positive
