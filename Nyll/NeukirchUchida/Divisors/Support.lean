/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Divisors.Prime
public import Mathlib.Order.Filter.Cofinite

/-! # Finite support and separation by the prime valuations -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Divisors

open WithZero UniqueFactorizationMonoid Filter
open scoped nonZeroDivisors

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- One generator for each prime up to associates. -/
abbrev PrimeIndex (R : Type*) [CommRing R] [NormalizationMonoid R] :=
  {q : R // Prime q ∧ normalize q = q}

variable (K) in
/-- Discrete prime valuations on the fraction field. -/
abbrev place (p : PrimeIndex R) := primeVal K p.property.1

theorem eventually_one_on_ring (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {x : R} (hx : x ≠ 0) :
    ∀ᶠ p : PrimeIndex R in cofinite, place K p (algebraMap R K x) = 1 := by
  classical
  apply eventually_cofinite.mpr
  refine ((normalizedFactors x).toFinset.finite_toSet.preimage
    Subtype.val_injective.injOn).subset ?_
  intro p hp
  have hd : p.val ∣ x := not_not.mp (mt (primeVal_unit_iff K p.property.1 hx).mpr hp)
  exact Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff' hx).mpr
    ⟨p.property.1.irreducible, p.property.2, hd⟩)

theorem eventually_one (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [Algebra R K] [IsFractionRing R K] {x : K} (hx : x ≠ 0) :
    ∀ᶠ p : PrimeIndex R in cofinite, place K p x = 1 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  have ha : a ≠ 0 := fun e ↦ hx (by rw [e, map_zero, zero_div])
  filter_upwards [eventually_one_on_ring K ha,
    eventually_one_on_ring K (nonZeroDivisors.ne_zero hb)] with p hp hq
  rw [map_div₀, hp, hq, div_one]

theorem place_eq (p : PrimeIndex R) : place K p (algebraMap R K p.val) = exp (-1) :=
  primeVal_prime K p.property.1

theorem place_ne {p q : PrimeIndex R} (hpq : p ≠ q) :
    place K p (algebraMap R K q.val) = 1 := by
  apply (primeVal_unit_iff K p.property.1 q.property.1.ne_zero).mpr
  intro h
  apply hpq
  have he := normalize_eq_normalize_iff_associated.mpr
    (p.property.1.irreducible.associated_of_dvd q.property.1.irreducible h)
  exact Subtype.ext (p.property.2.symm.trans (he.trans q.property.2))

/-- Equality of all prime valuations recognizes association of nonzero
numerators and denominators. -/
theorem associated_of_places {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : ∀ p : PrimeIndex R, place K p (algebraMap R K a) = place K p (algebraMap R K b)) :
    Associated a b := by
  classical
  apply (associated_iff_normalizedFactors_eq_normalizedFactors ha hb).mpr
  apply Multiset.ext.mpr
  intro q
  by_cases hq : Prime q ∧ normalize q = q
  · have h := he ⟨q, hq⟩
    change primeVal K hq.1 (algebraMap R K a) = primeVal K hq.1 (algebraMap R K b) at h
    rw [primeVal_apply K hq.1 ha, primeVal_apply K hq.1 hb, exp_inj,
      neg_inj, Int.natCast_inj, ← ENat.natCast_inj,
      ← (FiniteMultiplicity.of_prime_left hq.1 ha).emultiplicity_eq_multiplicity,
      ← (FiniteMultiplicity.of_prime_left hq.1 hb).emultiplicity_eq_multiplicity,
      emultiplicity_eq_count_normalizedFactors hq.1.irreducible ha,
      emultiplicity_eq_count_normalizedFactors hq.1.irreducible hb, hq.2, ENat.natCast_inj] at h
    exact h
  have hz (x : R) : q ∉ normalizedFactors x :=
    fun h ↦ hq ⟨prime_of_normalized_factor q h, normalize_normalized_factor q h⟩
  rw [Multiset.count_eq_zero.mpr (hz a), Multiset.count_eq_zero.mpr (hz b)]

theorem unit_of_places {x : K} (hx : x ≠ 0)
    (h : ∀ p : PrimeIndex R, place K p x = 1) :
    ∃ u : Rˣ, algebraMap R K (u : R) = x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  have ha : a ≠ 0 := fun e ↦ hx (by rw [e, map_zero, zero_div])
  have hb' : algebraMap R K b ≠ 0 :=
    fun e ↦ nonZeroDivisors.ne_zero hb (IsFractionRing.to_map_eq_zero_iff.mp e)
  obtain ⟨u, hu⟩ := associated_of_places (K := K) (nonZeroDivisors.ne_zero hb) ha
    (fun p ↦ by
      have he := h p
      rw [map_div₀, div_eq_one_iff_eq ((place K p).ne_zero_iff.mpr hb')] at he
      exact he.symm)
  exact ⟨u, (eq_div_iff hb').mpr (by rw [mul_comm, ← map_mul, hu])⟩

end Nyll.NeukirchUchida.Divisors
