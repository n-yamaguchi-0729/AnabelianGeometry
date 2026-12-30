/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Splitting.DegreeOne
public import Nyll.NeukirchUchida.Splitting.Restrict
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Ramification.FiniteRamifiedPrimes
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Inertia

/-!
# Primes with trivial decomposition group

In a finite Galois extension, a single unramified prime of prime norm
forces the decomposition groups of every prime over it to be trivial.
-/

public section

open NumberField IsDedekindDomain Filter Ideal IntermediateField MulAction
open scoped Pointwise

namespace Nyll.NeukirchUchida.Splitting

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

private theorem card_stab (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥) :
    Nat.card (stabilizer Gal(K/ℚ) p) = p.ramificationIdx ℤ * p.inertiaDeg ℤ := by
  have : (p.under ℤ).IsMaximal := (IsPrime.under ℤ p).isMaximal (under_ne_bot ℤ hp)
  rw [Ideal.card_stabilizer_eq (p.under ℤ) p,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ p Gal(K/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg _ p Gal(K/ℚ)]

theorem absNorm_of_free (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥)
    (hf : stabilizer Gal(K/ℚ) p = ⊥) : absNorm p = absNorm (p.under ℤ) := by
  have h := (card_stab p hp).symm
  rw [hf, Subgroup.card_bot] at h
  have hd : p.inertiaDeg ℤ = 1 := Nat.eq_one_of_dvd_one (h ▸ dvd_mul_left _ _)
  rw [← absNorm_pow_inertiaDeg (p.under ℤ) p, hd, pow_one]

theorem free_of_prime_norm (p : HeightOneSpectrum (𝓞 K))
    (hp : (absNorm p.asIdeal).Prime) (hu : Algebra.IsUnramifiedAt ℤ p.asIdeal)
    (q : Ideal (𝓞 K)) [q.IsPrime] (he : q.under ℤ = p.asIdeal.under ℤ) :
    stabilizer Gal(K/ℚ) q = ⊥ := by
  have : q.LiesOver (p.asIdeal.under ℤ) := (liesOver_iff _ _).mpr he.symm
  apply Subgroup.eq_bot_of_card_eq
  rw [Ideal.card_stabilizer_eq (p.asIdeal.under ℤ) q,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ p.asIdeal Gal(K/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg _ p.asIdeal Gal(K/ℚ),
    ramificationIdx_eq_one, one_mul]
  exact (hp.pow_eq_iff.mp (below_pow p)).2

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem exists_free_test_prime (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {f : ℕ → Prop} (hf : ∀ᶠ n in cofinite, f n) :
    ∃ p : HeightOneSpectrum (𝓞 K), (absNorm p.asIdeal).Prime ∧
      Algebra.IsUnramifiedAt ℤ p.asIdeal ∧ f (absNorm p.asIdeal) ∧ ¬ TwoAbove L p := by
  have hb : {p : HeightOneSpectrum (𝓞 K) | ¬ f (absNorm p.asIdeal)}.Finite := by
    have h : {n | ¬ f n}.Finite := hf
    exact ((h.biUnion fun n _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).preimage
      HeightOneSpectrum.asIdeal_injective.injOn).subset fun p hp ↦
        Set.mem_iUnion₂.mpr ⟨_, hp, rfl⟩
  have hr := AlgebraicNumberTheory.Ramification.finite_ramified_heightOne_primes ℤ (𝓞 K)
  obtain ⟨p, ⟨hp, ht⟩, h⟩ :=
    (infinite_degreeOne_no_twoAbove (K := K) L).exists_notMem_finite (hr.union hb)
  exact ⟨p, hp, Classical.byContradiction fun hu ↦ h (.inl hu),
    Classical.byContradiction fun hn ↦ h (.inr hn), ht⟩

end Nyll.NeukirchUchida.Splitting
