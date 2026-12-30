/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Divisors.PolynomialPrimes
public import Nyll.NeukirchUchida.Divisors.NormOrder
public import Nyll.NeukirchUchida.Horizontal.DivisorCriterion

/-! # Finite rank after norming to a rational function field -/

public section

namespace Nyll.NeukirchUchida.Divisors

open Horizontal KummerMap IsLocalRing Filter IntermediateField WithZero

variable {d : ℕ} (R : Type*) [Field R]
    [norm : NormalizationMonoid (MvPolynomial (Fin (d + 1)) ℚ)]
    [Algebra (MvPolynomial (Fin (d + 1)) ℚ) R]
    [IsFractionRing (MvPolynomial (Fin (d + 1)) ℚ) R]

local notation "P" => MvPolynomial (Fin (d + 1)) ℚ

variable {A : Type*} [Field A] [Algebra R A]
    {U : PrimeIndex (MvPolynomial (Fin (d + 1)) ℚ) → ValuationSubring A}

/-- The prime valuations escape every fixed function, and remain
nontrivial on prolongation. -/
theorem generic_primes [Algebra.IsAlgebraic R A]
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

variable {F : Type*} [Field F] [CharZero R] [CharZero A] [Algebra R F] [Algebra F A]
    [IsScalarTower R F A] [FiniteDimensional R F] [IsAlgClosure R A]
    [Algebra.EssFiniteType ℚ R] [IsScalarTower ℚ (MvPolynomial (Fin (d + 1)) ℚ) R]
    {p : ∀ n : ℕ, n ≠ 0 → Classes n F}

/-- Unit representatives on each conjugate separately give finite rank
for the norm. The exceptional set is uniform in the exponent. -/
theorem finiteRank_norm_of_primes (hd : Algebra.trdeg ℚ R = ↑(d + 1))
    (hu : ∀ q, (U q).comap (algebraMap R A) = (place R q).valuationSubring)
    (hp : ∀ m n hm hn (d : m ∣ n), reduce d (p n hn) = p m hm)
    (h : ∀ g : Gal(A/ℚ), ∀ᶠ q in cofinite,
      UnitClasses p (((U q).comap g.toRingEquiv.toRingHom).comap (algebraMap F A))) :
    FiniteRankReps (normClasses R p) := by
  classical
  obtain ⟨E, hf, σ, g, hnorm, hg, _⟩ := exists_norm_embeddings R F A
  have ho : ∀ᶠ q in cofinite, ∀ i,
      UnitClasses p (((U q).comap (g i).toRingEquiv.toRingHom).comap (algebraMap F A)) :=
    eventually_all.mpr fun i ↦ h (g i)
  obtain ⟨_, _, ht⟩ := finiteExtension_trdeg R E
  have hE : Algebra.trdeg ℚ E = ↑(d + 1) := by
    simpa only [hd, Cardinal.lift_natCast, Cardinal.lift_eq_natCast_iff] using ht
  have : IsAlgClosure E A := ⟨IsAlgClosure.isAlgClosed R, Algebra.IsAlgebraic.tower_top (K := R) E⟩
  apply finiteRank_of_dvd P unit_algebraic
  filter_upwards [ho] with q hq
  obtain ⟨_, hi⟩ := prime_coordinates R q (U q) (hu q)
  obtain ⟨w, -, hw⟩ := hi.divisor ((generic_primes R hu).2 q) hE
  have he : w.valuationSubring.comap (algebraMap R E) = (place R q).valuationSubring := by
    rw [← hw, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hu]
  exact norm_order _ (place_eq q) he hnorm hg hw hp hq

end Nyll.NeukirchUchida.Divisors
