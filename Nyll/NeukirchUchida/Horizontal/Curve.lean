/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# Places on a normal affine curve

For a Dedekind domain finite over a polynomial ring, choose one prime over
each rational point of the affine line. The valuation at any closed point
has finite residue degree, and a nonzero function is a unit away from
finitely many closed points.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsDedekindDomain HeightOneSpectrum Polynomial Filter IsLocalRing

variable (k R : Type*) [Field k] [CommRing R]

/-- Choose distinct closed points above the linear primes of the parameter line. -/
theorem exists_points_over_line [Algebra k[X] R] [FaithfulSMul k[X] R]
    [Algebra.IsIntegral k[X] R] :
    ∃ p : k ↪ HeightOneSpectrum R, ∀ c : k,
      (p c).asIdeal.under k[X] = Ideal.span {X - C c} := by
  have exists_point (c : k) : ∃ p : HeightOneSpectrum R,
      p.asIdeal.under k[X] = Ideal.span {X - C c} := by
    have hne : Ideal.span {X - C c} ≠ (⊥ : Ideal k[X]) :=
      mt Ideal.span_singleton_eq_bot.mp (X_sub_C_ne_zero c)
    have : (Ideal.span {X - C c}).IsMaximal :=
      ((Ideal.span_singleton_prime (X_sub_C_ne_zero c)).mpr (prime_X_sub_C c)).isMaximal hne
    obtain ⟨P, hP, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := R) (Ideal.span {X - C c})
    exact ⟨⟨P, hP.isPrime, Ideal.ne_bot_of_mem_primesOver hne ⟨hP.isPrime, h⟩⟩, h.over.symm⟩
  choose p hp using exists_point
  refine ⟨⟨p, ?_⟩, hp⟩
  intro c d h
  have hmem : X - C d ∈ Ideal.span {X - C c} := by
    rw [← hp, h, hp]
    exact Ideal.subset_span rfl
  simpa [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot, sub_eq_zero] using hmem

variable [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The residue of a closed point is a finite extension of the coefficient field. -/
theorem finite_residue [Algebra k R] [Algebra.FiniteType k R] (p : HeightOneSpectrum R) :
    ∃ _ : Algebra k (ResidueField (p.valuation K).valuationSubring),
      FiniteDimensional k (ResidueField (p.valuation K).valuationSubring) := by
  rw [← valuationSubringAtPrime_eq_valuationSubring]
  let V := valuationSubringAtPrime K p
  let e : (R ⧸ p.asIdeal) ≃+* ResidueField V :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal p.asIdeal V).toRingEquiv
  let := Ideal.Quotient.field p.asIdeal
  have hf : (algebraMap k (R ⧸ p.asIdeal)).Finite :=
    RingHom.finite_algebraMap.mpr <| finite_of_finite_type_of_isJacobsonRing k (R ⧸ p.asIdeal)
  exact ⟨(e.toRingHom.comp (algebraMap k (R ⧸ p.asIdeal))).toAlgebra, e.finite.comp hf⟩

/-- Outside a finite set of closed points a nonzero rational function is a unit. -/
theorem eventually_valuation_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ p : HeightOneSpectrum R in cofinite, p.valuation K x = 1 := by
  have le_one (y : K) : ∀ᶠ p : HeightOneSpectrum R in cofinite, p.valuation K y ≤ 1 := by
    simpa only [eventually_cofinite, not_le, Support] using Support.finite R y
  filter_upwards [le_one x, le_one x⁻¹] with p hp hp'
  exact le_antisymm hp (((p.valuation K).one_le_val_iff hx).mpr hp')

end Nyll.NeukirchUchida.Horizontal
