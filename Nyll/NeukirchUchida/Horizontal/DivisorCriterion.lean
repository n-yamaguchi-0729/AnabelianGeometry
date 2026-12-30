/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.PoleExclusion
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.IsPrincipalIdealRing

/-! # Recognizing horizontal divisors from independent residue coordinates -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing WithZero Rigid AlgebraicCurve ValuationSubring

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K]
    [Algebra.EssFiniteType ℚ K] {d : ℕ}

omit [Algebra.EssFiniteType ℚ K] in
private theorem normalized_of_eq (V : ValuationSubring K) [CharZero (ResidueField V)]
    (hf : Algebra.EssFiniteType ℚ (ResidueField V))
    (hd : Algebra.trdeg ℚ (ResidueField V) + 1 = Algebra.trdeg ℚ K)
    (v : Valuation K ℤᵐ⁰) (hs : Function.Surjective v) (he : v.valuationSubring = V) :
    IsHorizontalDivisor v := by
  subst V
  have := isTrivialOn_rat v.valuationSubring
  refine ⟨hs, .of_le_one _ (fun a ↦ ?_), inferInstance, hf, hd⟩
  exact (v.mem_valuationSubring_iff _).mp ((v.valuationSubring.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one _ a))

/-- A proper place of maximal residue dimension is discrete and has a
finitely generated residue field. Normalize it using the associated
place on a curve over a lift of the residue transcendence basis. -/
theorem normalize_divisor (V : ValuationSubring K) [CharZero (ResidueField V)]
    (hn : V ≠ ⊤) (h : Algebra.trdeg ℚ (ResidueField V) + 1 = Algebra.trdeg ℚ K) :
    ∃ v : Valuation K ℤᵐ⁰, IsHorizontalDivisor v ∧ V = v.valuationSubring := by
  obtain ⟨F, hfg, hF, hv⟩ := residue_presentation V h
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp ℚ F K
  obtain ⟨s, hs, hf, hsep⟩ := exists_separating_transcendental_of_trdeg_eq_one hF
  have := isCurveOver_of_transcendental hs hf hsep
  have hc (a : F) : algebraMap F K a ∈ V := (V.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one V.valuation a)
  let w : Place F K := ⟨V, hc, hn, isPrincipalIdealRing_of_finiteDimensional_adjoin s V hc hn⟩
  have : FiniteDimensional F w.ResidueField := IsCurveOver.finite_residueField w
  have : CharZero w.ResidueField := inferInstanceAs (CharZero (ResidueField V))
  have : IsPrincipalIdealRing V := w.isPrincipalIdealRing'
  have hs : Function.Surjective w.adicValuation :=
    IsDedekindDomain.HeightOneSpectrum.valuation_surjective K w.heightOneSpectrum
  exact ⟨w.adicValuation, normalized_of_eq V (Algebra.EssFiniteType.comp ℚ F w.ResidueField)
    h _ hs w.adicValuation_valuationSubring, w.adicValuation_valuationSubring.symm⟩

/-- Independence may be tested on functions in the closure, without
requiring the chosen functions to belong to the ground field. -/
theorem IndependentAt.divisor [IsGalois K A] {V : ValuationSubring A}
    {t : Fin d → A} (hi : IndependentAt V t) (hn : V ≠ ⊤)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) :
    ∃ v : Valuation K ℤᵐ⁰, IsHorizontalDivisor v ∧
      V.comap (algebraMap K A) = v.valuationSubring := by
  let T := V.comap (algebraMap K A)
  have hnt : T ≠ ⊤ := mt (eq_top_of_comap_eq_top V) hn
  obtain ⟨hc, s, _, hs⟩ := hi
  have : CharZero (ResidueField T) := RingHom.charZero
    (algebraMap (ResidueField T) (ResidueField V))
  have := normal_residueField K V
  have hl : d ≤ Algebra.trdeg ℚ (ResidueField T) :=
    dimension_of_coordinates hs (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _)
  have hu := trdeg_residue_lt T hnt
  rw [hd, Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at hu
  exact normalize_divisor T hnt (by rw [hu.antisymm hl, hd, Nat.cast_succ])

end Nyll.NeukirchUchida.Horizontal
