/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.DivisorRank
public import Nyll.NeukirchUchida.Horizontal.Divisors
public import Nyll.NeukirchUchida.Horizontal.Prolongation

/-! # Residue fields and full refinements of divisorial valuations -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IntermediateField IsLocalRing ValuationSubring AlgebraicCurve Rigid WithZero

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- A place with maximal possible residue dimension is a place on a
relative curve over lifts of a residue transcendence basis. -/
theorem residue_presentation [Algebra.EssFiniteType ℚ K] (V : ValuationSubring K)
    [CharZero (ResidueField V)]
    (hd : Algebra.trdeg ℚ (ResidueField V) + 1 = Algebra.trdeg ℚ K) :
    ∃ F : IntermediateField ℚ K, Algebra.EssFiniteType ℚ F ∧
      Algebra.trdeg F K = 1 ∧ V.valuation.IsTrivialOn F := by
  have := finTrdeg_residue V
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ (ResidueField V)
  have : Finite s := finite_of_isTranscendenceBasis hs
  choose u hu using fun i : s ↦ residue_surjective i.val
  obtain ⟨hi, ht⟩ := independent_lifts V (u := u) (by simp_rw [hu]; exact hs.1)
  let F := adjoin ℚ (Set.range (fun i ↦ (u i : K)))
  have : Algebra.EssFiniteType ℚ F := essFiniteType_iff.mpr
    (fg_adjoin_of_finite (Set.finite_range _))
  refine ⟨F, inferInstance, ?_, ht⟩
  apply Cardinal.eq_of_add_eq_add_left _ (trdeg_lt_aleph0 ℚ F)
  rw [trdeg_add_eq, ← hd, show Algebra.trdeg ℚ F = _ from
    (independent_trdeg hi).trans hs.cardinalMk_eq_trdeg]

/-- A discrete horizontal valuation with a full refinement has a finitely
generated residue field of transcendence degree one less. -/
theorem ValueBasis.divisor_residue [Algebra.EssFiniteType ℚ K]
    {V T : ValuationSubring K} [CharZero (ResidueField V)] [CharZero (ResidueField T)]
    (b : ValueBasis V 1) (hn : V ≠ ⊤) (h : T ≤ V)
    {x : Fin (d + 1) → Kˣ} (hx : ValueIndependent T x)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) :
    Algebra.EssFiniteType ℚ (ResidueField V) ∧ Algebra.trdeg ℚ (ResidueField V) = d := by
  have hlt := trdeg_residue_lt V hn
  rw [hd, Nat.cast_succ, Cardinal.lt_natCast_add_one_iff] at hlt
  have he := (hx.coarsening_lower h b).antisymm hlt
  obtain ⟨F, hfg, hF, hv⟩ := residue_presentation V (by rw [← he, hd, Nat.cast_succ])
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp ℚ F K
  obtain ⟨s, hs, hf, hsep⟩ := exists_separating_transcendental_of_trdeg_eq_one hF
  have := isCurveOver_of_transcendental hs hf hsep
  let w : Place F K := ⟨V, fun a ↦ (V.valuation_le_one_iff _).mp
    (Valuation.IsTrivialOn.valuation_algebraMap_le_one V.valuation a), hn, b.principal rfl hn⟩
  have : FiniteDimensional F w.ResidueField := IsCurveOver.finite_residueField w
  have : CharZero w.ResidueField := inferInstanceAs (CharZero (ResidueField V))
  exact ⟨Algebra.EssFiniteType.comp ℚ F w.ResidueField, he.symm⟩

variable {A : Type*} [Field A] [Algebra K A] {U : ValuationSubring A}

omit [CharZero K] in
/-- Refining a prolongation can be done with a prescribed refinement on
the base. The residue comparison is the one induced by the algebra map. -/
theorem refine_over (U : ValuationSubring A)
    (T : ValuationSubring (ResidueField (U.comap (algebraMap K A)))) :
    ∃ S : ValuationSubring A, S ≤ U ∧
      ∀ a : U.comap (algebraMap K A), (a : K) ∈ S.comap (algebraMap K A) ↔
        residue _ a ∈ T := by
  let V := U.comap (algebraMap K A)
  obtain ⟨R, hR⟩ := prolong (A := ResidueField U) T
  obtain ⟨S, hs, he, -⟩ := exists_refinement U R
  refine ⟨S, hs, fun a ↦ ?_⟩
  rw [← hR]
  exact he (U.comapHom (algebraMap K A) a)

omit [CharZero K] in
/-- A refinement with the expected integrality test has the prescribed
final residue field. -/
theorem residue_of_refinement {S V : ValuationSubring K}
    (T : ValuationSubring (ResidueField V)) (hle : S ≤ V)
    (he : ∀ a : V, (a : K) ∈ S ↔ residue V a ∈ T) :
    Nonempty (ResidueField S ≃+* ResidueField T) := by
  obtain ⟨S', hle', he', e, -⟩ := exists_refinement V T
  have h : S = S' := le_antisymm
    (fun a ha ↦ (he' ⟨a, hle ha⟩).mpr ((he ⟨a, hle ha⟩).mp ha))
    (fun a ha ↦ (he ⟨a, hle' ha⟩).mpr ((he' ⟨a, hle' ha⟩).mp ha))
  exact ⟨h.symm ▸ e⟩

/-- The arithmetic invariants at the restriction of a prolonged divisor. -/
theorem IsHorizontalDivisor.restriction {v : Valuation K ℤᵐ⁰} (hv : IsHorizontalDivisor v)
    {V : ValuationSubring K} (he : V = v.valuationSubring)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) :
    ∃ _ : CharZero (ResidueField V), Algebra.EssFiniteType ℚ (ResidueField V) ∧
      Algebra.trdeg ℚ (ResidueField V) = d := by
  subst V
  obtain ⟨_, _, hc, hf, ht⟩ := hv
  exact ⟨hc, hf, Cardinal.add_one_inj.mp (ht.trans (hd.trans (Nat.cast_succ _)))⟩

/-- Every prolongation of a horizontal divisor admits a full refinement
with number field residue and independent values on the original field. -/
theorem divisor_refinement {v : Valuation K ℤᵐ⁰} (hv : IsHorizontalDivisor v)
    (he : U.comap (algebraMap K A) = v.valuationSubring)
    (hd : Algebra.trdeg ℚ K = ↑(d + 1)) :
    ∃ S : ValuationSubring A, S ≤ U ∧ NumberField (ResidueField (S.comap (algebraMap K A))) ∧
      ∃ x : Fin (d + 1) → Kˣ, SquareIndependent (S.comap (algebraMap K A)) x := by
  obtain ⟨hs, _, hc, hfg, hdim⟩ := hv
  have hdeg : Algebra.trdeg ℚ (ResidueField v.valuationSubring) = d := by
    rw [← Cardinal.add_one_inj, hdim, hd, Nat.cast_succ]
  obtain ⟨T, hT, ⟨x, hx⟩, -⟩ := exists_integral_flag hdeg ∅ Set.finite_empty
  have hh : ∃ S : ValuationSubring A, S ≤ U ∧ ∀ a : v.valuationSubring,
      (a : K) ∈ S.comap (algebraMap K A) ↔ residue _ a ∈ T := by
    have hr := refine_over (K := K) U
    rw [he] at hr
    exact hr T
  obtain ⟨S, hle, hp⟩ := hh
  have hle' : S.comap (algebraMap K A) ≤ v.valuationSubring := by
    rw [← he]
    exact fun _ h ↦ hle h
  obtain ⟨e⟩ := residue_of_refinement T hle' hp
  exact ⟨S, hle, NumberField.of_ringEquiv _ _ e.symm, squareIndependent_refine hs T hle' hp hx⟩

end Nyll.NeukirchUchida.Horizontal
