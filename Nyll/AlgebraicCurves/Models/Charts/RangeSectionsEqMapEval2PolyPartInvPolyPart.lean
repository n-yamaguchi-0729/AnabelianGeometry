/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.FunctionFields.RangeAlgebraMapFunctionFieldEqIInf
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.GluedLines
import Nyll.AlgebraicCurves.Places.Rational.RatFuncEllSubEllEqGenusZero
import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroEqOrdAlgebraMap
import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.FinrankH0GluedLinesSectionsEqOneSubsingletonH1

/-! # Sections on the two affine charts of the rational function field

The punctured chart is obtained by clearing the pole at zero. On it, regularity
at infinity is precisely the degree bound for the inverse Laurent chart.
-/

@[expose] public section

open AlgebraicGeometry Polynomial LaurentPolynomial
open AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0OneH1Zero.TwoChartCech.GluedLinesMain
  (toLaurent_mem_polyPart toLaurent_trunc_of_mem_polyPart
    toLaurent_mul_T_mem_invPolyPart_iff_degree_lt)

universe u

namespace AlgebraicCurve.CurveModel

open RationalFunctionField

section Coordinates

variable {K : Type u} [Field K]

/-- Evaluation of Laurent polynomials at the rational function variable. -/
noncomputable abbrev readLaurent : LaurentPolynomial K →+* RatFunc K :=
  LaurentPolynomial.eval₂ (algebraMap K (RatFunc K)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

theorem readPolynomial (p : K[X]) :
    readLaurent (toLaurent p) = algebraMap K[X] (RatFunc K) p := by
  rw [LaurentPolynomial.eval₂_toLaurent]
  exact RatFunc.aeval_X_left_eq_algebraMap p

theorem readLaurent_injective : Function.Injective (readLaurent (K := K)) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (X : K[X])) _).mpr
  intro p q
  refine ⟨congrArg _, fun h => ?_⟩
  simp only [LaurentPolynomial.algebraMap_eq_toLaurent, readPolynomial] at h
  exact congrArg _ (RatFunc.algebraMap_injective K h)

variable [DecidableEq (RatFunc K)]

open AlgebraicCurves.Places.Rational.Proofs in
open RationalFunctionField_ell_sub_ell_eq_genus_zero.RRSol.RationalFunctionField
  (exists_eq_algebraMap_of_forall_ord_nonneg) in
theorem polynomialCriterion (g : RatFunc K) :
    (∀ v : Place K (RatFunc K), v ≠ placeInfty K → g ∈ v.toValuationSubring) ↔
      ∃ p : K[X], algebraMap K[X] (RatFunc K) p = g := by
  constructor
  · intro h
    by_cases z : g = 0
    · exact ⟨0, (map_zero _).trans z.symm⟩
    apply exists_eq_algebraMap_of_forall_ord_nonneg K z
    exact fun w => (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w).ord_nonneg_of_mem
      (h _ (placeInfty_ne_ofHeightOneSpectrum K w).symm)
  · rintro ⟨p, rfl⟩ v hv
    exact algebraMap_polynomial_mem_of_ne_placeInfty K hv p

open Classical in
private theorem coordinateOrder (v : Place K (RatFunc K)) (h : v ≠ placeInfty K) :
    v.ord RatFunc.X = if v = RationalFunctionField.placeOfPoint K 0 then 1 else 0 := by
  have value := ord_X_sub_C K 0 v
  simp only [map_zero, sub_zero, RatFunc.algebraMap_X, add_apply,
    Finsupp.single_eq_of_ne h, add_zero] at value
  split_ifs with eq
  · subst v
    rwa [Finsupp.single_eq_same] at value
  · rwa [Finsupp.single_eq_of_ne eq] at value

omit [DecidableEq (RatFunc K)] in
private theorem shifted (p : K[X]) (n : ℕ) :
    readLaurent (toLaurent p * T (-(n : ℤ))) =
      algebraMap K[X] (RatFunc K) p * (RatFunc.X : RatFunc K) ^ (-(n : ℤ)) := by
  rw [map_mul, readPolynomial, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem overlapCriterion (g : RatFunc K) :
    (∀ v : Place K (RatFunc K), v ≠ placeInfty K ∧ v ≠ RationalFunctionField.placeOfPoint K 0 →
      g ∈ v.toValuationSubring) ↔ g ∈ readLaurent.range := by
  constructor
  · intro h
    by_cases z : g = 0
    · exact ⟨0, (map_zero _).trans z.symm⟩
    let n := (-(RationalFunctionField.placeOfPoint K 0).ord g).toNat
    have clear : ∀ v : Place K (RatFunc K), v ≠ placeInfty K →
        g * RatFunc.X ^ (n : ℤ) ∈ v.toValuationSubring := by
      intro v hv
      have nz := zpow_ne_zero (n : ℤ) (RatFunc.X_ne_zero (K := K))
      apply (v.mem_iff_ord_nonneg (mul_ne_zero z nz)).mpr
      rw [v.ord_mul z nz, v.ord_zpow, coordinateOrder v hv]
      split_ifs with eq
      · subst v
        rw [mul_one]
        dsimp only [n]
        omega
      · rw [mul_zero, add_zero]
        exact v.ord_nonneg_of_mem (h v ⟨hv, eq⟩)
    obtain ⟨p, hp⟩ := (polynomialCriterion _).mp clear
    refine ⟨toLaurent p * T (-(n : ℤ)), ?_⟩
    rw [shifted, hp, mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  · rintro ⟨f, rfl⟩ v hv
    obtain ⟨n, p, hp⟩ := exists_T_pow f
    have hneg : (RatFunc.X : RatFunc K) ^ (-(n : ℤ)) ∈ v.toValuationSubring := by
      apply (v.mem_iff_ord_nonneg (zpow_ne_zero _ RatFunc.X_ne_zero)).mpr
      simpa only [v.ord_zpow, coordinateOrder v hv.1, ite_eq_right hv.2, mul_zero] using
        (le_refl (0 : ℤ))
    have repr : toLaurent p * T (-(n : ℤ)) = f := by
      rw [hp, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    rw [← repr, shifted]
    exact mul_mem (algebraMap_polynomial_mem_of_ne_placeInfty K hv.1 p) hneg

private theorem atInfinity (f : LaurentPolynomial K) :
    readLaurent f ∈ (placeInfty K).toValuationSubring ↔ f ∈ TwoChartCech.invPolyPart K := by
  obtain ⟨n, p, hp⟩ := exists_T_pow f
  have repr : toLaurent p * T (-(n : ℤ)) = f := by
    rw [hp, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
  have test := toLaurent_mul_T_mem_invPolyPart_iff_degree_lt p (n + 1)
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, repr] at test
  rw [test, ← repr, shifted]
  by_cases z : p = 0
  · subst p
    rw [map_zero, zero_mul, Polynomial.degree_zero]
    exact iff_of_true (zero_mem _) (WithBot.bot_lt_coe _)
  have nz := RatFunc.algebraMap_ne_zero z
  have hn := zpow_ne_zero (-(n : ℤ)) (RatFunc.X_ne_zero (K := K))
  rw [(placeInfty K).mem_iff_ord_nonneg (mul_ne_zero nz hn),
    (placeInfty K).ord_mul nz hn, ord_placeInfty_algebraMap z, (placeInfty K).ord_zpow,
    ord_placeInfty_X, Polynomial.degree_eq_natDegree z]
  change _ ↔ (p.natDegree : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ)
  exact Iff.trans (by omega : _ ↔ p.natDegree < n + 1) WithBot.coe_lt_coe.symm

end Coordinates

theorem range_sections_eq_map_eval2_polyPart_invPolyPart_of_coe_eq_compl
    (K : Type u) [Field K] [DecidableEq (RatFunc K)]
    (M : CurveModel K (RatFunc K)) (U V : M.C.Opens)
    [Nonempty U] [Nonempty V] [Nonempty (U ⊓ V : M.C.Opens)]
    (hUset : ((U : Set M.C)) = {(M.placeEquiv.symm (RationalFunctionField.placeInfty K)).val}ᶜ)
    (hVset : ((V : Set M.C)) =
      {(M.placeEquiv.symm (RationalFunctionField.placeOfPoint K 0)).val}ᶜ) :
    Function.Injective
        (LaurentPolynomial.eval₂ (algebraMap K (RatFunc K)) (Units.mk0 (RatFunc.X : RatFunc K)
          RatFunc.X_ne_zero)) ∧
      ((M.ffEquiv.symm : M.C.functionField ≃+* RatFunc K).toRingHom.comp
          (algebraMap Γ(M.C, U) M.C.functionField)).range =
        ((TwoChartCech.polyPart K).toSubring).map
          (LaurentPolynomial.eval₂ (algebraMap K (RatFunc K)) (Units.mk0 (RatFunc.X : RatFunc K)
            RatFunc.X_ne_zero)) ∧
      ((M.ffEquiv.symm : M.C.functionField ≃+* RatFunc K).toRingHom.comp
          (algebraMap Γ(M.C, V) M.C.functionField)).range =
        ((TwoChartCech.invPolyPart K).toSubring).map
          (LaurentPolynomial.eval₂ (algebraMap K (RatFunc K)) (Units.mk0 (RatFunc.X : RatFunc K)
            RatFunc.X_ne_zero)) ∧
      ((M.ffEquiv.symm : M.C.functionField ≃+* RatFunc K).toRingHom.comp
          (algebraMap Γ(M.C, U ⊓ V) M.C.functionField)).range =
        (LaurentPolynomial.eval₂ (algebraMap K (RatFunc K))
          (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero)).range := by
  have away (W : M.C.Opens) (p : Place K (RatFunc K))
      (eq : (W : Set M.C) = {(M.placeEquiv.symm p).val}ᶜ) (w : Place K (RatFunc K)) :
      (M.placeEquiv.symm w).val ∈ W ↔ w ≠ p := by
    change (M.placeEquiv.symm w).val ∈ (W : Set M.C) ↔ _
    rw [eq, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.val_inj,
      M.placeEquiv.symm.injective.eq_iff]
  have punctured (g : RatFunc K) :
      g ∈ (M.ffEquiv.symm.toRingHom.comp (algebraMap Γ(M.C, U ⊓ V) M.C.functionField)).range ↔
        g ∈ readLaurent.range := by
    rw [M.mem_sectionRange_iff, ← overlapCriterion]
    simp only [TopologicalSpace.Opens.mem_inf, away U _ hUset, away V _ hVset]
  refine ⟨readLaurent_injective, ?_, ?_, Subring.ext punctured⟩
  · ext g
    rw [M.mem_sectionRange_iff]
    simp only [away U _ hUset]
    rw [polynomialCriterion]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨toLaurent p, toLaurent_mem_polyPart p, readPolynomial p⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨trunc f, (readPolynomial _).symm.trans (congrArg readLaurent
        (toLaurent_trunc_of_mem_polyPart hf))⟩
  · ext g
    rw [M.mem_sectionRange_iff]
    simp only [away V _ hVset]
    constructor
    · intro h
      obtain ⟨f, eq⟩ := (overlapCriterion g).mp fun v hv => h v hv.2
      refine ⟨f, (atInfinity f).mp ?_, eq⟩
      rw [eq]
      exact h _ (placeOfPoint_ne_placeInfty K 0).symm
    · rintro ⟨f, hf, rfl⟩ v hv
      by_cases inf : v = placeInfty K
      · exact inf.symm ▸ (atInfinity f).mpr hf
      · exact (overlapCriterion _).mpr ⟨f, rfl⟩ v ⟨inf, hv⟩

end AlgebraicCurve.CurveModel
