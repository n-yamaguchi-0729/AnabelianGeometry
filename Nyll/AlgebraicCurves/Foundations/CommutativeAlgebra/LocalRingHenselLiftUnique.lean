/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion
public import Nyll.AlgebraicCurves.Places.Completion

/-! # Normalization and integral trace for completions of places -/

@[expose] public section

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace IsLocalRing_hensel_lift_unique.AlgebraicCurve.Place

open _root_.AlgebraicCurve _root_.AlgebraicCurve.Place
open IsDedekindDomain IsLocalRing WithZero
open scoped Valued WithZero

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

private theorem primitive {a b : ℤ} (ha : 0 ≤ a) (h : a * b = 1) : a = 1 :=
  Int.eq_one_of_dvd_one ha ⟨b, h.symm⟩

private theorem unit_test (V : Place K F) (y : V.adicCompletionIntegers) :
    IsUnit y ↔ Valued.v (y : V.adicCompletion) = 1 :=
  (HeightOneSpectrum.adicCompletionIntegers.integers F
    V.heightOneSpectrum).isUnit_iff_valuation_eq_one

section

variable (V : Place K F)

/-- Express a point of value exp(1) in the DVR normal form. Its exponent
forces the negative logarithm of the prime element to divide one. -/
theorem valued_coe_irreducible_adicCompletionIntegers
    {π : V.adicCompletionIntegers} (hπ : Irreducible π) :
    Valued.v (π : V.adicCompletion) = exp (-1 : ℤ) := by
  obtain ⟨x, hx⟩ := V.heightOneSpectrum.valuedAdicCompletion_surjective F (exp (1 : ℤ))
  have nz : x ≠ 0 := by
    intro e
    rw [e, map_zero] at hx
    exact exp_ne_zero hx.symm
  obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ nz
  rw [h, Units.smul_def, Algebra.smul_def] at hx
  change Valued.v ((u.val : V.adicCompletion) * (π : V.adicCompletion) ^ n) = _ at hx
  rw [map_mul, (unit_test V _).mp u.isUnit, one_mul, map_zpow₀] at hx
  have eq := congrArg WithZero.log hx
  rw [log_zpow, smul_eq_mul, log_exp] at eq
  have nonzero : Valued.v (π : V.adicCompletion) ≠ 0 :=
    (map_ne_zero (Valued.v (R := V.adicCompletion))).mpr fun h => hπ.ne_zero (Subtype.ext h)
  have bound := (log_le_log nonzero one_ne_zero).mpr
    (show Valued.v (π : V.adicCompletion) ≤ 1 from π.property)
  rw [log_one] at bound
  have one := primitive (neg_nonneg.mpr bound) (b := -n)
    (by rw [neg_mul_neg, mul_comm, eq])
  rw [← exp_log nonzero, show log (Valued.v (π : V.adicCompletion)) = -1 by omega]

end

variable (F) [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F'] (W : Place K F')

theorem ramificationIndex_eq_one_of_comap_surjective
    (hsurj : Function.Surjective (kw_ffgc_adicCompletionComap F W)) :
    W.ramificationIndex F = 1 := by
  obtain ⟨x, hx⟩ := (W.heightOneSpectrum.valuedAdicCompletion_surjective F').comp hsurj (exp
    (1 : ℤ))
  change Valued.v (kw_ffgc_adicCompletionComap F W x) = _ at hx
  have h := congrArg WithZero.log hx
  rw [valued_adicCompletionComap, log_pow, nsmul_eq_mul, log_exp] at h
  exact_mod_cast primitive (Int.natCast_nonneg _) h

scoped instance kw_ffgc_isLocalHom_adicCompletionComapIntegers :
    IsLocalHom (kw_ffgc_adicCompletionComapIntegers F W) where
  map_nonunit x hx := by
    rw [unit_test, adicCompletionComapIntegers_coe, valued_adicCompletionComap] at hx
    exact (unit_test _ _).mpr
      ((pow_eq_one_iff_of_nonneg zero_le (W.ramificationIndex_pos (F := F)).ne').mp hx)

theorem adicCompletionComapIntegers_mem_maximalIdeal
    {x : (W.restrict F).adicCompletionIntegers}
    (hx : x ∈ maximalIdeal (W.restrict F).adicCompletionIntegers) :
    kw_ffgc_adicCompletionComapIntegers F W x ∈ maximalIdeal W.adicCompletionIntegers := by
  rw [mem_maximalIdeal] at hx ⊢
  exact fun h => hx (isUnit_of_map_unit (kw_ffgc_adicCompletionComapIntegers F W) x h)

scoped instance kw_ffgc_isIntegrallyClosed_adicCompletionIntegers :
    IsIntegrallyClosed (W.restrict F).adicCompletionIntegers :=
  inferInstanceAs (IsIntegrallyClosed
    ((W.restrict F).heightOneSpectrum.adicCompletionIntegers F))

scoped instance kw_ffgc_faithfulSMul_adicCompletionComapIntegers :
    FaithfulSMul (W.restrict F).adicCompletionIntegers W.adicCompletionIntegers where
  eq_of_smul_eq_smul {a b} h := by
    apply adicCompletionComapIntegers_injective F W
    have e := h (1 : W.adicCompletionIntegers)
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at e
    exact e

scoped instance kw_ffgc_isTorsionFree_adicCompletionComapIntegers :
    Module.IsTorsionFree (W.restrict F).adicCompletionIntegers W.adicCompletionIntegers :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)

theorem isClosed_intermediateField_of_finiteDimensional
    (E : IntermediateField (W.restrict F).adicCompletion W.adicCompletion)
    [FiniteDimensional (W.restrict F).adicCompletion E] :
    IsClosed (E : Set W.adicCompletion) := by
  let := kw_ffgc_rankOne_adicCompletion (W.restrict F)
  let : NontriviallyNormedField (W.restrict F).adicCompletion :=
    Valued.toNontriviallyNormedField (W.restrict F).adicCompletion ℤᵐ⁰
  exact Submodule.isClosed_of_finiteDimensional E.toSubalgebra.toSubmodule

theorem adjoin_adicCompletion_eq_top_of_denseSubset {ζ : W.adicCompletion}
    (hint : IsIntegral (W.restrict F).adicCompletion ζ)
    (hsubset : ∀ x : F', algebraMap F' W.adicCompletion x
      ∈ IntermediateField.adjoin (W.restrict F).adicCompletion {ζ}) :
    Algebra.adjoin (W.restrict F).adicCompletion {ζ} = ⊤ := by
  have : FiniteDimensional (W.restrict F).adicCompletion
      (IntermediateField.adjoin (W.restrict F).adicCompletion {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
  apply top_unique
  intro z _
  exact (HeightOneSpectrum.denseRange_algebraMap F' W.heightOneSpectrum).induction_on z
    (isClosed_intermediateField_of_finiteDimensional F W
      (IntermediateField.adjoin (W.restrict F).adicCompletion {ζ})) hsubset

theorem finrank_adicCompletion_le_global_degree [FiniteDimensional F F'] :
    Module.finrank (W.restrict F).adicCompletion W.adicCompletion ≤ Module.finrank F F' :=
  finrank_completion_le F W

theorem completionTrace_mem_integers [FiniteDimensional F F']
    [Algebra.IsSeparable (W.restrict F).adicCompletion W.adicCompletion]
    (x : W.adicCompletion) (hx : x ∈ W.adicCompletionIntegers) :
    kw_ffgc_completionTrace F W x ∈ (W.restrict F).adicCompletionIntegers := by
  have : Algebra.IsAlgebraic (W.restrict F).adicCompletion W.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  let i := IsScalarTower.toAlgHom (W.restrict F).adicCompletionIntegers
    W.adicCompletionIntegers W.adicCompletion
  have integral := (isIntegral_adicCompletionIntegers_of_algebraic F W ⟨x, hx⟩).map i
  have trace : IsIntegral (W.restrict F).adicCompletionIntegers
      (Algebra.trace (W.restrict F).adicCompletion W.adicCompletion x) :=
    Algebra.isIntegral_trace integral
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp trace
  exact (show (a : (W.restrict F).adicCompletion) = kw_ffgc_completionTrace F W x from ha) ▸
    a.property

end IsLocalRing_hensel_lift_unique.AlgebraicCurve.Place
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
