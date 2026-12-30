/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceOrdSubEqOneHasValueCurve
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionEvaluation
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-! # Uniformizers normalized simultaneously along a finite set of places -/

public section

namespace AlgebraicCurve

universe u

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- The parameter has the same leading coefficient as the chosen uniformizer
and is a unit at all other marked places. -/
theorem exists_normalized_parameter (S : Finset (Place K F)) (P : Place K F) (hp : P ∈ S) :
    ∃ t : F, t ≠ 0 ∧ P.ord t = 1 ∧ P.HasValue (P.uniformizer / t) 1 ∧
      ∀ R ∈ S, R ≠ P → R.ord t = 0 := by
  classical
  have : Infinite (Place K F) := IsCurveOver.infinite_places P
  obtain ⟨Q, hq⟩ := Infinite.exists_notMem_finset S
  let m : ℤ := 2 * (genusFF K F : ℤ) + S.card
  let E : Divisor K F := Finsupp.single Q m - Finsupp.single P 1
  have size : 2 * (genusFF K F : ℤ) + S.card ≤ E.degree + 1 := by
    unfold E m
    rw [map_sub, Divisor.degree_single, Divisor.degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one, mul_one, sub_add_cancel]
  have ep : E P = -1 := by
    have hne : Q ≠ P := fun h => hq (h.symm ▸ hp)
    unfold E
    rw [sub_apply, Finsupp.single_eq_of_ne hne.symm,
      Finsupp.single_eq_same, zero_sub]
  obtain ⟨_, hrr⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  obtain ⟨t, _, he⟩ := weighted_interpolation_of_dimension_formula hrr E S
    (fun R => R.uniformizer ^ E R) (fun R _ => LSpace.local_weight E R) size (fun _ => 1)
  have h := he P hp
  rw [ep, zpow_neg_one] at h
  have hn : t ≠ 0 := right_ne_zero_of_mul (h.ne_zero one_ne_zero)
  have ho := h.ord_eq_zero one_ne_zero
  rw [P.ord_mul (inv_ne_zero P.uniformizer_ne_zero) hn, P.ord_inv, P.ord_uniformizer] at ho
  refine ⟨t, hn, by omega, ?_, fun R hr hrp => ?_⟩
  · have hi := h.inv one_ne_zero
    rw [inv_one, mul_inv_rev, inv_inv, mul_comm, ← div_eq_mul_inv] at hi
    exact hi
  · have hne : R ≠ Q := fun h => hq (h ▸ hr)
    have e := he R hr
    have er : E R = 0 := by
      unfold E
      rw [sub_apply, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hrp, sub_zero]
    rw [er, zpow_zero, one_mul] at e
    exact e.ord_eq_zero one_ne_zero

end AlgebraicCurve
