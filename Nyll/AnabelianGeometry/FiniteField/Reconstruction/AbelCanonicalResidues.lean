/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalSystems
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionEvaluation

/-! # Leading coefficients of canonical sections with two allowed simple poles -/

public section

namespace AlgebraicCurve.Divisor.IsCanonicalClass

open LSpace

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- A canonical section with at most one simple pole is regular. -/
theorem lSpace_add_point_eq (hw : IsCanonicalClass W) (P : Place K F) :
    LSpace (W + pt[P]) = LSpace W := by
  have hc := constantsAreBase_of_deg_eq_one P (IsCurveOver.deg_eq_one_of_isAlgClosed P)
  have : FiniteDimensional K (LSpace (0 : Divisor K F)) := by
    rw [hc]
    infer_instance
  have : FiniteDimensional K (LSpace (W + pt[P])) := finiteDimensional_lSpace _
  have hd : degree (W + pt[P]) = 2 * (genusFF K F : ℤ) - 1 := by
    rw [map_add, hw.1, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
      Nat.cast_one, mul_one]
    omega
  have h := ell_of_canonical_formula (hw.riemannRoch P) (W + pt[P]) hd.ge
  symm
  apply Submodule.eq_of_le_of_finrank_eq
    (lSpace_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)))
  change ell W = ell (W + pt[P])
  rw [hw.2]
  omega

/-- At two allowed poles, either leading coefficient vanishes exactly
when the section is already regular. -/
theorem evalAtPoint_pair_zero_iff (hw : IsCanonicalClass W) (P Q : Place K F)
    (f : LSpace (W + pt[P] + pt[Q])) :
    (evalAtPoint (W + pt[P] + pt[Q]) P f = 0 ↔ f.val ∈ LSpace W) ∧
    (evalAtPoint (W + pt[P] + pt[Q]) Q f = 0 ↔ f.val ∈ LSpace W) := by
  rw [evalAtPoint_zero_iff, evalAtPoint_zero_iff,
    show W + pt[P] + pt[Q] - pt[P] = W + pt[Q] by abel, add_sub_cancel_right,
    hw.lSpace_add_point_eq P, hw.lSpace_add_point_eq Q]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Normalizing at the second pole gives a nonzero leading coefficient
at the first pole. Both poles can vary. -/
theorem exists_normalized_pair (hw : IsCanonicalClass W) (P Q : Place K F) :
    ∃ f : LSpace (W + pt[P] + pt[Q]), evalAtPoint (W + pt[P] + pt[Q]) Q f = 1 ∧
      evalAtPoint (W + pt[P] + pt[Q]) P f ≠ 0 := by
  have hd : degree (W + pt[P] + pt[Q]) = 2 * (genusFF K F : ℤ) := by
    rw [map_add, map_add, hw.1, degree_single, degree_single,
      IsCurveOver.deg_eq_one_of_isAlgClosed P, IsCurveOver.deg_eq_one_of_isAlgClosed Q]
    omega
  have hr := ell_of_canonical_formula (hw.riemannRoch P) (W + pt[P] + pt[Q]) (by omega)
  have ht : ell (W + pt[P]) = genusFF K F := by
    change Module.finrank K (LSpace (W + pt[P])) = _
    rw [hw.lSpace_add_point_eq]
    exact hw.2
  obtain ⟨f, hf⟩ := exists_evalAtPoint_one_of_drop (W + pt[P] + pt[Q]) Q (by
    rw [add_sub_cancel_right]
    omega)
  refine ⟨f, hf, fun hz => ?_⟩
  obtain ⟨hp, hq⟩ := hw.evalAtPoint_pair_zero_iff P Q f
  exact one_ne_zero (hf.symm.trans (hq.mpr (hp.mp hz)))

/-- The two leading coefficients satisfy the same linear relation on
the whole space, determined by one normalized section. -/
theorem evalAtPoint_pair_relation (hw : IsCanonicalClass W) (P Q : Place K F)
    (f : LSpace (W + pt[P] + pt[Q])) (hf : evalAtPoint (W + pt[P] + pt[Q]) Q f = 1)
    (s : LSpace (W + pt[P] + pt[Q])) :
    evalAtPoint (W + pt[P] + pt[Q]) P s =
      evalAtPoint (W + pt[P] + pt[Q]) Q s * evalAtPoint (W + pt[P] + pt[Q]) P f := by
  let r := s - evalAtPoint (W + pt[P] + pt[Q]) Q s • f
  have hr : evalAtPoint (W + pt[P] + pt[Q]) Q r = 0 := by
    unfold r
    rw [map_sub, map_smul, hf, smul_eq_mul, mul_one, sub_self]
  obtain ⟨hp, hq⟩ := hw.evalAtPoint_pair_zero_iff P Q r
  have h := hp.mpr (hq.mp hr)
  unfold r at h
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  exact h

end AlgebraicCurve.Divisor.IsCanonicalClass
