/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionZeroDivisor

/-! # A section with prescribed leading coefficient and a section with a simple zero -/

public section

universe u

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F] {D : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

theorem exists_unit_section (hd : 2 * (genusFF K F : ℤ) ≤ D.degree) (P : Place K F) :
    ∃ f : LSpace D, evalAtPoint D P f = 1 := by
  have he : degree (D - pt[P]) = D.degree - 1 := by
    rw [map_sub, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have h₁ := ell_of_canonical_formula hw D (by omega)
  have h₂ := ell_of_canonical_formula hw (D - pt[P]) (by omega)
  exact exists_evalAtPoint_one_of_drop D P (by omega)

theorem exists_simple_zero_section (hd : 2 * (genusFF K F : ℤ) + 1 ≤ D.degree)
    (P : Place K F) :
    ∃ f : LSpace D, f.val ≠ 0 ∧ (divOf (K := K) f.val + D) P = 1 := by
  have he : degree (D - pt[P]) = D.degree - 1 := by
    rw [map_sub, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  obtain ⟨f, hf⟩ := exists_unit_section (D := D - pt[P]) (by omega) P
  have hm : f.val ∈ LSpace D :=
    lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)) f.property
  obtain ⟨hn, hz⟩ := effective_coeff_of_eval_ne_zero (hf.trans_ne one_ne_zero)
  refine ⟨⟨f.val, hm⟩, hn, ?_⟩
  change (divOf (K := K) f.val + D) P = 1
  rw [← add_sub_assoc, sub_apply, Finsupp.single_eq_same] at hz
  exact sub_eq_zero.mp hz

end AlgebraicCurve.Divisor
