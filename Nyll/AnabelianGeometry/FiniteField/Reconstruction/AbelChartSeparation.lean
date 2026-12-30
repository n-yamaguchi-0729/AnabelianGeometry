/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelChartSurjection
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionEvaluation

/-! # Injectivity of a chart containing a very ample system -/

public section

namespace AlgebraicCurve.Constructible

open Divisor LSpace

variable {K F I : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] {S : Finset F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Away from the support of the divisor, the choice of local parameter
does not affect evaluation. -/
theorem eval_eq_evalAt {D : Divisor K F} {P : Place K F} (hp : D P = 0) (f : LSpace D) :
    evalAtPoint D P f = P.evalAt f.val := by
  have h := evalAtPoint_value P f
  rw [hp, zpow_zero, one_mul] at h
  exact h.unique ⟨h.mem, (P.algebraMap_evalAt (rational K P) h.mem).symm⟩

variable [Algebra.EssFiniteType K F]

theorem eval_separates {D : Divisor K F} (hd : 2 * (genusFF K F : ℤ) + 1 ≤ D.degree)
    {P Q : Place K F} (h : evalAtPoint D P = evalAtPoint D Q) : P = Q := by
  by_contra hn
  have hd₁ : degree (D - pt[P]) = degree D - 1 := by
    rw [map_sub, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  have hd₂ : degree (D - pt[P] - pt[Q]) = degree D - 2 := by
    rw [map_sub, hd₁, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]
    omega
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have h₁ := ell_of_canonical_formula hw (D - pt[P]) (by omega)
  have h₂ := ell_of_canonical_formula hw (D - pt[P] - pt[Q]) (by omega)
  obtain ⟨f, hf⟩ := exists_evalAtPoint_one_of_drop (D - pt[P]) Q (by omega)
  have hm : f.val ∈ LSpace D :=
    lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)) f.property
  let g : LSpace D := ⟨f.val, hm⟩
  have hz : evalAtPoint D P g = 0 := (evalAtPoint_zero_iff P g).mpr f.property
  have he : (D - pt[P]) Q = D Q := by
    rw [sub_apply, Finsupp.single_eq_of_ne (Ne.symm hn), sub_zero]
  have he' : evalAtPoint (D - pt[P]) Q f = evalAtPoint D Q g :=
    evalAtPoint_eq_of_coeff he f.property hm rfl
  rw [← h, hz, hf] at he'
  exact one_ne_zero he'

theorem character_injective {R : Place K F} (hr : R.uniformizer⁻¹ ∈ S)
    {D : Divisor K F} (hd : 2 * (genusFF K F : ℤ) + 1 ≤ D.degree)
    (hR : ∀ P, P ≠ R → D P = 0) (b : Module.Basis I K (LSpace D))
    (hb : ∀ i, (b i).val ∈ S) : Function.Injective (character K S) := by
  intro P Q h
  refine Subtype.ext (eval_separates hd ?_)
  apply b.ext
  intro i
  rw [eval_eq_evalAt (hR _ (chart_ne_pole hr P)), eval_eq_evalAt (hR _ (chart_ne_pole hr Q))]
  exact DFunLike.congr_fun h ⟨(b i).val, Algebra.subset_adjoin (hb i)⟩

end AlgebraicCurve.Constructible
