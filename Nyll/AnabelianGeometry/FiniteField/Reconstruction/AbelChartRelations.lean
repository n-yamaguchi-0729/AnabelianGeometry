/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelChartBoundary

/-! # Integer combinations of prescribed simple principal parts -/

public section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  (M : CurveModel K F) (V : M.C.TwoAffineOpenCover)
  [Nonempty V.U0] [Nonempty V.U1] [Nonempty (V.U0 ⊓ V.U1 : M.C.Opens)]

local notation "A" => V.cover M.toBase

/-- Repeated points present no ambiguity. Their local coefficients are summed. -/
theorem chart_sum_iff_parts {I : Type*} [Fintype I] (P : I → Place K F)
    (e : I → K) (z : I → (A).A01) (n : I → ℤ)
    (h0 : ∀ i, (M.placeEquiv.symm (P i)).val ∉ V.U0)
    (h1 : ∀ i R, (M.placeEquiv.symm R).val ∈ V.U1 →
      M.chartRead (V.U0 ⊓ V.U1) (z i) -
        algebraMap K F (Finsupp.single (P i) (e i) R) / R.uniformizer ∈ R.toValuationSubring) :
    let u := ∑ i, Finsupp.single (P i) (n i • e i)
    (∃ a b, (A).ρ1 b - (A).ρ0 a = ∑ i, n i • z i) ↔
      ∃ r : F, ∀ R : Place K F,
        r - algebraMap K F (u R) / R.uniformizer ∈ R.toValuationSubring := by
  intro u
  apply M.chart_boundary_iff_principal_parts V
  · intro R hr
    unfold u
    rw [sum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (fun eq => h0 i (eq ▸ hr))
  · intro R hr
    unfold u
    erw [map_sum, sum_apply, map_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    have he : Finsupp.single (P i) (n i • e i) R = n i • Finsupp.single (P i) (e i) R := by
      rw [← Finsupp.smul_single, smul_apply]
    erw [he, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_div_assoc, ← mul_sub]
    exact mul_mem (intCast_mem _ _) (h1 i R hr)

end AlgebraicCurve.CurveModel
