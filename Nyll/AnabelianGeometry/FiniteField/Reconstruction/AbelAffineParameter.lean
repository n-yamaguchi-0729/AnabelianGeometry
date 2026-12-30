/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFieldSections
public import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-! # A section with one simple zero generates the affine point ideal -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)

variable [IsAlgClosed K] (U : M.C.Opens) [Nonempty U] (P : Place K F)
  (h : ⊤ ≤ (M.pointEquivPlace.symm P).val ⁻¹ᵁ U)

local notation "π" => affineMarkedSectionEvaluation M.toBase
  (Subtype.val (M.pointEquivPlace.symm P)) (Subtype.property (M.pointEquivPlace.symm P)) U h

private theorem evaluation_zero_iff (a : Γ(M.C, U)) :
    π a = 0 ↔ M.chartRead U a = 0 ∨ 0 < P.ord (M.chartRead U a) := by
  have hz : P.HasValue (M.chartRead U a) 0 ↔
      M.chartRead U a = 0 ∨ 0 < P.ord (M.chartRead U a) := by
    rw [P.hasValue_iff_vanishesAt_sub, map_zero, sub_zero, P.vanishesAt_iff]
  have hv := M.chartRead_hasValue U P h a
  exact ⟨fun e => hz.mp (e ▸ hv), fun e => hv.unique (hz.mpr e)⟩

/-- A uniformizer with no other zeros or poles in the chart generates
the kernel of evaluation on the entire chart. -/
theorem kernel_eq_span_parameter (t : Γ(M.C, U)) (hn : M.chartRead U t ≠ 0)
    (ht : P.ord (M.chartRead U t) = 1)
    (hu : ∀ R, (M.placeEquiv.symm R).val ∈ U → R ≠ P → R.ord (M.chartRead U t) = 0) :
    (let := algebraOfHom M.toBase U
     RingHom.ker (π).toRingHom = Ideal.span {t}) := by
  let := algebraOfHom M.toBase U
  apply le_antisymm
  · intro a ha
    have hz := (M.evaluation_zero_iff U P h a).mp (RingHom.mem_ker.mp ha)
    by_cases hzero : M.chartRead U a = 0
    · have e : a = 0 := M.chartRead_injective U (hzero.trans (map_zero _).symm)
      rw [e]
      exact Ideal.zero_mem _
    have hpos := hz.resolve_left hzero
    have reg (R : Place K F) (hr : (M.placeEquiv.symm R).val ∈ U) :
        M.chartRead U a / M.chartRead U t ∈ R.toValuationSubring := by
      rw [R.integral_iff_order, div_eq_mul_inv, R.ord_mul hzero (inv_ne_zero hn), R.ord_inv]
      rcases eq_or_ne R P with rfl | ne
      · rw [ht]
        omega
      · rw [hu R hr ne, neg_zero, add_zero]
        exact R.ord_nonneg_of_mem (M.chartRead_mem U a R hr)
    obtain ⟨b, hb⟩ := M.exists_chartRead U _ reg
    refine Ideal.mem_span_singleton'.mpr ⟨b, M.chartRead_injective U ?_⟩
    rw [map_mul, hb, div_mul_cancel₀ _ hn]
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply RingHom.mem_ker.mpr
    exact (M.evaluation_zero_iff U P h t).mpr (.inr (ht.symm ▸ zero_lt_one))

end AlgebraicCurve.CurveModel
