/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualTransitions
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClass

/-! # Integer relations between moving Abel points and an additive Čech equation -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  [IsSeparated c] [SmoothOfRelativeDimension 1 c]

omit [IsSeparated c] [SmoothOfRelativeDimension 1 c] in
/-- Vanishing of a representative is an explicit two-chart equation. -/
theorem tangent_quotient_zero_iff (V : C.TwoAffineOpenCover)
    (t : (deformationCharts K V c).A01) :
    (Submodule.Quotient.mk t : H1StructureSheaf c K V) = 0 ↔
      ∃ (a : (deformationCharts K V c).A0) (b : (deformationCharts K V c).A1),
        (deformationCharts K V c).ρ1 b - (deformationCharts K V c).ρ0 a = t := by
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    rw [TwoChartCech.Sections.cechDiff_apply, TwoChartCech.Cover.lineBundle_r0_apply,
      TwoChartCech.Cover.lineBundle_r1_apply, Units.val_one, _root_.one_mul] at h
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    refine ⟨(a, b), ?_⟩
    rw [TwoChartCech.Sections.cechDiff_apply, TwoChartCech.Cover.lineBundle_r0_apply,
      TwoChartCech.Cover.lineBundle_r1_apply, Units.val_one, _root_.one_mul]
    exact h

variable
  {ε : SchemeHomOver (𝟙 (Spec (.of K))) c} {D : RelativePic0Designation K c}
  (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  (hc : (hD.relativeGroupLaw (P := algEquivZeroGroupCut c ε)).IsCommutative)
  (aj : SchemeHomOver c D.toBase)

local notation "G" => hD.relativeGroupLaw (P := algEquivZeroGroupCut c ε)

/-- The same transition functions test all integer relations. -/
theorem abel_sum_iff_cech (haj : AbelDualClass hD aj) (V : C.TwoAffineOpenCover)
    {I : Type*} [Fintype I] (x : I → SchemeHomOver (𝟙 (Spec (.of K))) c)
    (v : ∀ i, TangentPoints c (x i).val K) (n : I → ℤ)
    (t : I → (deformationCharts K V c).A01)
    (h : ∀ i, ∃ r, GraphTransition V (v i) r ∧
      GraphTransition V (tangentConstant (x i)) (oneAddEpsMul K V c (t i) * r)) :
    (∑ i, n i • abelTangentPoint G hc aj (v i)) =
      ∑ i, n i • abelTangentPoint G hc aj (tangentConstant (x i)) ↔
      ∃ (a : (deformationCharts K V c).A0) (b : (deformationCharts K V c).A1),
        (deformationCharts K V c).ρ1 b - (deformationCharts K V c).ρ0 a =
          ∑ i, n i • t i := by
  obtain ⟨δ, hδ⟩ := exists_isDeformationClassMap c ε K V
  let q := (LinearMap.range (deformationCharts K V c).structureSheaf.cechDiff).mkQ
  have step (i : I) :
      tangentClass hD hc hδ (abelDifference G hc aj (x i) (v i)) = q (t i) := by
    obtain ⟨r, hr, ht⟩ := h i
    exact tangentClass_of_graph_transition hD hc aj haj hδ (x i) (v i) (t i) r hr ht
  rw [abelDifference_sum_iff, ← tangent_quotient_zero_iff,
    ← (tangentClass_injective hD hc hδ).eq_iff, map_zero, map_sum]
  change _ ↔ q (∑ i, n i • t i) = 0
  simp only [map_sum, map_zsmul, step]

end AlgebraicGeometry.RelPicard
