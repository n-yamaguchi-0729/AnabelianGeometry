/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualPoints
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber

/-! # The dual-number kernel and the Abel difference -/

@[expose] public noncomputable section

open CategoryTheory NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw

namespace AlgebraicGeometry.RelPicard

universe u

variable {K : Type u} [Field K] {C J : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  {f : J ⟶ Spec (.of K)} (G : RelativeGroupLaw K f) (hc : G.IsCommutative)

/-- The additive kernel of reduction of points over the dual numbers. -/
abbrev tangentKernel : AddSubgroup (G.AlgPoints hc (DualNumber K)) :=
  (AlgPoints.map (TrivSqZeroExt.fstHom K K K) :
    G.AlgPoints hc (DualNumber K) →+ G.AlgPoints hc K).ker

/-- The literal scheme-valued point together with its kernel condition. -/
def tangentKernelPoint (x : tangentKernel G hc) :
    {z : SchemeHomOver (Scheme.TwoAffineOpenCover.specMap K (DualNumber K)) f //
      dualNumberReduction K K ≫ z.val =
        (G.one (Scheme.TwoAffineOpenCover.specMap K K)).val} :=
  ⟨AlgPoints.toPoint x.val, congrArg
    (fun a : G.AlgPoints hc K => (AlgPoints.toPoint a).val)
    (show AlgPoints.map (TrivSqZeroExt.fstHom K K K) x.val = 0 from x.property)⟩

theorem tangentKernelPoint_injective : Function.Injective (tangentKernelPoint G hc) := by
  intro x y h
  have he := congrArg Subtype.val h
  exact Subtype.ext (AlgPoints.toPoint_injective he)

variable (aj : SchemeHomOver c f) (x : SchemeHomOver (𝟙 (Spec (.of K))) c)

/-- Changing a point to its first-order deformation preserves the reduction. -/
def abelDifference (v : TangentPoints c x.val K) : tangentKernel G hc := by
  refine ⟨abelTangentPoint G hc aj v - abelTangentPoint G hc aj (tangentConstant x), ?_⟩
  change AlgPoints.map (TrivSqZeroExt.fstHom K K K) _ = 0
  rw [map_sub, sub_eq_zero]
  apply AlgPoints.toPoint_injective
  apply Subtype.ext
  change SquareZero.basePoint K K ≫ v.val ≫ aj.val =
    SquareZero.basePoint K K ≫ (tangentConstant x).val ≫ aj.val
  rw [← Category.assoc, ← Category.assoc, v.property.2, (tangentConstant x).property.2]

theorem abelDifference_val (v : TangentPoints c x.val K) :
    (abelDifference G hc aj x v).val =
      abelTangentPoint G hc aj v - abelTangentPoint G hc aj (tangentConstant x) := rfl

theorem abelDifference_sum_iff {I : Type*} [Fintype I]
    (p : I → SchemeHomOver (𝟙 (Spec (.of K))) c) (n : I → ℤ)
    (v : ∀ i, TangentPoints c (p i).val K) :
    (∑ i, n i • abelTangentPoint G hc aj (v i)) =
      ∑ i, n i • abelTangentPoint G hc aj (tangentConstant (p i)) ↔
    ∑ i, n i • abelDifference G hc aj (p i) (v i) = 0 := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hi := (tangentKernel G hc).subtype_injective
  rw [← hi.eq_iff, map_sum, map_zero]
  simp only [map_zsmul, AddSubgroup.subtype_apply, abelDifference_val, smul_sub]

end AlgebraicGeometry.RelPicard
