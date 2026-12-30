/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualKernel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTensorComparison
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityPullbackMulIso
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints

/-! # Identifying the infinitesimal Abel difference by the two graph ideals -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  [IsSeparated c] [SmoothOfRelativeDimension 1 c]
  {ε : SchemeHomOver (𝟙 (Spec (.of K))) c} {D : RelativePic0Designation K c}
  (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  (hc : (hD.relativeGroupLaw (P := algEquivZeroGroupCut c ε)).IsCommutative)
  (aj : SchemeHomOver c D.toBase)

local notation "G" => hD.relativeGroupLaw (P := algEquivZeroGroupCut c ε)

/-- Evaluation of the universal bundle on dual-number tests. -/
def AbelDualClass : Prop :=
  ∀ x : SchemeHomOver (specMap K (DualNumber K)) c,
    Nonempty ((hD.poincare.pullbackAlong (postComp aj x)).L ≅
      (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c (specMap K (DualNumber K) ≫ ε.val)
          (g := specMap K (DualNumber K))
          (by rw [Category.assoc, ε.property, Category.comp_id])).idealModule)

/-- The ideal of the graph of an infinitesimal point. -/
abbrev tangentIdeal {pt : Spec (.of K) ⟶ C} (v : TangentPoints c pt K) :=
  (graphOver c v.val (g := specMap K (DualNumber K)) v.property.1).ker.module

omit [IsSeparated c] [SmoothOfRelativeDimension 1 c] in
private theorem abel_difference_product (x : SchemeHomOver (𝟙 (Spec (.of K))) c)
    (v : TangentPoints c x.val K) :
    let P := fun y : (G).AlgPoints hc (DualNumber K) =>
      (hD.poincare.pullbackAlong (AlgPoints.toPoint y)).L
    Nonempty (P (abelTangentPoint G hc aj v) ≅
      P (abelDifference G hc aj x v).val ⊗ P (abelTangentPoint G hc aj (tangentConstant x))) := by
  intro P
  let a := abelTangentPoint G hc aj v
  let b := abelTangentPoint G hc aj (tangentConstant x)
  have h : Nonempty (P (a - b + b) ≅ P (a - b) ⊗ P b) :=
    hD.nonempty_pullbackAlong_mul_iso (P := algEquivZeroGroupCut c ε) _
      (AlgPoints.toPoint (a - b)) (AlgPoints.toPoint b)
  rw [sub_add_cancel] at h
  exact h

/-- The moving ideal tensored with the Poincaré representative is the constant ideal. -/
theorem abel_difference_graph_ideal (haj : AbelDualClass hD aj)
    (x : SchemeHomOver (𝟙 (Spec (.of K))) c) (v : TangentPoints c x.val K) :
    let y := tangentKernelPoint G hc (abelDifference G hc aj x v)
    Nonempty (tangentIdeal (tangentConstant x) ≅
      (hD.kernelRepresentative K y.val y.property).val.L ⊗ tangentIdeal v) := by
  intro y
  let t := specMap K (DualNumber K)
  let u : SchemeHomOver t c := ⟨v.val, v.property.1⟩
  let w : SchemeHomOver t c := ⟨(tangentConstant x).val, (tangentConstant x).property.1⟩
  let b : SchemeHomOver t c := ⟨t ≫ ε.val, by rw [Category.assoc, ε.property, Category.comp_id]⟩
  obtain ⟨i⟩ := haj u
  obtain ⟨j⟩ := haj w
  obtain ⟨e⟩ := abel_difference_product hD hc aj x v
  exact Scheme.Modules.graph_ideal_ratio
    (RelEffCartierDiv.ofPoint c w.val w.property).isInvertible_I
    (RelEffCartierDiv.ofPoint c u.val u.property).isInvertible_I
    (RelEffCartierDiv.ofPoint c b.val b.property).isInvertible_I i j e

end AlgebraicGeometry.RelPicard
