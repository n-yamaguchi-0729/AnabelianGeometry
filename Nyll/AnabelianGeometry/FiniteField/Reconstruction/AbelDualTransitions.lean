/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualGraph
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDeformationMap
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFrameRatio

/-! # The Čech class of two graph ideals with prescribed local equations -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  [IsSeparated c] [SmoothOfRelativeDimension 1 c]

/-- Two frames for the graph ideal and their actual transition on the overlap. -/
def GraphTransition (V : C.TwoAffineOpenCover)
    {pt : Spec (.of K) ⟶ C} (v : TangentPoints c pt K)
    (r : (deformationCharts (DualNumber K) V c).A01) : Prop :=
  let L := tangentIdeal v
  let W := V.pullback c (DualNumber K)
  ∃ (a : Γ(L, W.U0)) (b : Γ(L, W.U1)),
    Scheme.Modules.IsFrameOn a W.U0 ∧ Scheme.Modules.IsFrameOn b W.U1 ∧
    L.presheaf.map (homOfLE inf_le_right).op b =
      (show Γ(pullback c (specMap K (DualNumber K)), W.U0 ⊓ W.U1) from r) •
        L.presheaf.map (homOfLE inf_le_left).op a

variable
  {ε : SchemeHomOver (𝟙 (Spec (.of K))) c} {D : RelativePic0Designation K c}
  (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  (hc : (hD.relativeGroupLaw (P := algEquivZeroGroupCut c ε)).IsCommutative)
  (aj : SchemeHomOver c D.toBase)

local notation "G" => hD.relativeGroupLaw (P := algEquivZeroGroupCut c ε)

/-- If the ratio of the constant and moving graph equations is 1 + εt, the
Abel difference is represented by t. -/
theorem tangentClass_of_graph_transition (haj : AbelDualClass hD aj)
    {V : C.TwoAffineOpenCover} {δ : RigKerDualNumber c ε K → H1StructureSheaf c K V}
    (hδ : IsDeformationClassMap c ε K V δ)
    (x : SchemeHomOver (𝟙 (Spec (.of K))) c) (v : TangentPoints c x.val K)
    (t : (deformationCharts K V c).A01) (r : (deformationCharts (DualNumber K) V c).A01)
    (hr : GraphTransition V v r)
    (ht : GraphTransition V (tangentConstant x) (oneAddEpsMul K V c t * r)) :
    tangentClass hD hc hδ (abelDifference G hc aj x v) = Submodule.Quotient.mk t := by
  obtain ⟨e⟩ := abel_difference_graph_ideal hD hc aj haj x v
  obtain ⟨s, s', hs, hs', hr⟩ := hr
  obtain ⟨u, u', hu, hu', ht⟩ := ht
  obtain ⟨a, b, ha, hb, eq⟩ := Scheme.Modules.exists_frames_of_transition_ratio
    e hs hs' hu hu' r (oneAddEpsMul K V c t) hr ht
  let y := tangentKernelPoint G hc (abelDifference G hc aj x v)
  exact hδ (hD.kernelRepresentative K y.val y.property) a b t ha hb eq

end AlgebraicGeometry.RelPicard
