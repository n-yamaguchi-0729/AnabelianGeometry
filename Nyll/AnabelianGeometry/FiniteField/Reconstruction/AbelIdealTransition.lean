/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIdealFrame
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDualTransitions
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule

/-! # Computing the overlap transition from an affine graph equation -/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

namespace Scheme.IdealSheafData

open AlgebraicGeometry.Scheme.Modules

/-- A unit ideal on the first chart and a specified generator on the second
chart produce a transition equal to the restriction of the generator. -/
theorem exists_transition_of_span {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : Modules.IsInvertible I.module) (V : X.TwoAffineOpenCover) (g : Γ(X, V.U1))
    (h0 : I.ideal ⟨V.U0, V.isAffineOpen_U0⟩ = ⊤)
    (h1 : I.ideal ⟨V.U1, V.isAffineOpen_U1⟩ = Ideal.span {g}) :
    ∃ (a : Γ(I.module, V.U0)) (b : Γ(I.module, V.U1)),
      IsFrameOn a V.U0 ∧ IsFrameOn b V.U1 ∧
      I.module.presheaf.map (homOfLE inf_le_right).op b =
        (X.presheaf.map (homOfLE (inf_le_right : V.U0 ⊓ V.U1 ≤ V.U1)).op g) •
          I.module.presheaf.map (homOfLE inf_le_left).op a := by
  obtain ⟨a, ha, ea⟩ := exists_frame_of_span hI ⟨V.U0, V.isAffineOpen_U0⟩ 1
    (h0.trans Ideal.span_singleton_one.symm)
  obtain ⟨b, hb, eb⟩ := exists_frame_of_span hI ⟨V.U1, V.isAffineOpen_U1⟩ g h1
  refine ⟨a, b, ha, hb, ?_⟩
  apply I.moduleIota_app_injective
  rw [Hom.app_smul, moduleIota_app_restrict, moduleIota_app_restrict]
  let p := X.presheaf.map (homOfLE (inf_le_left : V.U0 ⊓ V.U1 ≤ V.U0)).op
  let q := X.presheaf.map (homOfLE (inf_le_right : V.U0 ⊓ V.U1 ≤ V.U1)).op
  change q.hom (I.moduleι.app V.U1 b) = q.hom g * p.hom (I.moduleι.app V.U0 a)
  have hp : p.hom (I.moduleι.app V.U0 a) = 1 := (congrArg p.hom ea).trans (map_one _)
  have hq : q.hom (I.moduleι.app V.U1 b) = q.hom g := congrArg q.hom eb
  exact hq.trans ((congrArg (q.hom g * ·) hp).trans (mul_one _)).symm

end Scheme.IdealSheafData

namespace RelPicard

open Scheme.TwoAffineOpenCover

/-- The graph's affine generator is its actual overlap transition. -/
theorem graphTransition_of_span {K : Type u} [Field K] {C : Scheme.{u}}
    {c : C ⟶ Spec (.of K)} [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (V : C.TwoAffineOpenCover) {pt : Spec (.of K) ⟶ C} (v : TangentPoints c pt K)
    (g : (deformationCharts (DualNumber K) V c).A1)
    (h0 : (graphOver c v.val v.property.1).ker.ideal
      ⟨(V.pullback c (DualNumber K)).U0, (V.pullback c (DualNumber K)).isAffineOpen_U0⟩ = ⊤)
    (h1 : (graphOver c v.val v.property.1).ker.ideal
      ⟨(V.pullback c (DualNumber K)).U1, (V.pullback c (DualNumber K)).isAffineOpen_U1⟩ =
      Ideal.span {g}) :
    GraphTransition V v ((deformationCharts (DualNumber K) V c).ρ1 g) :=
  Scheme.IdealSheafData.exists_transition_of_span
    (RelEffCartierDiv.ofPoint c v.val v.property.1).isInvertible_I.isInvertible_module
    (V.pullback c (DualNumber K)) g h0 h1

end RelPicard

end AlgebraicGeometry
