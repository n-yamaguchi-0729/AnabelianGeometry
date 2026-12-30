/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Nyll.AlgebraicCurves.Geometry.Deformation.SquareZeroDeformation
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.AlgebraicPoints

/-! # Tangent vectors as dual-number points of the Abel map -/

@[expose] public noncomputable section

universe u

open CategoryTheory NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

variable {K : Type u} [Field K] {C J : Scheme.{u}} {c : C ⟶ Spec (.of K)}
  {f : J ⟶ Spec (.of K)}

/-- The constant lift of a rational point. -/
def tangentConstant (x : SchemeHomOver (𝟙 (Spec (.of K))) c) : TangentPoints c x.val K :=
  ⟨SquareZero.toBase K K ≫ x.val,
    by rw [Category.assoc, x.property, Category.comp_id],
    by rw [← Category.assoc, SquareZero.basePoint_toBase, Category.id_comp]⟩

theorem tangentConstant_val (x : SchemeHomOver (𝟙 (Spec (.of K))) c) :
    (tangentConstant x).val = SquareZero.toBase K K ≫ x.val := rfl

variable (G : RelativeGroupLaw K f) (hc : G.IsCommutative)
  (aj : SchemeHomOver c f) {pt : Spec (.of K) ⟶ C}

/-- Evaluate the Abel map on the test vector, keeping the additive notation
on the group of algebra-valued points. -/
def abelTangentPoint (v : TangentPoints c pt K) : G.AlgPoints hc (DualNumber K) :=
  RelativeGroupLaw.AlgPoints.ofPoint
    (postComp aj (⟨v.val, v.property.1⟩ : SchemeHomOver (SquareZero.toBase K K) c))

theorem abelTangentPoint_val (v : TangentPoints c pt K) :
    (RelativeGroupLaw.AlgPoints.toPoint (abelTangentPoint G hc aj v)).val =
      v.val ≫ aj.val := rfl

end AlgebraicGeometry.RelPicard
