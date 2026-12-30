/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricOpenProjection
public import Nyll.AnabelianGeometry.WeightFiltration.ArithmeticNumericalBaseChange

/-! # Geometric open points and sections of the compact model -/

public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.GeneralizedJacobian
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration NeronModelInfra

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
  {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

local notation "cL" => baseChange k c L
local notation "M" => literalCurveModel cL
local notation "F" => Scheme.functionField (pullback c (specMap k L))

variable {X : Scheme.{u}} [IsIntegral C] [IsIntegral X] (j : X ⟶ C) [IsOpenImmersion j]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (hD : let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j)

/-- The rational section of the geometric open followed by its actual immersion
in the geometric compactification is precisely the section of its geometric place. -/
theorem geometricOpenMap_section_of_place
    (P : Over.mk (specMap k L) ⟶ Over.mk (j ≫ c)) :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    (originalGeometricRationalPointEquiv (κ := L) (j ≫ c) P).val ≫
      geometricOpenMap (specMap k L) c j =
      ((CurveModel.pointEquivPlace M).symm (geometricOpenPlace L c j D hD P)).val := by
  intro alg
  let y := originalGeometricRationalPointEquiv (κ := L) (j ≫ c) P
  let v := geometricOpenPlace L c j D hD P
  have hy : y.val ≫ pullback.snd (specMap k L) (j ≫ c) = P.left := pullback.lift_snd ..
  apply pullback.hom_ext (f := c) (g := specMap k L)
  · have hp := compactPointOfGeometricPlace_open L c j D hD P
    have hv := compactPointOfGeometricPlace_val L c v
    change (y.val ≫ geometricOpenMap (specMap k L) c j) ≫ pullback.fst c (specMap k L) = _
    erw [Category.assoc, geometricOpenMap_fst, ← Category.assoc, hy]
    exact hp.symm.trans hv
  · erw [Category.assoc, geometricOpenMap_snd]
    exact y.property.trans (((CurveModel.pointEquivPlace M).symm v).property.symm)

end EtaleFundamentalGroups.Tame
