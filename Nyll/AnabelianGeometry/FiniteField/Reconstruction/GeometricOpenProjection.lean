/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelExtension
public import Nyll.AnabelianGeometry.FiniteField.TameMixedInertiaLiteralBoundary

/-! # Point coordinates of places in the geometric Abel correspondence -/

public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.GeneralizedJacobian
open AnabelianGeometry.FiniteField NeronModelInfra

namespace EtaleFundamentalGroups.Tame

attribute [local instance] Inertia.smoothOpenCurve
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
  {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

local notation "cL" => baseChange k c L
local notation "M" => literalCurveModel cL
local notation "F" => Scheme.functionField (pullback c (specMap k L))

/-- A geometric place retains the map to the original compact curve,
including the chosen embedding of its residue field. -/
def compactPointOfGeometricPlace :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    Place L F ≃ SchemeHomOver (specMap k L) c := by
  intro alg
  exact (CurveModel.pointEquivPlace M).symm.trans
    (geometricBoundarySectionEquiv c M (Iso.refl _) (Category.id_comp _)).symm

/-- The underlying map is the rational section followed by projection. -/
theorem compactPointOfGeometricPlace_val :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    ∀ v : Place L F, (compactPointOfGeometricPlace L c v).val =
      ((CurveModel.pointEquivPlace M).symm v).val ≫ pullback.fst c (specMap k L) := by
  intro alg v
  change ((CurveModel.pointEquivPlace M).symm v).val ≫
    𝟙 _ ≫ pullback.fst c (specMap k L) = _
  erw [Category.id_comp]

variable {X : Scheme.{u}} [IsIntegral C] [IsIntegral X] (j : X ⟶ C) [IsOpenImmersion j]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (hD : let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j)

local notation "DL" => D.changeBaseOfIdentity (specMap k L)
local notation "S" => Over.mk (specMap k L)
local notation "O" => Over.mk (j ≫ c)

include hD in
/-- Passing from an open point to its geometric place and then projecting
to the compactification gives the original point as a morphism. -/
theorem compactPointOfGeometricPlace_open (x : S ⟶ O) :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    (compactPointOfGeometricPlace L c (geometricOpenPlace L c j D hD x)).val = x.left ≫ j := by
  intro alg
  let y := geometricOpenPointEquiv c j D hD L x
  let p := modulusComplementSection cL (modulusCurveMap DL) ⟨y.left, Over.w y⟩
  have h : geometricOpenPlace L c j D hD x = CurveModel.pointEquivPlace M p := rfl
  erw [compactPointOfGeometricPlace_val, h, Equiv.symm_apply_apply]
  change (y.left ≫ (modulusComplement (modulusCurveMap DL)).ι) ≫ pullback.fst c (specMap k L) = _
  erw [← divisorScalarExtensionPoint_inclusion c D L y]
  have hi := congrArg (fun t => t.left) (geometricOpenPointEquiv_projection c j D hD L x)
  change 𝟙 _ ≫ (divisorScalarExtensionPoint c D L y).left =
    x.left ≫ (tameBoundaryComplementHom c j D hD).left at hi
  rw [Category.id_comp] at hi
  erw [hi, Category.assoc, tameBoundaryComplementHom_comp]

include hD in
/-- A marked place projects to the actual geometric boundary. -/
theorem compactPointOfGeometricPlace_boundary :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    ∀ v : Place L F, CurveModel.functionFieldModulus M DL v ≠ 0 →
      (compactPointOfGeometricPlace L c v).val (IsLocalRing.closedPoint L) ∉ Set.range j := by
  intro alg v hv hp
  let P := compactPointOfGeometricPlace L c v
  have hr : Set.range P.val ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (IsLocalRing.closedPoint L)]
    exact hp
  let x : S ⟶ O := Over.homMk (IsOpenImmersion.lift j P.val hr) (by
    change IsOpenImmersion.lift j P.val hr ≫ j ≫ c = specMap k L
    rw [← Category.assoc, IsOpenImmersion.lift_fac, P.property])
  have h : geometricOpenPlace L c j D hD x = v := by
    apply (compactPointOfGeometricPlace L c).injective
    apply Subtype.ext
    exact (compactPointOfGeometricPlace_open L c j D hD x).trans
      (IsOpenImmersion.lift_fac j P.val hr)
  apply hv
  rw [← h]
  exact CurveModel.functionFieldModulus_modulusPlace_eq_zero M DL
    (geometricOpenPointEquiv c j D hD L x)

end EtaleFundamentalGroups.Tame
