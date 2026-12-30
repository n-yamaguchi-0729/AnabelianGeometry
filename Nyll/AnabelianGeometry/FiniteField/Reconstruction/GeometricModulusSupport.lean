/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricOpenProjection

/-! # Counting boundary places after extending the constant field -/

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
variable {X : Scheme.{u}} [IsIntegral C] [IsIntegral X] (j : X ⟶ C) [IsOpenImmersion j]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (hD : let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).functionFieldModulus D = Inertia.openSourceBoundaryModulus c j)

local notation "DL" => D.changeBaseOfIdentity (specMap k L)
local notation "S" => Over.mk (specMap k L)
local notation "O" => Over.mk (j ≫ c)

include hD in
/-- The cardinal of the geometric boundary counts the support of the
base-changed modulus, without any assertion about its multiplicities. -/
theorem card_support_geometricModulus :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    (CurveModel.functionFieldModulus M DL).support.card =
      Nat.card (GeometricBoundaryPoint k L c j) := by
  intro alg
  let m := CurveModel.functionFieldModulus M DL
  let e := compactPointOfGeometricPlace L c
  have hs (v : Place L F) : v ∈ m.support ↔
      (e v).val (IsLocalRing.closedPoint L) ∉ Set.range j := by
    rw [Finsupp.mem_support_iff]
    refine ⟨compactPointOfGeometricPlace_boundary L c j D hD v, fun h he => ?_⟩
    obtain ⟨P, rfl⟩ := CurveModel.exists_modulusPlace_eq M DL v he
    obtain ⟨x, rfl⟩ := (geometricOpenPointEquiv c j D hD L).surjective P
    apply h
    change (compactPointOfGeometricPlace L c (geometricOpenPlace L c j D hD x)).val
      (IsLocalRing.closedPoint L) ∈ Set.range j
    rw [compactPointOfGeometricPlace_open L c j D hD x]
    exact ⟨_, Scheme.Hom.comp_apply _ _ _ |>.symm⟩
  let a : m.support ≃ GeometricBoundaryPoint k L c j := e.subtypeEquiv hs
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr a

end EtaleFundamentalGroups.Tame
