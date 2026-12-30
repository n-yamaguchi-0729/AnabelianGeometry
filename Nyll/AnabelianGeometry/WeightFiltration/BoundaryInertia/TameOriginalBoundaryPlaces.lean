/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed

/-!
# The original geometric boundary-place type

The open-pair boundary chart identifies the places used to index the arithmetic inertia
family.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AnabelianGeometry.FiniteField

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [IsProper c] [GeometricallyIntegral c]
  [SmoothOfRelativeDimension 1 c] (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k κ
local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "F" => Scheme.functionField Y
local notation "p" => Limits.pullback.snd b (j ≫ c)
local notation "M" => originalGeometricOpenPairModel k κ c j
local notation "i" => coefficientModelMap b c j
local notation "S" => CurveModel.openBoundaryPlaces M i
local notation "B" => GeometricBoundaryPoint k κ c j
local notation "E" => originalGeometricBoundaryEquiv k κ c j

/-- The actual places of the geometric open pair's omitted points. -/
abbrev OriginalGeometricBoundaryPlace : Type u := S

end EtaleFundamentalGroups.Tame
