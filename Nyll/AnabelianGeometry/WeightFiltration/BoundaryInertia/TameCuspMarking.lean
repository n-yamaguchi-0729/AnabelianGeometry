/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameCuspMarkingBasic
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameBoundaryInertiaBasic
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryPlaces
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Inertia for the original marked geometric point

The marking and its normalization primes are owned by `TameCuspMarkingBasic`.
This is the original inertia definition at that same arithmetic point.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.WeightFiltration SchemeTheory
open AnabelianGeometry.FiniteField ProCGroups ProCGroups.Abelian ProCGroups.ProC

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosed κ] [IsSepClosure k κ] [IsSepClosed κ]
  {C X : Scheme.{u}} [IsIntegral X] (c : C ⟶ Spec (.of k)) [IsProper c]
  [GeometricallyIntegral c] [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k κ
local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "F" => Scheme.functionField Y
local notation "Ω" => SeparableClosure (Scheme.functionField X)
local notation "S" => OriginalGeometricBoundaryPlace k κ c j

variable [IsAlgClosure k κ] [IsIntegral C] [CompactSpace X] [QuasiSeparatedSpace X]

/-- The inertia in the original full abelian pro-`sigma'` geometric group
posed at the original marked geometric point. -/
noncomputable def TameCuspMarking.inertia (M : TameCuspMarking k κ c j) (sigma' : Set ℕ)
    (s : GeometricBoundaryPoint k κ c j) :
    let π := tameArithmeticProjection k κ c j M.arithmeticPoint
    ClosedSubgroup (AbelianProSigmaQuotient sigma' π.toMonoidHom.ker) :=
  let : Algebra F Ω := M.fieldAlgebra
  let : IsSepClosure F Ω := M.geometricClosure
  let : ∀ s : S, Algebra s.val.toValuationSubring Ω := M.placeAlgebra
  let : ∀ s : S, IsScalarTower s.val.toValuationSubring F Ω := M.placeTower
  originalGeometricBoundaryInertia k κ c j Ω M.prime sigma' s

end EtaleFundamentalGroups.Tame
