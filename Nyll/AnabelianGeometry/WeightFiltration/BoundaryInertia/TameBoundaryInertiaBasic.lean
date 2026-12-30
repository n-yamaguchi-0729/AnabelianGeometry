/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.BoundaryInertiaProSigma
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaClosedImage
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertia
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Closed inertia at the original geometric boundary

These are the original boundary inertia definitions, before the later
injectivity and Galois-action results. The geometric open is the literal
coefficient pullback, and the given normalization prime is unchanged.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale
open AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration
open SchemeTheory ProCGroups ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Tame

section OriginalBoundary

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

variable (Ω : Type u) [Field Ω]
  [Algebra (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  [IsSepClosure (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω] [IsSepClosed Ω]
  [∀ v : OriginalGeometricBoundaryPlace k κ c j, Algebra v.val.toValuationSubring Ω]
  [∀ v : OriginalGeometricBoundaryPlace k κ c j, IsScalarTower v.val.toValuationSubring
    (Limits.pullback (Spec.algebraMap k κ) (j ≫ c)).functionField Ω]
  (Q : ∀ v : OriginalGeometricBoundaryPlace k κ c j,
    Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))

local notation "y" => Scheme.genericExtensionMorphism Y Ω
local notation "x" => y ≫ p
local notation "π" => tameArithmeticProjection k κ c j x
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)

/-- The closed inertia group at the literal geometric cusp point in the full
abelian pro-`sigma'` quotient of the actual original geometric kernel. -/
noncomputable def originalGeometricBoundaryInertia (sigma' : Set ℕ) (s : B) :
    ClosedSubgroup (AbelianProSigmaQuotient sigma' D) :=
  boundaryInertiaProSigma k κ c j M i Q sigma' (E s)


end OriginalBoundary

end EtaleFundamentalGroups.Tame
