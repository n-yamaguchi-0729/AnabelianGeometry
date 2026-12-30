/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.ProCGroups.Abelian.MaximalAbelianProSigma
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaClosedImage
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertia
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # Closed boundary inertia in the abelian pro-Σ quotient -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale
open SchemeTheory ProCGroups ProCGroups.Abelian
open EtaleFundamentalGroups.Inertia AnabelianGeometry.WeightFiltration

namespace EtaleFundamentalGroups.Tame

section BoundaryModel

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C X : Scheme.{u}} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : X ⟶ C) [IsOpenImmersion j]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u})]
  [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u})]
  [Algebra κ (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u}).functionField]

local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "F" => Scheme.functionField Y

variable (M : CurveModel κ
    (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u}).functionField)
  (i : (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u}) ⟶ M.C)
  {Ω : Type u} [Field Ω]
  [Algebra (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u}).functionField Ω]
  [IsSepClosed Ω]
  [IsSepClosure (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u}).functionField Ω]
  [∀ v : M.openBoundaryPlaces i, Algebra v.val.toValuationSubring Ω]
  [∀ v : M.openBoundaryPlaces i, IsScalarTower v.val.toValuationSubring
    (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme.{u}).functionField Ω]
  (Q : ∀ v : M.openBoundaryPlaces i,
    Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
  (sigma' : Set ℕ)

local notation "y" => Scheme.genericExtensionMorphism Y Ω
local notation "x" => y ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)
local notation "δ" => geometricTameArithmeticProjection k κ c j y
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (tameArithmeticProjection k κ c j x))
local notation "A" => AbelianProSigmaQuotient sigma' D

/-- The actual closed image of the boundary inertia subgroup in the original
abelian pro-`sigma'` geometric group. -/
noncomputable def boundaryInertiaProSigma (v : M.openBoundaryPlaces i) : ClosedSubgroup A :=
  let f := (AbelianProSigmaQuotient.mk sigma' D).comp δ
  ⟨(genericPlaceInertia Y v.val (Q v)).map f.toMonoidHom,
    AnabelianGeometry.WeightFiltration.isClosed_genericPlaceInertia_image
      Y v.val (Q v) f⟩

end BoundaryModel

end EtaleFundamentalGroups.Tame
