/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField
public import Nyll.AlgebraicCurves.Models.FunctionFields.OriginalOpenPairPlaces
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.GeometricRationalPointPlace
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.EtaleFundamentalGroups.Inertia.RationalClosedPointEquivalence

/-! # Geometric open points and the complement of the geometric boundary -/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve TopologicalSpace AnabelianGeometry.WeightFiltration
open AnabelianGeometry.FiniteField

namespace EtaleFundamentalGroups.Tame

section OneCurve

attribute [local instance] Inertia.smoothOpenCurve

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  {C X : Scheme.{u}} [IsIntegral X] (c : C ⟶ Spec (.of k)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j]

local notation "s" => Spec.algebraMap k κ
local notation "Y" => (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)
local notation "cκ" => Limits.pullback.fst (Spec.algebraMap k κ) c
local notation "i" => coefficientModelMap (Spec.algebraMap k κ) c j
local notation "q" => (i ≫ cκ)
local notation "M" => originalGeometricOpenPairModel k κ c j
local notation "A" => originalGeometricRationalPointEquivAt (j ≫ c) q
  (originalGeometricOpen_structure k κ c j)
local notation "Pκ" => originalGeometricRationalPointPlace (j ≫ c) q
  (originalGeometricOpen_structure k κ c j)

/-- The geometric points of the original open give precisely the places outside
the boundary of the geometric model. -/
theorem originalGeometricRationalPointPlace_mem_range_iff :
    let hI : IsIntegral Y := originalGeometricOpen_isIntegral k κ c j
    let _ : IrreducibleSpace Y := @irreducibleSpace_of_isIntegral Y hI
    ∀ W : Place κ (Y).functionField, W ∈ Set.range Pκ ↔ W ∉ (M).openBoundaryPlaces i := by
  intro hI hIrr W
  have hset : (M).openBoundaryPlaces i = Inertia.openSourceBoundaryPlaces cκ i :=
    literalOpenPairModel_openBoundaryPlaces cκ i
  rw [hset]
  constructor
  · rintro ⟨P, rfl⟩
    exact Inertia.closedPointPlace_not_mem_openSourceBoundary cκ i
      (Inertia.rationalPointEquivDegreeOneClosedPoint q (A P)).val
  · intro hW
    have : IsCurveOver κ (Y).functionField :=
      isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
        (M).toBase (M).ffEquiv (M).ffEquiv_algebraMap
    have hzero := (Inertia.openSourceBoundaryModulus_eq_zero_iff cκ i W).mpr hW
    let e := Inertia.rationalPointEquivDegreeOneInteriorPlace cκ i
    obtain ⟨p, hp⟩ := e.surjective ⟨W, hzero, IsCurveOver.deg_eq_one_of_isAlgClosed W⟩
    obtain ⟨P, rfl⟩ := (A).surjective p
    exact ⟨P, congrArg Subtype.val hp⟩

end OneCurve

attribute [local instance] Inertia.smoothOpenCurve

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  {C₁ X₁ C₂ X₂ : Scheme.{u}} [IsIntegral X₁] [IsIntegral X₂]
  (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [GeometricallyIntegral c₁]
  (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
  [GeometricallyIntegral c₂]
  (j₁ : X₁ ⟶ C₁) [IsOpenImmersion j₁] (j₂ : X₂ ⟶ C₂) [IsOpenImmersion j₂]

local notation "s" => Spec.algebraMap k κ
local notation "Sκ" => Over.mk (Spec.algebraMap k κ)
local notation "O₁" => Over.mk (j₁ ≫ c₁)
local notation "O₂" => Over.mk (j₂ ≫ c₂)
local notation "Y₁" => (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)
local notation "Y₂" => (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)
local notation "i₁" => coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
local notation "i₂" => coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
local notation "Q₁" => (i₁ ≫ Limits.pullback.fst (Spec.algebraMap k κ) c₁)
local notation "Q₂" => (i₂ ≫ Limits.pullback.fst (Spec.algebraMap k κ) c₂)
local notation "P₁" => originalGeometricRationalPointPlace (j₁ ≫ c₁) Q₁
  (originalGeometricOpen_structure k κ c₁ j₁)
local notation "P₂" => originalGeometricRationalPointPlace (j₂ ≫ c₂) Q₂
  (originalGeometricOpen_structure k κ c₂ j₂)
local notation "G₁" => originalGeometricRationalPointEquiv (κ := κ) (j₁ ≫ c₁)
local notation "G₂" => originalGeometricRationalPointEquiv (κ := κ) (j₂ ≫ c₂)

/-- Compatibility at every geometric open point recovers boundary preservation,
even in the cases of zero, one or two punctures. -/
theorem geometricBoundary_iff_of_openPointPlaces :
    let hI₁ : IsIntegral Y₁ := originalGeometricOpen_isIntegral k κ c₁ j₁
    let hI₂ : IsIntegral Y₂ := originalGeometricOpen_isIntegral k κ c₂ j₂
    let _ : IrreducibleSpace Y₁ := @irreducibleSpace_of_isIntegral Y₁ hI₁
    let _ : IrreducibleSpace Y₂ := @irreducibleSpace_of_isIntegral Y₂ hI₂
    ∀ (v : Place κ (Y₁).functionField ≃ Place κ (Y₂).functionField)
      (w : (Sκ ⟶ O₁) ≃ (Sκ ⟶ O₂)) (_hpoint : ∀ P, v (P₁ P) = P₂ (w P))
      (W : Place κ (Y₁).functionField),
    W ∈ (originalGeometricOpenPairModel k κ c₁ j₁).openBoundaryPlaces i₁ ↔
      v W ∈ (originalGeometricOpenPairModel k κ c₂ j₂).openBoundaryPlaces i₂ := by
  intro hI₁ hI₂ hIrr₁ hIrr₂ v w hpoint W
  apply not_iff_not.mp
  rw [← originalGeometricRationalPointPlace_mem_range_iff k κ c₁ j₁ W,
    ← originalGeometricRationalPointPlace_mem_range_iff k κ c₂ j₂ (v W)]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨w P, (hpoint P).symm⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨P, rfl⟩ := w.surjective Q
    exact ⟨P, v.injective ((hpoint P).trans hQ)⟩

end EtaleFundamentalGroups.Tame
