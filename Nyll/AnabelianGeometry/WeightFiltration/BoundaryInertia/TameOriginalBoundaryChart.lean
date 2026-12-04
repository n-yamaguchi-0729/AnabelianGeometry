/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField
public import Nyll.AnabelianGeometry.FiniteField.TameMixedInertiaLiteralBoundary
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties

/-! # The actual geometric boundary chart of the given smooth pair -/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AnabelianGeometry.FiniteField

namespace EtaleFundamentalGroups.Tame

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
  {C X : Scheme.{u}} [IsIntegral X] (c : C ⟶ Spec (.of k)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (j : X ⟶ C) [IsOpenImmersion j]

local notation "b" => Spec.algebraMap k κ
local notation "Cbar" => Limits.pullback (Spec.algebraMap k κ) c
local notation "Xbar" => Limits.pullback (Spec.algebraMap k κ) (j ≫ c)
local notation "pC" => Limits.pullback.snd b c
local notation "pX" => Limits.pullback.snd b (j ≫ c)
local notation "cbar" => Limits.pullback.fst b c
local notation "jbar" => coefficientModelMap b c j

/-- The geometric proper curve has the integral structure of the literal pullback. -/
instance originalGeometricProper_isIntegral : IsIntegral (Cbar : Scheme.{u}) :=
  GeometricallyIntegral.geometrically_isIntegral (f := c) b pC cbar
    (CategoryTheory.IsPullback.of_hasPullback b c).flip

/-- The actual inclusion of geometric open pairs is an open immersion. -/
instance originalGeometricOpen_isOpenImmersion : IsOpenImmersion jbar :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback b c j).flip ‹IsOpenImmersion j›

/-- The geometric open of the given pair is integral. -/
instance originalGeometricOpen_isIntegral : IsIntegral (Xbar : Scheme.{u}) :=
  isIntegral_of_isOpenImmersion jbar

/-- The proper structural map of the literal geometric compactification. -/
instance originalGeometricProper_isProper : IsProper cbar :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (CategoryTheory.IsPullback.of_hasPullback b c).flip ‹IsProper c›

/-- The literal geometric compactification is a smooth curve. -/
instance originalGeometricProper_smooth : SmoothOfRelativeDimension 1 cbar := by
  let : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
    (CategoryTheory.IsPullback.of_hasPullback b c).flip ‹SmoothOfRelativeDimension 1 c›

omit [IsAlgClosed κ] [IsIntegral X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [IsOpenImmersion j] in
/-- The open supplement on the actual geometric compactification is the pullback
of the original open supplement. -/
theorem range_originalGeometricOpen : Set.range jbar = pC ⁻¹' Set.range j := by
  let sq := coefficientBaseChange_isPullback b c j
  have hv : sq.isoPullback.hom ≫ Limits.pullback.fst pC j = jbar := sq.isoPullback_hom_fst
  rw [← hv]
  change Set.range ((Limits.pullback.fst pC j) ∘ sq.isoPullback.hom) = _
  have hs : Function.Surjective sq.isoPullback.hom := sq.isoPullback.hom.homeomorph.surjective
  rw [Set.range_comp, Set.range_eq_univ.mpr hs,
    Set.image_univ, Scheme.Pullback.range_fst]

omit [IsAlgClosed κ] [IsIntegral X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [IsOpenImmersion j] in
/-- The two coefficient maps agree on the given geometric open. -/
theorem originalGeometricOpen_structure : jbar ≫ cbar = Limits.pullback.fst b (j ≫ c) :=
  Limits.pullback.lift_fst _ _ _

omit [IsAlgClosed κ] [IsIntegral X] [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] [IsOpenImmersion j] in
/-- The two projections to the original proper curve agree. -/
theorem originalGeometricOpen_projection : jbar ≫ pC = pX ≫ j :=
  Limits.pullback.lift_snd _ _ _

/-- The original open function field carries its actual geometric structure map. -/
instance originalGeometricOpen_algebra : Algebra κ (Xbar : Scheme.{u}).functionField :=
  (baseToFunctionField (jbar ≫ cbar)).toAlgebra

/-- The genuine geometric compactification with the original open function field. -/
noncomputable def originalGeometricOpenPairModel : CurveModel κ (Xbar : Scheme.{u}).functionField :=
  literalOpenPairModel cbar jbar

local notation "M" => originalGeometricOpenPairModel k κ c j

/-- The compactification in the field model is the same actual scheme. -/
noncomputable def originalGeometricOpenPairModelIso : (M).C ≅ Limits.pullback c b :=
  pullbackSymmetry b c

/-- The coordinate-free identification with places preserves individual geometric cusps. -/
noncomputable def originalGeometricBoundaryEquiv :
    GeometricBoundaryPoint k κ c j ≃ (M).openBoundaryPlaces
      (show Xbar ⟶ (M).C from jbar) := by
  let t := originalGeometricOpenPairModelIso k κ c j
  have ht : t.hom ≫ Limits.pullback.snd c b = (M).toBase :=
    pullbackSymmetry_hom_comp_snd b c
  have hr : Set.range jbar = (t.hom ≫ Limits.pullback.fst c b) ⁻¹' Set.range j := by
    change Set.range jbar = ((pullbackSymmetry b c).hom ≫ Limits.pullback.fst c b) ⁻¹' Set.range j
    rw [pullbackSymmetry_hom_comp_fst]
    exact range_originalGeometricOpen k κ c j
  exact geometricBoundaryPointEquiv_openBoundaryPlaces c M t ht j jbar hr

end EtaleFundamentalGroups.Tame
