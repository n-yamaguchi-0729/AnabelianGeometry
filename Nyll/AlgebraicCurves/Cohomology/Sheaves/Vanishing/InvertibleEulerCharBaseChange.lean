/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.ModulesInvertibleSubsingletonH1SectionsOf
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineCoverCechSectionsOfBaseChangeEquiv
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # The Euler characteristic vanishing bound over the ground field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

/-- The Euler characteristic criterion for vanishing of first cohomology
holds over the ground field of a smooth proper geometrically integral curve.
The two-chart dimensions are unchanged after extending the constants. -/
theorem subsingleton_H1_sectionsOf_of_le_eulerChar_sub_of_geometricallyIntegral
    {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (M : X.Modules) (hM : IsInvertible M)
    (𝒱 : X.TwoAffineOpenCover)
    (h : 2 * (Module.finrank K (𝒱.sectionsOf c (𝟙_ X.Modules)).H1 : ℤ) - 1 ≤
      ((Module.finrank K (𝒱.sectionsOf c M).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf c M).H1) -
      ((Module.finrank K (𝒱.sectionsOf c (𝟙_ X.Modules)).H0 : ℤ) -
        Module.finrank K (𝒱.sectionsOf c (𝟙_ X.Modules)).H1)) :
    Subsingleton (𝒱.sectionsOf c M).H1 := by
  let Ω := AlgebraicClosure K
  let σ := Scheme.TwoAffineOpenCover.specMap K Ω
  let Y := Limits.pullback c σ
  let p : Y ⟶ X := Limits.pullback.fst c σ
  let π : Y ⟶ Spec (.of Ω) := Limits.pullback.snd c σ
  let W := 𝒱.pullback c Ω
  have : IsIntegral Y :=
    GeometricallyIntegral.geometrically_isIntegral (f := c) σ _ _ (IsPullback.of_hasPullback _ _)
  have : IsProper π := inferInstanceAs (IsProper (Limits.pullback.snd c σ))
  have : SmoothOfRelativeDimension 1 π :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd c σ))
  have hO : IsInvertible (𝟙_ X.Modules) := isInvertible_unit X
  obtain ⟨⟨eM1⟩, _, hM0⟩ := 𝒱.exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial
    c M hM.exists_trivialization Ω
  obtain ⟨⟨eO1⟩, _, hO0⟩ := 𝒱.exists_cech_sectionsOf_baseChange_equiv_of_locallyTrivial
    c (𝟙_ X.Modules) hO.exists_trivialization Ω
  obtain ⟨eM0⟩ := hM0 inferInstance
  obtain ⟨eO0⟩ := hO0 inferInstance
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := Scheme.TwoAffineOpenCover.sectionsOf_linearEquiv_of_moduleIso π W
    (Scheme.Modules.pullbackTensorUnitObjIso p)
  have hΩ : 2 * (Module.finrank Ω (W.sectionsOf π (𝟙_ Y.Modules)).H1 : ℤ) - 1 ≤
      ((Module.finrank Ω (W.sectionsOf π ((Scheme.Modules.pullback p).obj M)).H0 : ℤ) -
        Module.finrank Ω (W.sectionsOf π ((Scheme.Modules.pullback p).obj M)).H1) -
      ((Module.finrank Ω (W.sectionsOf π (𝟙_ Y.Modules)).H0 : ℤ) -
        Module.finrank Ω (W.sectionsOf π (𝟙_ Y.Modules)).H1) := by
    rw [← e0.finrank_eq, ← e1.finrank_eq, eM0.finrank_eq, eM1.finrank_eq,
      eO0.finrank_eq, eO1.finrank_eq, Module.finrank_baseChange, Module.finrank_baseChange,
      Module.finrank_baseChange, Module.finrank_baseChange]
    exact h
  have : Subsingleton (W.sectionsOf π ((Scheme.Modules.pullback p).obj M)).H1 :=
    subsingleton_H1_sectionsOf_of_le_eulerChar_sub Ω π
    ((Scheme.Modules.pullback p).obj M) (hM.pullback p) W hΩ
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right K Ω).mp
    eM1.symm.injective.subsingleton

end AlgebraicGeometry.Scheme.Modules.IsInvertible
