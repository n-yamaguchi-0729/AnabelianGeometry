/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenericPointCoefficientStage
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperPrimeSectionComparison

/-! # A variable target mark on the proper model -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- The test also works over a nonaffine parameter base, at any field point
whose residue field is essentially of finite type over the integers. -/
theorem primeSectionComparison_at_fieldPoint
    {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℤ K]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra K Ω]
    {T : Type} [CommRing T] [Algebra.FiniteType ℤ T]
    {B C D : Scheme} (f : B ⟶ Spec (.of T)) [LocallyOfFinitePresentation f]
    (q : Spec (.of K) ⟶ B) (c : C ⟶ B) (d : D ⟶ B)
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : B ⟶ C) (n : B ⟶ D) (hm : m ≫ c = 𝟙 _) (hn : n ≫ d = 𝟙 _)
    (hC : 2 ≤ geometricGenus K (pullback.snd c q))
    (hD : 2 ≤ geometricGenus K (pullback.snd d q)) :
    HasPrimeSectionComparison Ω q c d m n := by
  obtain ⟨R, hR, hfrac, _, u, _, hu⟩ := exists_genericPoint_coefficientStage f q
  have : SmoothOfRelativeDimension 1 (pullback.snd c u) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c u) inferInstance
  have : SmoothOfRelativeDimension 1 (pullback.snd d u) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d u) inferInstance
  have hgC := geometricGenus_over_intermediate_model (IsPullback.of_hasPullback c u) hu
  have hgD := geometricGenus_over_intermediate_model (IsPullback.of_hasPullback d u) hu
  apply HasPrimeSectionComparison.of_baseChange q c d m n hm hn u (Spec.algebraMap R K) hu
  exact primeSectionComparison_of_high_genus Ω R hR (pullback.snd c u) (pullback.snd d u)
    (baseChangeBoundarySection c u m hm) (baseChangeBoundarySection d u n hn)
    (baseChangeBoundarySection_snd c u m hm) (baseChangeBoundarySection_snd d u n hn)
    (hC.trans_eq hgC.symm) (hD.trans_eq hgD.symm)

/-- On the parameter space given by the target curve itself, the diagonal
is a section. Its value at an arbitrary point is precisely that point. -/
theorem markedIsomorphismAt_diagonal_iff
    {B C D S : Scheme} (c : C ⟶ B) (d : D ⟶ B)
    (m : B ⟶ C) (hm : m ≫ c = 𝟙 _) (y : S ⟶ D) :
    MarkedIsomorphismAt (pullback.snd c d) (pullback.snd d d) y
        (y ≫ baseChangeBoundarySection c d m hm) (y ≫ pullback.diagonal d) ↔
      MarkedIsomorphismAt c d (y ≫ d) ((y ≫ d) ≫ m) y := by
  have h₁ : (y ≫ baseChangeBoundarySection c d m hm) ≫ pullback.snd c d = y := by
    rw [Category.assoc, baseChangeBoundarySection_snd, Category.comp_id]
  have h₂ : (y ≫ pullback.diagonal d) ≫ pullback.snd d d = y := by
    rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
  rw [MarkedIsomorphismAt.baseChange_iff (IsPullback.of_hasPullback c d).flip
    (IsPullback.of_hasPullback d d).flip h₁ h₂]
  simp only [Category.assoc, baseChangeBoundarySection_fst, pullback.diagonal_fst, Category.comp_id]

/-- Testing the diagonal section is testing all possible values of the
image of a fixed source mark. -/
theorem primeSectionComparison_diagonal
    {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℤ K]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra K Ω]
    {T : Type} [CommRing T] [Algebra.FiniteType ℤ T]
    {C D : Scheme} (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of T) ⟶ C) (hm : m ≫ c = 𝟙 _) (q : Spec (.of K) ⟶ D)
    (hC : 2 ≤ geometricGenus K (pullback.snd c (q ≫ d)))
    (hD : 2 ≤ geometricGenus K (pullback.snd d (q ≫ d))) :
    HasPrimeSectionComparison Ω q (pullback.snd c d) (pullback.snd d d)
      (baseChangeBoundarySection c d m hm) (pullback.diagonal d) := by
  have : SmoothOfRelativeDimension 1 (pullback.snd c d) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c d) inferInstance
  have : SmoothOfRelativeDimension 1 (pullback.snd d d) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d d) inferInstance
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have h : q ≫ d = q ≫ d := rfl
  have hgC := geometricGenus_over_intermediate_model (IsPullback.of_hasPullback c d) h
  have hgD := geometricGenus_over_intermediate_model (IsPullback.of_hasPullback d d) h
  exact primeSectionComparison_at_fieldPoint Ω d q (pullback.snd c d) (pullback.snd d d)
    (baseChangeBoundarySection c d m hm) (pullback.diagonal d)
    (baseChangeBoundarySection_snd c d m hm) (pullback.diagonal_snd d)
    (hC.trans_eq hgC.symm) (hD.trans_eq hgD.symm)

end AnabelianGeometry.WeightFiltration
