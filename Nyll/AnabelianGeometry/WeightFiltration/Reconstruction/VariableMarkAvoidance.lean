/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.VariableMarkPrimeComparison
public import Nyll.SchemeTheory.Descent.DominantPointParameterChart

/-! # Excluding a dense open of the target as an image of the auxiliary point -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups TopologicalSpace

namespace AnabelianGeometry.WeightFiltration

/-- A generic obstruction excludes all prime-field images in a whole open
neighbourhood of the generic point of the target. -/
theorem exists_open_avoiding_marked_images_of_generic
    {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℤ K]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [Algebra K Ω]
    {T : Type} [CommRing T] [Algebra.FiniteType ℤ T]
    {C D : Scheme} [IsIntegral D] [IsLocallyNoetherian D]
    (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of T) ⟶ C) (hm : m ≫ c = 𝟙 _) (q : Spec (.of K) ⟶ D)
    [IsDominant q] [IsPreimmersion q]
    (hC : 2 ≤ geometricGenus K (pullback.snd c (q ≫ d)))
    (hD : 2 ≤ geometricGenus K (pullback.snd d (q ≫ d)))
    (hgeneric :
      let a := Spec.algebraMap K Ω ≫ q
      ¬ MarkedIsomorphismAt c d (a ≫ d) ((a ≫ d) ≫ m) a) :
    ∃ U : D.Opens, genericPoint D ∈ U ∧
      ∀ {p : ℕ} [Fact p.Prime] (y : Spec (.of (ZMod p)) ⟶ D),
        MarkedIsomorphismAt c d (y ≫ d) ((y ≫ d) ≫ m) y →
          y (IsLocalRing.closedPoint (ZMod p)) ∉ U := by
  obtain ⟨R, hR, u, hu, r, hr, htest⟩ :=
    primeSectionComparison_diagonal Ω c d m hm q hC hD
  obtain ⟨U, hη, hU⟩ := exists_dominantPoint_parameterChart q R hR u hu r hr
  refine ⟨U, hη, ?_⟩
  intro p hp y hW hy
  obtain ⟨χ, hχ, hχy⟩ := hU (ZMod p) y hy
  apply hgeneric
  apply (markedIsomorphismAt_diagonal_iff c d m hm _).mp
  apply htest χ hχ
  rw [hχy]
  exact (markedIsomorphismAt_diagonal_iff c d m hm y).mpr hW

end AnabelianGeometry.WeightFiltration
