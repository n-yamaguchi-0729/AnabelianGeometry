/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedPoleBases
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.GeometricParameterChart

/-! # The geometric parameter chart from the selected pole bases -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open EtaleFundamentalGroups

open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- The selected bases give the literal geometric chart used for the finite
étale calculation. -/
theorem nonempty_markedDeltaGeometricChart_of_selectedPoleBases
    {T S R E L I J M : Type} [CommRing T] [CommRing S] [CommRing R]
    [Field E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype M]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    [Algebra T L] [Algebra S L] [Algebra R L] [Algebra S E]
    [IsScalarTower T S L] [IsScalarTower S R L] [IsScalarTower T R L]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (m : M → (Spec (.of T) ⟶ X)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hDistinct : ∀ z : Spec (.of T), Function.Injective (fun i => m i z))
    (pole : M) (hHyper : 2 < markedPoleDegreeMinimum (L := L) c + Fintype.card M)
    (n k : ℕ) (hn : n ≠ 0) (hk : k ≠ 0)
    (hAffine : IsAffineOpen (m pole).ker.supportComplement)
    (hBound : markedPoleDegreeMinimum (L := L) c ≤ n)
    (low : NormalizedLowChart (S := S) c (m pole) (hm pole) n) :
    let bS := specMap T S
    let bR := specMap T R
    let bL := specMap T L
    let sS := markedSectionAfterBaseChange (S := S) c (m pole) (hm pole)
    let cS := pullback.snd c bS
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let US := (markedPoleIdeal (S := S) c (m pole) (hm pole) n).supportComplement
    let UR := (markedPoleIdeal (S := R) c (m pole) (hm pole) n).supportComplement
    let UL := (markedPoleIdeal (S := L) c (m pole) (hm pole) n).supportComplement
    ∀ (eqs : I → MvPolynomial J Γ(pullback c bS, US))
      (high : HigherPoleBasis (K := E) (R := R) cS sS hsS US eqs k),
      Nonempty UL →
    let B := Γ(pullback c bR, UR)
    let C := Γ(pullback c bL, UL)
    let _ : Algebra R B := algebraOfHom (pullback.snd c bR) UR
    let _ : Algebra L C := algebraOfHom (pullback.snd c bL) UL
    let _ : Algebra R C := ((algebraMap L C).comp (algebraMap R L)).toAlgebra
    let a := selectedLowFunctions (R := R) c (m pole) (hm pole) n low
    let u := selectedHigherFunctions (R := R) c (m pole) (hm pole) n low
      k high.rank hn hk high.invertible high.basis
    let rel := markedDeltaCoefficientRelations (S := R) low.relations
    let p := normalizedMarkedChartEvaluation (R := R) c m hm pole n hn hDistinct
    Nonempty (MarkedDeltaGeometricChart R L B C (Fin low.rank) (Fin high.rank)
      {i : M // i ≠ pole} a u rel p) := by
  intro bS bR bL sS cS hsS US UR UL eqs high hNe B C algB algC algRC a u rel p
  let g := selectedLowProjection (R := R) c (m pole) (hm pole) n low
  obtain ⟨hCart, hProj, hOpen, _⟩ :=
    selectedLowProjection_spec (R := R) c (m pole) (hm pole) n low
  have hOpenHigh := selectedHigherProjection_open (R := R)
    c (m pole) (hm pole) n low k hn hk
  obtain ⟨η, hCartL, hProjL, hOpenL, hInvertL, basisL, hBasisL⟩ := high.normalized.1 L
  exact nonempty_markedDeltaGeometricChart_of_normalizedScalarBases (R := R) (L := L)
    c m hm hDistinct pole hHyper n k high.rank hn hk hAffine hBound low
    g hCart hProj hOpen hOpenHigh high.invertible high.basis
    η hProjL hCartL.w hOpenL.le hInvertL basisL hBasisL hNe

end AnabelianGeometry.WeightFiltration
