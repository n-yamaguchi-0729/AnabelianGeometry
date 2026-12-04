/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.HigherFromNormalizedLow
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedLowChartIntermediateStage

/-! # Common normalized low and higher charts for the marked model pair -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AnabelianGeometry.ArithmeticIsomorphisms
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Choose the low normalized presentations and the higher bases bounding all their equations. -/
theorem exists_low_and_higher_parameter_charts
    (E L : Type) [Field E] [Field L] [Algebra E L]
    (T : Subalgebra ℤ E) (hT : T.FG) [IsFractionRing T E]
    {C D U V : Scheme} {c : C ⟶ Spec (.of E)} {d : D ⟶ Spec (.of E)}
    {j : U ⟶ C} {i : V ⟶ D} {M N : Type} [Finite M] [Finite N] [Finite (M ≃ N)]
    {s : M → (Spec (.of E) ⟶ C)} {t : N → (Spec (.of E) ⟶ D)}
    (C₀ : MarkedOpenModel T c j s) (D₀ : MarkedOpenModel T d i t)
    (hThreeC : 3 ≤ Nat.card M) (hThreeD : 3 ≤ Nat.card N)
    (hPoleC : ∀ m, IsAffineOpen (C₀.marks m).ker.supportComplement ∧
      Nonempty (C₀.marks m).ker.supportComplement)
    (hPoleD : ∀ m, IsAffineOpen (D₀.marks m).ker.supportComplement ∧
      Nonempty (D₀.marks m).ker.supportComplement) :
    let _ : Algebra T L := ((algebraMap E L).comp (algebraMap T E)).toAlgebra
    let Xlo := markedDeltaLowScheme (N := N) C₀.total D₀.total
    let clo : ∀ p : MarkedDeltaLowIndex N, Xlo p ⟶ Spec (.of T) :=
      markedDeltaLowStructureMap C₀.base D₀.base
    let _ : ∀ p, IsProper (clo p) := fun p => by cases p with
      | inl _ => exact C₀.proper
      | inr _ => exact D₀.proper
    let _ : ∀ p, SmoothOfRelativeDimension 1 (clo p) := fun p => by cases p with
      | inl _ => exact C₀.smooth
      | inr _ => exact D₀.smooth
    let _ : ∀ p, GeometricallyIntegral (clo p) := fun p => by
      let : Smooth (clo p) := SmoothOfRelativeDimension.smooth 1 (clo p)
      let : GeometricallyConnected (clo p) := by cases p with
        | inl _ => exact C₀.connected
        | inr _ => exact D₀.connected
      exact Smooth.geometricallyIntegral_of_geometricallyConnected (clo p)
    ∃ (m₀ : M) (n : ℕ) (hn : n ≠ 0), (∀ p, markedPoleDegreeMinimum (L := L) (clo p) ≤ n) ∧
      ∃ (S : Subalgebra ℤ E) (hTS : T ≤ S) (hS : S.FG) (hFrac : IsFractionRing S E),
      let _ : IsFractionRing S E := hFrac
      let _ : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
      let slo := markedDeltaLowPoleSection (C₀.marks m₀) D₀.marks
      let hslo := markedDeltaLowPoleSection_comp C₀.base D₀.base (C₀.marks m₀) D₀.marks
        (C₀.markSection m₀) D₀.markSection
      ∃ low : ∀ p, NormalizedLowChart (S := S) (clo p) (slo p) (hslo p) n,
      ∃ hNonempty : ∀ p,
        let cS := pullback.snd (clo p) (specMap T S)
        let sS := markedSectionAfterBaseChange (S := S) (clo p) (slo p) (hslo p)
        let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
        Nonempty (markedSectionAfterBaseChange (S := E) cS sS hsS).ker.supportComplement,
      type_of% (exists_common_higherCharts_from_normalizedLow
        E S hS m₀ n hn Xlo clo slo hslo low hNonempty) := by
  intro algTL Xlo clo hProp hSmooth hInt
  obtain ⟨m, n, hn, hMin, S, hTS, hS, hFrac, ⟨lo⟩⟩ :=
    exists_common_normalizedLowCharts E L T hT C₀ D₀ hThreeC hThreeD hPoleC hPoleD
  refine ⟨m, n, hn, hMin, S, hTS, hS, hFrac, ?_⟩
  intro frac algebraTS slo hslo
  let : IsScalarTower T S E := IsScalarTower.of_algebraMap_eq' rfl
  let hNonempty (p : MarkedDeltaLowIndex N) :
      Nonempty (markedPoleIdeal (S := E) (clo p) (slo p) (hslo p) n).supportComplement := by
    have hPow : (markedPoleIdeal (S := E) (clo p) (slo p) (hslo p) n).supportComplement =
        (markedSectionAfterBaseChange (S := E) (clo p) (slo p) (hslo p)).ker.supportComplement := by
      change
        (((markedSectionAfterBaseChange (S := E) (clo p) (slo p) (hslo p)).ker ^ n).support).compl =
        (markedSectionAfterBaseChange (S := E) (clo p) (slo p) (hslo p)).ker.support.compl
      rw [Scheme.IdealSheafData.support_pow _ n hn]
    rw [hPow]
    cases p with
    | inl _ =>
      let : IsProper C₀.base := C₀.proper
      exact nonempty_markedPole_fibre (E := E) C₀.base C₀.marks C₀.markSection
        C₀.marksDistinct hThreeC m
    | inr j =>
      let : IsProper D₀.base := D₀.proper
      exact nonempty_markedPole_fibre (E := E) D₀.base D₀.marks D₀.markSection
        D₀.marksDistinct hThreeD j
  let hIterated (p : MarkedDeltaLowIndex N) := by
    let : Nonempty (markedPoleIdeal (S := E) (clo p) (slo p) (hslo p) n).supportComplement :=
      hNonempty p
    exact iteratedPoleComplement_nonempty (S := S) (Q := E)
      (clo p) (slo p) (hslo p) n hn (lo p)
  refine ⟨lo, hIterated, ?_⟩
  exact exists_common_higherCharts_from_normalizedLow
    E S hS m n hn Xlo clo slo hslo lo hIterated

end AnabelianGeometry.WeightFiltration
