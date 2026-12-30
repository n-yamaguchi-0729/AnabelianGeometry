/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedGenericFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedNativeParameterLifts

/-! # The common finite étale parameters and native lifts -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AnabelianGeometry.ArithmeticIsomorphisms EtaleFundamentalGroups IsLocalRing
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Choose a common parameter stage with native lifts for all matched
residue isomorphisms at the original valuation. -/
theorem exists_common_marked_parameter_models_of_modelDegree
    (E L : Type) [Field E] [Field L] [IsAlgClosed L] [CharZero L]
    [algEL : Algebra E L]
    (T : Subalgebra ℤ E) (hT : T.FG) [IsFractionRing T E]
    {C D U V : Scheme} {c : C ⟶ Spec (.of E)} {d : D ⟶ Spec (.of E)}
    {j : U ⟶ C} {i : V ⟶ D} {M N : Type} [Finite M] [Finite N]
    {s : M → (Spec (.of E) ⟶ C)} {t : N → (Spec (.of E) ⟶ D)}
    (C₀ : MarkedOpenModel T c j s) (D₀ : MarkedOpenModel T d i t)
    (hSource : Nonempty M)
    (hHyperC : 2 < markedModelPoleDegree L C₀ + Nat.card M)
    (hHyperD : 2 < markedModelPoleDegree L D₀ + Nat.card N)
    (hPoleC : ∀ m, IsAffineOpen (C₀.marks m).ker.supportComplement ∧
      Nonempty (C₀.marks m).ker.supportComplement)
    (hPoleD : ∀ m, IsAffineOpen (D₀.marks m).ker.supportComplement ∧
      Nonempty (D₀.marks m).ker.supportComplement) :
    ∃ (P : Subalgebra ℤ E) (hTP : T ≤ P), P.FG ∧
      Nonempty (NativeMarkedParameterFamily E T P M N
        (Subalgebra.inclusion hTP).toRingHom C₀.base D₀.base C₀.marks D₀.marks
        C₀.markSection D₀.markSection) := by
  let : Algebra T L := ((algebraMap E L).comp (algebraMap T E)).toAlgebra
  let Xlo := markedDeltaLowScheme (N := N) C₀.total D₀.total
  let clo : ∀ p : MarkedDeltaLowIndex N, Xlo p ⟶ Spec (.of T) :=
    markedDeltaLowStructureMap C₀.base D₀.base
  let : ∀ p, IsProper (clo p) := fun p => by
    cases p with
    | inl _ => exact C₀.proper
    | inr _ => exact D₀.proper
  let : ∀ p, SmoothOfRelativeDimension 1 (clo p) := fun p => by
    cases p with
    | inl _ => exact C₀.smooth
    | inr _ => exact D₀.smooth
  let : ∀ p, GeometricallyIntegral (clo p) := fun p => by
    let : Smooth (clo p) := SmoothOfRelativeDimension.smooth 1 (clo p)
    let : GeometricallyConnected (clo p) := by
      cases p with
      | inl _ => exact C₀.connected
      | inr _ => exact D₀.connected
    exact Smooth.geometricallyIntegral_of_geometricallyConnected (clo p)
  obtain ⟨stage⟩ := nonempty_selectedPoleStage E L T hT C₀ D₀
    hSource hPoleC hPoleD
  let coords := coordinatesOfSelectedPoleStage E L T C₀ D₀ stage
  have hFinite := exists_finiteEtale_on_selectedPoleStage E L T C₀ D₀
    hHyperC hHyperD hPoleC hPoleD stage
  obtain ⟨P, hRP, hP, _, parameterCoefficients⟩ := hFinite
  let : Algebra (↥stage.higherRing) P := (Subalgebra.inclusion hRP).toRingHom.toAlgebra
  obtain ⟨coeffA, coeffB, hCoeffA, hCoeffB, hParameter⟩ := parameterCoefficients
  let : ∀ τ, CommRing (coords.A τ) := coords.ringA
  let : ∀ τ, CommRing (coords.B τ) := coords.ringB
  let : ∀ τ, Algebra (↥stage.higherRing) (coords.A τ) := coords.algA
  let : ∀ τ, Algebra (↥stage.higherRing) (coords.B τ) := coords.algB
  let : ∀ τ, Fintype (coords.I τ) := coords.finiteI
  let : ∀ τ, Fintype (coords.J τ) := coords.finiteJ
  let : ∀ τ, Fintype (coords.CA τ) := coords.finiteCA
  let : ∀ τ, Fintype (coords.CB τ) := coords.finiteCB
  let D (τ : M ≃ N) := BoundedMarkedIsomParameterRing
    (markedDeltaCoefficientInclusion (R := ↥stage.higherRing) (S := ↥P)
      (A := coords.A τ) ∘ coords.a τ)
    (markedDeltaCoefficientInclusion (R := ↥stage.higherRing) (S := ↥P)
      (A := coords.B τ) ∘ coords.b τ)
    (markedDeltaCoefficientRelations (S := ↥P) (coords.ra τ))
    (markedDeltaCoefficientRelations (S := ↥P) (coords.rb τ))
    (markedDeltaCoefficientMark ∘ coords.p τ)
    (markedDeltaCoefficientMark ∘ coords.q τ ∘ coords.matchMarks τ) (coeffA τ) (coeffB τ)
  let hTP := stage.original_le_low.trans (stage.low_le_higher.trans hRP)
  have hLifts : HasNativeMarkedParameterLifts T P M N D
      (Subalgebra.inclusion hTP).toRingHom C₀.base D₀.base C₀.marks D₀.marks
      C₀.markSection D₀.markSection := by
    intro A Q ringA domainA dvrA fieldQ η e τ
    exact nativeParameterLifts_on_selectedPoleStage E L T C₀ D₀
      hPoleC hPoleD stage P hRP coeffA coeffB hCoeffA hCoeffB
      (A := A) (Q := Q) η e τ
  exact ⟨P, hTP, hP, ⟨{
    parameter := D
    finiteType := fun τ => (hParameter τ).1
    genericFinite := fun τ => (hParameter τ).2.1
    genericEtale := fun τ => (hParameter τ).2.2
    liftOpen := hLifts }⟩⟩

/-- The geometric generic curves need only be hyperbolic. A single source
mark supplies the pole chart. This includes genus one with two marks and every
positive number of marks in higher genus. -/
theorem exists_common_marked_parameter_models_of_hyperbolic
    (E L : Type) [Field E] [Field L] [IsAlgClosed L] [CharZero L]
    [algEL : Algebra E L]
    (T : Subalgebra ℤ E) (hT : T.FG) [IsFractionRing T E]
    {C D U V : Scheme} {c : C ⟶ Spec (.of E)} {d : D ⟶ Spec (.of E)}
    {j : U ⟶ C} {i : V ⟶ D} {M N : Type} [Finite M] [Finite N]
    {s : M → (Spec (.of E) ⟶ C)} {t : N → (Spec (.of E) ⟶ D)}
    (C₀ : MarkedOpenModel T c j s) (D₀ : MarkedOpenModel T d i t)
    [IsIntegral C] [IsIntegral D] [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (hSource : Nonempty M)
    (hHyperC : 2 < 2 * SmoothProperCurve.geometricGenus E c + Nat.card M)
    (hHyperD : 2 < 2 * SmoothProperCurve.geometricGenus E d + Nat.card N)
    (hPoleC : ∀ m, IsAffineOpen (C₀.marks m).ker.supportComplement ∧
      Nonempty (C₀.marks m).ker.supportComplement)
    (hPoleD : ∀ m, IsAffineOpen (D₀.marks m).ker.supportComplement ∧
      Nonempty (D₀.marks m).ker.supportComplement) :
    ∃ (P : Subalgebra ℤ E) (hTP : T ≤ P), P.FG ∧
      Nonempty (NativeMarkedParameterFamily E T P M N
        (Subalgebra.inclusion hTP).toRingHom C₀.base D₀.base C₀.marks D₀.marks
        C₀.markSection D₀.markSection) := by
  refine exists_common_marked_parameter_models_of_modelDegree E L T hT C₀ D₀
    hSource ?_ ?_ hPoleC hPoleD
  · rw [markedModelPoleDegree_eq]
    exact hHyperC
  · rw [markedModelPoleDegree_eq]
    exact hHyperD

/-- With three marked sections on both sides, the geometric numerical
conditions follow for every genus. -/
theorem exists_common_marked_parameter_models
    (E L : Type) [Field E] [Field L] [IsAlgClosed L] [CharZero L]
    [algEL : Algebra E L]
    (T : Subalgebra ℤ E) (hT : T.FG) [IsFractionRing T E]
    {C D U V : Scheme} {c : C ⟶ Spec (.of E)} {d : D ⟶ Spec (.of E)}
    {j : U ⟶ C} {i : V ⟶ D} {M N : Type} [Finite M] [Finite N]
    {s : M → (Spec (.of E) ⟶ C)} {t : N → (Spec (.of E) ⟶ D)}
    (C₀ : MarkedOpenModel T c j s) (D₀ : MarkedOpenModel T d i t)
    (hThreeC : 3 ≤ Nat.card M) (hThreeD : 3 ≤ Nat.card N)
    (hPoleC : ∀ m, IsAffineOpen (C₀.marks m).ker.supportComplement ∧
      Nonempty (C₀.marks m).ker.supportComplement)
    (hPoleD : ∀ m, IsAffineOpen (D₀.marks m).ker.supportComplement ∧
      Nonempty (D₀.marks m).ker.supportComplement) :
    ∃ (P : Subalgebra ℤ E) (hTP : T ≤ P), P.FG ∧
      Nonempty (NativeMarkedParameterFamily E T P M N
        (Subalgebra.inclusion hTP).toRingHom C₀.base D₀.base C₀.marks D₀.marks
        C₀.markSection D₀.markSection) := by
  have hSource : Nonempty M :=
    (Nat.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) hThreeC)).1
  exact exists_common_marked_parameter_models_of_modelDegree E L T hT C₀ D₀
    hSource (by omega) (by omega) hPoleC hPoleD

end AnabelianGeometry.WeightFiltration
