/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedPoleBases
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.MarkedDeltaParameterCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedGeometricChartFromScalar
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterActualResidueCharts

/-! # Coordinates from the selected marked pole bases -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The literal normalized coordinate functions and evaluations at the selected stage. -/
@[expose] noncomputable def coordinatesOfSelectedPoleStage
    (E L : Type) [Field E] [Field L] [IsAlgClosed L] [CharZero L] [Algebra E L]
    (T : Subalgebra ℤ E)
    {C D U V : Scheme} {c : C ⟶ Spec (.of E)} {d : D ⟶ Spec (.of E)}
    {j : U ⟶ C} {i : V ⟶ D} {M N : Type} [Finite M] [Finite N]
    {s : M → (Spec (.of E) ⟶ C)} {t : N → (Spec (.of E) ⟶ D)}
    (C₀ : MarkedOpenModel T c j s) (D₀ : MarkedOpenModel T d i t) :
    let _ : Algebra T L := ((algebraMap E L).comp (algebraMap T E)).toAlgebra
    let Xlo := markedDeltaLowScheme (N := N) C₀.total D₀.total
    let clo : ∀ p : MarkedDeltaLowIndex N, Xlo p ⟶ Spec (.of T) :=
      markedDeltaLowStructureMap C₀.base D₀.base
    let _ : ∀ p, IsProper (clo p) := fun p => by
      cases p with
      | inl _ => exact C₀.proper
      | inr _ => exact D₀.proper
    let _ : ∀ p, SmoothOfRelativeDimension 1 (clo p) := fun p => by
      cases p with
      | inl _ => exact C₀.smooth
      | inr _ => exact D₀.smooth
    let _ : ∀ p, GeometricallyIntegral (clo p) := fun p => by
      let : Smooth (clo p) := SmoothOfRelativeDimension.smooth 1 (clo p)
      let : GeometricallyConnected (clo p) := by
        cases p with
        | inl _ => exact C₀.connected
        | inr _ => exact D₀.connected
      exact Smooth.geometricallyIntegral_of_geometricallyConnected (clo p)
    ∀ (stage : SelectedPoleStage (L := L) T Xlo clo
      (fun m => markedDeltaLowPoleSection (C₀.marks m) D₀.marks)
      (fun m => markedDeltaLowPoleSection_comp C₀.base D₀.base
        (C₀.marks m) D₀.marks (C₀.markSection m) D₀.markSection)),
      MarkedDeltaParameterCoordinates (↥stage.higherRing) (M ≃ N) := by
  intro algTL Xlo clo hProp hSmooth hIntegral stage
  let m := stage.pole
  let n := stage.degree
  let hn := stage.degree_ne
  let S := stage.lowRing
  let R := stage.higherRing
  let : Algebra T S := (Subalgebra.inclusion stage.original_le_low).toRingHom.toAlgebra
  let : Algebra S R := (Subalgebra.inclusion stage.low_le_higher).toRingHom.toAlgebra
  let : Algebra T R := (Subalgebra.inclusion
    (stage.original_le_low.trans stage.low_le_higher)).toRingHom.toAlgebra
  let : IsScalarTower T S R := IsScalarTower.of_algebraMap_eq' rfl
  let slo := markedDeltaLowPoleSection (C₀.marks m) D₀.marks
  let hslo := markedDeltaLowPoleSection_comp C₀.base D₀.base (C₀.marks m) D₀.marks
    (C₀.markSection m) D₀.markSection
  let low := stage.low
  let high := stage.higher
  let side := markedDeltaEquationSide_chart (N := N) m
  let U (p : MarkedDeltaLowIndex N) :=
    (markedPoleIdeal (S := R) (clo p) (slo p) (hslo p) n).supportComplement
  let B (p : MarkedDeltaLowIndex N) := Γ(pullback (clo p) (specMap T R), U p)
  let ringB (p : MarkedDeltaLowIndex N) : CommRing (B p) :=
    inferInstanceAs (CommRing Γ(pullback (clo p) (specMap T R), U p))
  let algB (p : MarkedDeltaLowIndex N) : Algebra R (B p) :=
    algebraOfHom (pullback.snd (clo p) (specMap T R)) (U p)
  let a (p : MarkedDeltaLowIndex N) := selectedLowFunctions (R := ↥R)
    (clo p) (slo p) (hslo p) n (low p)
  let u (t : MarkedDeltaEquationSide M N) :=
    selectedHigherFunctions (R := ↥R) (clo (side t)) (slo (side t)) (hslo (side t))
      n (low (side t)) (stage.higherDegree t) (high t).rank hn (stage.higherDegree_ne t)
      (high t).invertible (high t).basis
  let : IsProper C₀.base := C₀.proper
  let : IsProper D₀.base := D₀.proper
  exact {
    A := fun _ => B (.inl ())
    B := fun τ => B (.inr (τ m))
    I := fun _ => Fin (low (.inl ())).rank
    J := fun τ => Fin (low (.inr (τ m))).rank
    CA := fun τ => Fin (high (.inl τ)).rank
    CB := fun τ => Fin (high (.inr τ)).rank
    MA := fun _ => {t : M // t ≠ m}
    MB := fun τ => {t : N // t ≠ τ m}
    finiteI := fun _ => inferInstanceAs (Fintype (Fin (low (.inl ())).rank))
    finiteJ := fun τ => inferInstanceAs (Fintype (Fin (low (.inr (τ m))).rank))
    finiteCA := fun τ => inferInstanceAs (Fintype (Fin (high (.inl τ)).rank))
    finiteCB := fun τ => inferInstanceAs (Fintype (Fin (high (.inr τ)).rank))
    ringA := fun _ => ringB (.inl ())
    ringB := fun τ => ringB (.inr (τ m))
    algA := fun _ => algB (.inl ())
    algB := fun τ => algB (.inr (τ m))
    a := fun _ => a (.inl ())
    b := fun τ => a (.inr (τ m))
    ra := fun _ => markedDeltaCoefficientRelations (S := ↥R) (low (.inl ())).relations
    rb := fun τ => markedDeltaCoefficientRelations (S := ↥R) (low (.inr (τ m))).relations
    u := fun τ => u (.inl τ)
    v := fun τ => u (.inr τ)
    p := fun _ => normalizedMarkedChartEvaluation (R := R)
      C₀.base C₀.marks C₀.markSection m n hn C₀.marksDistinct
    q := fun τ => normalizedMarkedChartEvaluation (R := R)
      D₀.base D₀.marks D₀.markSection (τ m) n hn D₀.marksDistinct
    matchMarks := fun τ => markEquivWithoutPole τ m
  }

end AnabelianGeometry.WeightFiltration
