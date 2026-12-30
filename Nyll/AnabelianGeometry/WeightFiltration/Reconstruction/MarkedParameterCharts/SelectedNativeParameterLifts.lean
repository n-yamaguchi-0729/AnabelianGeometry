/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.NativeMarkedParameterFamily
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.BaseChangedNativePair
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedNativeParameterSides

/-! # Lifting on the selected marked parameter family -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AnabelianGeometry.ArithmeticIsomorphisms EtaleFundamentalGroups IsLocalRing
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Construct the native lifts from the chosen coefficients, separately
from the finite étale proof for those same equation rings. -/
theorem nativeParameterLifts_on_selectedPoleStage
    (E L : Type) [Field E] [Field L] [IsAlgClosed L] [CharZero L]
    [algEL : Algebra E L]
    (T : Subalgebra ℤ E)
    {C D U V : Scheme} {c : C ⟶ Spec (.of E)} {d : D ⟶ Spec (.of E)}
    {j : U ⟶ C} {i : V ⟶ D} {M N : Type} [Finite M] [Finite N]
    {s : M → (Spec (.of E) ⟶ C)} {t : N → (Spec (.of E) ⟶ D)}
    (C₀ : MarkedOpenModel T c j s) (D₀ : MarkedOpenModel T d i t)
    (hPoleC : ∀ m, IsAffineOpen (C₀.marks m).ker.supportComplement ∧
      Nonempty (C₀.marks m).ker.supportComplement)
    (hPoleD : ∀ m, IsAffineOpen (D₀.marks m).ker.supportComplement ∧
      Nonempty (D₀.marks m).ker.supportComplement) :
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
    let coords := coordinatesOfSelectedPoleStage E L T C₀ D₀ stage
    ∀ (P : Subalgebra ℤ E) (hRP : stage.higherRing ≤ P),
    let R := stage.higherRing
    let _ : CommSemiring R := (Subalgebra.toCommRing R).toCommSemiring
    let _ : Algebra R P := (Subalgebra.inclusion hRP).toRingHom.toAlgebra
    let _ : ∀ τ, CommRing (coords.A τ) := coords.ringA
    let _ : ∀ τ, CommRing (coords.B τ) := coords.ringB
    let _ : ∀ τ, Algebra R (coords.A τ) := coords.algA
    let _ : ∀ τ, Algebra R (coords.B τ) := coords.algB
    let _ : ∀ τ, Fintype (coords.I τ) := coords.finiteI
    let _ : ∀ τ, Fintype (coords.J τ) := coords.finiteJ
    let _ : ∀ τ, Fintype (coords.CA τ) := coords.finiteCA
    let _ : ∀ τ, Fintype (coords.CB τ) := coords.finiteCB
    let aP (τ : M ≃ N) :=
      markedDeltaCoefficientInclusion (R := R) (S := ↥P) (A := coords.A τ) ∘ coords.a τ
    let bP (τ : M ≃ N) :=
      markedDeltaCoefficientInclusion (R := R) (S := ↥P) (A := coords.B τ) ∘ coords.b τ
    let raP (τ : M ≃ N) := markedDeltaCoefficientRelations (S := ↥P) (coords.ra τ)
    let rbP (τ : M ≃ N) := markedDeltaCoefficientRelations (S := ↥P) (coords.rb τ)
    let pP (τ : M ≃ N) := markedDeltaCoefficientMark (S := ↥P) ∘ coords.p τ
    let qP (τ : M ≃ N) := markedDeltaCoefficientMark (S := ↥P) ∘ coords.q τ
    ∀ (coeffA : ∀ τ, MarkedIsomEquationCoefficients (R := P) (C₀ := coords.CA τ)
        (markedIsomFirstAlgebraEquation (aP τ) (rbP τ)))
      (coeffB : ∀ τ, MarkedIsomEquationCoefficients (R := P) (C₀ := coords.CB τ)
        (markedIsomSecondAlgebraEquation (bP τ) (raP τ))),
    (∀ τ, (coeffA τ).elements =
      markedDeltaCoefficientInclusion (R := R) (S := ↥P) (A := coords.A τ) ∘ coords.u τ) →
    (∀ τ, (coeffB τ).elements =
      markedDeltaCoefficientInclusion (R := R) (S := ↥P) (A := coords.B τ) ∘ coords.v τ) →
    let parameter (τ : M ≃ N) := BoundedMarkedIsomParameterRing
      (aP τ) (bP τ) (raP τ) (rbP τ) (pP τ) (qP τ ∘ coords.matchMarks τ)
      (coeffA τ) (coeffB τ)
    let hTP := stage.original_le_low.trans (stage.low_le_higher.trans hRP)
    HasNativeMarkedParameterLifts T P M N parameter
      (Subalgebra.inclusion hTP).toRingHom C₀.base D₀.base C₀.marks D₀.marks
      C₀.markSection D₀.markSection := by
  intro algTL Xlo clo hProp hSmooth hIntegral stage coords P hRP R scalarR algRP
    ringA ringB algA algB finI finJ finCA finCB aP bP₀ raP rbP pP qP coeffA coeffB
    hCoeffA hCoeffB parameter hTP
    A Q rA da dva fQ η e τ ρ bP bA s cP dP cA dA mP nP hmP hnP mA nA hmA hnA
    UA VA i j hi hj hM hN W H hW hH hMatch hLift
  let : Algebra T P := (Subalgebra.inclusion hTP).toRingHom.toAlgebra
  let : Algebra P A := η.toAlgebra
  let : Algebra A Q := ρ.toAlgebra
  let : Algebra P Q := (ρ.comp η).toAlgebra
  let : IsScalarTower P A Q := IsScalarTower.of_algebraMap_eq' rfl
  let : IsProper C₀.base := C₀.proper
  let : IsProper D₀.base := D₀.proper
  let : SmoothOfRelativeDimension 1 C₀.base := C₀.smooth
  let : SmoothOfRelativeDimension 1 D₀.base := D₀.smooth
  let : GeometricallyIntegral C₀.base := hIntegral (.inl ())
  let : GeometricallyIntegral D₀.base := by
    let : Smooth D₀.base := D₀.smooth.smooth
    let : GeometricallyConnected D₀.base := D₀.connected
    exact Smooth.geometricallyIntegral_of_geometricallyConnected D₀.base
  have hSides := nativeParameterSides_on_selectedPoleStage E L T C₀ D₀
    hPoleC hPoleD stage P hRP coeffA coeffB hCoeffA hCoeffB η e τ
  exact exists_nativeMarkedOpenIso_of_baseChangedParameterSides
    (T := ↥T) (S := ↥P) (A := A) (Q := Q)
    C₀.base D₀.base C₀.marks D₀.marks C₀.markSection D₀.markSection
    C₀.marksDistinct D₀.marksDistinct τ stage.pole stage.degree stage.degree_ne
    (aP τ) (bP₀ τ) (raP τ) (rbP τ) (pP τ) (qP τ) (coeffA τ) (coeffB τ)
    i j hM hN W H hW hH hMatch hSides.1 hSides.2 hLift

end AnabelianGeometry.WeightFiltration
