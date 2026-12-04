/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.MarkedDeltaParameterCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedGenericSide
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedGeometricSide
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedEquationSpanScalarTransfer

/-! # The finite étale generic parameter family -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

/-- The literal equations of the selected normalized bases have finite
étale generic fibres after choosing their common coefficient stage. -/
theorem exists_finiteEtale_on_selectedPoleStage
    (E L : Type) [Field E] [Field L] [IsAlgClosed L] [CharZero L]
    [algEL : Algebra E L]
    (T : Subalgebra ℤ E)
    {C D U V : Scheme} {c : C ⟶ Spec (.of E)} {d : D ⟶ Spec (.of E)}
    {j : U ⟶ C} {i : V ⟶ D} {M N : Type} [Finite M] [Finite N]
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
    HasFiniteEtaleMarkedDeltaParameterFamily stage.higherRing coords := by
  intro algTL Xlo clo hProp hSmooth hIntegral stage coords
  classical
  let : Fintype M := Fintype.ofFinite M
  let : Fintype N := Fintype.ofFinite N
  rcases stage with ⟨m₀, n, hn, hMin, S, hTS, hFracS, low,
    R, hSR, hR, hFracR, higherDegree, hHigherDegree, high⟩
  let algTS : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
  let : Algebra T S := algTS
  let : IsFractionRing S E := hFracS
  let slo := markedDeltaLowPoleSection (C₀.marks m₀) D₀.marks
  let hslo := markedDeltaLowPoleSection_comp C₀.base D₀.base (C₀.marks m₀) D₀.marks
    (C₀.markSection m₀) D₀.markSection
  let P := MarkedDeltaEquationSide M N
  let side := markedDeltaEquationSide_chart (N := N) m₀
  let algSR : Algebra S R := (Subalgebra.inclusion hSR).toRingHom.toAlgebra
  let : Algebra S R := algSR
  let algTR : Algebra T R := (Subalgebra.inclusion (hTS.trans hSR)).toRingHom.toAlgebra
  let : Algebra T R := algTR
  let : IsScalarTower T S R := IsScalarTower.of_algebraMap_eq' rfl
  let algTE : Algebra T E := inferInstance
  let algSE : Algebra S E := inferInstance
  let algRE : Algebra R E := inferInstance
  let towerSRE : @IsScalarTower S R E algSR.toSMul algRE.toSMul algSE.toSMul :=
    @IsScalarTower.of_algebraMap_eq' S R E _ _ _ algSR algRE algSE rfl
  let towerTSE : @IsScalarTower T S E algTS.toSMul algSE.toSMul algTE.toSMul :=
    @IsScalarTower.of_algebraMap_eq' T S E _ _ _ algTS algSE algTE rfl
  let : @IsScalarTower S R E algSR.toSMul algRE.toSMul algSE.toSMul := towerSRE
  let : @IsScalarTower T S E algTS.toSMul algSE.toSMul algTE.toSMul := towerTSE
  let : IsScalarTower T R E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsFractionRing R E := hFracR
  let rankH (t : P) := (high t).rank
  let basisH (t : P) := (high t).basis
  let hInvH (t : P) := (high t).invertible
  let hHigher (t : P) := (high t).normalized
  let gR (p : MarkedDeltaLowIndex N) :=
    selectedLowProjection (R := ↥R) (clo p) (slo p) (hslo p) n (low p)
  let hCartR (p : MarkedDeltaLowIndex N) :=
    selectedLowProjection_isPullback (R := ↥R) (clo p) (slo p) (hslo p) n (low p)
  let hOpenR (p : MarkedDeltaLowIndex N) :=
    selectedLowProjection_open (R := ↥R) (clo p) (slo p) (hslo p) n (low p)
  let hNonempty (Q : Type) [Field Q] [Algebra T Q] (p : MarkedDeltaLowIndex N) :
      Nonempty (markedPoleIdeal (S := Q) (clo p) (slo p) (hslo p) n).supportComplement := by
    change Nonempty ↥(((markedSectionAfterBaseChange (S := Q)
      (clo p) (slo p) (hslo p)).ker ^ n).support.compl)
    rw [Scheme.IdealSheafData.support_pow _ n hn]
    cases p with
    | inl _ =>
      let : IsProper C₀.base := C₀.proper
      exact nonempty_markedPole_fibre (E := Q) C₀.base C₀.marks C₀.markSection
        C₀.marksDistinct hThreeC m₀
    | inr j =>
      let : IsProper D₀.base := D₀.proper
      exact nonempty_markedPole_fibre (E := Q) D₀.base D₀.marks D₀.markSection
        D₀.marksDistinct hThreeD j
  let bS := specMap T S
  let bR := specMap T R
  let bE := specMap T E
  let dR := specMap S R
  let dE := specMap S E
  let XS (p : MarkedDeltaLowIndex N) := pullback (clo p) bS
  let XR (p : MarkedDeltaLowIndex N) := pullback (clo p) bR
  let XE (p : MarkedDeltaLowIndex N) := pullback (clo p) bE
  let cS (p : MarkedDeltaLowIndex N) := pullback.snd (clo p) bS
  let cR (p : MarkedDeltaLowIndex N) := pullback.snd (clo p) bR
  let cE (p : MarkedDeltaLowIndex N) := pullback.snd (clo p) bE
  let sS (p : MarkedDeltaLowIndex N) :=
    markedSectionAfterBaseChange (S := S) (clo p) (slo p) (hslo p)
  let hsS (p : MarkedDeltaLowIndex N) : sS p ≫ cS p = 𝟙 _ := pullback.lift_snd _ _ _
  let PS (p : MarkedDeltaLowIndex N) := markedPoleIdeal (S := S) (clo p) (slo p) (hslo p) n
  let US (p : MarkedDeltaLowIndex N) := (PS p).supportComplement
  let UR (p : MarkedDeltaLowIndex N) :=
    (markedPoleIdeal (S := R) (clo p) (slo p) (hslo p) n).supportComplement
  let UE (p : MarkedDeltaLowIndex N) :=
    (markedPoleIdeal (S := E) (clo p) (slo p) (hslo p) n).supportComplement
  let I (p : MarkedDeltaLowIndex N) := Fin (low p).rank
  let A (p : MarkedDeltaLowIndex N) : Type := Γ(XS p, US p)
  let : ∀ p, CommRing (A p) := fun p => inferInstanceAs (CommRing Γ(XS p, US p))
  let algSA (p : MarkedDeltaLowIndex N) : Algebra S (A p) := algebraOfHom (cS p) (US p)
  let : ∀ p, Algebra S (A p) := algSA
  let a (p : MarkedDeltaLowIndex N) (j : I p) : A p :=
    markedPoleSectionFunction (PS p) (low p).invertible ((low p).basis j)
  let rel (p : MarkedDeltaLowIndex N) := (low p).relations
  let uR (t : P) := selectedHigherFunctions (R := ↥R)
    (clo (side t)) (slo (side t)) (hslo (side t)) n (low (side t))
    (higherDegree t) (rankH t) hn (hHigherDegree t) (hInvH t) (basisH t)
  let equations := markedDeltaEquationSide_polynomials m₀ I A a rel
  let AR (p : MarkedDeltaLowIndex N) : Type := Γ(XR p, UR p)
  let AE (p : MarkedDeltaLowIndex N) : Type := Γ(XE p, UE p)
  let : ∀ p, CommRing (AR p) := fun p => inferInstanceAs (CommRing Γ(XR p, UR p))
  let : ∀ p, CommRing (AE p) := fun p => inferInstanceAs (CommRing Γ(XE p, UE p))
  let algRAR (p : MarkedDeltaLowIndex N) : Algebra R (AR p) := algebraOfHom (cR p) (UR p)
  let algEAE (p : MarkedDeltaLowIndex N) : Algebra E (AE p) := algebraOfHom (cE p) (UE p)
  let : ∀ p, Algebra R (AR p) := algRAR
  let : ∀ p, Algebra E (AE p) := algEAE
  let algSAR (p : MarkedDeltaLowIndex N) : Algebra S (AR p) :=
    ((algebraMap R (AR p)).comp (algebraMap S R)).toAlgebra
  let algRAE (p : MarkedDeltaLowIndex N) : Algebra R (AE p) :=
    ((algebraMap E (AE p)).comp (algebraMap R E)).toAlgebra
  let : ∀ p, Algebra S (AR p) := algSAR
  let : ∀ p, Algebra R (AE p) := algRAE
  let algSAE (p : MarkedDeltaLowIndex N) : Algebra S (AE p) :=
    ((algebraMap R (AE p)).comp (algebraMap S R)).toAlgebra
  let : ∀ p, Algebra S (AE p) := algSAE
  let towerSAR (p : MarkedDeltaLowIndex N) :
      @IsScalarTower S R (AR p) algSR.toSMul (algRAR p).toSMul (algSAR p).toSMul :=
    @IsScalarTower.of_algebraMap_eq' S R (AR p) _ _ _ algSR (algRAR p) (algSAR p) rfl
  let towerSAE (p : MarkedDeltaLowIndex N) :
      @IsScalarTower S R (AE p) algSR.toSMul (algRAE p).toSMul (algSAE p).toSMul :=
    @IsScalarTower.of_algebraMap_eq' S R (AE p) _ _ _ algSR (algRAE p) (algSAE p) rfl
  let towerRAE (p : MarkedDeltaLowIndex N) :
      @IsScalarTower R E (AE p) algRE.toSMul (algEAE p).toSMul (algRAE p).toSMul :=
    @IsScalarTower.of_algebraMap_eq' R E (AE p) _ _ _ algRE (algEAE p) (algRAE p) rfl
  let iR (p : MarkedDeltaLowIndex N) : A p →ₐ[S] AR p := affineChartPullbackAlgHom
    (cS p) (cR p) (gR p) (hCartR p).w (US p) (UR p) (hOpenR p).le
  let aR (p : MarkedDeltaLowIndex N) := iR p ∘ a p
  let rR (p : MarkedDeltaLowIndex N) := markedDeltaCoefficientRelations (S := R) (rel p)
  have hAff0 (p : MarkedDeltaLowIndex N) : IsAffineOpen (slo p).ker.supportComplement := by
    cases p with
    | inl _ => exact (hPoleC m₀).1
    | inr j => exact (hPoleD j).1
  have hGeneric (t : P) := exists_selectedPoleBasis_genericCoefficientSpan (S := ↥S)
    (R := ↥R) (E := E) (IsFractionRing.injective R E)
    (clo (side t)) (slo (side t)) (hslo (side t)) n (higherDegree t) hn (hHigherDegree t)
    (hAff0 (side t)) (low (side t)) (equations t) (high t) (hNonempty E (side t))
  choose iE hInjE hSpanLow using hGeneric
  have hSpanA (τ : M ≃ N) : ∀ e d, iE (.inl τ)
      ((markedIsomFirstAlgebraEquation (aR (.inl ())) (rR (.inr (τ m₀))) e).coeff d) ∈
        Submodule.span E (Set.range (iE (.inl τ) ∘ uR (.inl τ))) := by
    let : DecidableEq (MvPolynomial (I (.inr (τ m₀))) R) := Classical.decEq _
    let p₀ : MarkedDeltaLowIndex N := .inl ()
    exact @firstMarkedEquation_genericSpan_of_scalarMap S R E (A p₀) (AR p₀) (AE p₀)
      (I (.inl ())) (I (.inr (τ m₀))) (Fin (rankH (.inl τ)))
      _ _ _ _ _ _ algSR (algSA p₀) (algSAR p₀) (algRAR p₀) (towerSAR p₀)
      (algSAE p₀) (algRAE p₀) (towerSAE p₀) (algEAE p₀) _ _ _
      (iR p₀) (iE (.inl τ)) (a p₀) (rel (.inr (τ m₀)))
      (iE (.inl τ) ∘ uR (.inl τ)) (hSpanLow (.inl τ))
  have hSpanB (τ : M ≃ N) : ∀ e d, iE (.inr τ)
      ((markedIsomSecondAlgebraEquation (aR (.inr (τ m₀))) (rR (.inl ())) e).coeff d) ∈
        Submodule.span E (Set.range (iE (.inr τ) ∘ uR (.inr τ))) := by
    let : DecidableEq (MvPolynomial (I (.inl ())) R) := Classical.decEq _
    let p₀ : MarkedDeltaLowIndex N := .inr (τ m₀)
    exact @secondMarkedEquation_genericSpan_of_scalarMap S R E (A p₀) (AR p₀) (AE p₀)
      (I (.inl ())) (I (.inr (τ m₀))) (Fin (rankH (.inr τ)))
      _ _ _ _ _ _ algSR (algSA p₀) (algSAR p₀) (algRAR p₀) (towerSAR p₀)
      (algSAE p₀) (algRAE p₀) (towerSAE p₀) (algEAE p₀) _ _ _
      (iR p₀) (iE (.inr τ)) (a p₀) (rel (.inl ()))
      (iE (.inr τ) ∘ uR (.inr τ)) (hSpanLow (.inr τ))
  let algSL : Algebra S L := ((algebraMap E L).comp (algebraMap S E)).toAlgebra
  let algRL : Algebra R L := ((algebraMap E L).comp (algebraMap R E)).toAlgebra
  let : Algebra S L := algSL
  let : Algebra R L := algRL
  let towerTSL : @IsScalarTower T S L algTS.toSMul algSL.toSMul algTL.toSMul :=
    @IsScalarTower.of_algebraMap_eq' T S L _ _ _ algTS algSL algTL rfl
  let towerSRL : @IsScalarTower S R L algSR.toSMul algRL.toSMul algSL.toSMul :=
    @IsScalarTower.of_algebraMap_eq' S R L _ _ _ algSR algRL algSL rfl
  let : @IsScalarTower T S L algTS.toSMul algSL.toSMul algTL.toSMul := towerTSL
  let : @IsScalarTower S R L algSR.toSMul algRL.toSMul algSL.toSMul := towerSRL
  let : @IsScalarTower T R L algTR.toSMul algRL.toSMul algTL.toSMul :=
    @IsScalarTower.of_algebraMap_eq' T R L _ _ _ algTR algRL algTL rfl
  let : @IsScalarTower R E L algRE.toSMul algEL.toSMul algRL.toSMul :=
    @IsScalarTower.of_algebraMap_eq' R E L _ _ _ algRE algEL algRL rfl
  let bL := specMap T L
  let XL (p : MarkedDeltaLowIndex N) := pullback (clo p) bL
  let cL (p : MarkedDeltaLowIndex N) := pullback.snd (clo p) bL
  let PL (p : MarkedDeltaLowIndex N) := markedPoleIdeal (S := L) (clo p) (slo p) (hslo p) n
  let UL (p : MarkedDeltaLowIndex N) := (PL p).supportComplement
  let AL (p : MarkedDeltaLowIndex N) : Type := Γ(XL p, UL p)
  let : ∀ p, CommRing (AL p) := fun p => inferInstanceAs (CommRing Γ(XL p, UL p))
  let algLAL (p : MarkedDeltaLowIndex N) : Algebra L (AL p) := algebraOfHom (cL p) (UL p)
  let : ∀ p, Algebra L (AL p) := algLAL
  let algRAL (p : MarkedDeltaLowIndex N) : Algebra R (AL p) :=
    ((algebraMap L (AL p)).comp (algebraMap R L)).toAlgebra
  let : ∀ p, Algebra R (AL p) := algRAL
  let towerRAL (p : MarkedDeltaLowIndex N) :
      @IsScalarTower R L (AL p) algRL.toSMul (algLAL p).toSMul (algRAL p).toSMul :=
    @IsScalarTower.of_algebraMap_eq' R L (AL p) _ _ _ algRL (algLAL p) (algRAL p) rfl
  have hCardC : 3 ≤ Fintype.card M := by
    simpa only [Nat.card_eq_fintype_card] using hThreeC
  have hCardD : 3 ≤ Fintype.card N := by
    simpa only [Nat.card_eq_fintype_card] using hThreeD
  let : IsProper C₀.base := C₀.proper
  let : IsProper D₀.base := D₀.proper
  let : SmoothOfRelativeDimension 1 C₀.base := C₀.smooth
  let : SmoothOfRelativeDimension 1 D₀.base := D₀.smooth
  let : GeometricallyIntegral C₀.base := ‹∀ x, GeometricallyIntegral (clo x)› (.inl ())
  let : GeometricallyIntegral D₀.base := by
    let : Smooth D₀.base := D₀.smooth.smooth
    let : GeometricallyConnected D₀.base := D₀.connected
    exact Smooth.geometricallyIntegral_of_geometricallyConnected D₀.base
  have geoLeft (τ : M ≃ N) :=
    nonempty_markedDeltaGeometricChart_of_selectedPoleBases (S := ↥S) (R := ↥R) (L := L)
      C₀.base C₀.marks C₀.markSection C₀.marksDistinct m₀ hCardC n
      (higherDegree (.inl τ))
      hn (hHigherDegree (.inl τ)) (hPoleC m₀).1 (hMin (.inl ()))
      (low (.inl ())) _ (high (.inl τ)) (hNonempty L (.inl ()))
  have geoRight (τ : M ≃ N) :=
    nonempty_markedDeltaGeometricChart_of_selectedPoleBases (S := ↥S) (R := ↥R) (L := L)
      D₀.base D₀.marks D₀.markSection D₀.marksDistinct (τ m₀) hCardD n
      (higherDegree (.inr τ))
      hn (hHigherDegree (.inr τ)) (hPoleD (τ m₀)).1 (hMin (.inr (τ m₀)))
      (low (.inr (τ m₀))) _ (high (.inr τ)) (hNonempty L (.inr (τ m₀)))
  let geoA (τ : M ≃ N) := (geoLeft τ).some
  let geoB (τ : M ≃ N) := (geoRight τ).some
  exact @HasFiniteEtaleMarkedDeltaParameterFamily.of_geometricCharts
    E L _ _ _ algEL R hR hFracR algRL
    (@IsScalarTower.of_algebraMap_eq' R E L _ _ _ algRE algEL algRL rfl)
    (M ≃ N) _ coords
    (fun _ => AE (.inl ())) (fun τ => AE (.inr (τ m₀)))
    (fun _ => AL (.inl ())) (fun τ => AL (.inr (τ m₀))) _ _ _ _
    (fun _ => algRAL (.inl ())) (fun τ => algRAL (.inr (τ m₀)))
    (fun _ => algLAL (.inl ())) (fun τ => algLAL (.inr (τ m₀)))
    (fun _ => towerRAL (.inl ())) (fun τ => towerRAL (.inr (τ m₀)))
    (fun _ => algRAE (.inl ())) (fun τ => algRAE (.inr (τ m₀)))
    (fun _ => algEAE (.inl ())) (fun τ => algEAE (.inr (τ m₀)))
    (fun _ => towerRAE (.inl ())) (fun τ => towerRAE (.inr (τ m₀)))
    (fun τ => iE (.inl τ)) (fun τ => iE (.inr τ))
    (fun τ => hInjE (.inl τ)) (fun τ => hInjE (.inr τ)) hSpanA hSpanB
    (fun _ => inferInstanceAs (Finite {i : M // i ≠ m₀}))
    (fun τ => inferInstanceAs (Finite {i : N // i ≠ τ m₀})) geoA geoB

end AnabelianGeometry.WeightFiltration
