/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedCoordinates
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedNativeSide

/-! # The actual native presentations from the selected stage -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AnabelianGeometry.ArithmeticIsomorphisms EtaleFundamentalGroups IsLocalRing
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- Every other marked section avoids the chosen positive pole power on
each scalar fibre. -/
private theorem nonempty_markedPolePower_fibre
    {T Q M : Type} [CommRing T] [Field Q] [Algebra T Q] [Finite M]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsSeparated c]
    (m : M → (Spec (.of T) ⟶ X)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hDistinct : ∀ z : Spec (.of T), Function.Injective (fun i => m i z))
    (hCard : 3 ≤ Nat.card M) (pole : M) (n : ℕ) (hn : n ≠ 0) :
    Nonempty (markedPoleIdeal (S := Q) c (m pole) (hm pole) n).supportComplement := by
  change Nonempty ↥(((markedSectionAfterBaseChange (S := Q)
    c (m pole) (hm pole)).ker ^ n).support.compl)
  rw [Scheme.IdealSheafData.support_pow _ n hn]
  exact nonempty_markedPole_fibre (E := Q) c m hm hDistinct hCard pole

/-- The selected equation coefficients give the two actual native presentations. -/
theorem nativeParameterSides_on_selectedPoleStage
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
    ∀ (P : Subalgebra ℤ E) (hRP : stage.higherRing ≤ P),
    let R := stage.higherRing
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
    let hTP := stage.original_le_low.trans (stage.low_le_higher.trans hRP)
    ∀ {A Q : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field Q]
      (η : P →+* A) (e : ResidueField A ≃+* Q) (τ : M ≃ N),
    let ρ := e.toRingHom.comp (residue A)
    let _ : Algebra P A := η.toAlgebra
    let _ : Algebra A Q := ρ.toAlgebra
    let _ : Algebra P Q := (ρ.comp η).toAlgebra
    let bCoefficient := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hTP).toRingHom)
    let bA := specMap P A
    let s := specMap A Q
    let cP := pullback.snd C₀.base bCoefficient
    let dP := pullback.snd D₀.base bCoefficient
    let cA := pullback.snd cP bA
    let dA := pullback.snd dP bA
    let mP (i : M) :=
      baseChangeBoundarySection C₀.base bCoefficient (C₀.marks i) (C₀.markSection i)
    let nP (i : N) :=
      baseChangeBoundarySection D₀.base bCoefficient (D₀.marks i) (D₀.markSection i)
    let hmP i : mP i ≫ cP = 𝟙 _ :=
      baseChangeBoundarySection_snd C₀.base bCoefficient (C₀.marks i) (C₀.markSection i)
    let hnP i : nP i ≫ dP = 𝟙 _ :=
      baseChangeBoundarySection_snd D₀.base bCoefficient (D₀.marks i) (D₀.markSection i)
    let mA (i : M) := baseChangeBoundarySection cP bA (mP i) (hmP i)
    let nA (i : N) := baseChangeBoundarySection dP bA (nP i) (hnP i)
    let hmA i : mA i ≫ cA = 𝟙 _ := baseChangeBoundarySection_snd cP bA (mP i) (hmP i)
    let hnA i : nA i ≫ dA = 𝟙 _ := baseChangeBoundarySection_snd dP bA (nP i) (hnP i)
    HasNativeMarkedDVRParameterSide cA s rfl mA hmA stage.pole stage.degree
      (aP τ) (raP τ) (pP τ) (coeffA τ).elements ∧
    HasNativeMarkedDVRParameterSide dA s rfl nA hnA (τ stage.pole) stage.degree
      (bP τ) (rbP τ) (qP τ) (coeffB τ).elements := by
  intro algTL Xlo clo hProp hSmooth hIntegral stage coords P hRP R algRP
    ringA ringB algA algB finI finJ finCA finCB aP bP₀ raP rbP pP qP coeffA coeffB
    hCoeffA hCoeffB hTP
  classical
  let : Fintype M := Fintype.ofFinite M
  let : Fintype N := Fintype.ofFinite N
  let m₀ := stage.pole
  let n := stage.degree
  let hn := stage.degree_ne
  let S := stage.lowRing
  let hTS := stage.original_le_low
  let hSR := stage.low_le_higher
  let low := stage.low
  let higherDegree := stage.higherDegree
  let hHigherDegree := stage.higherDegree_ne
  let high := stage.higher
  let algTS : Algebra T S := (Subalgebra.inclusion hTS).toRingHom.toAlgebra
  let : Algebra T S := algTS
  let slo := markedDeltaLowPoleSection (C₀.marks m₀) D₀.marks
  let hslo := markedDeltaLowPoleSection_comp C₀.base D₀.base (C₀.marks m₀) D₀.marks
    (C₀.markSection m₀) D₀.markSection
  let side := markedDeltaEquationSide_chart (N := N) m₀
  let algSR : Algebra S R := (Subalgebra.inclusion hSR).toRingHom.toAlgebra
  let : Algebra S R := algSR
  let algTR : Algebra T R := (Subalgebra.inclusion (hTS.trans hSR)).toRingHom.toAlgebra
  let : Algebra T R := algTR
  let towerTSR : @IsScalarTower T S R algTS.toSMul algSR.toSMul algTR.toSMul :=
    @IsScalarTower.of_algebraMap_eq T S R _ _ _ algTS algSR algTR (fun _ => rfl)
  let : IsProper C₀.base := C₀.proper
  let : IsProper D₀.base := D₀.proper
  let : SmoothOfRelativeDimension 1 C₀.base := C₀.smooth
  let : SmoothOfRelativeDimension 1 D₀.base := D₀.smooth
  let : GeometricallyIntegral C₀.base := ‹∀ x, GeometricallyIntegral (clo x)› (.inl ())
  let : GeometricallyIntegral D₀.base := by
    let : Smooth D₀.base := D₀.smooth.smooth
    let : GeometricallyConnected D₀.base := D₀.connected
    exact Smooth.geometricallyIntegral_of_geometricallyConnected D₀.base
  intro A Q rA da dva fQ η e τ ρ algPA algAQ algPQ bP bA s
    cP dP cA dA mP nP hmP hnP mA nA hmA hnA
  let algTP : Algebra T P := (Subalgebra.inclusion hTP).toRingHom.toAlgebra
  let : Algebra T P := algTP
  let : Algebra P A := algPA
  let : Algebra A Q := algAQ
  let : Algebra P Q := algPQ
  let algSA : Algebra S A := (η.comp (Subalgebra.inclusion (hSR.trans hRP)).toRingHom).toAlgebra
  let : Algebra S A := algSA
  let algRA : Algebra R A := (η.comp (algebraMap R P)).toAlgebra
  let : Algebra R A := algRA
  let algTA : Algebra T A := (η.comp (algebraMap T P)).toAlgebra
  let : Algebra T A := algTA
  let algSQ : Algebra S Q := (ρ.comp (algebraMap S A)).toAlgebra
  let : Algebra S Q := algSQ
  let algRQ : Algebra R Q := (ρ.comp (algebraMap R A)).toAlgebra
  let : Algebra R Q := algRQ
  let algTQ : Algebra T Q := (ρ.comp (algebraMap T A)).toAlgebra
  let : Algebra T Q := algTQ
  let towerTSA : @IsScalarTower T S A algTS.toSMul algSA.toSMul algTA.toSMul :=
    @IsScalarTower.of_algebraMap_eq T S A _ _ _ algTS algSA algTA (fun _ => rfl)
  let towerTRA : @IsScalarTower T R A algTR.toSMul algRA.toSMul algTA.toSMul :=
    @IsScalarTower.of_algebraMap_eq T R A _ _ _ algTR algRA algTA (fun _ => rfl)
  let towerTPA : @IsScalarTower T P A algTP.toSMul algPA.toSMul algTA.toSMul :=
    @IsScalarTower.of_algebraMap_eq T P A _ _ _ algTP algPA algTA (fun _ => rfl)
  let towerSRA : @IsScalarTower S R A algSR.toSMul algRA.toSMul algSA.toSMul :=
    @IsScalarTower.of_algebraMap_eq S R A _ _ _ algSR algRA algSA (fun _ => rfl)
  let towerRPA : @IsScalarTower R P A algRP.toSMul algPA.toSMul algRA.toSMul :=
    @IsScalarTower.of_algebraMap_eq R P A _ _ _ algRP algPA algRA (fun _ => rfl)
  let towerPAQ : @IsScalarTower P A Q algPA.toSMul algAQ.toSMul algPQ.toSMul :=
    @IsScalarTower.of_algebraMap_eq P A Q _ _ _ algPA algAQ algPQ (fun _ => rfl)
  let : IsScalarTower P A Q := towerPAQ
  let towerTAQ : @IsScalarTower T A Q algTA.toSMul algAQ.toSMul algTQ.toSMul :=
    @IsScalarTower.of_algebraMap_eq T A Q _ _ _ algTA algAQ algTQ (fun _ => rfl)
  let towerRAQ : @IsScalarTower R A Q algRA.toSMul algAQ.toSMul algRQ.toSMul :=
    @IsScalarTower.of_algebraMap_eq R A Q _ _ _ algRA algAQ algRQ (fun _ => rfl)
  let towerTSQ : @IsScalarTower T S Q algTS.toSMul algSQ.toSMul algTQ.toSMul :=
    @IsScalarTower.of_algebraMap_eq T S Q _ _ _ algTS algSQ algTQ (fun _ => rfl)
  let towerTRQ : @IsScalarTower T R Q algTR.toSMul algRQ.toSMul algTQ.toSMul :=
    @IsScalarTower.of_algebraMap_eq T R Q _ _ _ algTR algRQ algTQ (fun _ => rfl)
  let towerSRQ : @IsScalarTower S R Q algSR.toSMul algRQ.toSMul algSQ.toSMul :=
    @IsScalarTower.of_algebraMap_eq S R Q _ _ _ algSR algRQ algSQ (fun _ => rfl)
  let towerRPQ : @IsScalarTower R P Q algRP.toSMul algPQ.toSMul algRQ.toSMul :=
    @IsScalarTower.of_algebraMap_eq R P Q _ _ _ algRP algPQ algRQ (fun _ => rfl)
  have hNeA := nonempty_markedPolePower_fibre (Q := Q) C₀.base C₀.marks C₀.markSection
    C₀.marksDistinct hThreeC m₀ n hn
  have hNeB := nonempty_markedPolePower_fibre (Q := Q) D₀.base D₀.marks D₀.markSection
    D₀.marksDistinct hThreeD (τ m₀) n hn
  let rank (p : MarkedDeltaLowIndex N) := Fin (low p).rank
  let rel (p : MarkedDeltaLowIndex N) := (low p).relations
  let EQ := markedDeltaEquationSide_indices m₀ rank rel
  let VAR := markedDeltaEquationSide_variables m₀ rank
  let algSE : Algebra S E := inferInstance
  have hSideA := @hasNativeMarkedDVRParameterSide_of_selectedPoleBases
      T S R P A Q E (EQ (.inl τ)) (VAR (.inl τ)) M
      _ _ _ _ rA fQ _ da dva algTS algTR algSR towerTSR
      algTA algSA algRA towerTSA towerTRA towerSRA algTQ algSQ algRQ algAQ
      towerTSQ towerTRQ towerSRQ towerTAQ towerRAQ algSE
      algTP algPA algPQ algRP towerTPA towerRPA towerRPQ towerPAQ
      e rfl C₀.total C₀.base C₀.proper C₀.smooth inferInstance
      C₀.marks C₀.markSection C₀.marksDistinct m₀ n (higherDegree (.inl τ))
      hn (hHigherDegree (.inl τ)) (hPoleC m₀).1 (low (.inl ())) _ (high (.inl τ))
      hNeA (coeffA τ).elements (fun t => congrFun (hCoeffA τ) t)
  have hSideB := @hasNativeMarkedDVRParameterSide_of_selectedPoleBases
      T S R P A Q E (EQ (.inr τ)) (VAR (.inr τ)) N
      _ _ _ _ rA fQ _ da dva algTS algTR algSR towerTSR
      algTA algSA algRA towerTSA towerTRA towerSRA algTQ algSQ algRQ algAQ
      towerTSQ towerTRQ towerSRQ towerTAQ towerRAQ algSE
      algTP algPA algPQ algRP towerTPA towerRPA towerRPQ towerPAQ
      e rfl D₀.total D₀.base D₀.proper D₀.smooth inferInstance
      D₀.marks D₀.markSection D₀.marksDistinct (τ m₀) n (higherDegree (.inr τ))
      hn (hHigherDegree (.inr τ)) (hPoleD (τ m₀)).1 (low (.inr (τ m₀))) _ (high (.inr τ))
      hNeB (coeffB τ).elements (fun t => congrFun (hCoeffB τ) t)
  exact ⟨hSideA, hSideB⟩

end AnabelianGeometry.WeightFiltration
