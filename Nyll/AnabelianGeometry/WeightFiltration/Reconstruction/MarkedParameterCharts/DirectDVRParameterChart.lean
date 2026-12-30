/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.GeometricParameterChart
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AffineChartResidueIndependence
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedHigherFunctionsAcrossStages
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedLowChartTwoStageFunctions

/-! # Direct normalized parameter charts over a valuation ring and its residue field -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf

namespace AnabelianGeometry.WeightFiltration

/-- The direct scalar parameter charts at the chosen valuation and its
residue field retain the exact same generators, relations and higher
coefficient functions from the intermediate model. -/
theorem exists_normalizedMarkedDVRParameterCharts
    {T S R A L : Type} [CommRing T] [CommRing S] [CommRing R] [CommRing A] [Field L]
    [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    [Algebra T A] [Algebra S A] [Algebra R A] [IsScalarTower T S A] [IsScalarTower T R A]
    [IsScalarTower S R A] [Algebra T L] [Algebra S L] [Algebra R L] [Algebra A L]
    [IsScalarTower T S L] [IsScalarTower T R L] [IsScalarTower S R L]
    [IsScalarTower T A L] [IsScalarTower R A L]
    (e : IsLocalRing.ResidueField A ≃+* L)
    (hResidue : algebraMap A L = e.toRingHom.comp (IsLocalRing.residue A))
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _)
    (n m q : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hAffine : IsAffineOpen s.ker.supportComplement)
    (low : NormalizedLowChart (S := S) c s hs n) :
    let bS := specMap T S
    let bR := specMap T R
    let bL := specMap T L
    let bA := specMap T A
    let dR := specMap S R
    let dL := specMap S L
    let cS := pullback.snd c bS
    let cR := pullback.snd c bR
    let cL := pullback.snd c bL
    let cA := pullback.snd c bA
    let cIR := pullback.snd cS dR
    let cIL := pullback.snd cS dL
    let sS := markedSectionAfterBaseChange (S := S) c s hs
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let PS := markedPoleIdeal (S := S) c s hs n
    let PR := markedPoleIdeal (S := R) c s hs n
    let PL := markedPoleIdeal (S := L) c s hs n
    let PA := markedPoleIdeal (S := A) c s hs n
    let HR := markedPoleIdeal (S := R) cS sS hsS m
    let HL := markedPoleIdeal (S := L) cS sS hsS m
    let US := PS.supportComplement
    let UR := PR.supportComplement
    let UL := PL.supportComplement
    let UA := PA.supportComplement
    let _ : Module R Γ(HR.invModule, ⊤) := moduleSectionsOfHom cIR HR.invModule ⊤
    let _ : Module L Γ(HL.invModule, ⊤) := moduleSectionsOfHom cIL HL.invModule ⊤
    let _ : Module L Γ(PL.invModule, ⊤) := moduleSectionsOfHom cL PL.invModule ⊤
    let _ : Algebra R Γ(pullback c bR, UR) := algebraOfHom cR UR
    let _ : Algebra L Γ(pullback c bL, UL) := algebraOfHom cL UL
    let _ : Algebra A Γ(pullback c bA, UA) := algebraOfHom cA UA
    let _ : Algebra R Γ(pullback c bA, UA) :=
      ((algebraMap A Γ(pullback c bA, UA)).comp (algebraMap R A)).toAlgebra
    let _ : Algebra A Γ(pullback c bL, UL) :=
      ((algebraMap L Γ(pullback c bL, UL)).comp (algebraMap A L)).toAlgebra
    let _ : Algebra R Γ(pullback c bL, UL) :=
      ((algebraMap L Γ(pullback c bL, UL)).comp (algebraMap R L)).toAlgebra
    ∀ (gR : pullback c bR ⟶ pullback c bS) (hCartR : IsPullback gR cR cS dR)
      (_hProjR : gR ≫ pullback.fst c bS = pullback.fst c bR) (hOpenR : UR = gR ⁻¹ᵁ US)
      (hHighOpenR : hCartR.isoPullback.hom ⁻¹ᵁ HR.supportComplement = UR)
      (hInvertR : HR.IsInvertible) (basisR : Module.Basis (Fin q) R Γ(HR.invModule, ⊤))
      (η : pullback cS dL ⟶ pullback cS dR)
      (_hη : η ≫ pullback.fst cS dR = pullback.fst cS dL)
      (_hBase : η ≫ cIR = cIL ≫ specMap R L)
      (hHigher : HL.supportComplement ≤ η ⁻¹ᵁ HR.supportComplement)
      (hInvertL : HL.IsInvertible) (basisL : Module.Basis (Fin q) L Γ(HL.invModule, ⊤)),
      (∀ i, markedPoleSectionFunction HL hInvertL (basisL i) =
        η.appLE _ _ hHigher (markedPoleSectionFunction HR hInvertR (basisR i))) →
      Nonempty UL →
    let a (i : Fin low.rank) :=
      gR.appLE US UR hOpenR.le (markedPoleSectionFunction PS low.invertible (low.basis i))
    let u (i : Fin q) :=
      hCartR.isoPullback.hom.appLE _ _ hHighOpenR.ge
        (markedPoleSectionFunction HR hInvertR (basisR i))
    let rel := markedDeltaCoefficientRelations (S := R) low.relations
    ∃ (φA : pullback c bA ⟶ pullback c bR)
      (hCartA : IsPullback φA cA cR (specMap R A))
      (_hProjA : φA ≫ pullback.fst c bR = pullback.fst c bA)
      (hOpenA : UA = φA ⁻¹ᵁ UR)
      (φ : pullback c bL ⟶ pullback c bR) (hCart : IsPullback φ cL cR (specMap R L))
      (_hProj : φ ≫ pullback.fst c bR = pullback.fst c bL) (hOpen : UL = φ ⁻¹ᵁ UR)
      (hLow : PL.IsInvertible) (basis : Module.Basis (Fin low.rank) L Γ(PL.invModule, ⊤))
      (θ : pullback c bL ⟶ pullback c bA) (hCartθ : IsPullback θ cL cA (specMap A L))
      (_hProjθ : θ ≫ pullback.fst c bA = pullback.fst c bL) (hOpenθ : UL = θ ⁻¹ᵁ UA),
      let gA := affineChartPullbackAlgHom cR cA φA hCartA.w UR UA hOpenA.le
      let gL := affineChartPullbackAlgHom cR cL φ hCart.w UR UL hOpen.le
      let f := affineChartPullbackAlgHom cA cL θ hCartθ.w UA UL hOpenθ.le
      (∀ z, f (gA z) = gL z) ∧
      (gL ∘ a = fun i => markedPoleSectionFunction PL hLow (basis i)) ∧
      LinearIndependent A (gA ∘ u) ∧ LinearIndependent L (gL ∘ u) ∧
      let presentation :=
        (aeval (gA ∘ a) : MvPolynomial (Fin low.rank) A →ₐ[A] Γ(pullback c bA, UA))
      Function.Surjective presentation ∧ RingHom.ker presentation.toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R A) ''
          (↑rel : Set (MvPolynomial (Fin low.rank) R))) := by
  intro bS bR bL bA dR dL cS cR cL cA cIR cIL sS hsS PS PR PL PA HR HL US UR UL UA
    modR modL modLow algR algL algA algRA algAL algRL
    gR hCartR hProjR hOpenR hHighOpenR hInvertR basisR
    η hη hBase hHigher hInvertL basisL hBasisL hNe a u rel
  obtain ⟨φ, hCart, hProj, hOpen, hLow, basis, hGen, hLI, _, _⟩ :=
    exists_normalizedMarkedFieldParameterChart (S := S) (R := R) (L := L)
      c s hs n m q hn hm low gR hCartR hProjR hOpenR hHighOpenR
      hInvertR basisR η hη hBase hHigher hInvertL basisL hBasisL hNe
  obtain ⟨vA, hCartvA, hProjvA, hOpenvA, hLowA, basisA, hGenA, hSurjA, hKerA⟩ :=
    low.specialise A
  obtain ⟨φA, hCartA, hProjA, hOpenA, hFunctions⟩ := markedPoleFunctions_appLE_commonTower
    (R := T) (A := S) (S := R) (Q := A) c s hs n
    gR vA hProjR hProjvA hCartR.w hCartvA.w hOpenR hOpenvA
  obtain ⟨θ, hCartθ, hProjθ, hOpenθ, hReduce⟩ := markedPoleFunctions_appLE_commonTower
    (R := T) (A := R) (S := A) (Q := L) c s hs n
    φA φ hProjA hProj hCartA.w hCart.w hOpenA hOpen
  let gA : Γ(pullback c bR, UR) →ₐ[R] Γ(pullback c bA, UA) :=
    affineChartPullbackAlgHom cR cA φA hCartA.w UR UA hOpenA.le
  let hCoeff : θ ≫ cA = cL ≫ Spec.map
      (CommRingCat.ofHom (e.toRingHom.comp (IsLocalRing.residue A))) := by
    rw [← hResidue]
    exact hCartθ.w
  let : SmoothOfRelativeDimension 1 cA :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c bA))
  let : Smooth cA := SmoothOfRelativeDimension.smooth 1 cA
  have hUA : IsAffineOpen UA :=
    markedPoleScalarChart_isAffine (Q := A) c s hs n hn hAffine
  have hResidueLI : LinearIndependent L (fun i => θ.appLE UA UL hOpenθ.le (gA (u i))) := by
    have hReducer : (fun i => θ.appLE UA UL hOpenθ.le (gA (u i))) =
        fun i => φ.appLE UR UL hOpen.le (u i) := funext fun i => hReduce (u i)
    rw [hReducer]
    exact hLI
  have hA := affineChartPullback_linearIndependent_of_residue e cA cL θ hCoeff UA UL hUA
    hOpenθ.le (gA ∘ u) hResidueLI
  have hABasis : gA ∘ a = fun i => markedPoleSectionFunction PA hLowA (basisA i) :=
    funext fun i => (hFunctions _).trans (hGenA i).symm
  refine ⟨φA, hCartA, hProjA, hOpenA, φ, hCart, hProj, hOpen, hLow, basis,
    θ, hCartθ, hProjθ, hOpenθ, hReduce, hGen, hA, hLI, ?_⟩
  intro presentation
  dsimp only [presentation]
  rw [hABasis]
  exact ⟨hSurjA, hKerA.trans
    (congrArg Ideal.span (markedDeltaCoefficientRelations_image_tower low.relations)).symm⟩

end AnabelianGeometry.WeightFiltration
