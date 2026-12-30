/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedGeometricChartFromScalar
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedHigherFunctionsAcrossStages
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedLowChartTwoStageFunctions

/-! # Scalar presentations of a normalized marked parameter chart -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf

namespace AnabelianGeometry.WeightFiltration

/-- One normalized parameter chart over any selected field uses the same
intermediate generators, relations and higher coefficient functions. -/
theorem exists_normalizedMarkedFieldParameterChart
    {T S R L : Type} [CommRing T] [CommRing S] [CommRing R]
    [Field L]
    [Algebra T S] [Algebra T R] [Algebra T L] [Algebra S R] [Algebra S L] [Algebra R L]
    [IsScalarTower T S R] [IsScalarTower T S L] [IsScalarTower T R L] [IsScalarTower S R L]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _)
    (n m q : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (low : NormalizedLowChart (S := S) c s hs n) :
    let bS := specMap T S
    let bR := specMap T R
    let bL := specMap T L
    let dR := specMap S R
    let dL := specMap S L
    let cS := pullback.snd c bS
    let cR := pullback.snd c bR
    let cL := pullback.snd c bL
    let cIR := pullback.snd cS dR
    let cIL := pullback.snd cS dL
    let sS := markedSectionAfterBaseChange (S := S) c s hs
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let PS := markedPoleIdeal (S := S) c s hs n
    let PR := markedPoleIdeal (S := R) c s hs n
    let PL := markedPoleIdeal (S := L) c s hs n
    let HR := markedPoleIdeal (S := R) cS sS hsS m
    let HL := markedPoleIdeal (S := L) cS sS hsS m
    let US := PS.supportComplement
    let UR := PR.supportComplement
    let UL := PL.supportComplement
    let _ : Module R Γ(HR.invModule, ⊤) := moduleSectionsOfHom cIR HR.invModule ⊤
    let _ : Module L Γ(HL.invModule, ⊤) := moduleSectionsOfHom cIL HL.invModule ⊤
    let _ : Module L Γ(PL.invModule, ⊤) := moduleSectionsOfHom cL PL.invModule ⊤
    let _ : Algebra R Γ(pullback c bR, UR) := algebraOfHom cR UR
    let _ : Algebra L Γ(pullback c bL, UL) := algebraOfHom cL UL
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
    ∃ (φ : pullback c bL ⟶ pullback c bR) (hCart : IsPullback φ cL cR (specMap R L))
      (_hProj : φ ≫ pullback.fst c bR = pullback.fst c bL)
      (hOpen : UL = φ ⁻¹ᵁ UR) (hLow : PL.IsInvertible)
      (basis : Module.Basis (Fin low.rank) L Γ(PL.invModule, ⊤)),
      let f := affineChartPullbackAlgHom cR cL φ hCart.w UR UL hOpen.le
      (f ∘ a = fun i => markedPoleSectionFunction PL hLow (basis i)) ∧
      LinearIndependent L (f ∘ u) ∧
      let presentation :=
        (aeval (f ∘ a) : MvPolynomial (Fin low.rank) L →ₐ[L] Γ(pullback c bL, UL))
      Function.Surjective presentation ∧ RingHom.ker presentation.toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap R L) ''
          (↑rel : Set (MvPolynomial (Fin low.rank) R))) := by
  intro bS bR bL dR dL cS cR cL cIR cIL sS hsS PS PR PL HR HL US UR UL
    modR modL modLow algR algL algRL gR hCartR hProjR hOpenR hHighOpenR hInvertR basisR
    η hη hBase hHigher hInvertL basisL hBasisL hNe a u rel
  obtain ⟨gL, hCartL, hProjL, hOpenL, hInvLowL, basisLowL, hGenL, hSurjL, hKerL⟩ :=
    low.specialise L
  obtain ⟨φ, hCartφ, hProjφ, hOpenφ, hApp⟩ := markedPoleFunctions_appLE_commonTower
    (R := T) (A := S) (S := R) (Q := L) c s hs n
    gR gL hProjR hProjL hCartR.w hCartL.w hOpenR hOpenL
  have hComp := directScalarTransition_comp c gR gL φ
    hProjR hProjL hProjφ hCartR.w hCartL.w hCartφ.w
  obtain ⟨hIR, hScalars⟩ := exists_normalizedHigherFunctions_acrossStages
    c s hs n m q hn hm gR hCartR hOpenR hInvertR basisR
  obtain ⟨_, _, _, _, hLI⟩ := hScalars L gL hCartL hOpenL hNe φ η
    hComp hCartφ.w hη hBase hOpenφ.le hHigher hInvertL basisL hBasisL
  let pull : Γ(pullback c bR, UR) →ₐ[R] Γ(pullback c bL, UL) :=
    affineChartPullbackAlgHom cR cL φ hCartφ.w UR UL hOpenφ.le
  have hFunctions : pull ∘ a = fun i => markedPoleSectionFunction PL hInvLowL (basisLowL i) :=
    funext fun i => (hApp _).trans (hGenL i).symm
  let presentation := (aeval (pull ∘ a) : MvPolynomial (Fin low.rank) L →ₐ[L] Γ(pullback c bL, UL))
  have hSurj : Function.Surjective presentation := by
    dsimp only [presentation]
    rw [hFunctions]
    exact hSurjL
  have hRel : RingHom.ker presentation.toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R L) ''
        (↑rel : Set (MvPolynomial (Fin low.rank) R))) := by
    dsimp only [presentation]
    rw [hFunctions]
    exact hKerL.trans
      (congrArg Ideal.span (markedDeltaCoefficientRelations_image_tower low.relations)).symm
  exact ⟨φ, hCartφ, hProjφ, hOpenφ, hInvLowL, basisLowL, hFunctions, hLI, hSurj, hRel⟩

/-- A side of the marked isomorphism equations admits its geometric chart
with the exact original functions over the intermediate coefficient ring.
The higher and lower functions are transported through the same square. -/
theorem nonempty_markedDeltaGeometricChart_of_normalizedScalarBases
    {T S R L M : Type} [CommRing T] [CommRing S] [CommRing R]
    [Field L] [IsAlgClosed L] [CharZero L] [Fintype M]
    [Algebra T S] [Algebra T R] [Algebra T L] [Algebra S R] [Algebra S L] [Algebra R L]
    [IsScalarTower T S R] [IsScalarTower T S L] [IsScalarTower T R L] [IsScalarTower S R L]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (s : M → (Spec (.of T) ⟶ X)) (hs : ∀ i, s i ≫ c = 𝟙 _)
    (hDistinct : ∀ z : Spec (.of T), Function.Injective (fun i => s i z))
    (pole : M) (hHyper : 2 < markedPoleDegreeMinimum (L := L) c + Fintype.card M)
    (n m q : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hAffine : IsAffineOpen (s pole).ker.supportComplement)
    (hLarge : markedPoleDegreeMinimum (L := L) c ≤ n)
    (low : NormalizedLowChart (S := S) c (s pole) (hs pole) n) :
    let bS := specMap T S
    let bR := specMap T R
    let bL := specMap T L
    let dR := specMap S R
    let dL := specMap S L
    let cS := pullback.snd c bS
    let cR := pullback.snd c bR
    let cL := pullback.snd c bL
    let cIR := pullback.snd cS dR
    let cIL := pullback.snd cS dL
    let sS := markedSectionAfterBaseChange (S := S) c (s pole) (hs pole)
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let PS := markedPoleIdeal (S := S) c (s pole) (hs pole) n
    let PR := markedPoleIdeal (S := R) c (s pole) (hs pole) n
    let PL := markedPoleIdeal (S := L) c (s pole) (hs pole) n
    let HR := markedPoleIdeal (S := R) cS sS hsS m
    let HL := markedPoleIdeal (S := L) cS sS hsS m
    let US := PS.supportComplement
    let UR := PR.supportComplement
    let UL := PL.supportComplement
    let _ : Module R Γ(HR.invModule, ⊤) := moduleSectionsOfHom cIR HR.invModule ⊤
    let _ : Module L Γ(HL.invModule, ⊤) := moduleSectionsOfHom cIL HL.invModule ⊤
    let _ : Algebra R Γ(pullback c bR, UR) := algebraOfHom cR UR
    let _ : Algebra L Γ(pullback c bL, UL) := algebraOfHom cL UL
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
    let p := normalizedMarkedChartEvaluation (R := R) c s hs pole n hn hDistinct
    Nonempty (MarkedDeltaGeometricChart R L Γ(pullback c bR, UR) Γ(pullback c bL, UL)
      (Fin low.rank) (Fin q) {i : M // i ≠ pole} a u rel p) := by
  intro bS bR bL dR dL cS cR cL cIR cIL sS hsS PS PR PL HR HL US UR UL
    modR modL algR algL algRL gR hCartR hProjR hOpenR hHighOpenR hInvertR basisR
    η hη hBase hHigher hInvertL basisL hBasisL hNe a u rel p
  obtain ⟨φ, hCartφ, hProjφ, hOpenφ, hInvLowL, basisLowL, hFunctions, hLI, hSurj, hRel⟩ :=
    exists_normalizedMarkedFieldParameterChart (S := S) (R := R) (L := L)
      c (s pole) (hs pole) n m q hn hm low gR hCartR hProjR hOpenR hHighOpenR
      hInvertR basisR η hη hBase hHigher hInvertL basisL hBasisL hNe
  exact ⟨literalMarkedGeometricChart_from_scalarPresentation (T := T) (R := R) (L := L)
    c s hs hDistinct pole hHyper n hn
    hAffine a u rel φ hProjφ hCartφ.w hOpenφ.le hInvLowL basisLowL hLarge hNe
    hFunctions hLI hSurj hRel⟩

end AnabelianGeometry.WeightFiltration
