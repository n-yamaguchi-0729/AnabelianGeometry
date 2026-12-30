/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedDeltaNativeResidueTransport
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.DirectDVRParameterChart
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.NativeDVRChartComparison

/-! # The native parameter chart at the chosen valuation -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open EtaleFundamentalGroups
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_TwoAffineOpenCover_exists_stage_baseChangeIsos_structureSheaf

open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- The marked chart of a direct scalar model gives the parameter presentation
and the residue pole span on the native model, with the same coefficients. -/
private theorem exists_nativeMarkedParameterChart_of_directResidueChart
    {R S A k B DA Dk NA Nk I J M I' : Type}
    [CommRing R] [CommRing S] [CommRing A] [Field k] [CommRing B]
    [CommRing DA] [CommRing Dk] [CommRing NA] [CommRing Nk]
    [Algebra R S] [Algebra R A] [Algebra R k] [Algebra R B]
    [Algebra S A] [Algebra S k] [Algebra A k]
    [IsScalarTower R S A] [IsScalarTower R S k] [IsScalarTower S A k]
    [Algebra R DA] [Algebra R Dk] [Algebra S DA] [Algebra S Dk] [Algebra S NA]
    [Algebra A DA] [Algebra A Dk] [Algebra A NA] [Algebra A Nk]
    [Algebra k Dk] [Algebra k Nk]
    [IsScalarTower R S DA] [IsScalarTower R S Dk] [IsScalarTower S A DA]
    [IsScalarTower S A Dk] [IsScalarTower S k Dk] [IsScalarTower S A NA]
    (a : I → B) (u : J → B) (r : Finset (MvPolynomial I R))
    (gA : B →ₐ[R] DA) (gk : B →ₐ[R] Dk) (f : DA →ₐ[A] Dk) (F : NA →ₐ[A] Nk)
    (hReduce : ∀ z, f (gA z) = gk z)
    (eA : DA ≃ₐ[A] NA) (ek : Dk ≃ₐ[k] Nk) (hSquare : ∀ z, F (eA z) = ek (f z))
    (p : M → B →ₐ[R] R)
    (pA : M → DA →ₐ[A] A) (pk : M → Dk →ₐ[k] k)
    (PA : M → NA →ₐ[A] A) (Pk : M → Nk →ₐ[k] k)
    (hDirectA : ∀ m z, pA m (gA z) = algebraMap R A (p m z))
    (hDirectk : ∀ m z, pk m (gk z) = algebraMap R k (p m z))
    (hEvalA : ∀ m z, PA m (eA z) = pA m z)
    (hEvalk : ∀ m z, Pk m (ek z) = pk m z)
    (hSurj : Function.Surjective (aeval (gA ∘ a) : MvPolynomial I A →ₐ[A] DA))
    (hKer : RingHom.ker (aeval (gA ∘ a) : MvPolynomial I A →ₐ[A] DA).toRingHom =
      Ideal.span (MvPolynomial.map (algebraMap R A) '' (↑r : Set (MvPolynomial I R))))
    (hIndA : LinearIndependent A (gA ∘ u)) (hIndk : LinearIndependent k (gk ∘ u))
    (coeff : J → S ⊗[R] B) (v : I' → Nk) :
    let inc : B →ₐ[R] S ⊗[R] B := markedDeltaCoefficientInclusion
    (∀ j, coeff j = inc (u j)) →
    Submodule.span k (Set.range (ek ∘ gk ∘ a)) = Submodule.span k (Set.range v) →
    ∃ G : S ⊗[R] B →ₐ[S] NA,
      let P := (aeval (G ∘ inc ∘ a) : MvPolynomial I A →ₐ[A] NA)
      Function.Surjective P ∧ RingHom.ker P.toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap S A) ''
          (↑(markedDeltaCoefficientRelations (S := S) r) : Set (MvPolynomial I S))) ∧
      (∀ m z, PA m (G z) = algebraMap S A (markedDeltaCoefficientMark (p m) z)) ∧
      (∀ m z, Pk m (F (G z)) = algebraMap S k (markedDeltaCoefficientMark (p m) z)) ∧
      LinearIndependent A (G ∘ coeff) ∧ LinearIndependent k (F ∘ G ∘ coeff) ∧
      Submodule.span k (Set.range (F ∘ G ∘ inc ∘ a)) = Submodule.span k (Set.range v) := by
  intro inc hc hSpan
  obtain ⟨g, hgA, hgk, hGen, hRel, hp, hq⟩ :=
    exists_markedDeltaScalarChartResidueTower (S := S) a r gA gk f hReduce
      p pA pk hSurj hKer hDirectA hDirectk
  have hLI : LinearIndependent A (g ∘ inc ∘ u) := by
    have h : g ∘ inc ∘ u = gA ∘ u := funext fun j => hgA (u j)
    rwa [h]
  have hLIₛ : LinearIndependent k (f ∘ g ∘ inc ∘ u) := by
    have h : f ∘ g ∘ inc ∘ u = gk ∘ u := funext fun j => hgk (u j)
    rwa [h]
  obtain ⟨G, _, hG, hGen', hRel', hp', hq', hLI', hLIₛ'⟩ :=
    exists_markedDeltaNativeChart_of_directCharts a u r g f F eA ek hSquare
      p pA PA pk Pk hEvalA hEvalk hGen hRel hp hq hLI hLIₛ
  have hCoeff : coeff = inc ∘ u := funext hc
  have hFunctions : F ∘ G ∘ inc ∘ a = ek ∘ gk ∘ a := by
    funext j
    exact (hG (inc (a j))).trans (congrArg ek (hgk (a j)))
  refine ⟨G, hGen', hRel', hp', hq', ?_, ?_, ?_⟩
  · rw [hCoeff]
    exact hLI'
  · rw [hCoeff]
    exact hLIₛ'
  · rwa [hFunctions]

/-- The literal normalized generators and higher coefficients define the native
chart of the integral and residue curves at the chosen place. -/
theorem exists_nativeMarkedDVRParameterChart
    {T S R P A L M : Type} [CommRing T] [CommRing S] [CommRing R] [CommRing P]
    [CommRing A] [Field L] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    [Algebra T A] [Algebra S A] [Algebra R A] [IsScalarTower T S A] [IsScalarTower T R A]
    [IsScalarTower S R A] [Algebra T L] [Algebra S L] [Algebra R L] [Algebra A L]
    [IsScalarTower T S L] [IsScalarTower T R L] [IsScalarTower S R L]
    [IsScalarTower T A L] [IsScalarTower R A L]
    [Algebra T P] [Algebra P A] [Algebra P L] [Algebra R P]
    [IsScalarTower T P A] [IsScalarTower R P A] [IsScalarTower R P L] [IsScalarTower P A L]
    (e : IsLocalRing.ResidueField A ≃+* L)
    (hResidue : algebraMap A L = e.toRingHom.comp (IsLocalRing.residue A))
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (marks : M → (Spec (.of T) ⟶ X)) (hMarks : ∀ i, marks i ≫ c = 𝟙 _)
    (hDistinct : ∀ z : Spec (.of T), Function.Injective (fun i => marks i z))
    (pole : M) (n m q : ℕ) (hn : n ≠ 0) (hm : m ≠ 0)
    (hAffine : IsAffineOpen (marks pole).ker.supportComplement)
    (low : NormalizedLowChart (S := S) c (marks pole) (hMarks pole) n) :
    let s := marks pole
    let hs := hMarks pole
    let bS := specMap T S
    let bR := specMap T R
    let bL := specMap T L
    let bA := specMap T A
    let dR := specMap S R
    let dSL := specMap S L
    let cS := pullback.snd c bS
    let cR := pullback.snd c bR
    let cL := pullback.snd c bL
    let cA := pullback.snd c bA
    let cIR := pullback.snd cS dR
    let cIL := pullback.snd cS dSL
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
      (η : pullback cS dSL ⟶ pullback cS dR)
      (_hη : η ≫ pullback.fst cS dR = pullback.fst cS dSL)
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
    let bP := specMap T P
    let pA := specMap P A
    let r := specMap A L
    let cP := pullback.snd c bP
    let dA := pullback.snd cP pA
    let dL := pullback.fst r dA
    let NA := pullback cP pA
    let NL := pullback r dA
    let mP i := baseChangeBoundarySection c bP (marks i) (hMarks i)
    let hmP i : mP i ≫ cP = 𝟙 _ := baseChangeBoundarySection_snd c bP (marks i) (hMarks i)
    let mA i := baseChangeBoundarySection cP pA (mP i) (hmP i)
    let hmA i : mA i ≫ dA = 𝟙 _ := baseChangeBoundarySection_snd cP pA (mP i) (hmP i)
    let mL i := chosenPlaceResidueSection r dA (mA i) (hmA i)
    let hmL i : mL i ≫ dL = 𝟙 _ :=
      (chosenPlaceResidueSection_projections r dA (mA i) (hmA i)).1
    let IA := (mA pole).ker ^ n
    let IL := (mL pole).ker ^ n
    let VA := IA.supportComplement
    let VL := IL.supportComplement
    let _ : Module L Γ(IL.invModule, ⊤) := moduleSectionsOfHom dL IL.invModule ⊤
    let _ : Algebra A Γ(NA, VA) := algebraOfHom dA VA
    let _ : Algebra L Γ(NL, VL) := algebraOfHom dL VL
    let _ : Algebra P Γ(NA, VA) := ((algebraMap A Γ(NA, VA)).comp (algebraMap P A)).toAlgebra
    let _ : Algebra A Γ(NL, VL) := ((algebraMap L Γ(NL, VL)).comp (algebraMap A L)).toAlgebra
    let B := P ⊗[R] Γ(pullback c bR, UR)
    let inc : Γ(pullback c bR, UR) →ₐ[R] B := markedDeltaCoefficientInclusion
    let p := normalizedMarkedChartEvaluation (R := R) c marks hMarks pole n hn hDistinct
    let relP := markedDeltaCoefficientRelations (S := P) rel
    ∀ coeff : Fin q → B, (∀ j, coeff j = inc (u j)) →
    ∃ (hVA : ∀ i : {j : M // j ≠ pole}, ⊤ ≤ (mA i.val) ⁻¹ᵁ VA)
      (hVL : ∀ i : {j : M // j ≠ pole}, ⊤ ≤ (mL i.val) ⁻¹ᵁ VL)
      (hRes : VL ≤ (pullback.snd r dA) ⁻¹ᵁ VA)
      (J : Type) (hIL : IL.IsInvertible) (basis : Module.Basis J L Γ(IL.invModule, ⊤))
      (G : B →ₐ[P] Γ(NA, VA)),
      let F := affineChartPullbackAlgHom dA dL (pullback.snd r dA)
        (Limits.pullback.condition (f := r) (g := dA)).symm VA VL hRes
      let P₀ := (aeval (G ∘ inc ∘ a) : MvPolynomial (Fin low.rank) A →ₐ[A] Γ(NA, VA))
      Function.Surjective P₀ ∧ RingHom.ker P₀.toRingHom =
        Ideal.span (MvPolynomial.map (algebraMap P A) '' (↑relP : Set (MvPolynomial _ P))) ∧
      (∀ (i : {j : M // j ≠ pole}) z,
        affineMarkedSectionEvaluation dA (mA i.val) (hmA i.val) VA (hVA i) (G z) =
          algebraMap P A (markedDeltaCoefficientMark (p i) z)) ∧
      (∀ (i : {j : M // j ≠ pole}) z,
        affineMarkedSectionEvaluation dL (mL i.val) (hmL i.val) VL (hVL i) (F (G z)) =
          algebraMap P L (markedDeltaCoefficientMark (p i) z)) ∧
      LinearIndependent A (G ∘ coeff) ∧ LinearIndependent L (F ∘ G ∘ coeff) ∧
      Submodule.span L (Set.range (F ∘ G ∘ inc ∘ a)) =
        Submodule.span L (Set.range (fun j => markedPoleSectionFunction IL hIL (basis j))) := by
  intro s hs bS bR bL bA dR dSL cS cR cL cA cIR cIL sS hsS PS PR PL PA HR HL US UR UL UA
    modR modL modLow algR algL algA algRA algAL algRL
    gR hCartR hProjR hOpenR hHighOpenR hInvertR basisR
    η hη hBase hHigher hInvertL basisL hBasisL hNe a u rel
    bP pA r cP dA' dL' NA NL mP hmP mA hmA mL hmL IA IL VA VL modNL algNA algNL algPNA algANL
    B inc p relP coeff hCoeff
  obtain ⟨φA, hCartA, hProjA, hOpenA, φ, hCart, hProj, hOpen, hLow, basisLow,
      θ, hCartθ, hProjθ, hOpenθ, hReduce, hGen, hIndA, hIndL, hSurj, hKer⟩ :=
    exists_normalizedMarkedDVRParameterCharts (S := S) (R := R)
      e hResidue c (marks pole) (hMarks pole) n m q hn hm hAffine low
      gR hCartR hProjR hOpenR hHighOpenR hInvertR basisR
      η hη hBase hHigher hInvertL basisL hBasisL hNe
  obtain ⟨hRes, hVA, hVL, hUA, hUL, J, hIL, basis, eA, eL, hSquare, hEvalA, hEvalL, hSpan⟩ :=
    exists_nativeMarkedDVRChartComparison (S := P) c marks hMarks hDistinct pole n hn θ
      hProjθ hCartθ.w hOpenθ.le hLow basisLow
  let DA := Γ(pullback c bA, UA)
  let DL := Γ(pullback c bL, UL)
  let NA₀ := Γ(NA, VA)
  let NL₀ := Γ(NL, VL)
  let : Algebra P DA := ((algebraMap A DA).comp (algebraMap P A)).toAlgebra
  let : Algebra P DL := ((algebraMap L DL).comp (algebraMap P L)).toAlgebra
  let : IsScalarTower P A DA := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower P L DL := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower P A NA₀ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R A DA := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R L DL := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A L DL := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R P DA := IsScalarTower.to₁₂₄ R P A DA
  let : IsScalarTower R P DL := IsScalarTower.to₁₂₄ R P L DL
  let : IsScalarTower P A DL := IsScalarTower.to₁₂₄ P A L DL
  let gA := affineChartPullbackAlgHom cR cA φA hCartA.w UR UA hOpenA.le
  let gL := affineChartPullbackAlgHom cR cL φ hCart.w UR UL hOpen.le
  let f := affineChartPullbackAlgHom cA cL θ hCartθ.w UA UL hOpenθ.le
  let F := affineChartPullbackAlgHom dA' dL' (pullback.snd r dA')
    (Limits.pullback.condition (f := r) (g := dA')).symm VA VL hRes
  let pDA := normalizedMarkedChartEvaluation (R := A) c marks hMarks pole n hn hDistinct
  let pDL := normalizedMarkedChartEvaluation (R := L) c marks hMarks pole n hn hDistinct
  let pNA (i : {j : M // j ≠ pole}) :=
    affineMarkedSectionEvaluation dA' (mA i.val) (hmA i.val) VA (hVA i)
  let pNL (i : {j : M // j ≠ pole}) :=
    affineMarkedSectionEvaluation dL' (mL i.val) (hmL i.val) VL (hVL i)
  have hDisj := originalMarkedSections_disjoint_ranges c marks hMarks hDistinct
  have hMarksA : ∀ i z, pDA i (gA z) = algebraMap R A (p i z) :=
    normalizedChart_scalarEvaluations c marks hMarks pole n hn
      (fun i hi => hDisj i pole hi) φA hProjA hCartA.w hOpenA.le
  have hMarksL : ∀ i z, pDL i (gL z) = algebraMap R L (p i z) :=
    normalizedChart_scalarEvaluations c marks hMarks pole n hn
      (fun i hi => hDisj i pole hi) φ hProj hCart.w hOpen.le
  let v j := markedPoleSectionFunction IL hIL (basis j)
  have hLowFunctions : eL ∘ gL ∘ a =
      fun i => eL (markedPoleSectionFunction PL hLow (basisLow i)) :=
    congrArg (fun f : Fin low.rank → DL => eL ∘ f) hGen
  have hSpan' : Submodule.span L (Set.range (eL ∘ gL ∘ a)) =
      Submodule.span L (Set.range v) :=
    (congrArg (fun f => Submodule.span L (Set.range f)) hLowFunctions).trans hSpan
  obtain ⟨G, hP, hRel, hE, hEₛ, hI, hIₛ, hSp⟩ :=
    exists_nativeMarkedParameterChart_of_directResidueChart (S := P) a u rel
      gA gL f F hReduce eA eL hSquare p pDA pDL pNA pNL hMarksA hMarksL hEvalA hEvalL
      hSurj hKer hIndA hIndL coeff v hCoeff hSpan'
  exact ⟨hVA, hVL, hRes, J, hIL, basis, G, hP, hRel, hE, hEₛ, hI, hIₛ, hSp⟩

end AnabelianGeometry.WeightFiltration
