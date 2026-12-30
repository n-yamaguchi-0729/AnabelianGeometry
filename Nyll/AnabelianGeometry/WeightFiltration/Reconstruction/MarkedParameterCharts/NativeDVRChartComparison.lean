/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedScalarTowerNativeModels
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedNativePoleChartComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedNativeDVRResidueSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NativeResiduePoleGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralMarkedGeometricChartFromScalar

/-! # The actual marked chart isomorphisms at the chosen valuation -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- The pullback of disjoint marked sections is pointwise injective on labels. -/
theorem baseChangeBoundarySection_pointwise_injective
    {B B' X : Scheme} (c : X ⟶ B) (b : B' ⟶ B) {M : Type}
    (m : M → (B ⟶ X)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (h : ∀ z : B, Function.Injective (fun i => m i z)) (z : B') :
    Function.Injective (fun i => baseChangeBoundarySection c b (m i) (hm i) z) := by
  intro i j hij
  have hProj (l : M) : pullback.fst c b (baseChangeBoundarySection c b (m l) (hm l) z) =
      m l (b z) :=
    congrArg (fun u : B' ⟶ X => u z) (baseChangeBoundarySection_fst c b (m l) (hm l))
  exact h (b z) ((hProj i).symm.trans ((congrArg (pullback.fst c b) hij).trans (hProj j)))

private theorem baseChangeBoundarySection_eq_markedSectionAfterBaseChange
    {T A : Type} [CommRing T] [CommRing A] [Algebra T A] {X : Scheme}
    (c : X ⟶ Spec (.of T)) (m : Spec (.of T) ⟶ X) (hm : m ≫ c = 𝟙 _) :
    baseChangeBoundarySection c (specMap T A) m hm =
      markedSectionAfterBaseChange (S := A) c m hm := by
  apply pullback.hom_ext
  · exact (baseChangeBoundarySection_fst c (specMap T A) m hm).trans
      (pullback.lift_fst _ _ _).symm
  · exact (baseChangeBoundarySection_snd c (specMap T A) m hm).trans
      (pullback.lift_snd _ _ _).symm

/-- Comparing the direct scalar models with the native pullback models
preserves both residue and integral evaluations and the complete normalized
pole span in the residue field. -/
theorem exists_nativeMarkedDVRChartComparison
    {T S A Q M I : Type} [CommRing T] [CommRing S] [CommRing A] [Field Q]
    [Algebra T S] [Algebra T A] [Algebra T Q] [Algebra S A] [Algebra A Q]
    [IsScalarTower T S A] [IsScalarTower T A Q]
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (m : M → (Spec (.of T) ⟶ X)) (hm : ∀ i, m i ≫ c = 𝟙 _)
    (hDist : ∀ z : Spec (.of T), Function.Injective (fun i => m i z))
    (pole : M) (n : ℕ) (hn : n ≠ 0) :
    let b := specMap T S
    let a := specMap S A
    let s := specMap A Q
    let a₀ := specMap T A
    let s₀ := specMap T Q
    let cS := pullback.snd c b
    let cA := pullback.snd cS a
    let cQ := pullback.fst s cA
    let XA := pullback c a₀
    let XQ := pullback c s₀
    let YA := pullback cS a
    let YQ := pullback s cA
    let dA := pullback.snd c a₀
    let dQ := pullback.snd c s₀
    let mS i := baseChangeBoundarySection c b (m i) (hm i)
    let hmS i : mS i ≫ cS = 𝟙 _ := baseChangeBoundarySection_snd c b (m i) (hm i)
    let mA i := baseChangeBoundarySection cS a (mS i) (hmS i)
    let hmA i : mA i ≫ cA = 𝟙 _ := baseChangeBoundarySection_snd cS a (mS i) (hmS i)
    let mQ i := chosenPlaceResidueSection s cA (mA i) (hmA i)
    let hmQ i : mQ i ≫ cQ = 𝟙 _ :=
      (chosenPlaceResidueSection_projections s cA (mA i) (hmA i)).1
    let pA i := markedSectionAfterBaseChange (S := A) c (m i) (hm i)
    let hpA i : pA i ≫ dA = 𝟙 _ := pullback.lift_snd _ _ _
    let pQ i := markedSectionAfterBaseChange (S := Q) c (m i) (hm i)
    let hpQ i : pQ i ≫ dQ = 𝟙 _ := pullback.lift_snd _ _ _
    let PA := (pA pole).ker ^ n
    let PQ := (pQ pole).ker ^ n
    let IA := (mA pole).ker ^ n
    let IQ := (mQ pole).ker ^ n
    let UA := PA.supportComplement
    let UQ := PQ.supportComplement
    let VA := IA.supportComplement
    let VQ := IQ.supportComplement
    let _ : Algebra A Γ(XA, UA) := algebraOfHom dA UA
    let _ : Algebra A Γ(YA, VA) := algebraOfHom cA VA
    let _ : Algebra Q Γ(XQ, UQ) := algebraOfHom dQ UQ
    let _ : Algebra Q Γ(YQ, VQ) := algebraOfHom cQ VQ
    let _ : Module Q Γ(PQ.invModule, ⊤) := moduleSectionsOfHom dQ PQ.invModule ⊤
    let _ : Module Q Γ(IQ.invModule, ⊤) := moduleSectionsOfHom cQ IQ.invModule ⊤
    ∀ (θ : XQ ⟶ XA)
      (_hProj : θ ≫ pullback.fst c a₀ = pullback.fst c s₀)
      (hBase : θ ≫ dA = dQ ≫ s)
      (hOpen : UQ ≤ θ ⁻¹ᵁ UA)
      (hPQ : PQ.IsInvertible) (basis : Module.Basis I Q Γ(PQ.invModule, ⊤)),
    ∃ (hNative : VQ ≤ (pullback.snd s cA) ⁻¹ᵁ VA)
      (hVA : ∀ i : {j : M // j ≠ pole}, ⊤ ≤ (mA i.val) ⁻¹ᵁ VA)
      (hVQ : ∀ i : {j : M // j ≠ pole}, ⊤ ≤ (mQ i.val) ⁻¹ᵁ VQ)
      (hUA : ∀ i : {j : M // j ≠ pole}, ⊤ ≤ (pA i.val) ⁻¹ᵁ UA)
      (hUQ : ∀ i : {j : M // j ≠ pole}, ⊤ ≤ (pQ i.val) ⁻¹ᵁ UQ)
      (J : Type) (hIQ : IQ.IsInvertible) (basis' : Module.Basis J Q Γ(IQ.invModule, ⊤))
      (eA : Γ(XA, UA) ≃ₐ[A] Γ(YA, VA)) (eQ : Γ(XQ, UQ) ≃ₐ[Q] Γ(YQ, VQ)),
      let f := affineChartPullbackAlgHom dA dQ θ hBase UA UQ hOpen
      let F := affineChartPullbackAlgHom cA cQ (pullback.snd s cA)
        (Limits.pullback.condition (f := s) (g := cA)).symm VA VQ hNative
      (∀ z, F (eA z) = eQ (f z)) ∧
      (∀ (i : {j : M // j ≠ pole}) z,
        affineMarkedSectionEvaluation cA (mA i.val) (hmA i.val) VA (hVA i) (eA z) =
          affineMarkedSectionEvaluation dA (pA i.val) (hpA i.val) UA (hUA i) z) ∧
      (∀ (i : {j : M // j ≠ pole}) z,
        affineMarkedSectionEvaluation cQ (mQ i.val) (hmQ i.val) VQ (hVQ i) (eQ z) =
          affineMarkedSectionEvaluation dQ (pQ i.val) (hpQ i.val) UQ (hUQ i) z) ∧
      Submodule.span Q (Set.range (fun i => eQ (markedPoleSectionFunction PQ hPQ (basis i)))) =
        Submodule.span Q (Set.range (fun j => markedPoleSectionFunction IQ hIQ (basis' j))) := by
  intro b a s a₀ s₀ cS cA cQ XA XQ YA YQ dA dQ mS hmS mA hmA mQ hmQ pA hpA pQ hpQ
    PA PQ IA IQ UA UQ VA VQ algA algVA algQ algVQ modQ modVQ θ hProj hBase hOpen hPQ basis
  let : IsProper dA := inferInstanceAs (IsProper (pullback.snd c a₀))
  let : IsProper dQ := inferInstanceAs (IsProper (pullback.snd c s₀))
  let : IsProper cS := inferInstanceAs (IsProper (pullback.snd c b))
  let : IsProper cA := inferInstanceAs (IsProper (pullback.snd cS a))
  let : SmoothOfRelativeDimension 1 cS :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c b))
  let : SmoothOfRelativeDimension 1 cA :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd cS a))
  let : IsProper cQ := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback s cA).flip inferInstance
  let : SmoothOfRelativeDimension 1 cQ :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback s cA).flip inferInstance
  have hDistS := baseChangeBoundarySection_pointwise_injective c b m hm hDist
  have hDistA := baseChangeBoundarySection_pointwise_injective cS a mS hmS hDistS
  obtain ⟨hNative, hVA, hVQ⟩ :=
    nativeResiduePoleComplement_of_markedSections cA s mA hmA hDistA pole n hn
  have hDisj := originalMarkedSections_disjoint_ranges c m hm hDist
  let hUA (i : {j : M // j ≠ pole}) : ⊤ ≤ (pA i.val) ⁻¹ᵁ UA :=
    markedSectionAfterBaseChange_lies_in_poleComplement (S := A) c
      (m pole) (m i.val) (hm pole) (hm i.val) (hDisj i.val pole i.property) n hn
  let hUQ (i : {j : M // j ≠ pole}) : ⊤ ≤ (pQ i.val) ⁻¹ᵁ UQ :=
    markedSectionAfterBaseChange_lies_in_poleComplement (S := Q) c
      (m pole) (m i.val) (hm pole) (hm i.val) (hDisj i.val pole i.property) n hn
  obtain ⟨EA, EQ, hEA, hEQ, hMarkA, hMarkQ, hSq⟩ :=
    exists_markedScalarTowerNativeModelIsos c b a s a₀ s₀
      (Algebra.Descent.specMap_tower T S A) (Algebra.Descent.specMap_tower T A Q) m hm
  have hMarkA' (i : M) : mA i ≫ EA.hom = pA i :=
    (hMarkA i).trans (baseChangeBoundarySection_eq_markedSectionAfterBaseChange c (m i) (hm i))
  have hMarkQ' (i : M) : mQ i ≫ EQ.hom = pQ i :=
    (hMarkQ i).trans (baseChangeBoundarySection_eq_markedSectionAfterBaseChange c (m i) (hm i))
  obtain ⟨hEAInv, eA, hValueA, hEvalA⟩ :=
    exists_markedPoleChartAlgEquiv_preservingEvaluations dA cA EA hEA
      pA mA hpA hmA hMarkA' pole n hUA hVA
  have hIQ : IQ.IsInvertible :=
    (Scheme.Hom.isInvertible_ker_of_comp_eq_id (mQ pole) (hmQ pole)).pow n
  let J := Module.Free.ChooseBasisIndex Q Γ(IQ.invModule, ⊤)
  let basis' := Module.Free.chooseBasis Q Γ(IQ.invModule, ⊤)
  obtain ⟨hEQInv, eQ, hValueQ, hEvalQ, hSpan⟩ :=
    exists_markedPoleChartAlgEquiv_preservingEvaluations_and_span dQ cQ EQ hEQ
      pQ mQ hpQ hmQ hMarkQ' pole n hPQ hIQ basis basis' hUQ hVQ
  have hSquare := markedNativeResidueAlgHom_apply dA cA dQ cQ EA.hom EQ.hom θ
    (pullback.snd s cA) (hSq θ hProj hBase) hBase
    (Limits.pullback.condition (f := s) (g := cA)).symm
    UA VA UQ VQ hEAInv.ge hEQInv.ge hOpen hNative.le eA eQ hValueA hValueQ
  exact ⟨hNative.le, hVA, hVQ, hUA, hUQ, J, hIQ, basis', eA, eQ, hSquare,
    fun i z => DFunLike.congr_fun (hEvalA i) z,
    fun i z => DFunLike.congr_fun (hEvalQ i) z, hSpan⟩

end AnabelianGeometry.WeightFiltration
