/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.SelectedPoleBases
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AffineChartPullbackInjective
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.DirectHigherCoefficientSpan
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.NormalizedScalarMarkingGeometry

/-! # The higher coefficient bounds on a generic chart -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

/-- The literal scalar map at the intermediate stage embeds the low chart
in the generic one. The images of the selected higher functions bound all
coefficients of the given lower-stage equations. -/
theorem exists_selectedPoleBasis_genericCoefficientSpan
    {T S R E I J : Type} [CommRing T] [CommRing S] [CommRing R] [Field E]
    [Algebra T S] [Algebra T R] [Algebra S R] [IsScalarTower T S R]
    [Algebra T E] [Algebra R E] [IsScalarTower T R E]
    (hInject : Function.Injective (algebraMap R E))
    {X : Scheme} (c : X ⟶ Spec (.of T)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) (n k : ℕ) (hn : n ≠ 0) (hk : k ≠ 0)
    (hAffine : IsAffineOpen s.ker.supportComplement)
    (low : NormalizedLowChart (S := S) c s hs n) :
    let _ : Algebra S E := ((algebraMap R E).comp (algebraMap S R)).toAlgebra
    let bS := specMap T S
    let bR := specMap T R
    let bE := specMap T E
    let cS := pullback.snd c bS
    let cR := pullback.snd c bR
    let cE := pullback.snd c bE
    let sS := markedSectionAfterBaseChange (S := S) c s hs
    let hsS : sS ≫ cS = 𝟙 _ := pullback.lift_snd _ _ _
    let US := (markedPoleIdeal (S := S) c s hs n).supportComplement
    let UR := (markedPoleIdeal (S := R) c s hs n).supportComplement
    let UE := (markedPoleIdeal (S := E) c s hs n).supportComplement
    ∀ (eqs : I → MvPolynomial J Γ(pullback c bS, US))
      (high : HigherPoleBasis (K := E) (R := R) cS sS hsS US eqs k),
      Nonempty UE →
    let AS := Γ(pullback c bS, US)
    let AR := Γ(pullback c bR, UR)
    let AE := Γ(pullback c bE, UE)
    let _ : Algebra S AS := algebraOfHom cS US
    let _ : Algebra R AR := algebraOfHom cR UR
    let _ : Algebra E AE := algebraOfHom cE UE
    let _ : Algebra S AR := ((algebraMap R AR).comp (algebraMap S R)).toAlgebra
    let _ : Algebra R AE := ((algebraMap E AE).comp (algebraMap R E)).toAlgebra
    let g := selectedLowProjection (R := R) c s hs n low
    let i := affineChartPullbackAlgHom cS cR g
      (selectedLowProjection_isPullback (R := R) c s hs n low).w US UR
      (selectedLowProjection_open (R := R) c s hs n low).le
    let u := selectedHigherFunctions (R := R) c s hs n low
      k high.rank hn hk high.invertible high.basis
    ∃ f : AR →ₐ[R] AE, Function.Injective f ∧
      ∀ e d, f (i ((eqs e).coeff d)) ∈ Submodule.span E (Set.range (f ∘ u)) := by
  intro algSE bS bR bE cS cR cE sS hsS US UR UE eqs high hNe AS AR AE
    algS algR algE algSR algRE g i u
  let : IsScalarTower S R E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower T S E := IsScalarTower.to₁₂₄ T S R E
  obtain ⟨hCart, hProj, hOpen, hLow⟩ :=
    selectedLowProjection_spec (R := R) c s hs n low
  obtain ⟨gE, hCartE, hProjE, hOpenE, f, hCartf, hProjf, hOpenf, hComp, _⟩ := hLow.2.2 E
  obtain ⟨η, hCartη, hProjη, hOpenη, hInvertE, basisE, hBasisE⟩ := high.normalized.1 E
  let F : AR →ₐ[R] AE := affineChartPullbackAlgHom cR cE f hCartf.w UR UE hOpenf.le
  refine ⟨F, ?_, ?_⟩
  · let : SmoothOfRelativeDimension 1 cR :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c bR))
    let : Smooth cR := SmoothOfRelativeDimension.smooth 1 cR
    have hAffR := markedPoleScalarChart_isAffine (Q := R) c s hs n hn hAffine
    exact affineChartPullbackAlgHom_injective_of_flat cR cE f hCartf UR hAffR UE hOpenf hInject
  · obtain ⟨hR, hScalar⟩ := exists_normalizedHigherFunctions_acrossStages c s hs n k high.rank
      hn hk g hCart hOpen high.invertible high.basis
    obtain ⟨hE, e, he, hu, _⟩ :=
      hScalar E gE hCartE hOpenE hNe f η hComp hCartf.w hProjη hCartη.w hOpenf.le
        hOpenη.le hInvertE basisE hBasisE
    obtain ⟨hEOpen, hSpan⟩ := high.normalized.2
    let H := markedPoleIdeal (S := E) cS sS hsS k
    let baseMap := pullback.fst cS (specMap S E)
    let : Algebra E Γ(pullback cS (specMap S E), H.supportComplement) :=
      algebraOfHom (pullback.snd cS (specMap S E)) H.supportComplement
    have hSq : hCartE.isoPullback.hom ≫ baseMap = f ≫ g :=
      hCartE.isoPullback_hom_fst.trans hComp.symm
    exact directHigherCoefficientSpan US UR H.supportComplement UE
      hCartE.isoPullback.hom baseMap f g hSq hE.ge hEOpen.le hOpenf.le hOpen.le e he
      (fun j => markedPoleSectionFunction H hInvertE (basisE j)) u hu eqs
      (hSpan hInvertE basisE).2

end AnabelianGeometry.WeightFiltration
