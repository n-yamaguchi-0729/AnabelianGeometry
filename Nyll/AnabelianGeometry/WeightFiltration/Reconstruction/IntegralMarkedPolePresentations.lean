/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleBasisNormalizedAway
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedPoleBasisGeneration
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedLocalizedBasisPresentation
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.AffineMarkedPoleComplement
public import Nyll.SchemeTheory.Morphisms.AffineChartCoefficientTensor
public import Nyll.SchemeTheory.RingTheory.FinitePresentation.AffinePresentationBaseChange
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Affine presentations from normalized integral pole bases -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors MvPolynomial
open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- For every sufficiently large pole exponent, the actual normalized integral
basis gives one finite presentation that specializes to each affine fibre. -/
theorem exists_away_markedPolePresentation_of_affineComplement
    {R K : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {X : Scheme}
    (c : X ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ c = 𝟙 _)
    (hAff : IsAffineOpen σ.ker.supportComplement)
    [Nonempty (markedSectionAfterBaseChange (S := K) c σ hσ).ker.supportComplement] :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≠ 0 →
      ∃ r : R, r ≠ 0 ∧
        let A := Localization.Away r
        let bA := specMap R A
        let XA := pullback c bA
        let cA := pullback.snd c bA
        let IA := (markedSectionAfterBaseChange (S := A) c σ hσ).ker ^ n
        let UA := IA.supportComplement
        let : Algebra A Γ(XA, UA) := algebraOfHom cA UA
        let : Module A Γ(IA.invModule, ⊤) := moduleSectionsOfHom cA IA.invModule ⊤
        ∃ (q : ℕ) (basisA : Module.Basis (Fin q) A Γ(IA.invModule, ⊤))
          (hIA : IA.IsInvertible) (d : A), d ≠ 0 ∧
          let T := Localization.Away d
          ∃ relations : Finset (MvPolynomial (Fin q) T),
          ∀ (S : Type) [CommRing S] [Algebra R S] [Algebra A S] [Algebra T S]
            [IsScalarTower R A S] [IsScalarTower A T S],
            let bS := specMap R S
            let XS := pullback c bS
            let cS := pullback.snd c bS
            let IS := (markedSectionAfterBaseChange (S := S) c σ hσ).ker ^ n
            let US := IS.supportComplement
            let : Module S Γ(IS.invModule, ⊤) := moduleSectionsOfHom cS IS.invModule ⊤
            let : Algebra S Γ(XS, US) := algebraOfHom cS US
            ∃ (φ : XS ⟶ XA) (_hφ : IsPullback φ cS cA (specMap A S))
              (_hProjection : φ ≫ pullback.fst c bA = pullback.fst c bS)
              (hOpen : US = φ ⁻¹ᵁ UA) (hIS : IS.IsInvertible)
              (basisS : Module.Basis (Fin q) S Γ(IS.invModule, ⊤)),
              let aS i := markedPoleSectionFunction IS hIS (basisS i)
              let f := (aeval aS : MvPolynomial (Fin q) S →ₐ[S] Γ(XS, US))
              (∀ i, aS i = φ.appLE UA US hOpen.le (markedPoleSectionFunction IA hIA (basisA i))) ∧
              Function.Surjective f ∧
              RingHom.ker f.toRingHom =
                Ideal.span (MvPolynomial.map (algebraMap T S) '' (↑relations : Set _)) := by
  let bK := specMap R K
  let XK := pullback c bK
  let cK := pullback.snd c bK
  let σK := markedSectionAfterBaseChange (S := K) c σ hσ
  let : IsIntegral XK := SmoothProperCurve.isIntegral_pullback_Spec_field bK
  let : IsProper cK := inferInstanceAs (IsProper (pullback.snd c bK))
  let : SmoothOfRelativeDimension 1 cK :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c bK))
  let : GeometricallyIntegral cK := inferInstanceAs (GeometricallyIntegral (pullback.snd c bK))
  have hσK : σK ≫ cK = 𝟙 _ := pullback.lift_snd _ _ _
  have hAffK : IsAffineOpen σK.ker.supportComplement := by
    simpa only [pow_one] using isAffineOpen_markedPoleComplement cK σK hσK 1 one_ne_zero
  obtain ⟨N, hN⟩ := exists_markedPoleBasis_affinePresentation cK σK hσK hAffK
  refine ⟨N, fun n hn hn₀ => ?_⟩
  obtain ⟨r, hr, q, basisA, hIA, hBasis⟩ := exists_away_normalized_markedPoleBasis c σ hσ n
  let A := Localization.Away r
  let bA := specMap R A
  let XA := pullback c bA
  let cA := pullback.snd c bA
  let IA := (markedSectionAfterBaseChange (S := A) c σ hσ).ker ^ n
  let UA := IA.supportComplement
  let : Algebra A Γ(XA, UA) := algebraOfHom cA UA
  let : IsDomain A := IsLocalization.Away.isDomain A hr
  let : IsNoetherianRing A := IsLocalization.isNoetherianRing (Submonoid.powers r) A inferInstance
  have hrK : algebraMap R K r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr
  let toK := IsLocalization.Away.liftAlgHom (S := A) (f := Algebra.ofId R K) r hrK.isUnit
  let : Algebra A K := toK.toRingHom.toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun x => (toK.commutes x).symm
  let : IsFractionRing A K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers r) A K
  let a i := markedPoleSectionFunction IA hIA (basisA i)
  have hAffR : IsAffineOpen ((σ.ker ^ n).supportComplement) := by
    have he : (σ.ker ^ n).supportComplement = σ.ker.supportComplement := by
      change ((σ.ker ^ n).support).compl = σ.ker.support.compl
      rw [Scheme.IdealSheafData.support_pow _ n hn₀]
    exact he.symm ▸ hAff
  have hOpenA : UA = (pullback.fst c bA) ⁻¹ᵁ (σ.ker ^ n).supportComplement :=
    (markedPoleComplement_preimage (S := A) c σ hσ n).symm
  obtain ⟨hAffA, _⟩ := exists_affineChartTensorEquiv_of_isPullback c cA
    (pullback.fst c bA) (IsPullback.of_hasPullback c bA) _ hAffR UA hOpenA
  let : Smooth cA := SmoothOfRelativeDimension.smooth 1 cA
  obtain ⟨hFlatA, hFGA⟩ := affineChartSections_flat_finiteType cA UA hAffA
  obtain ⟨φ, hφ, _, hOpenK, hIK, basisK, hNorm⟩ := hBasis K
  let IK := σK.ker ^ n
  let UK := IK.supportComplement
  let : Module K Γ(IK.invModule, ⊤) := moduleSectionsOfHom cK IK.invModule ⊤
  let : Algebra K Γ(XK, UK) := algebraOfHom cK UK
  obtain ⟨_, eK, heK⟩ := exists_affineChartTensorEquiv_of_isPullback cA cK φ hφ UA hAffA UK hOpenK
  let aK i := markedPoleSectionFunction IK hIK (basisK i)
  obtain ⟨_, hGenK, _⟩ := hN n hn hn₀ (Fin q) hIK basisK
  let E := eK.toAlgHom
  let F := (aeval (Algebra.TensorProduct.includeRight ∘ a) :
    MvPolynomial (Fin q) K →ₐ[K] K ⊗[A] Γ(XA, UA))
  have hComp : E.comp F = aeval aK := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, F, aeval_X]
    exact (heK (a i)).trans (hNorm i).symm
  have hGen : Function.Surjective F := by
    intro t
    obtain ⟨z, hz⟩ := hGenK (eK t)
    exact ⟨z, eK.injective ((DFunLike.congr_fun hComp z).trans hz)⟩
  let : Module.Flat A Γ(XA, UA) := hFlatA
  let : Algebra.FiniteType A Γ(XA, UA) := hFGA
  obtain ⟨d, hd, equations, hGenT, hKerT⟩ := exists_localizedPresentation_of_genericAevalSurjective
    (K := K) a hGen
  refine ⟨r, hr, q, basisA, hIA, d, hd, equations, ?_⟩
  intro S hS hRS hAS hTS htRAS htATS bS XS cS IS US modS algS
  let T := Localization.Away d
  let : Algebra T S := hTS
  let : Algebra A T := inferInstanceAs (Algebra A (Localization.Away d))
  let : IsScalarTower A T S := htATS
  obtain ⟨φS, hφS, hProjection, hOpen, hIS, basisS, hNormS⟩ := hBasis S
  obtain ⟨_, eS, heS⟩ := exists_affineChartTensorEquiv_of_isPullback cA cS φS hφS UA hAffA US hOpen
  let aT := Algebra.TensorProduct.includeRight (R := A) (A := T) (B := Γ(XA, UA)) ∘ a
  let aS i := markedPoleSectionFunction IS hIS (basisS i)
  let C := T ⊗[A] Γ(XA, UA)
  let : CommRing C := inferInstanceAs (CommRing (T ⊗[A] Γ(XA, UA)))
  let : Algebra T C := inferInstanceAs (Algebra T (T ⊗[A] Γ(XA, UA)))
  let includeC : C →ₐ[T] S ⊗[T] C := Algebra.TensorProduct.includeRight
  let source := (aeval (includeC ∘ aT) : MvPolynomial (Fin q) S →ₐ[S] S ⊗[T] C)
  let target := (aeval aS : MvPolynomial (Fin q) S →ₐ[S] Γ(XS, US))
  obtain ⟨hsSource, hkSource⟩ := SchemeTheory.affinePresentation_baseChange (S := S)
    aT equations hGenT hKerT
  let e := (Algebra.TensorProduct.cancelBaseChange A T S S Γ(XA, UA)).trans eS
  have hCompS : e.toAlgHom.comp source = target := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, source, target, aeval_X]
    change eS ((Algebra.TensorProduct.cancelBaseChange A T S S Γ(XA, UA))
      ((1 : S) ⊗ₜ[T] ((1 : T) ⊗ₜ[A] a i))) = aS i
    rw [Algebra.TensorProduct.cancelBaseChange_tmul]
    have hUnit : (1 : T) • (1 : S) = (1 : S) := one_smul T (1 : S)
    exact (congrArg (fun z : S => eS (z ⊗ₜ[A] a i)) hUnit).trans
      ((heS (a i)).trans (hNormS i).symm)
  refine ⟨φS, hφS, hProjection, hOpen, hIS, basisS, hNormS, ?_, ?_⟩
  · change Function.Surjective target
    rw [← hCompS]
    exact e.surjective.comp hsSource
  · change RingHom.ker target.toRingHom = _
    rw [← hCompS]
    change RingHom.ker (e.toRingEquiv.toRingHom.comp source.toRingHom) = _
    exact (RingHom.ker_comp_of_injective source.toRingHom
      (f := e.toRingEquiv.toRingHom) e.toRingEquiv.injective).trans hkSource

end AnabelianGeometry.WeightFiltration
