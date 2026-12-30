/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.SchemeTheory.LocalGeometry.LocalRepresentabilityULift
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RelSubPicGlue
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimit
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimitHomIsLFPFinitePresentation
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimitPresheafULiftOpenImmersionIsLocallySurjective
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsLFPSurjPicardZeroPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsLFPInjPicardZeroPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.OpenChartPicardZeroPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.EulerCharFibreSectionTwistTensorIdealModuleEqOne
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSubsingletonH1Fibre
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.HasChartSectionsGeometricFibreRiemannRochImpEq
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqProdKerGraph
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.IsSheafPicardZeroPresheafZariskiFiniteMapData

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
/-! # Covering the zero component by divisor charts -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard

private theorem coverByResidueFields {T : Scheme.{u}} {I : Type u} (U : I → T.Opens)
    (covers : ∀ p : T, ∃ i, Set.range ⇑(T.fromSpecResidueField p) ⊆ (U i : Set T)) :
    (⨆ i, U i) = ⊤ := by
  apply top_le_iff.mp
  intro p _
  obtain ⟨i, hi⟩ := covers p
  rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff] at hi
  exact (le_iSup U i) hi

theorem openChartsOfTotalSheaf
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (hs : Presieve.IsSheaf Scheme.zariskiTopology
      (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal)
    (n g r : ℕ) (hgr : 2 * g < r)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hγ : HasChartSections c γ) :
    ∃ (X : ULift.{u} (Fin n) → Scheme.{u})
      (f : ∀ i, uliftYoneda.{u + 1}.obj (X i)
        ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal),
      (∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i)) ∧
        Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f) := by
  classical
  have degree : g + (r - g) = r := by omega
  have genus := HasChartSections.forall_geometricFibre_riemannRoch_imp_eq hγ
  choose D hD using fun i : Fin n =>
    RelEffCartierDiv.exists_I_eq_prodKerGraph (f := c) (g := 𝟙 _) (fun j => (γ i j).val) (fun j =>
      (γ i j).property)
  have euler := fun i : Fin n =>
    eulerChar_fibre_sectionTwist_tensor_idealModule_eq_one R c ε g (r - g) r degree (D i) genus
  choose X maps finite charts using fun i : ULift.{u} (Fin n) =>
    exists_openChart_relSubPicPresheaf_algEquivZeroCut_of_relEffCartierDiv
      R c ε h𝔉 g (r - g) r degree (D i.down) (euler i.down)
  refine ⟨X, maps,
    AffineLimit.presheafULift_isOpenImmersion_and_isLocallySurjective_of_locallyOfFiniteType
      R _ hs (isLFPSurj_relSubPicPresheaf_algEquivZeroCut R c ε h𝔉)
      (isLFPInj_relSubPicPresheaf_algEquivZeroCut R c ε h𝔉) X maps ?_ ?_⟩
  · intro i
    have := finite i
    exact AffineLimit.homIsLFP_of_locallyOfFinitePresentation R _
  · intro T x hx
    choose U lifts universal using fun i => charts i x hx
    refine ⟨U, lifts, coverByResidueFields U ?_, fun i => (universal i).2⟩
    obtain ⟨L, rep⟩ := Quotient.exists_rep (uliftYonedaEquiv x).2.val
    have trivialOnFibres : FibrewiseAlgEquivZero L := by
      have member := (uliftYonedaEquiv x).2.property
      rw [← rep] at member
      exact member
    intro p
    obtain ⟨i, vanishes⟩ := exists_chart_subsingleton_H1_fibre R c ε n g r hgr genus γ hγ
      D hD euler (uliftYonedaEquiv x).1 L trivialOnFibres (T.residueField p)
      (T.fromSpecResidueField p)
    exact ⟨⟨i⟩, ((universal ⟨i⟩).1 L rep _ _).mpr vanishes⟩

theorem exists_openCharts_relSubPicPresheaf_algEquivZeroCut_of_finiteMapData_of_isReduced
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (n g r : ℕ) (hgr : 2 * g < r)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hγ : HasChartSections c γ) :
    ∃ (X : ULift.{u} (Fin n) → Scheme.{u})
      (f : ∀ i, uliftYoneda.{u + 1}.obj (X i)
        ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal),
      (∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i)) ∧
        Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f) :=
  openChartsOfTotalSheaf R c ε h𝔉
    ((relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal_isSheaf _
      (isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_finiteMapData R c ε h𝔉))
    n g r hgr γ hγ

end AlgebraicGeometry.RelPicard
