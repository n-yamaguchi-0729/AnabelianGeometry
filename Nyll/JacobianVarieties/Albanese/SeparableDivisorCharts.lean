/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Cohomology.SeparableChartSections
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSubsingletonH1Fibre
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.HasChartSectionsGeometricFibreRiemannRochImpEq
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.EulerCharFibreSectionTwistTensorIdealModuleEqOne
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.OpensRangeSubsetIffSubsingletonH1Fibre
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.RelativeDivisorTwistModuleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.OpenChartPicardZeroPresheaf
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqProdKerGraph
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataLeIsUnit
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2

/-! # Effective-divisor charts after a finite separable extension

Actual chart sections give cohomology-vanishing opens which cover the represented
Picard scheme. On each open, an actual effective divisor of a common positive
degree has normalized line bundle equal to the Poincare restriction.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian

namespace JacobianVarieties.Albanese

/-- Realize the specified chart sections by divisors without changing the degree or index set. -/
theorem divisorChartsOfSections
    {K : Type u} [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    (n g r : ℕ) (hgr : 2 * g < r)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c)
    (hγ : HasChartSections c γ)
    {P : RelativePic0Designation K c} [LocallyOfFiniteType P.toBase]
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) P) :
    ∃ V : Fin n → P.P.Opens,
      TopologicalSpace.IsOpenCover V ∧
      ∀ i : Fin n, ∃ E : RelEffCartierDiv c r ((V i).ι ≫ P.toBase),
        Nonempty (E.twistModule c ε ≅
          (h.poincare.pullbackAlong (⟨(V i).ι, rfl⟩ :
            SchemeHomOver ((V i).ι ≫ P.toBase) P.toBase)).L) := by
  classical
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  have maps (m : ℕ) : ∃ F : FiniteMapData c ε, m ≤ F.m := by
    obtain ⟨F, bound, _⟩ := exists_finiteMapData_le_isUnit K c ε m
    exact ⟨F, bound⟩
  have genus := HasChartSections.forall_geometricFibre_riemannRoch_imp_eq hγ
  have degree : g + (r - g) = r := by omega
  choose D graphs using fun i : Fin n =>
    RelEffCartierDiv.exists_I_eq_prodKerGraph (f := c) (g := 𝟙 _)
      (fun j => (γ i j).val) (fun j => (γ i j).property)
  have euler := fun i : Fin n =>
    eulerChar_fibre_sectionTwist_tensor_idealModule_eq_one K c ε g (r - g) r degree (D i) genus
  choose opens criterion using fun i : Fin n =>
    exists_opens_range_subset_iff_forall_subsingleton_H1_fibre K c ε maps P.toBase
      (h.poincare.L ⊗ chartFactor ε r (D i) P.toBase)
      (h.poincare.isInvertible.tensor (chartFactor_line ε r (D i) P.toBase))
  have solution (i : Fin n) := exists_relEffCartierDiv_twistModule_iso_of_subsingleton_H1
    K c ε maps g (r - g) r degree (D i) (euler i) P.toBase h.poincare h.poincare_mem
    (opens i) (fun k _ point lands => (criterion i k point).mp lands)
  refine ⟨opens, TopologicalSpace.IsOpenCover.mk ?_, fun i => ?_⟩
  · apply top_le_iff.mp
    intro x _
    obtain ⟨i, zero⟩ := exists_chart_subsingleton_H1_fibre K c ε n g r hgr genus γ hγ D graphs
      euler P.toBase h.poincare h.poincare_mem (P.P.residueField x) (P.P.fromSpecResidueField x)
    have inside := (criterion i _ (P.P.fromSpecResidueField x)).mpr zero
    erw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff] at inside
    exact (le_iSup opens i) inside
  · obtain ⟨E, _, _, same⟩ := solution i
    exact ⟨E, same⟩

/-- Over a finite separable field extension, the Picard scheme has a finite
open cover whose Poincare bundle is represented by actual effective divisors
of one common positive degree. The extension is constructed from the curve. -/
theorem exists_finite_separable_divisor_charts
    (K : Type u) [Field K] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (_ : Algebra.IsSeparable K L),
      ∀ (P : RelativePic0Designation L (SmoothProperCurve.baseChange K c L))
        [LocallyOfFiniteType P.toBase]
        (h : RepresentsRelSubPic (SmoothProperCurve.baseChange K c L)
          (sectionBaseChange L ε)
          (algEquivZeroCut (SmoothProperCurve.baseChange K c L) (sectionBaseChange L ε)) P),
        ∃ (r : ℕ), 0 < r ∧ ∃ (n : ℕ) (V : Fin n → P.P.Opens),
          TopologicalSpace.IsOpenCover V ∧
          ∀ i : Fin n, ∃ E : RelEffCartierDiv
              (SmoothProperCurve.baseChange K c L) r ((V i).ι ≫ P.toBase),
            Nonempty (E.twistModule (SmoothProperCurve.baseChange K c L)
              (sectionBaseChange L ε) ≅
              (h.poincare.pullbackAlong (⟨(V i).ι, rfl⟩ :
                SchemeHomOver ((V i).ι ≫ P.toBase) P.toBase)).L) := by
  obtain ⟨L, hL, hKL, hfin, hsep, n, g, r, hgr, γ, hγ⟩ :=
    exists_finite_separable_hasChartSections_of_field K c ε
  refine ⟨L, hL, hKL, hfin, hsep, ?_⟩
  intro P _ h
  obtain ⟨V, covers, divisors⟩ := divisorChartsOfSections (SmoothProperCurve.baseChange K c L)
    (sectionBaseChange L ε) n g r hgr γ hγ h
  exact ⟨r, by omega, n, V, covers, divisors⟩

end JacobianVarieties.Albanese
