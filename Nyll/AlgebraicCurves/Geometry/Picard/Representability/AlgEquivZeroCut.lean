/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.SchemeTheory.LocalGeometry.LocalRepresentabilityULift
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RelSubPicGlue
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.IsSheafPicardZeroPresheafZariskiFiniteMapData
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.OpenChartsPicardZeroPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.IsProperGeometricallyConnected
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SmoothPicardRepresentabilityAlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.LocallyOfFiniteTypePicardRepresentabilityAlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.HasChartSectionsGeometricFibreRiemannRochImpEq

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf

/-! # Representing the zero component from an open atlas -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard

private theorem designationFromAtlas {R : Type u} [CommRing R] {C : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    (hs : Presieve.IsSheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of R)))
      (relSubPicPresheaf c ε (algEquivZeroCut c ε)))
    {I : Type u} {X : I → Scheme.{u}}
    (f : ∀ i, uliftYoneda.{u + 1}.obj (X i) ⟶
      (relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal)
    (ho : ∀ i, MorphismProperty.presheafULift.{u + 1} @IsOpenImmersion (f i))
    [Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f)] :
    ∃ D : RelativePic0Designation R c, Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) :=
  ⟨_, RepresentsRelSubPic.nonempty_of_overTotal_representableBy
    (Scheme.LocalRepresentabilityULift.representableBy (F := relSubPicTotalSheaf hs) (f := f) ho)⟩

theorem exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {C : Scheme.{u}} (c : C ⟶
      Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (n g r : ℕ) (hgr : 2 * g < r)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hγ : HasChartSections c γ) :
    ∃ D : RelativePic0Designation R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  have sheaf := isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_finiteMapData R c ε h𝔉
  obtain ⟨X, atlas, opened, covers⟩ :=
    openChartsOfTotalSheaf R c ε h𝔉
      ((relSubPicPresheaf c ε (algEquivZeroCut c ε)).overTotal_isSheaf _ sheaf) n g r hgr γ hγ
  obtain ⟨D, ⟨rep⟩⟩ := designationFromAtlas sheaf atlas opened
  have : LocallyOfFiniteType D.toBase :=
    locallyOfFiniteType_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData R c ε h𝔉 D rep
  refine ⟨D, ⟨rep⟩, ?_, ?_⟩
  · obtain ⟨data, _⟩ := h𝔉 0
    exact smooth_of_representsRelSubPic_algEquivZeroCut_of_twoAffineOpenCover
      R c data.twoAffineOpenCover ε D rep
  · exact
      isProper_and_geometricallyConnected_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
      R c ε h𝔉 g (HasChartSections.forall_geometricFibre_riemannRoch_imp_eq hγ) D rep

end AlgebraicGeometry.RelPicard
