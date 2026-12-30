module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelBoundaryScalarTower
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalGenusZeroFiniteModelSupply
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.BoundaryModelTransport
public import Nyll.AnabelianGeometry.ProjectiveLine.LinearSchemeScalarExtension

/-!
# The original geometric chart after finite projective normalization

The linear coordinate change of the finite proper model gives the corresponding
linear coordinate change of the original geometric chart and its place labels.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.ProjectiveLine
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k E κ : Type) [Field k] [Field E] [Field κ] [Infinite E] [Infinite κ]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    {C : Scheme} (c : C ⟶ Spec (.of k)) (U : C.Opens)
    (M N : GenusZeroFiniteRationalModel k E c U)
    (F : (E × E) ≃ₗ[E] (E × E))

/-- The geometric chart of the normalized finite model is the original chart
followed by the scalar-extended normalization. -/
theorem finiteRationalModelBoundaryChart_coordinateChange
    (hF : N.properIso = M.properIso ≪≫ pairLinearCoordinateIso F) :
    let f := U.ι ≫ c
    let Fκ := linearEquivFieldMap (algebraMap E κ) F
    finiteRationalModelBoundaryChart k E κ f N.labels N.openIso N.openBase =
      finiteRationalModelBoundaryChart k E κ f M.labels M.openIso M.openBase ≫
        (pairLinearCoordinateIso Fκ).hom := by
  intro f Fκ
  let jN := finiteRationalModelBoundaryChart k E κ f N.labels N.openIso N.openBase
  let jM := finiteRationalModelBoundaryChart k E κ f M.labels M.openIso M.openBase
  let H := pairLinearCoordinateIso F
  let Hκ := pairLinearCoordinateIso Fκ
  have hι : N.openIso.hom ≫ (rationalConfigurationOpen N.labels).ι =
      (M.openIso.hom ≫ (rationalConfigurationOpen M.labels).ι) ≫ H.hom := by
    rw [N.openChart, M.openChart, hF]
    let P := (openBaseChangeIso c (specMap k E) U).hom
    let i := (pullback.fst c (specMap k E) ⁻¹ᵁ U).ι
    change P ≫ i ≫ M.properIso.hom ≫ H.hom = (P ≫ i ≫ M.properIso.hom) ≫ H.hom
    exact ((Category.assoc P (i ≫ M.properIso.hom) H.hom).trans
      (congrArg (P ≫ ·) (Category.assoc i M.properIso.hom H.hom))).symm
  have hπ : Hκ.hom ≫ π κ 1 = π κ 1 :=
    linearCoordinateIso_hom_comp_π (finCoordinateEquiv Fκ)
  apply (isPullback_map E κ 1).hom_ext
  · calc
      jN ≫ map E κ 1 = constantCoverRestriction k E κ f ≫
          N.openIso.hom ≫ (rationalConfigurationOpen N.labels).ι :=
        finiteRationalModelBoundaryChart_comp_map k E κ f N.labels N.openIso N.openBase
      _ = (jM ≫ map E κ 1) ≫ H.hom := by
        rw [hι, finiteRationalModelBoundaryChart_comp_map, Category.assoc, Category.assoc]
        exact congrArg (constantCoverRestriction k E κ f ≫ ·)
          (Category.assoc M.openIso.hom (rationalConfigurationOpen M.labels).ι H.hom).symm
      _ = (jM ≫ Hκ.hom) ≫ map E κ 1 := by
        rw [Category.assoc, Category.assoc, pairLinearCoordinateIso_fieldMap E κ F]
  · rw [Category.assoc, hπ, finiteRationalModelBoundaryChart_comp_π,
      finiteRationalModelBoundaryChart_comp_π]

omit [Infinite E] [Infinite κ] in
/-- The same lifted normalization gives the exact place value on every
actual geometric boundary label. -/
theorem finiteRationalModelBoundaryLabels_coordinateChange_apply_val
    (r : M.labels ≃ N.labels) (hF : ∀ v : M.labels, projectiveLinearEquiv F v.val = (r v).val)
    (v : M.labels) :
    let f := U.ι ≫ c
    let Fκ := linearEquivFieldMap (algebraMap E κ) F
    (finiteRationalModelBoundaryLabels k E κ f N.labels N.openIso N.openBase (r v)).val =
      projectiveRatFuncPlace
        (projectiveLinearEquiv Fκ (projectiveFieldMap (algebraMap E κ) v.val)) := by
  intro f Fκ
  rw [finiteRationalModelBoundaryLabels_apply_val, projectiveLinearEquiv_fieldMap, hF v]

/-- The relabeling after normalization is the actual place bijection of
the projective coordinate change over the identity map of the original open. -/
theorem finiteRationalModelBoundaryLabels_coordinateChange
    (hproper : N.properIso = M.properIso ≪≫ pairLinearCoordinateIso F)
    (r : M.labels ≃ N.labels) (hF : ∀ v : M.labels, projectiveLinearEquiv F v.val = (r v).val)
    (v : M.labels) :
    let f := U.ι ≫ c
    let P := projectiveLineRatFuncModel κ
    let jM := finiteRationalModelBoundaryChart k E κ f M.labels M.openIso M.openBase
    let jN := finiteRationalModelBoundaryChart k E κ f N.labels N.openIso N.openBase
    let H := pairLinearCoordinateIso (linearEquivFieldMap (algebraMap E κ) F)
    let I := Iso.refl (pullback (specMap k κ) f)
    let hI : I.hom ≫ jN = jM ≫ H.hom := (Category.id_comp jN).trans
      (finiteRationalModelBoundaryChart_coordinateChange k E κ c U M N F hproper)
    boundaryPlaceEquivOfModelIso P P jM jN H I hI
        (finiteRationalModelBoundaryLabels k E κ f M.labels M.openIso M.openBase v) =
      finiteRationalModelBoundaryLabels k E κ f N.labels N.openIso N.openBase (r v) := by
  intro f P jM jN H I hI
  let x := finiteRationalModelBoundaryLabels k E κ f M.labels M.openIso M.openBase v
  let y := finiteRationalModelBoundaryLabels k E κ f N.labels N.openIso N.openBase (r v)
  have hx := finiteRationalModelBoundaryLabels_center k E κ f M.labels M.openIso M.openBase v
  have hy := finiteRationalModelBoundaryLabels_center k E κ f N.labels N.openIso N.openBase (r v)
  have hpoint : H.hom (projectiveRationalPoint (projectiveFieldMap (algebraMap E κ) v.val)) =
      projectiveRationalPoint (projectiveFieldMap (algebraMap E κ) (r v).val) := by
    change (pairLinearCoordinateIso (linearEquivFieldMap (algebraMap E κ) F)).hom _ = _
    rw [pairLinearCoordinateIso_projectiveRationalPoint, projectiveLinearEquiv_fieldMap, hF v]
  change boundaryPlaceEquivOfModelIso P P jM jN H I hI x = y
  apply Subtype.ext
  apply P.placeEquiv.symm.injective
  apply Subtype.ext
  exact (boundaryPlaceEquivOfModelIso_center P P jM jN H I hI x).trans
    ((congrArg H.hom hx).trans (hpoint.trans hy.symm))

end AnabelianGeometry.WeightFiltration
