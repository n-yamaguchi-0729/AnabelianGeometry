module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelGeometricBoundaryChart
public import Nyll.AlgebraicCurves.Models.Rational.RationalConfigurationPairCrossRatio
public import Nyll.AnabelianGeometry.WeightFiltration.SameModelIsoInertia

/-!
# The actual geometric places of the finite model labels

The label equivalence uses the same original geometric chart as the aligned
generic point. The value of each label is its scalar-extended projective place.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k E κ : Type) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    {X : Scheme} (f : X ⟶ Spec (.of k))
    (s : Finset (Projectivization E (E × E)))
    (J : pullback (specMap k E) f ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      pullback.fst (specMap k E) f)

/-- The original geometric chart obtained from the actual finite model. -/
def finiteRationalModelBoundaryChart :
    pullback (specMap k κ) f ⟶ projectiveLineScheme κ :=
  ((geometricConstantCoverIso k E κ f).symm ≪≫ rationalModelGeometricIso k E κ f s J hJ).hom ≫
    rationalConfigurationBaseChangeChart E κ s

/-- The geometric chart is the same scalar extension used for model descent. -/
theorem finiteRationalModelBoundaryChart_eq :
    finiteRationalModelBoundaryChart k E κ f s J hJ =
      (scalarExtensionModelIso k E κ f ((rationalConfigurationOpen s).ι ≫ π E 1) J hJ).hom ≫
        rationalConfigurationBaseChangeChart E κ s := rfl

theorem finiteRationalModelBoundaryChart_isOpenImmersion :
    IsOpenImmersion (finiteRationalModelBoundaryChart k E κ f s J hJ) := by
  let B := (geometricConstantCoverIso k E κ f).symm ≪≫ rationalModelGeometricIso k E κ f s J hJ
  change IsOpenImmersion (B.hom ≫ rationalConfigurationBaseChangeChart E κ s)
  let _ := rationalConfigurationBaseChangeChart_isOpenImmersion E κ s
  infer_instance

/-- Assign a finite rational label to its actual original geometric place. -/
def finiteRationalModelBoundaryLabels :
    s ≃ (projectiveLineRatFuncModel κ).openBoundaryPlaces
      (finiteRationalModelBoundaryChart k E κ f s J hJ) := by
  let B := (geometricConstantCoverIso k E κ f).symm ≪≫ rationalModelGeometricIso k E κ f s J hJ
  let j := rationalConfigurationBaseChangeChart E κ s
  let e := Set.equivOfEq (openBoundaryPlaces_comp_iso (projectiveLineRatFuncModel κ) B j)
  exact (rationalConfigurationBoundaryPlaceEquiv E κ s).trans e.symm

/-- The place of a finite rational label is computed by its coefficient map. -/
theorem finiteRationalModelBoundaryLabels_apply_val (x : s) :
    (finiteRationalModelBoundaryLabels k E κ f s J hJ x).val =
      projectiveRatFuncPlace (projectiveFieldMap (algebraMap E κ) x.val) := by
  have hc : rationalConfigurationProjectivePoint E κ x.val =
      projectiveFieldMap (algebraMap E κ) x.val := by
    apply projectiveRationalPoint_injective
    rw [rationalConfigurationProjectivePoint_actualPoint,
      projectiveRationalPoint_projectiveFieldMap]
  change (rationalConfigurationBoundaryPlace E κ s x).val = _
  exact (rationalConfigurationBoundaryPlace_eq_projectiveRatFuncPlace E κ s x).trans
    (congrArg projectiveRatFuncPlace hc)

/-- The center of the named boundary place is the corresponding actual
geometric projective point. -/
theorem finiteRationalModelBoundaryLabels_center (x : s) :
    ((projectiveLineRatFuncModel κ).placeEquiv.symm
      (finiteRationalModelBoundaryLabels k E κ f s J hJ x).val).val =
      projectiveRationalPoint (projectiveFieldMap (algebraMap E κ) x.val) := by
  change ((projectiveLineRatFuncModel κ).placeEquiv.symm
    (rationalConfigurationBoundaryPlace E κ s x).val).val = _
  exact (rationalConfigurationBoundaryPlace_center E κ s x).trans
    (projectiveRationalPoint_projectiveFieldMap E κ x.val).symm

end AnabelianGeometry.WeightFiltration
