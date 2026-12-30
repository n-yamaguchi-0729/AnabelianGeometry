module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelBoundaryLabels
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ScalarExtendedBoundaryMatching
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.ScalarExtendedRationalModelChart

/-!
# The same geometric chart and places through a finite constant tower

Rebasing the actual finite model at a larger field leaves its chart over the
coefficient closure unchanged. Each relabeled cusp is the same place there.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem constantCoverRestriction_tower
    (k E L κ : Type) [Field k] [Field E] [Field L] [Field κ]
    [Algebra k E] [Algebra k L] [Algebra k κ] [Algebra E L] [Algebra L κ] [Algebra E κ]
    [IsScalarTower k E L] [IsScalarTower k L κ] [IsScalarTower k E κ] [IsScalarTower E L κ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) :
    constantCoverRestriction k L κ f ≫ constantCoverRestriction k E L f =
      constantCoverRestriction k E κ f := by
  apply pullback.hom_ext
  · simp only [constantCoverRestriction, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
    exact congrArg (pullback.fst (specMap k κ) f ≫ ·)
      (configurationCoefficientTower_comp E L κ)
  · simp only [constantCoverRestriction, Category.assoc, pullback.lift_snd]

section Chart

variable (k E κ : Type) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    {X : Scheme} (f : X ⟶ Spec (.of k))
    (s : Finset (Projectivization E (E × E)))
    (J : pullback (specMap k E) f ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) = pullback.fst (specMap k E) f)

/-- The geometric chart followed by coefficient restriction is the original
finite chart on the native constant cover. -/
theorem finiteRationalModelBoundaryChart_comp_map :
    finiteRationalModelBoundaryChart k E κ f s J hJ ≫ map E κ 1 =
      constantCoverRestriction k E κ f ≫ J.hom ≫ (rationalConfigurationOpen s).ι := by
  let g := (rationalConfigurationOpen s).ι ≫ π E 1
  let S := scalarExtensionModelIso k E κ f g J hJ
  let Q := rationalConfigurationBaseChangeChart E κ s
  let a := pullback.snd (specMap E κ) g
  let i := (rationalConfigurationOpen s).ι
  change (S.hom ≫ Q) ≫ map E κ 1 = _
  exact (Category.assoc S.hom Q (map E κ 1)).trans
    ((congrArg (S.hom ≫ ·) (rationalConfigurationBaseChangeChart_comp_map E κ s)).trans
      ((Category.assoc S.hom a i).symm.trans
        ((congrArg (· ≫ i) (scalarExtensionModelIso_hom_comp_model k E κ f g J hJ)).trans
          (Category.assoc _ _ _))))

/-- The actual geometric chart retains its coefficient projection. -/
theorem finiteRationalModelBoundaryChart_comp_π :
    finiteRationalModelBoundaryChart k E κ f s J hJ ≫ π κ 1 =
      pullback.fst (specMap k κ) f := by
  let g := (rationalConfigurationOpen s).ι ≫ π E 1
  let S := scalarExtensionModelIso k E κ f g J hJ
  let Q := rationalConfigurationBaseChangeChart E κ s
  change (S.hom ≫ Q) ≫ π κ 1 = _
  exact (Category.assoc S.hom Q (π κ 1)).trans
    ((congrArg (S.hom ≫ ·) (rationalConfigurationBaseChangeChart_comp_π E κ s)).trans
      (scalarExtensionModelIso_hom_comp_base k E κ f g J hJ))

end Chart

variable (k E L κ : Type) [Field k] [Field E] [Field L] [Field κ]
    [Algebra k E] [Algebra k L] [Algebra k κ] [Algebra E L] [Algebra L κ] [Algebra E κ]
    [IsScalarTower k E L] [IsScalarTower k L κ] [IsScalarTower k E κ] [IsScalarTower E L κ]
    {X : Scheme} (f : X ⟶ Spec (.of k))
    (s : Finset (Projectivization E (E × E)))
    (J : pullback (specMap k E) f ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) = pullback.fst (specMap k E) f)

/-- Extending the same finite model retains the same actual geometric chart. -/
theorem finiteRationalModelBoundaryChart_scalarExtension :
    let sL := configurationScalarExtension E L s
    let JL := rationalModelScalarExtensionIso k E L f s J hJ
    let hJL := rationalModelScalarExtensionIso_hom_comp_base k E L f s J hJ
    finiteRationalModelBoundaryChart k L κ f sL JL hJL =
      finiteRationalModelBoundaryChart k E κ f s J hJ := by
  intro sL JL hJL
  let cL := finiteRationalModelBoundaryChart k L κ f sL JL hJL
  let cE := finiteRationalModelBoundaryChart k E κ f s J hJ
  let R := constantCoverRestriction k L κ f
  let A := constantCoverRestriction k E L f
  let i := (rationalConfigurationOpen s).ι
  apply (isPullback_map E κ 1).hom_ext
  · calc
      cL ≫ map E κ 1 = (cL ≫ map L κ 1) ≫ map E L 1 := by
        have hmap := configurationProjectiveCoefficientTower_comp E L κ
        exact (congrArg (cL ≫ ·) hmap.symm).trans
          (Category.assoc cL (map L κ 1) (map E L 1)).symm
      _ = R ≫ JL.hom ≫
          (rationalConfigurationOpen sL).ι ≫ map E L 1 := by
        let j := (rationalConfigurationOpen sL).ι
        exact (congrArg (· ≫ map E L 1)
          (finiteRationalModelBoundaryChart_comp_map k L κ f sL JL hJL)).trans
            ((Category.assoc R (JL.hom ≫ j) (map E L 1)).trans
              (congrArg (R ≫ ·) (Category.assoc JL.hom j (map E L 1))))
      _ = R ≫ A ≫ J.hom ≫ i :=
        congrArg (R ≫ ·) (rationalModelScalarExtensionIso_hom_chart_comp_map k E L f s J hJ)
      _ = cE ≫ map E κ 1 := by
        exact (Category.assoc R A (J.hom ≫ i)).symm.trans
          ((congrArg (· ≫ J.hom ≫ i) (constantCoverRestriction_tower k E L κ f)).trans
            (finiteRationalModelBoundaryChart_comp_map k E κ f s J hJ).symm)
  · exact (finiteRationalModelBoundaryChart_comp_π k L κ f sL JL hJL).trans
      (finiteRationalModelBoundaryChart_comp_π k E κ f s J hJ).symm

/-- The extended finite label and the original label give the same place in
the coefficient closure, with both places taken in their actual charts. -/
theorem finiteRationalModelBoundaryLabels_scalarExtension_apply_val (v : s) :
    let sL := configurationScalarExtension E L s
    let JL := rationalModelScalarExtensionIso k E L f s J hJ
    let hJL := rationalModelScalarExtensionIso_hom_comp_base k E L f s J hJ
    (finiteRationalModelBoundaryLabels k L κ f sL JL hJL
      (configurationScalarExtensionLabels E L s v)).val =
      (finiteRationalModelBoundaryLabels k E κ f s J hJ v).val := by
  intro sL JL hJL
  rw [finiteRationalModelBoundaryLabels_apply_val, finiteRationalModelBoundaryLabels_apply_val,
    configurationScalarExtensionLabels_apply_val, ← projectiveFieldMap_comp,
    ← IsScalarTower.algebraMap_eq E L κ]

/-- Under identification of the two equal geometric charts, each extended
finite label gives the very same geometric boundary place. -/
theorem finiteRationalModelBoundaryLabels_scalarExtension_apply (v : s) :
    let sL := configurationScalarExtension E L s
    let JL := rationalModelScalarExtensionIso k E L f s J hJ
    let hJL := rationalModelScalarExtensionIso_hom_comp_base k E L f s J hJ
    let P := projectiveLineRatFuncModel κ
    let e := Set.equivOfEq (congrArg P.openBoundaryPlaces
      (finiteRationalModelBoundaryChart_scalarExtension k E L κ f s J hJ))
    e (finiteRationalModelBoundaryLabels k L κ f sL JL hJL
        (configurationScalarExtensionLabels E L s v)) =
      finiteRationalModelBoundaryLabels k E κ f s J hJ v := by
  intro sL JL hJL P e
  apply Subtype.ext
  exact finiteRationalModelBoundaryLabels_scalarExtension_apply_val k E L κ f s J hJ v

end AnabelianGeometry.WeightFiltration
