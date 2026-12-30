/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.FiniteRationalModelBaseChange

/-!
# The open chart square through a further constant extension

Restricting the enlarged chart to the previous projective line recovers the
previous chart of the same actual open and the same constant restriction.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve AnabelianGeometry.ProjectiveLine
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

/-- The scalar-extended chart recovers the original chart after applying the
actual projective coefficient map. -/
theorem rationalModelScalarExtensionIso_hom_chart_comp_map
    (k E L : Type) [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    {X : Scheme} (f : X ⟶ Spec (.of k))
    (s : Finset (Projectivization E (E × E)))
    (J : pullback (specMap k E) f ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      pullback.fst (specMap k E) f) :
    (rationalModelScalarExtensionIso k E L f s J hJ).hom ≫
        (rationalConfigurationOpen (configurationScalarExtension E L s)).ι ≫ map E L 1 =
      constantCoverRestriction k E L f ≫ J.hom ≫ (rationalConfigurationOpen s).ι := by
  let g := (rationalConfigurationOpen s).ι ≫ π E 1
  let S := scalarExtensionModelIso k E L f g J hJ
  let Q := rationalConfigurationScalarExtensionIso E L s
  let i := (rationalConfigurationOpen (configurationScalarExtension E L s)).ι
  change (S.hom ≫ Q.hom) ≫ i ≫ map E L 1 = _
  calc
    _ = S.hom ≫ (Q.hom ≫ i) ≫ map E L 1 := by simp only [Category.assoc]
    _ = S.hom ≫ rationalConfigurationBaseChangeChart E L s ≫ map E L 1 := by
      rw [rationalConfigurationScalarExtensionIso_hom_chart]
    _ = (S.hom ≫ pullback.snd (specMap E L) g) ≫ (rationalConfigurationOpen s).ι := by
      rw [rationalConfigurationBaseChangeChart_comp_map, Category.assoc]
    _ = _ := by rw [scalarExtensionModelIso_hom_comp_model, Category.assoc]

end AnabelianGeometry.WeightFiltration
