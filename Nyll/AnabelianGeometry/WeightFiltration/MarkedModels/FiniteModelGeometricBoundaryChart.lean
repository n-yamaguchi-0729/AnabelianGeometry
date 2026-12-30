module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.GeometricConstantCoverComparison
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.FiniteRationalModelBaseChange

/-! # The original geometric chart associated to the actual finite model -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AnabelianGeometry.ProjectiveLine
open AlgebraicGeometry.SmoothProperCurve AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem scalarExtensionModelIso_congr
    (k E κ : Type) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of E))
    (J J' : pullback (specMap k E) f ≅ Y) (h : J = J')
    (hJ : J.hom ≫ g = pullback.fst (specMap k E) f)
    (hJ' : J'.hom ≫ g = pullback.fst (specMap k E) f) :
    scalarExtensionModelIso k E κ f g J hJ = scalarExtensionModelIso k E κ f g J' hJ' := by
  subst J'
  rfl

/-- The actual geometric model coming from the same finite rational model
has the original coefficient map and open immersion into the original
compactification. Its affine coordinate chart is the same chart used for
the fixed generic-point transport. -/
theorem exists_finiteModel_geometric_boundary_chart
    (k E κ : Type) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    {C : Scheme} (c : C ⟶ Spec (.of k)) (U : C.Opens)
    (I : pullback c (specMap k E) ≅ (projectiveLineRatFuncModel E).C)
    (hI : I.hom ≫ (projectiveLineRatFuncModel E).toBase =
      pullback.snd c (specMap k E))
    (s : Finset (Projectivization E (E × E)))
    (J : pullback (specMap k E) (U.ι ≫ c) ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      pullback.fst (specMap k E) (U.ι ≫ c))
    (hJchart : J.hom ≫ (rationalConfigurationOpen s).ι =
      (openBaseChangeIso c (specMap k E) U).hom ≫
        (pullback.fst c (specMap k E) ⁻¹ᵁ U).ι ≫ I.hom) :
    let f := U.ι ≫ c
    let T := geometricConstantCoverIso k E κ f
    let Jκ := rationalModelGeometricIso k E κ f s J hJ
    let B := T.symm ≪≫ Jκ
    let j := B.hom ≫ rationalConfigurationBaseChangeChart E κ s
    ∃ eC : (projectiveLineRatFuncModel κ).C ≅ pullback c (specMap k κ),
      eC.hom ≫ pullback.snd c (specMap k κ) = (projectiveLineRatFuncModel κ).toBase ∧
      j ≫ eC.hom ≫ pullback.fst c (specMap k κ) = pullback.snd (specMap k κ) f ≫ U.ι ∧
      j ≫ (projectiveLineRatFuncModel κ).toBase = pullback.fst (specMap k κ) f := by
  intro f T Jκ B j
  let P := openBaseChangeIso c (specMap k E) U
  let J' := P.symm ≪≫ J
  let i : pullback c (specMap k E) ⟶ projectiveLineScheme E := I.hom
  have hchart : J.hom ≫ (rationalConfigurationOpen s).ι =
      P.hom ≫ (pullback.fst c (specMap k E) ⁻¹ᵁ U).ι ≫ i := hJchart
  have hJ' : J'.hom ≫ (rationalConfigurationOpen s).ι =
      (pullback.fst c (specMap k E) ⁻¹ᵁ U).ι ≫ I.hom := by
    calc
      (P.inv ≫ J.hom) ≫ (rationalConfigurationOpen s).ι =
          P.inv ≫ J.hom ≫ (rationalConfigurationOpen s).ι := Category.assoc _ _ _
      _ = P.inv ≫ P.hom ≫ (pullback.fst c (specMap k E) ⁻¹ᵁ U).ι ≫ i :=
        congrArg (P.inv ≫ ·) hchart
      _ = _ := P.inv_hom_id_assoc _
  obtain ⟨Iκ, hIκ, K, hK, hKchart, hKeq⟩ :=
    exists_rationalModelScalarExtension_with_ambient k E κ c U I hI s J' hJ'
  have hP : P ≪≫ J' = J := by
    apply Iso.ext
    change P.hom ≫ P.inv ≫ J.hom = J.hom
    exact P.hom_inv_id_assoc J.hom
  have hKj : K.hom ≫ (rationalConfigurationOpen (configurationScalarExtension E κ s)).ι = j := by
    rw [hKeq]
    change ((scalarExtensionModelIso k E κ f ((rationalConfigurationOpen s).ι ≫ π E 1)
      (P ≪≫ J') _).hom ≫ (rationalConfigurationScalarExtensionIso E κ s).hom) ≫ _ = j
    rw [Category.assoc, rationalConfigurationScalarExtensionIso_hom_chart]
    exact congrArg (fun V => V.hom ≫ rationalConfigurationBaseChangeChart E κ s)
      (scalarExtensionModelIso_congr k E κ f _ (P ≪≫ J') J hP _ hJ)
  refine ⟨Iκ.symm, ?_, ?_, ?_⟩
  · exact (congrArg (Iκ.inv ≫ ·) hIκ.symm).trans (Iκ.inv_hom_id_assoc _)
  · rw [← hKj, hKchart]
    change ((openBaseChangeIso c (specMap k κ) U).hom ≫ _ ≫ Iκ.hom) ≫
      Iκ.inv ≫ pullback.fst c (specMap k κ) = _
    rw [Category.assoc, Category.assoc, Iκ.hom_inv_id_assoc]
    exact openBaseChangeIso_hom_comp_ambient c (specMap k κ) U
  · change j ≫ π κ 1 = pullback.fst (specMap k κ) f
    exact (congrArg (· ≫ π κ 1) hKj.symm).trans ((Category.assoc _ _ _).trans hK)

end AnabelianGeometry.WeightFiltration
