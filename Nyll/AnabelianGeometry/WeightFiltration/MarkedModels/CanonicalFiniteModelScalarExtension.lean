module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalGenusZeroFiniteModelSupply
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.FiniteRationalModelBaseChange

/-!
# The actual finite model with its canonical enlarged open chart

The named scalar-extension isomorphism is used as the open chart of the
enlarged model. Its compatibility with the proper compactification is retained.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k E L : Type) [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]

private theorem rationalModelScalarExtensionIso_congr
    {X : Scheme} (f : X ⟶ Spec (.of k)) (s : Finset (Projectivization E (E × E)))
    (J K : pullback (specMap k E) f ≅ (rationalConfigurationOpen s : Scheme)) (h : J = K)
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) = pullback.fst (specMap k E) f)
    (hK : K.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) = pullback.fst (specMap k E) f) :
    rationalModelScalarExtensionIso k E L f s J hJ =
      rationalModelScalarExtensionIso k E L f s K hK := by
  subst K
  rfl

variable {C : Scheme} (c : C ⟶ Spec (.of k)) (U : C.Opens)
    (M : GenusZeroFiniteRationalModel k E c U)

/-- The canonical scalar extension of the open chart extends to a compatible proper model
isomorphism. -/
theorem exists_scalarExtensionProperIso :
    ∃ IL : pullback c (specMap k L) ≅ (projectiveLineRatFuncModel L).C,
      IL.hom ≫ (projectiveLineRatFuncModel L).toBase = pullback.snd c (specMap k L) ∧
      (rationalModelScalarExtensionIso k E L (U.ι ≫ c) M.labels M.openIso M.openBase).hom ≫
          (rationalConfigurationOpen (configurationScalarExtension E L M.labels)).ι =
        (openBaseChangeIso c (specMap k L) U).hom ≫
          (pullback.fst c (specMap k L) ⁻¹ᵁ U).ι ≫ IL.hom := by
  let P := openBaseChangeIso c (specMap k E) U
  let J := P.symm ≪≫ M.openIso
  have hJ : J.hom ≫ (rationalConfigurationOpen M.labels).ι =
      (pullback.fst c (specMap k E) ⁻¹ᵁ U).ι ≫ M.properIso.hom := by
    change (P.inv ≫ M.openIso.hom) ≫ _ = _
    exact (Category.assoc _ _ _).trans ((congrArg (P.inv ≫ ·) M.openChart).trans
      (P.inv_hom_id_assoc _))
  obtain ⟨IL, hIL, JL, _hJL, hJLchart, hJL_eq⟩ :=
    exists_rationalModelScalarExtension_with_ambient
      k E L c U M.properIso M.properBase M.labels J hJ
  have hP : P ≪≫ J = M.openIso := by
    apply Iso.ext
    exact P.hom_inv_id_assoc M.openIso.hom
  have heq : JL = rationalModelScalarExtensionIso k E L (U.ι ≫ c) M.labels
      M.openIso M.openBase :=
    hJL_eq.trans (rationalModelScalarExtensionIso_congr k E L (U.ι ≫ c) M.labels
      (P ≪≫ J) M.openIso hP _ M.openBase)
  exact ⟨IL, hIL, (congrArg (fun K => K.hom ≫ _) heq.symm).trans hJLchart⟩

/-- The model after extending the constants, with the literal extended cusp
set and canonical open isomorphism as fields of the record. -/
def GenusZeroFiniteRationalModel.scalarExtension : GenusZeroFiniteRationalModel k L c U where
  labels := configurationScalarExtension E L M.labels
  card_ge_three := by
    rw [configurationScalarExtension_card]
    exact M.card_ge_three
  properIso := (exists_scalarExtensionProperIso k E L c U M).choose
  properBase := (exists_scalarExtensionProperIso k E L c U M).choose_spec.1
  openIso := rationalModelScalarExtensionIso k E L (U.ι ≫ c) M.labels M.openIso M.openBase
  openBase := rationalModelScalarExtensionIso_hom_comp_base
    k E L (U.ι ≫ c) M.labels M.openIso M.openBase
  openChart := (exists_scalarExtensionProperIso k E L c U M).choose_spec.2

end AnabelianGeometry.WeightFiltration
