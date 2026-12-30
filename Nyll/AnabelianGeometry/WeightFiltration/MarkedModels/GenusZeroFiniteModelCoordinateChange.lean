module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalGenusZeroFiniteModelSupply
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitBoundaryCoordinateNormalization
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.FiniteRationalModelBaseChange

/-!
# The same finite rational model after coordinate changes

Changing coordinates gives new charts for the same original open in the
same original compactification. The retained open inclusion and coefficient
equations follow from the actual chart maps.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Normalize the actual finite model at its indicated three distinct
labels, preserving the proper model, open curve, and their charts. -/
theorem exists_genusZeroFiniteRationalModel_normalized
    (k E : Type) [Field k] [Field E] [Algebra k E] [Infinite E]
    {C : Scheme} (c : C ⟶ Spec (.of k)) (U : C.Opens)
    (M : GenusZeroFiniteRationalModel k E c U)
    (a b d : M.labels) (hab : a ≠ b) (hdb : d ≠ b) (hda : d ≠ a) :
    let e := normalizeTriple a.val b.val d.val
      (Subtype.val_injective.ne hab) (Subtype.val_injective.ne hdb)
      (Subtype.val_injective.ne hda)
    let s := M.labels.map e.toEmbedding
    let τ := Finset.equivMap e.toEmbedding M.labels
    (τ a).val = affinePoint 0 ∧ (τ b).val = infinityPoint ∧ (τ d).val = affinePoint 1 ∧
    ∃ F : (E × E) ≃ₗ[E] (E × E),
      (∀ j : M.labels, projectiveLinearEquiv F j.val = (τ j).val) ∧
      ∃ N : GenusZeroFiniteRationalModel k E c U,
        N.labels = s ∧ N.properIso = M.properIso ≪≫ pairLinearCoordinateIso F := by
  intro e s τ
  obtain ⟨ha, hb, hd, _, F, hF, J, hJchart, hJbase⟩ :=
    rationalConfiguration_normalize_coordinates E M.labels a b d hab hdb hda
  refine ⟨ha, hb, hd, F, hF, ?_⟩
  let I := pairLinearCoordinateIso F
  have hIbase : I.hom ≫ (projectiveLineRatFuncModel E).toBase =
      (projectiveLineRatFuncModel E).toBase :=
    linearCoordinateIso_hom_comp_π (finCoordinateEquiv F)
  have hcard : 3 ≤ s.card := (Finset.card_map e.toEmbedding).symm ▸ M.card_ge_three
  have hproper : (M.properIso ≪≫ I).hom ≫ (projectiveLineRatFuncModel E).toBase =
        Limits.pullback.snd c (specMap k E) :=
    (Category.assoc _ _ _).trans ((congrArg (M.properIso.hom ≫ ·) hIbase).trans M.properBase)
  have hopen : (M.openIso ≪≫ J).hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) =
      Limits.pullback.fst (specMap k E) (U.ι ≫ c) :=
    (Category.assoc _ _ _).trans ((congrArg (M.openIso.hom ≫ ·) hJbase).trans M.openBase)
  have hchart : (M.openIso ≪≫ J).hom ≫ (rationalConfigurationOpen s).ι =
      (openBaseChangeIso c (specMap k E) U).hom ≫
        (Limits.pullback.fst c (specMap k E) ⁻¹ᵁ U).ι ≫ (M.properIso ≪≫ I).hom := by
    change (M.openIso.hom ≫ J.hom) ≫ _ = _
    rw [Category.assoc, hJchart, ← Category.assoc M.openIso.hom, M.openChart]
    let P := (openBaseChangeIso c (specMap k E) U).hom
    let i := (Limits.pullback.fst c (specMap k E) ⁻¹ᵁ U).ι
    let Fhom := (pairLinearCoordinateIso F).hom
    change (P ≫ i ≫ M.properIso.hom) ≫ Fhom = P ≫ i ≫ M.properIso.hom ≫ Fhom
    exact (Category.assoc P (i ≫ M.properIso.hom) Fhom).trans
      (congrArg (P ≫ ·) (Category.assoc i M.properIso.hom Fhom))
  exact ⟨⟨s, hcard, M.properIso ≪≫ I, hproper, M.openIso ≪≫ J, hopen, hchart⟩, rfl, rfl⟩

end AnabelianGeometry.WeightFiltration
