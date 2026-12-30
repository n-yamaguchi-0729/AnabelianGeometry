/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import Nyll.EtaleCohomology.Sites.SetSheafFunctors
public import Nyll.EtaleCohomology.Sites.SetPullbackComposition
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.RepresentableSheaves
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.NatIso

/-!
# Naturality of the inverse-image comparison for represented étale sheaves
-/

@[expose] public section

open Stacks.EtaleCohomology (smallEtaleBaseChange)

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
namespace EtaleCohomology
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

/-- Under the inverse-image adjunction, the representable comparison corresponds
to the identity section of the base-changed étale scheme. -/
lemma etaleSetPullbackYonedaObjIso_hom_homEquiv (U : Y.Etale) :
    (etaleSetPullbackPushforwardAdjunction f).homEquiv _ _
        (etaleSetPullbackYonedaObjIso f U).hom =
      Y.smallEtaleTopology.yonedaEquiv.symm (𝟙 ((smallEtaleBaseChange f).obj U)) := by
  change (etaleSetPullbackPushforwardAdjunction f).homEquiv _ _
      (((etaleSetPullbackPushforwardAdjunction f).homEquiv _ _).symm
        (Y.smallEtaleTopology.yonedaEquiv.symm
          (X.smallEtaleTopology.yonedaEquiv (𝟙 _)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The existing objectwise comparison is natural in the represented étale scheme. -/
lemma etaleSetPullbackYonedaObjIso_hom_naturality {U V : Y.Etale} (k : U ⟶ V) :
    (etaleSetPullback f).map (Y.smallEtaleTopology.yoneda.map k) ≫
        (etaleSetPullbackYonedaObjIso f V).hom =
      (etaleSetPullbackYonedaObjIso f U).hom ≫
        X.smallEtaleTopology.yoneda.map ((smallEtaleBaseChange f).map k) := by
  apply ((etaleSetPullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    etaleSetPullbackYonedaObjIso_hom_homEquiv, etaleSetPullbackYonedaObjIso_hom_homEquiv]
  erw [Y.smallEtaleTopology.yonedaEquiv_symm_naturality_left,
    Y.smallEtaleTopology.yonedaEquiv_symm_naturality_right]
  congr 1

end EtaleCohomology
