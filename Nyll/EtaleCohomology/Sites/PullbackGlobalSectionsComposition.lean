/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import Nyll.EtaleCohomology.Sites.PullbackComposition
public import Nyll.EtaleCohomology.Sites.PullbackSections
public import Nyll.EtaleCohomology.Sites.SheafFunctors
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Continuous

/-!
# The unit for a composite of étale inverse image functors
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

variable {X Y Z : Scheme.{u}} (p : Z ⟶ Y) (q : Y ⟶ X)
variable (Λ : Type u) [CommRing Λ]

/-- The actual inverse-image composition comparison intertwines the two adjunction units. -/
lemma etalePullbackComp_unit
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (etalePullbackPushforwardAdjunction (p ≫ q) Λ).unit.app F ≫
        (etalePushforward (p ≫ q) Λ).map ((etalePullbackCompIso p q Λ).hom.app F) =
      ((etalePullbackPushforwardAdjunction q Λ).unit.app F ≫
        (etalePushforward q Λ).map ((etalePullbackPushforwardAdjunction p Λ).unit.app
          ((etalePullback q Λ).obj F))) ≫
        (etalePushforwardCompIso p q Λ).hom.app
          ((etalePullback p Λ).obj ((etalePullback q Λ).obj F)) := by
  let a := etalePullbackPushforwardAdjunction (p ≫ q) Λ
  let b := (etalePullbackPushforwardAdjunction q Λ).comp
    (etalePullbackPushforwardAdjunction p Λ)
  let e := etalePushforwardCompIso p q Λ
  have h := Adjunction.unit_leftAdjointUniq_hom_app a (b.ofNatIsoRight e) F
  change a.unit.app F ≫ (etalePushforward (p ≫ q) Λ).map
      ((etalePullbackCompIso p q Λ).hom.app F) = b.unit.app F ≫
        e.hom.app ((etalePullback p Λ).obj ((etalePullback q Λ).obj F)) at h
  rw [Adjunction.comp_unit_app] at h
  exact h

end EtaleCohomology
