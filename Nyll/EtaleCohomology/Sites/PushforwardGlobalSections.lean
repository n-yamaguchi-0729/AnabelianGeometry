/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Sites.PullbackSections
public import Nyll.EtaleCohomology.Sites.PullbackUnitGeometricStalks
public import Nyll.EtaleCohomology.Sites.PushforwardStalkComparison

/-!
# Global sections of étale direct images
-/

@[expose] public section

open Stacks.EtaleCohomology (smallEtaleBaseChange)

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

variable {X Y : Scheme.{u}} (q : Y ⟶ X)

/-- The identity étale object on the source is the base change of the
identity étale object on the target. -/
def baseChangeIdentityIso :
    (Scheme.Etale.mk (𝟙 Y) : Y.Etale) ≅ (smallEtaleBaseChange q).obj (Scheme.Etale.mk (𝟙 X)) := by
  let B : Y.Etale := (smallEtaleBaseChange q).obj (Scheme.Etale.mk (𝟙 X))
  let j : (Scheme.Etale.mk (𝟙 Y) : Y.Etale) ⟶ B :=
    etaleBaseChangeLift q q ((Category.comp_id q).trans (Category.id_comp q).symm)
  let k : B ⟶ Scheme.Etale.mk (𝟙 Y) := MorphismProperty.Over.homMk
    (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤)
    B.hom (Category.comp_id B.hom)
  have hj : j.left ≫ B.hom = 𝟙 Y := j.w
  have : IsIso B.hom := inferInstanceAs (IsIso (pullback.snd (𝟙 X) q))
  refine ⟨j, k, ?_, ?_⟩
  · apply MorphismProperty.Over.Hom.ext
    exact hj
  · apply MorphismProperty.Over.Hom.ext
    change B.hom ≫ j.left = 𝟙 B.left
    apply (cancel_mono B.hom).mp
    exact (Category.assoc B.hom j.left B.hom).trans
      ((congrArg (fun z : Y ⟶ Y => B.hom ≫ z) hj).trans
        ((Category.comp_id B.hom).trans (Category.id_comp B.hom).symm))

variable (Λ : Type u) [CommRing Λ]

/-- Global sections of actual direct image are the original global sections. -/
def etalePushforwardGlobalSectionsIso
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ((etalePushforward q Λ).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 X))) ≅
      F.obj.obj (op (Scheme.Etale.mk (𝟙 Y))) :=
  F.obj.mapIso (baseChangeIdentityIso q).op

/-- Evaluation of the unit followed by the direct-image section comparison
is the original global inverse-image map. -/
lemma etalePullbackGlobalSectionsMap_eq_unit
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ((etalePullbackPushforwardAdjunction q Λ).unit.app F).hom.app
        (op (Scheme.Etale.mk (𝟙 X))) ≫
      (etalePushforwardGlobalSectionsIso q Λ ((etalePullback q Λ).obj F)).hom =
        etalePullbackGlobalSectionsMap q Λ F := rfl

end EtaleCohomology
