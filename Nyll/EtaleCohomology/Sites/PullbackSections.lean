/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import Nyll.EtaleCohomology.Sites.SheafFunctors
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Pullback of sections through a local factor and its naturality
-/

@[expose] public section

open Stacks.EtaleCohomology (smallEtaleBaseChange)

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

variable {X Y : Scheme.{u}} (q : Y ⟶ X)

/-- The actual small-site arrow supplied by a commuting scheme square. -/
def etaleBaseChangeLift {U : Y.Etale} {V : X.Etale}
    (l : U.left ⟶ V.left) (hl : l ≫ V.hom = U.hom ≫ q) :
    U ⟶ (smallEtaleBaseChange q).obj V :=
  MorphismProperty.Over.homMk
    (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤)
    (pullback.lift l U.hom hl) (pullback.lift_snd l U.hom hl)

variable (Λ : Type u) [CommRing Λ]

/-- Pull a section through an actual local factor, using the chosen unit. -/
def etalePullbackSectionMap (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    {U : Y.Etale} {V : X.Etale} (l : U.left ⟶ V.left)
    (hl : l ≫ V.hom = U.hom ≫ q) :
    F.obj.obj (op V) ⟶ ((etalePullback q Λ).obj F).obj.obj (op U) :=
  ((etalePullbackPushforwardAdjunction q Λ).unit.app F).hom.app (op V) ≫
    ((etalePullback q Λ).obj F).obj.map (etaleBaseChangeLift q l hl).op

/-- The actual map on global sections induced by inverse image. -/
def etalePullbackGlobalSectionsMap (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    F.obj.obj (op (Scheme.Etale.mk (𝟙 X))) ⟶
      ((etalePullback q Λ).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 Y))) :=
  etalePullbackSectionMap q Λ F q ((Category.comp_id q).trans (Category.id_comp q).symm)

/-- Pulling a local section commutes with an actual sheaf morphism. -/
lemma etalePullbackSectionMap_naturality
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)} (η : F ⟶ G)
    {U : Y.Etale} {V : X.Etale} (l : U.left ⟶ V.left)
    (hl : l ≫ V.hom = U.hom ≫ q) :
    etalePullbackSectionMap q Λ F l hl ≫ ((etalePullback q Λ).map η).hom.app (op U) =
      η.hom.app (op V) ≫ etalePullbackSectionMap q Λ G l hl := by
  let W : Y.Etale := (smallEtaleBaseChange q).obj V
  let a : U ⟶ W := etaleBaseChangeLift q l hl
  let PF : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ := ((etalePullback q Λ).obj F).obj
  let PG : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ := ((etalePullback q Λ).obj G).obj
  let ηq : PF ⟶ PG := ((etalePullback q Λ).map η).hom
  let uF : F.obj.obj (op V) ⟶ PF.obj (op W) :=
    ((etalePullbackPushforwardAdjunction q Λ).unit.app F).hom.app (op V)
  let uG : G.obj.obj (op V) ⟶ PG.obj (op W) :=
    ((etalePullbackPushforwardAdjunction q Λ).unit.app G).hom.app (op V)
  let rF : PF.obj (op W) ⟶ PF.obj (op U) := PF.map a.op
  let rG : PG.obj (op W) ⟶ PG.obj (op U) := PG.map a.op
  let ηV : F.obj.obj (op V) ⟶ G.obj.obj (op V) := η.hom.app (op V)
  let ηW : PF.obj (op W) ⟶ PG.obj (op W) := ηq.app (op W)
  let ηU : PF.obj (op U) ⟶ PG.obj (op U) := ηq.app (op U)
  have hu : ηV ≫ uG = uF ≫ ηW :=
    congrArg (fun k : F ⟶ (etalePushforward q Λ).obj
      ((etalePullback q Λ).obj G) => k.hom.app (op V))
      ((etalePullbackPushforwardAdjunction q Λ).unit.naturality η)
  have hη : rF ≫ ηU = ηW ≫ rG := ηq.naturality a.op
  change (uF ≫ rF) ≫ ηU = ηV ≫ (uG ≫ rG)
  rw [Category.assoc, hη, ← Category.assoc, ← hu, Category.assoc]

end EtaleCohomology
