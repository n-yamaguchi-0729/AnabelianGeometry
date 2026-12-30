/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Sites.ZariskiRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SmallEtaleColimitOpensSections
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Opposites

/-!
# Global sections of the actual Zariski restriction

The top open subscheme is identified with the identity object of the small
étale site. The induced identification of sections commutes with restriction
to every open subscheme.
-/

@[expose] public section

open Stacks.EtaleCohomology (opensToEtaleTopIso)

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Opposite

namespace EtaleCohomology

variable (X : Scheme.{u})

variable (A : Type v) [Category.{w} A]

/-- The actual identification of global sections on the two sites. -/
def etaleZariskiGlobalSectionsIso (F : Sheaf X.smallEtaleTopology A) :
    ((etaleZariskiRestriction X A).obj F).obj.obj (op (⊤ : X.Opens)) ≅
      F.obj.obj (op (Scheme.Etale.mk (𝟙 X))) :=
  (F.obj.mapIso (opensToEtaleTopIso X).op).symm

/-- Converting a global étale section and restricting to an open is exactly
restriction along that open's structural morphism. -/
theorem etaleZariskiGlobalSectionsIso_inv_restrict
    (F : Sheaf X.smallEtaleTopology A) (U : X.Opens) :
    (etaleZariskiGlobalSectionsIso X A F).inv ≫
        ((etaleZariskiRestriction X A).obj F).obj.map
          (homOfLE (show U ≤ ⊤ from le_top)).op =
      F.obj.map
        (MorphismProperty.Over.homMk
          (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤)
          (A := (opensToEtale X).obj U) (B := Scheme.Etale.mk (𝟙 X))
          U.ι (Category.comp_id U.ι)).op := by
  let g : (opensToEtale X).obj U ⟶ (opensToEtale X).obj ⊤ :=
    (opensToEtale X).map (homOfLE (show U ≤ ⊤ from le_top))
  let j : (opensToEtale X).obj U ⟶ Scheme.Etale.mk (𝟙 X) :=
    MorphismProperty.Over.homMk
      (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤)
      U.ι (Category.comp_id U.ι)
  have hgj : g ≫ (opensToEtaleTopIso X).hom = j :=
    (Stacks.EtaleCohomology.etaleMkIdIsTerminal X).hom_ext _ _
  change F.obj.map (opensToEtaleTopIso X).hom.op ≫ F.obj.map g.op = F.obj.map j.op
  rw [← F.obj.map_comp, ← op_comp, hgj]

end EtaleCohomology
