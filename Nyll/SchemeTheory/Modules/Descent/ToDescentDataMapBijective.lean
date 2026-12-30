/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.Tactic.TermCongr

/-! # Pullback transitions and the covering condition for module descent -/

@[expose] public section

universe v u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules Opposite TopologicalSpace

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_toDescentData_map_bijective_of_openCover
namespace AlgebraicGeometry.Scheme.Modules.HomZar

/-- The category of module sheaves on the given site. -/
noncomputable abbrev Mdl : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  (Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

/-! ## Composition maps for canonical pullback transitions -/

theorem Mdl_mapComp'_hom_app {X₀ X₁ Y : Scheme.{u}} (f : X₀ ⟶ X₁) (g : X₁ ⟶ Y) (L : Y.Modules)
    (fg : X₀ ⟶ Y) (hfg : f ≫ g = fg) :
    (Mdl.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← hfg]; rfl)).hom.toNatTrans.app L =
    (Scheme.Modules.pullbackCongr hfg.symm).hom.app L ≫ (Scheme.Modules.pullbackComp f
      g).inv.app L := by
  subst fg
  have e := Mdl.mapComp'_eq_mapComp g.op.toLoc f.op.toLoc
  rw [show (Scheme.Modules.pullbackCongr (rfl : f ≫ g = f ≫ g)).hom.app L = 𝟙 _ from rfl,
    Category.id_comp]
  exact congr($(e).hom.toNatTrans.app L)

theorem Mdl_mapComp'_inv_app {X₀ X₁ Y : Scheme.{u}} (f : X₀ ⟶ X₁) (g : X₁ ⟶ Y) (L : Y.Modules)
    (fg : X₀ ⟶ Y) (hfg : f ≫ g = fg) :
    (Mdl.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← hfg]; rfl)).inv.toNatTrans.app L =
    (Scheme.Modules.pullbackComp f g).hom.app L ≫ (Scheme.Modules.pullbackCongr hfg).hom.app L := by
  subst fg
  have e := Mdl.mapComp'_eq_mapComp g.op.toLoc f.op.toLoc
  rw [show (Scheme.Modules.pullbackCongr (rfl : f ≫ g = f ≫ g)).hom.app L = 𝟙 _ from rfl,
    Category.comp_id]
  exact congr($(e).inv.toNatTrans.app L)

end AlgebraicGeometry.Scheme.Modules.HomZar
end Scheme_Modules_toDescentData_map_bijective_of_openCover
end AlgebraicCurves.Geometry.Sheaves.Proofs

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {ι : Type v} {V : ι → Scheme.{u}} (g : ∀ i, V i ⟶ Y)
    [∀ i, IsOpenImmersion (g i)]

lemma descent_cover_eq_top (hg : ∀ y : Y, ∃ i, y ∈ Set.range (g i).base) :
    (⨆ i, (g i).opensRange) = ⊤ :=
  top_unique fun y _ => Opens.mem_iSup.mpr (hg y)

end AlgebraicGeometry.Scheme.Modules
