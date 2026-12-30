/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module
public import Nyll.SchemeTheory.Modules.Functoriality.BaseChangeHom
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackUnitComposition
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Pasting
import StacksFrontier.CategoryTheory.Adjunction.BaseChangeProjectionFormula

/-!
# Composition of module base-change comparisons

The module base-change morphism agrees with the Stacks mate of the direct-image
square. Its composition laws follow from pasting the corresponding squares.
-/

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory.TwoSquare
open Stacks.AlgebraicGeometry.AffinePushforward (pushforwardSquareIso)
open Stacks.AlgebraicGeometry.AffineBaseChangeIso (mateEquiv_baseChangeNatTrans)
open Stacks.CategoryTheory.BaseChange (mateEquiv_whiskerTop_whiskerBottom)

/-- Pasting base-change squares along their vertical morphisms composes their
module comparisons, with the corresponding pushforward identifications. -/
theorem baseChangeHom_comp_vertical
    {X Y T X' Y' T' : Scheme.{u}} {ρ : X ⟶ Y} {σ : Y ⟶ T} {ρ' : X' ⟶ Y'} {σ' : Y' ⟶ T'}
    {g' : X' ⟶ X} {k' : Y' ⟶ Y} {ψ : T' ⟶ T}
    (htop : g' ≫ ρ = ρ' ≫ k') (hbot : k' ≫ σ = σ' ≫ ψ) (h : g' ≫ (ρ ≫ σ) = (ρ' ≫ σ') ≫ ψ)
    (F : X.Modules) :
    (baseChangeNatTrans h).app F =
      (pullback ψ).map ((pushforwardComp ρ σ).inv.app F) ≫
        (baseChangeNatTrans hbot).app ((pushforward ρ).obj F) ≫
          (pushforward σ').map ((baseChangeNatTrans htop).app F) ≫
            (pushforwardComp ρ' σ').hom.app ((pullback g').obj F) := by
  have paste :
      TwoSquare.mk _ _ _ _ (baseChangeNatTrans h) =
        ((TwoSquare.mk _ _ _ _ (baseChangeNatTrans htop)
          ≫ₕ TwoSquare.mk _ _ _ _
            (baseChangeNatTrans hbot)).whiskerTop
              (pushforwardComp ρ σ).inv).whiskerBottom (pushforwardComp ρ' σ').hom := by
    apply (mateEquiv (pullbackPushforwardAdjunction g') (pullbackPushforwardAdjunction ψ)).injective
    rw [mateEquiv_whiskerTop_whiskerBottom, mateEquiv_vcomp,
      mateEquiv_baseChangeNatTrans, mateEquiv_baseChangeNatTrans, mateEquiv_baseChangeNatTrans]
    ext M U : 3
    simp only [Functor.comp_obj, Scheme.Modules.pushforward_obj_obj, Scheme.Hom.comp_base,
      TopologicalSpace.Opens.map_comp_obj, pushforwardSquareIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Scheme.Modules.Hom.comp_app, pushforwardComp_hom_app_app,
      pushforwardCongr_hom_app_app, pushforwardComp_inv_app_app, Category.comp_id,
      Category.id_comp, whiskerRight_app, whiskerLeft_app, vComp_app, Category.assoc,
      Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforward_obj_presheaf_map,
      ← Functor.map_comp, ← op_comp]
    exact congrArg M.presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  simpa only [whiskerTop_app, whiskerBottom_app, hComp_app, Category.assoc] using
    NatTrans.congr_app paste F

end AlgebraicGeometry.Scheme.Modules
