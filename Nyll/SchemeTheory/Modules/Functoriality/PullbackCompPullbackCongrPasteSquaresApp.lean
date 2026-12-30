/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.MapDescentStage
import StacksFrontier.AlgebraicGeometry.ModuleLimits.PullbackSquarePaste

/-! # Pullbacks along composable squares

Use the canonical Stacks comparison for frame functors and the Stacks
pasting theorem for the composite square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry.ModuleLimits

universe u

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_pullbackComp_pullbackCongr_pasteSquares_app
namespace AlgebraicGeometry.Scheme.Modules

variable {X₀ X₁ X₂ X₃ : Scheme.{u}}

/-- The canonical comparison for pullback along a composite. -/
noncomputable abbrev τ (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (m : X₀ ⟶ X₂) (e : f ≫ g = m) :
    pullback g ⋙ pullback f ≅ pullback m := canNatIso f g m e

theorem τ_hom_app (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (m : X₀ ⟶ X₂) (e : f ≫ g = m) (M : X₂.Modules) :
    (τ f g m e).hom.app M = (pullbackComp f g).hom.app M ≫ eqToHom (by rw [e]) := by
  cases e
  exact (canNatIso_hom_app f g _ rfl M)

theorem τ_paste_app (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃)
    (fg : X₀ ⟶ X₂) (gh : X₁ ⟶ X₃) (m : X₀ ⟶ X₃)
    (e₁ : f ≫ g = fg) (e₂ : g ≫ h = gh) (e₃ : fg ≫ h = m) (M : X₃.Modules) :
    (τ f g fg e₁).hom.app ((pullback h).obj M) ≫ (τ fg h m e₃).hom.app M =
      (pullback f).map ((τ g h gh e₂).hom.app M) ≫
        (τ f gh m (by rw [← e₂, ← Category.assoc, e₁, e₃])).hom.app M :=
  (canHom_comp f g h fg e₁ gh e₂ m e₃
    (by rw [← e₂, ← Category.assoc, e₁, e₃]) M).symm

end AlgebraicGeometry.Scheme.Modules
end Scheme_Modules_pullbackComp_pullbackCongr_pasteSquares_app
end AlgebraicCurves.Geometry.Sheaves.Proofs

namespace AlgebraicGeometry.Scheme.Modules

theorem pullbackComp_pullbackCongr_pasteSquares_app
    {X X₀ X₁ Y Y₀ Y₁ : Scheme.{u}}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X) (d : X₀ ⟶ X) (e : a ≫ b = d)
    (s₀ : Y₀ ⟶ X₀) (s₁ : Y₁ ⟶ X₁) (s : Y ⟶ X)
    (r : Y₀ ⟶ Y₁) (p : Y₁ ⟶ Y) (m : Y₀ ⟶ Y) (G : r ≫ p = m)
    (E : s₀ ≫ a = r ≫ s₁) (F : s₁ ≫ b = p ≫ s) (H : s₀ ≫ d = m ≫ s) (M : X.Modules) :
    (pullbackComp s₀ a ≪≫ pullbackCongr E ≪≫
          (pullbackComp r s₁).symm).hom.app ((pullback b).obj M) ≫
      (pullback r).map
          ((pullbackComp s₁ b ≪≫ pullbackCongr F ≪≫
            (pullbackComp p s).symm).hom.app M) ≫
        (pullbackComp r p ≪≫ pullbackCongr G).hom.app
          ((pullback s).obj M) =
      (pullback s₀).map
          ((pullbackComp a b ≪≫ pullbackCongr e).hom.app M) ≫
        (pullbackComp s₀ d ≪≫ pullbackCongr H ≪≫
          (pullbackComp m s).symm).hom.app M := by
  subst d
  simpa only [← canNatIso_hom_app, canNatIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    NatTrans.comp_app, pullbackCongr_rfl_hom_app, Category.comp_id, Functor.map_comp,
    Category.assoc, ← pullbackCongr_symm_hom_app] using
      canHom_paste_comp a b s₀ s₁ s r p m E.symm F.symm H.symm G M

end AlgebraicGeometry.Scheme.Modules
