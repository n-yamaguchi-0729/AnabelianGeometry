/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Exactness
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SurjectiveAppShortExact
/-! # Lifting sections across a union of two affine opens -/

public section
universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.Modules

/-- A surjective difference map for the kernel removes the obstruction to lifting. -/
theorem surjective_app_sup_of_shortExact_of_locallyTrivial
    {X : Scheme.{u}} (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (htriv : ∀ p : X, ∃ W : X.Opens, p ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj S.X₁ ≅ SheafOfModules.unit
        W.toScheme.ringCatSheaf))
    (W₀ W₁ : X.Opens) (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
    (hH1 : ∀ δ : Γ(S.X₁, W₀ ⊓ W₁), ∃ (a : Γ(S.X₁, W₀)) (b : Γ(S.X₁, W₁)),
      δ = S.X₁.presheaf.map (homOfLE inf_le_left).op a - S.X₁.presheaf.map (homOfLE
        inf_le_right).op b) :
    Function.Surjective (S.g.app (W₀ ⊔ W₁)) := by
  intro s
  exact lift_of_split_difference S hS W₀ W₁ hH1 s
    (surjective_app_of_shortExact_of_locallyTrivial S hS htriv W₀ h₀ _)
    (surjective_app_of_shortExact_of_locallyTrivial S hS htriv W₁ h₁ _)

end AlgebraicGeometry.Scheme.Modules
