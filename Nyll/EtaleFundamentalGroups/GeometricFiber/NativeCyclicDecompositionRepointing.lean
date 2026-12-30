module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-! # Use the original arithmetic point in the native decomposition intersection -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Changing the displayed base point along its literal equality transports
the raw decomposition group, retaining the same cover subgroup and map.
The same pointed identity transport is used in the retained base projection. -/
theorem pointedCover_decomposition_map_at_equal_target
    {W X : Scheme.{u}} [ConnectedSpace X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : W ⟶ X) (x : Spec (.of Ω) ⟶ W)
    (y₀ y : Spec (.of Ω) ⟶ X) (hx : x ≫ f = y₀) (hy : y₀ = y)
    (B : Subgroup π₁ᵉᵗ(x)) (D : Subgroup π₁ᵉᵗ(y₀)) :
    let i₀ := (pointedFundamentalGroupHom f x y₀ hx).toMonoidHom
    let i := (pointedFundamentalGroupHom f x y (hx.trans hy)).toMonoidHom
    let t := (pointedFundamentalGroupHom (𝟙 X) y₀ y
      ((Category.comp_id y₀).trans hy)).toMonoidHom
    B.map i₀ = D ⊓ i₀.range → B.map i = D.map t ⊓ i.range := by
  subst y
  dsimp only
  rw [pointedFundamentalGroupHom_id]
  intro h
  change B.map _ = D.map (MonoidHom.id _) ⊓ _
  rw [Subgroup.map_id]
  exact h

end AlgebraicGeometry.FiniteEtale
