/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-! # Deck conjugation after transport to a specified base point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

/-- The actual deck comparison also works with a separately named original
base point. Its map remains the specified pointed inclusion. -/
theorem exists_pointedDeckGeometricFiberIso_conjugation
    {S : Scheme.{u}} [ConnectedSpace S] (A : FiniteEtale S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ A.left) (xi : Spec (.of Ω) ⟶ S)
    (hz : z ≫ A.hom = xi) (σ : Aut A) (g : π₁ᵉᵗ(xi))
    (h : (fiber xi).map σ.asIso.hom
        ((fiberObjEquivHom xi A).symm (Over.homMk z hz)) =
      g • (fiberObjEquivHom xi A).symm (Over.homMk z hz)) :
    ∃ t : pullback σ.asIso.hom.left ⋙ fiber z ≅ fiber z,
      ∀ a : π₁ᵉᵗ(z),
        pointedFundamentalGroupHom A.hom z xi hz
            (autHomOfCompIso (pullback σ.asIso.hom.left) t a) =
          g⁻¹ * pointedFundamentalGroupHom A.hom z xi hz a * g := by
  subst xi
  have hd : (fiber (z ≫ A.hom)).map σ.asIso.hom (liftedFiberPoint A z) =
      g • liftedFiberPoint A z := h
  refine ⟨deckPointedGeometricFiberIso A z σ g hd, ?_⟩
  intro a
  exact fundamentalGroupHom_deckPointed A z σ g hd a

end AlgebraicGeometry.FiniteEtale
