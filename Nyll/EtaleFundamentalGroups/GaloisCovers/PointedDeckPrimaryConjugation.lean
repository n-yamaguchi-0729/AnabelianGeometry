module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiberQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckFundamentalGroup

/-! # Inverse deck pullback on the primary abelianization of an actual cover -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

universe u

variable {X : Scheme.{u}} [ConnectedSpace X] (W : FiniteEtale X)
  (hW : IsGalois W) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (z : Spec (.of Ω) ⟶ W.left)

local instance : ConnectedSpace ((Functor.fromPUnit X).obj W.right : Scheme) :=
  inferInstanceAs (ConnectedSpace X)

local notation "G" => π₁ᵉᵗ(z ≫ W.hom)
local notation "q" => finiteEtaleGaloisCoverQuotientMonoidHom (z ≫ W.hom) W hW
  (liftedFiberPoint W z)

/-- The actual pointed pullback by the inverse deck map acts by forward
conjugation by the original ambient representative. -/
theorem exists_inverseDeckPointedAction (g : G) :
    let σ := (q g).unop
    let b : W.left ⟶ W.left := σ.asIso.inv.left
    ∃ t : FiniteEtale.pullback b ⋙ fiber z ≅ fiber z,
      ∀ v : π₁ᵉᵗ(z), fundamentalGroupHom W.hom z
        (autHomOfCompIso (FiniteEtale.pullback b) t v) =
        g * fundamentalGroupHom W.hom z v * g⁻¹ := by
  intro σ b
  let : IsGalois W := hW
  have hσ : σ⁻¹ = (q g⁻¹).unop := by rw [map_inv]; rfl
  have hz : (fiber (z ≫ W.hom)).map (σ⁻¹).asIso.hom (liftedFiberPoint W z) =
      g⁻¹ • liftedFiberPoint W z := by
    rw [hσ]
    exact finiteEtaleGaloisCoverQuotientMonoidHom_evaluation (z ≫ W.hom) W hW
      (liftedFiberPoint W z) g⁻¹
  let t : FiniteEtale.pullback b ⋙ fiber z ≅ fiber z :=
    deckPointedGeometricFiberIso W z σ⁻¹ g⁻¹ hz
  refine ⟨t, ?_⟩
  intro v
  change fundamentalGroupHom W.hom z
    (autHomOfCompIso (FiniteEtale.pullback (σ⁻¹).asIso.hom.left)
      (deckPointedGeometricFiberIso W z σ⁻¹ g⁻¹ hz) v) = _
  simpa only [inv_inv] using fundamentalGroupHom_deckPointed W z σ⁻¹ g⁻¹ hz v

end EtaleFundamentalGroups
