module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-! # The commuting pointed square of an arithmetic cover and its geometric fibre -/

public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Keeping all four specified points, a commuting scheme cover square
induces the commuting square of actual fundamental group homomorphisms. -/
theorem pointedFundamentalGroupHom_cover_commutes
    {Wg W Xg X : Scheme.{u}} (a : W ⟶ X) (b : Wg ⟶ Xg)
    (pW : Wg ⟶ W) (pX : Xg ⟶ X) (h : b ≫ pX = pW ≫ a)
    {Ω : Type u} [Field Ω]
    (z : Spec (.of Ω) ⟶ Wg) (y : Spec (.of Ω) ⟶ W)
    (xg : Spec (.of Ω) ⟶ Xg) (x : Spec (.of Ω) ⟶ X)
    (hw : z ≫ pW = y) (hg : z ≫ b = xg) (hx : xg ≫ pX = x) (hy : y ≫ a = x) :
    (pointedFundamentalGroupHom pX xg x hx).comp (pointedFundamentalGroupHom b z xg hg) =
      (pointedFundamentalGroupHom a y x hy).comp (pointedFundamentalGroupHom pW z y hw) := by
  have ht (c d : Wg ⟶ X) (hc : z ≫ c = x) (hd : z ≫ d = x) (hdc : c = d) :
      pointedFundamentalGroupHom c z x hc = pointedFundamentalGroupHom d z x hd := by
    subst d
    rfl
  exact (pointedFundamentalGroupHom_comp b pX z xg x hg hx).trans
    ((ht _ _ _ _ h).trans (pointedFundamentalGroupHom_comp pW a z y x hw hy).symm)

end AlgebraicGeometry.FiniteEtale
