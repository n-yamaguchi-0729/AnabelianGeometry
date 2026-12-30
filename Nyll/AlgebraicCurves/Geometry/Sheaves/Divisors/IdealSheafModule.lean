/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Sheaves.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv

/-! # The two modules attached to a divisor -/

@[expose] public section

noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry

/-- Keep the negative and positive twists together, even before proving invertibility. -/
abbrev Scheme.IdealSheafData.twistPair {X : Scheme.{u}} (J : X.IdealSheafData) :
    X.Modules × X.Modules := (J.module, J.invModule)

namespace RelEffCartierDiv

variable {𝒞 S T : Scheme.{u}} {f : 𝒞 ⟶ S} {g : T ⟶ S} {r : ℕ}

/-- Functions vanishing along the divisor. -/
abbrev idealModule (D : RelEffCartierDiv f r g) := D.I.twistPair.1

/-- The positive twist permits poles along the divisor. -/
abbrev lineBundle (D : RelEffCartierDiv f r g) := D.I.twistPair.2

theorem trivialTwists (D : RelEffCartierDiv f 0 g) :
    Nonempty (D.idealModule ≅ 𝟙_ (pullback f g).Modules) ∧
    Nonempty (D.lineBundle ≅ 𝟙_ (pullback f g).Modules) := by
  unfold idealModule lineBundle
  rw [I_eq_top_of_degree_zero D]
  exact ⟨⟨Scheme.IdealSheafData.topModuleIso⟩, ⟨Scheme.IdealSheafData.topInvModuleIso⟩⟩

end RelEffCartierDiv
end AlgebraicGeometry

end
