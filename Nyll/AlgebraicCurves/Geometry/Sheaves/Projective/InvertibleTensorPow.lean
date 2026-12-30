/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor

/-! # Uniform trivializations for twists of a line bundle -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.localTwistModels {X : Scheme.{u}} {L H : X.Modules}
    (hL : IsInvertible L) (hH : IsInvertible H) (x : X) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ n : ℕ, HasUnitModel (L ⊗ H.tensorPow n) W := by
  obtain ⟨W, s, t, hx, hs, ht⟩ := hL.commonFrames hH x
  exact ⟨W, hx, fun n =>
    (hs.tensorSections (ht.tensorPowSection n)).nonempty_pullback_iso_unit W le_rfl le_rfl⟩

theorem IsInvertible.tensor_tensorPow {X : Scheme.{u}} {L H : X.Modules}
    (hL : IsInvertible L) (hH : IsInvertible H) (n : ℕ) :
    IsInvertible (L ⊗ H.tensorPow n) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨W, hx, models⟩ := hL.localTwistModels hH x
  exact ⟨W, hx, models n⟩

end AlgebraicGeometry.Scheme.Modules
