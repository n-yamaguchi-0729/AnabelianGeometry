/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Projections of a completed marked open to its three original models -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- Cartesian projections of a completed open onto its integral,
split generic and original geometric models. The same projections relate
the completed closed open to the closed open of the integral model. -/
structure OriginalCompletedCurveProjectionSquares
    {A R F K L l κ X Xf Q W U Y : Scheme}
    (f : X ⟶ A) (b : R ⟶ A) (δ : K ⟶ F) (γ : L ⟶ K) (ρ : L ⟶ R)
    (s : l ⟶ A) (r : κ ⟶ R) (β : κ ⟶ l)
    (fF : Xf ⟶ F) (u : Xf ⟶ X) (pF : Xf ⟶ Y) (p₀ : U ⟶ Y)
    (d : U ⟶ K) (q : Q ⟶ R) (w : W ⟶ L) (aη : W ⟶ Q)
    (g : pullback s f ⟶ l)
    (J : pullback r q ≅ pullback β g) where
  /-- The projection of the relative open to the original integral open. -/
  relative : Q ⟶ X
  /-- The completion is a base change of the original open. -/
  relativeCartesian : IsPullback q relative b f
  /-- The generic open is a base change of the relative open. -/
  geometricCartesian : IsPullback w aη ρ q
  /-- Projection from the completed geometric generic open to the split model. -/
  split : W ⟶ pullback δ fF
  /-- The split projection is Cartesian over the coefficient embedding. -/
  splitCartesian : IsPullback w split γ (pullback.fst δ fF)
  /-- The split projection is compatible with the relative projection. -/
  relativeSquare : split ≫ pullback.snd δ fF ≫ u = aη ≫ relative
  /-- Projection to the original geometric generic fibre. -/
  original : W ⟶ U
  /-- The original geometric projection is Cartesian over the coefficient embedding. -/
  originalCartesian : IsPullback w original γ d
  /-- The original geometric projection factors through the split projection. -/
  splitSquare : original ≫ p₀ = split ≫ pullback.snd δ fF ≫ pF
  /-- The closed comparison preserves the residue coefficient map. -/
  closedCoefficient : J.hom ≫ pullback.fst β g = pullback.fst r q
  /-- The closed comparison identifies the two projections to the original open. -/
  closedProjection :
    J.hom ≫ pullback.snd β g ≫ pullback.snd s f = pullback.snd r q ≫ relative

end AnabelianGeometry.WeightFiltration
