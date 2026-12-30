/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn

/-! # Projection of a point divisor onto the curve -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem image_support_ofPoint {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f]
    {T : Scheme.{u}} {g : T ⟶ S} (a : T ⟶ 𝒞) (ha : a ≫ f = g) :
    pullback.fst f g '' ((ofPoint f a ha).I.support : Set ↥(pullback f g)) = Set.range a := by
  rw [ofPoint_I, Scheme.Hom.support_ker,
    (graphOver f a ha).isClosedEmbedding.isClosed_range.closure_eq,
    ← Set.range_comp]
  exact congrArg Set.range (funext fun t => by
    rw [Function.comp_apply, ← Scheme.Hom.comp_apply, graphOver_fst])

theorem supportedIn_ofPoint
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] {T : Scheme.{u}} {g : T ⟶ S}
    (a : T ⟶ 𝒞) (ha : a ≫ f = g) (U : 𝒞.Opens) (hU : ∀ t : T, a t ∈ U) :
    (RelEffCartierDiv.ofPoint f a ha).SupportedIn U := by
  change _ ⊆ (pullback.fst f g) ⁻¹' (U : Set 𝒞)
  rw [← Set.image_subset_iff, image_support_ofPoint]
  exact Set.range_subset_iff.mpr hU

end AlgebraicGeometry.RelEffCartierDiv
