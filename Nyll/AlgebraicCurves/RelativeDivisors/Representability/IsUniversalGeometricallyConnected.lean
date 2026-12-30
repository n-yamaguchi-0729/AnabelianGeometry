/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalSumMap
public import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyWidePullbackBase
public import Nyll.SchemeTheory.Morphisms.GeometricallyConnectedDescent
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalProper

/-! # Geometric connectedness of the scheme of divisors -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

/-- Geometric connectedness composes along universally open morphisms. -/
theorem connectedOpenMultiplicative :
    (@GeometricallyConnected ⊓ @UniversallyOpen :
      MorphismProperty Scheme.{u}).IsMultiplicative where
  id_mem X := by
    refine ⟨⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩, inferInstance⟩
    intro K field k
    exact (pullback.snd (𝟙 X) k).homeomorph.connectedSpace_iff.mpr inferInstance
  comp_mem f g hf hg := by
    obtain ⟨c, op⟩ := hf
    obtain ⟨c', op'⟩ := hg
    exact ⟨GeometricallyConnected.comp f g, inferInstance⟩

theorem IsUniversal.geometricallyConnected
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] {r : ℕ} {Y : Scheme.{u}} {y : Y ⟶ S}
    {Duniv : RelEffCartierDiv f r y} (hU : Duniv.IsUniversal) : GeometricallyConnected y := by
  have := connectedOpenMultiplicative.{u}
  have : Smooth f := SmoothOfRelativeDimension.smooth (n := 1) (f := f)
  have : MorphismProperty.IsStableUnderBaseChange (C := Scheme.{u})
      (@GeometricallyConnected ⊓ @UniversallyOpen) := MorphismProperty.IsStableUnderBaseChange.inf
  refine hU.descend_sumCover (@GeometricallyConnected ⊓ @UniversallyOpen)
    ⟨inferInstance, inferInstance⟩ ?_
  intro σ _ _ _ _ h
  have : GeometricallyConnected (σ ≫ y) := h.1
  exact GeometricallyConnected.of_comp_of_surjective σ y

end AlgebraicGeometry.RelEffCartierDiv
