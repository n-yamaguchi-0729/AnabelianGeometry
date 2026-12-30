/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.IntegralMarkedPoleBasis
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # A single section leaves a nonempty open in every smooth curve fibre -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.TwoAffineOpenCover AlgebraicCurves.RelativeDivisors

namespace AnabelianGeometry.WeightFiltration

universe u

/-- The complement of a section of a smooth curve is nonempty on every field
fibre. Otherwise the fibre would be a singleton of dimension one. -/
theorem nonempty_markedPole_fibre_of_smooth
    {T E : Type u} [CommRing T] [Field E] [Algebra T E]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of T)) [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (s : Spec (.of T) ⟶ X) (hs : s ≫ c = 𝟙 _) :
    Nonempty (markedSectionAfterBaseChange (S := E) c s hs).ker.supportComplement := by
  let b := specMap T E
  let Y := pullback c b
  let d := pullback.snd c b
  let t := markedSectionAfterBaseChange (S := E) c s hs
  have ht : t ≫ d = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsClosedImmersion t := isClosedImmersion_of_comp_eq_id d t ht
  have : SmoothOfRelativeDimension 1 d :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c b) inferInstance
  by_contra h
  have hsurj : Function.Surjective t := by
    intro y
    by_contra hy
    apply h
    refine ⟨⟨y, ?_⟩⟩
    change y ∉ (t.ker.support : Set Y)
    rw [Scheme.Hom.support_ker, t.isClosedEmbedding.isClosed_range.closure_eq]
    exact hy
  have : Subsingleton Y := by
    constructor
    intro y z
    obtain ⟨a, rfl⟩ := hsurj y
    obtain ⟨b', rfl⟩ := hsurj z
    exact congrArg t (Subsingleton.elim a b')
  have : IrreducibleSpace Y := { toNonempty := ⟨t (IsLocalRing.closedPoint E)⟩ }
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension d 1
  rw [topologicalKrullDim_eq_zero_of_subsingleton, Nat.cast_one] at dim
  exact zero_ne_one dim

end AnabelianGeometry.WeightFiltration
