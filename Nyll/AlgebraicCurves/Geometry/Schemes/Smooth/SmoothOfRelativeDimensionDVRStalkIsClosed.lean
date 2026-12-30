/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk

/-!
# Discrete valuation stalks at closed points of smooth curves

An integral scheme smooth of relative dimension one over a field has a discrete valuation
ring as its stalk at every closed point. Proper curves of this form are non-affine.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- A closed point on an integral smooth curve has a discrete valuation ring as its stalk. -/
theorem SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [SmoothOfRelativeDimension 1 f]
    (x : X) (hx : IsClosed ({x} : Set X)) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : IsRegularLocalRing (X.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth_over_field f x
  have hdim : ringKrullDim (X.presheaf.stalk x) = 1 :=
    (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f x hx).symm.trans
      (topologicalKrullDimAt_eq_one_of_smoothOfRelativeDimension_one f x)
  have hcot := (IsRegularLocalRing.iff_finrank_cotangentSpace (X.presheaf.stalk x)).mp inferInstance
  rw [hdim] at hcot
  exact (IsLocalRing.finrank_CotangentSpace_eq_one_iff).mp (by exact_mod_cast hcot)

/-- An integral scheme smooth of relative dimension one and proper over a field cannot be
affine. -/
theorem not_isAffine_of_isProper_of_smoothOfRelativeDimension_one
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsProper f] [SmoothOfRelativeDimension 1 f] : ¬ IsAffine X := by
  intro hX
  let : IsAffineHom f := isAffineHom_of_isAffine f
  let : IsIntegralHom f :=
    IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hbase : topologicalKrullDim (Spec (.of k)) = 0 := by
    change topologicalKrullDim (PrimeSpectrum k) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  have hle := (topologicalKrullDimAt_le_topologicalKrullDim (genericPoint X)).trans
    (topologicalKrullDim_le_of_isIntegralHom f)
  rw [topologicalKrullDimAt_eq_one_of_smoothOfRelativeDimension_one f, hbase] at hle
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) hle

end AlgebraicGeometry
