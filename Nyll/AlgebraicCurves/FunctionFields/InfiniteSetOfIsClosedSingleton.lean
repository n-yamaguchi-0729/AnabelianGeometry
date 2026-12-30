/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.RingTheory.Jacobson.Examples

/-!
# Infinitely many closed points of a smooth curve

A locally finite type scheme over a field is Jacobson. Finitely many closed points
would make its topology discrete, which is incompatible with local dimension one.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicCurves.FunctionFields.Proofs.Infinite_setOf_isClosed_singleton.AlgebraicCurve
namespace LInf

/-- A Jacobson domain with a finite maximal spectrum is a field. -/
theorem isField_of_finite_maximalSpectrum (A : Type*) [CommRing A] [IsDomain A] [IsJacobsonRing A]
    [Finite (MaximalSpectrum A)] : IsField A :=
  isField_of_isDomain_finite_maximalIdeal
    (MaximalSpectrum.range_asIdeal A ▸ Set.finite_range MaximalSpectrum.asIdeal)

end LInf
end AlgebraicCurves.FunctionFields.Proofs.Infinite_setOf_isClosed_singleton.AlgebraicCurve

namespace AlgebraicCurve

universe u

/-- A smooth integral curve over a field has infinitely many closed points. -/
theorem infinite_setOf_isClosed_singleton
    {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c] :
    {x : C | IsClosed ({x} : Set C)}.Infinite := by
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace c
  intro hfin
  let : DiscreteTopology C := JacobsonSpace.discreteTopology hfin
  have hdim := (topologicalKrullDimAt_le_topologicalKrullDim (genericPoint C)).trans
    (topologicalKrullDim_zero_of_discreteTopology C)
  rw [topologicalKrullDimAt_eq_one_of_smoothOfRelativeDimension_one c] at hdim
  exact (by decide : ¬ (1 : WithBot ℕ∞) ≤ 0) hdim

end AlgebraicCurve
