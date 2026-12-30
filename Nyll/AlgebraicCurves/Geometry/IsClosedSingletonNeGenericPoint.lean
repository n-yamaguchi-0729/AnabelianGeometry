/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.AlgebraStandardSmoothDVRLocalizationAtPrime
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
import StacksFrontier.Topology.Dimension.DimensionLEOne

/-!
# Closed points of an integral smooth curve

On an integral curve smooth of relative dimension one over a field, every point other than
the generic point has a closed singleton.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Proofs.IsClosed_singleton_of_ne_genericPoint

universe u v

open CategoryTheory AlgebraicGeometry IsLocalRing Topology

namespace Algebra
open _root_.Algebra
namespace IsStandardSmoothOfRelativeDimension
open _root_.Algebra.IsStandardSmoothOfRelativeDimension
end Algebra.IsStandardSmoothOfRelativeDimension
open scoped _root_.Algebra _root_.Algebra.IsStandardSmoothOfRelativeDimension in
theorem Algebra.IsStandardSmoothOfRelativeDimension.isMaximal_of_isPrime_of_ne_bot
    {k : Type u} [Field k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 k A]
    (q : Ideal A) [hq : q.IsPrime] (hq0 : q ≠ ⊥) : q.IsMaximal := by
  have hdim := _root_.Algebra.IsStandardSmoothOfRelativeDimension.ringKrullDim_le
    (K := k) (B := A) 1
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hdim
  exact hq.isMaximal_of_ne_bot hq0

theorem _root_.AlgebraicCurve.isClosed_singleton_of_ne_genericPoint
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c]
    (x : C) (hx : x ≠ genericPoint C) : IsClosed ({x} : Set C) := by
  have hdim : topologicalKrullDim C ≤ 1 :=
    SmoothOfRelativeDimension.topologicalKrullDim_le c 1
  have hclosure : closure ({x} : Set C) ≠ Set.univ := fun h =>
    hx ((isGenericPoint_def.mpr h).eq (genericPoint_spec C))
  exact Stacks.Topology.Dimension.isClosed_singleton_of_mem_of_ne_univ hdim
    isClosed_closure hclosure (subset_closure (Set.mem_singleton x))
end AlgebraicCurves.Geometry.Proofs.IsClosed_singleton_of_ne_genericPoint
end ProofImplementation
