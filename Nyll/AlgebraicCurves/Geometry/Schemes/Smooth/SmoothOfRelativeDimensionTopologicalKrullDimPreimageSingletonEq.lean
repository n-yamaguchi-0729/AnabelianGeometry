/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionLeTopologicalKrullDim
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension

import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension

/-!
# Krull dimension of nonempty smooth fibres
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- A nonempty fibre of a morphism smooth of relative dimension `n` has Krull dimension `n`. -/
theorem _root_.AlgebraicGeometry.SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq
    {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) [SmoothOfRelativeDimension n f]
    (y : ↥Y) (hy : (f.base ⁻¹' {y}).Nonempty) :
    topologicalKrullDim ↥(f.base ⁻¹' {y}) = n := by
  have : Nonempty (f.fiber y) := by
    obtain ⟨x, hx⟩ := hy
    exact ⟨(f.fiberHomeo y).symm ⟨x, hx⟩⟩
  calc
    topologicalKrullDim ↥(f.base ⁻¹' {y}) = topologicalKrullDim (f.fiber y) :=
      (IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo y).isHomeomorph).symm
    _ = n := by
      rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim,
        iSup_congr (localKrullDim_fiber_eq_of_smoothOfRelativeDimension n f y), iSup_const]

end SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
end AlgebraicCurves.Geometry.Schemes.Proofs
end ProofImplementation
