/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.Tactic.Algebraize
public import Nyll.SchemeTheory.RingTheory.Dimension.IdealHeightAddKrullDimensionQuotientEqKrullDimension
import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
import StacksFrontier.Topology.Dimension.LocalKrullDim

/-!
# Smooth Of Relative Dimension le topological Krull Dim
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.SmoothOfRelativeDimension.le_topologicalKrullDim
    {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) [SmoothOfRelativeDimension n f] [Nonempty X] :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [topologicalKrullDim_eq_iSup_localKrullDim,
    ← SmoothOfRelativeDimension.localKrullDim_eq_over_field f n x]
  exact le_iSup (localKrullDim X) x
