/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Tactic.Push
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealComapOpenCover

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal

/-! # Support of a pulled-back invertible ideal -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- Testing only the support suffices for a Cartier ideal. -/
theorem isInvertible_of_cartierAt_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (test : ∀ x ∈ I.support, I.IsEffectiveCartierAt x) : I.IsInvertible := by
  apply IsEffectiveCartier.isInvertible
  intro x
  by_cases hx : x ∈ I.support
  · exact test x hx
  obtain ⟨U, affine, mem, eqn, reg, gen⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_notMem_support I x hx
  exact ⟨⟨U, affine⟩, mem, eqn, reg, gen⟩

theorem IsInvertible.of_comap_of_support_subset_range
    {W X : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j] (I : X.IdealSheafData)
    (hsupp : (I.support : Set ↥X) ⊆ Set.range ⇑j) (h : (I.comap j).IsInvertible) :
    I.IsInvertible := by
  apply I.isInvertible_of_cartierAt_support
  intro x hx
  obtain ⟨w, rfl⟩ := hsupp hx
  exact I.isEffectiveCartierAt_of_comap_openImmersion j w (h.isEffectiveCartier w)

end AlgebraicGeometry.Scheme.IdealSheafData
