/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.RingTheory.Ideal.Maps
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierInvertibility
public import Nyll.SchemeTheory.Divisors.CartierOpenDescent

/-! # Pullback of invertible ideals on an open cover -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A chart need only admit a regular equation at the selected lift. -/
theorem IsInvertible.of_forall_comap_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (I : X.IdealSheafData) (h : ∀ i, (I.comap (𝒰.f i)).IsInvertible) : I.IsInvertible := by
  apply IsEffectiveCartier.isInvertible
  intro x
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  exact I.isEffectiveCartierAt_of_comap_openImmersion (𝒰.f i) y
    ((h i).isEffectiveCartier y)

end AlgebraicGeometry.Scheme.IdealSheafData
