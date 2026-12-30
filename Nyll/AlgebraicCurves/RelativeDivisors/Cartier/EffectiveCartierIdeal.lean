/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Sheaves.IdealHom
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.UniversalData
public import Nyll.SchemeTheory.Divisors.Basic
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Original invertible ideals are effective Cartier ideals

The existing invertibility condition supplies actual principal affine basic
opens and actual non-zero-divisor generators. Those same equations satisfy
the effective Cartier condition used in scheme theory.
-/

@[expose] public section

universe u

open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A principal equation on the basic chart cut out by `f`. -/
def HasRegularEquation {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.affineOpens} (f : Γ(X, U)) : Prop :=
  let V := X.affineBasicOpen f
  ∃ a : Γ(X, V), a ∈ nonZeroDivisors Γ(X, V) ∧ I.ideal V = Ideal.span {a}

/-- Every point lies in a chart with a regular local equation. -/
def IsInvertible {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U)), x ∈ X.basicOpen f ∧ I.HasRegularEquation (U := U) f

/-- Reuse the literal local equations in the original invertibility
condition as the equations of an effective Cartier divisor. -/
theorem IsInvertible.isEffectiveCartier
    {X : Scheme.{u}} {I : X.IdealSheafData} (hI : I.IsInvertible) :
    I.IsEffectiveCartier := by
  intro x
  obtain ⟨U, f, hx, g, hg, hIg⟩ := hI x
  refine ⟨X.affineBasicOpen f, hx, g, ?_, hIg⟩
  constructor
  · intro a b hab
    change g * a = g * b at hab
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hg).1
    rw [mul_sub, hab, sub_self]
  · intro a b hab
    change a * g = b * g at hab
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hg).2
    rw [sub_mul, hab, sub_self]

end AlgebraicGeometry.Scheme.IdealSheafData
