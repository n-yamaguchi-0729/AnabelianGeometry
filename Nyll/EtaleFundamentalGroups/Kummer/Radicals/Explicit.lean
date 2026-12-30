/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootExtraction
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The explicit one-component Kummer algebra

This file records the first concrete algebra facts for the Kummer equation
`X ^ n - a`.  After the boundary parameter has been inverted, its adjoined
root is a unit.  Consequently the derivative at that root is a unit exactly
when the exponent is a unit in the localized base ring.

No etaleness or derivative-unit conclusion is assumed here.  The remaining
geometric input is a producer that turns etaleness of the explicit Kummer
algebra into the derivative-unit side of the final equivalence.
-/

@[expose] public section

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe u v

/-- Evaluation of the derivative of the explicit Kummer polynomial at its adjoined root. -/
theorem aeval_derivative_X_pow_sub_C
    {A : Type u} [CommRing A] (n : ℕ) (a : A) :
    aeval (AdjoinRoot.root (X ^ n - C a)) (X ^ n - C a).derivative =
      algebraMap A (AdjoinRoot (X ^ n - C a)) (n : A) *
        AdjoinRoot.root (X ^ n - C a) ^ (n - 1) := by
  rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, aeval_mul, aeval_C, aeval_X_pow]

/--
The positive-degree monic Kummer algebra is faithfully flat over a nontrivial
base ring.

Indeed the monic quotient is free.  Positive degree makes it nontrivial over
a nontrivial base, hence free-module faithful flatness applies.
-/
theorem faithfullyFlat_adjoinRoot_X_pow_sub_C
    {A : Type u} [CommRing A] [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (a : A) :
    Module.FaithfullyFlat A (AdjoinRoot (X ^ n - C a)) := by
  have hmonic := Polynomial.monic_X_pow_sub_C a hn.ne'
  have : Nontrivial (AdjoinRoot (X ^ n - C a)) :=
    (AdjoinRoot.nontrivial_iff_of_monic hmonic).mpr (by
      rw [Polynomial.degree_X_pow_sub_C hn]
      exact_mod_cast hn)
  have : Module.Free A (AdjoinRoot (X ^ n - C a)) :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free A _ a n ⟨hn.ne'⟩
  infer_instance

/--
For a Kummer polynomial with invertible constant term, its formal derivative at the
adjoined root is a unit exactly when the exponent is a unit in the base.
-/
theorem isUnit_aeval_derivative_iff_isUnit_natCast
    {A : Type u} [CommRing A] [Nontrivial A] {n : ℕ} (hn : 0 < n)
    {a : A} (ha : IsUnit a) :
    IsUnit (aeval (AdjoinRoot.root (X ^ n - C a))
      (X ^ n - C a).derivative) ↔ IsUnit (n : A) := by
  constructor
  · intro h
    rw [aeval_derivative_X_pow_sub_C] at h
    let : Module.FaithfullyFlat A (AdjoinRoot (X ^ n - C a)) :=
      Stacks.Kummer.faithfullyFlat_adjoinRoot_unit hn.ne' ha.unit
    exact (isUnit_map_iff (algebraMap A (AdjoinRoot (X ^ n - C a))) (n : A)).mp
      ((Commute.all _ _).isUnit_mul_iff.mp h).1
  · intro h
    rw [AdjoinRoot.aeval_eq]
    exact Stacks.Kummer.isUnit_mk_derivative_X_pow_sub_C_unit h ha.unit

/--
On the complement of a prime boundary parameter `t`, derivative invertibility
for `X ^ n - t` is equivalent to invertibility of the localized exponent.

The right side is exactly the input consumed by the unit-descent lemma for
the map `R → R[1/t]`.
-/
theorem isUnit_aeval_derivative_iff_isUnit_algebraMap_natCast_away
    {R : Type u} {S : Type v} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] {t : R} [IsLocalization.Away t S]
    (ht : Prime t) {n : ℕ} (hn : 0 < n) :
    IsUnit (aeval
      (AdjoinRoot.root (X ^ n - C (algebraMap R S t)))
      (X ^ n - C (algebraMap R S t)).derivative) ↔
      IsUnit (algebraMap R S (n : R)) := by
  let : IsDomain S := IsLocalization.Away.isDomain S ht.ne_zero
  simpa using
    (isUnit_aeval_derivative_iff_isUnit_natCast
      (A := S) (a := algebraMap R S t) hn
      (IsLocalization.Away.algebraMap_isUnit t))

end EtaleFundamentalGroups.Kummer
