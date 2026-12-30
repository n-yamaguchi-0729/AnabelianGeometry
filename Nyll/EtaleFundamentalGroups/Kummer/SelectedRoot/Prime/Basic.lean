/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.Radicals.Explicit
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.Abhyankar.KummerAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Primality of the selected Kummer root

The Stacks quotient equivalence identifies the root divisor with `R ⧸ (a)`.
It therefore carries primality of the radicand to the adjoined root.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe u

/-- A positive-degree Kummer root of a prime element is prime. -/
theorem prime_adjoinRoot_root_of_prime
    {R : Type u} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 0 < n) {a : R} (ha : Prime a) :
    Prime (AdjoinRoot.root (X ^ n - C a)) := by
  let f : R[X] := X ^ n - C a
  let : (Ideal.span ({a} : Set R)).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime ha
  let : NeZero n := ⟨hn.ne'⟩
  have : Nontrivial (AdjoinRoot f) :=
    (AlgebraicGeometry.Abhyankar.toQuot_surjective R a n).nontrivial
  have hroot : AdjoinRoot.root f ≠ 0 :=
    nonZeroDivisors.ne_zero (AlgebraicGeometry.Abhyankar.root_mem_nonZeroDivisors R n ha.ne_zero)
  let e := AlgebraicGeometry.Abhyankar.quotRootEquiv R a n
  exact (Ideal.span_singleton_prime hroot).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp (e.injective.isDomain e))

end EtaleFundamentalGroups.Kummer

end
