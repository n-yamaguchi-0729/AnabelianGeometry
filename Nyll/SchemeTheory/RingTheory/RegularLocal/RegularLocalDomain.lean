/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.RegularLocal.QuotientRegular
public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import StacksFrontier.RingTheory.RegularLocalRing.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import StacksFrontier.RingTheory.RegularLocalRing.Criteria
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Depth and factorization in regular local rings

Stacks supplies the domain instance, factoriality, and the equality of depth with Krull dimension.
-/

@[expose] public section

/-- A regular local ring of dimension at most one is an integrally closed domain. -/
theorem IsRegularLocalRing.isDomain_and_isIntegrallyClosed_of_ringKrullDim_le_one
    (A : Type*) [CommRing A] [IsRegularLocalRing A] :
    (h : ringKrullDim A ≤ 1) → IsDomain A ∧ IsIntegrallyClosed A :=
  fun _ => ⟨IsRegularLocalRing.isDomain A, isIntegrallyClosed_of_isRegularLocalRing A⟩

/-- The depth of a regular local ring is its Krull dimension. -/
theorem IsRegularLocalRing.depth_self_eq_ringKrullDim
    (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    (Module.localDepth R R : WithBot ℕ∞) = ringKrullDim R := by
  rw [Module.localDepth_eq_depth]
  exact (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    R).2

/-- A Noetherian local domain is factorial if its quotient by one element is
a principal ideal domain. -/
theorem IsLocalRing.uniqueFactorizationMonoid_of_isPrincipalIdealRing_quotient
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] (t : A)
    [IsDomain (A ⧸ Ideal.span {t})] [IsPrincipalIdealRing (A ⧸ Ideal.span {t})] :
    UniqueFactorizationMonoid A := by
  let Q := A ⧸ Ideal.span {t}
  have : IsLocalRing Q :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hQ : IsRegularLocalRing Q := inferInstance
  have : IsRegularLocalRing A := by
    by_cases ht : t = 0
    · have hzero : Ideal.span ({t} : Set A) = ⊥ := by rw [ht, Ideal.span_singleton_zero]
      exact IsRegularLocalRing.of_ringEquiv
        ((Ideal.quotEquivOfEq hzero).trans (RingEquiv.quotientBot A))
    · exact isRegularLocalRing_of_nonZeroDivisor A t (mem_nonZeroDivisors_of_ne_zero ht) hQ
  exact IsRegularLocalRing.uniqueFactorizationMonoid A
