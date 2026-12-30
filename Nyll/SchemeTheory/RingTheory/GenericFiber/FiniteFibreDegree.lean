/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreLift
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreReducedRank

/-! # The point count detects vanishing of the tangent spaces of a finite fibre -/

public section

namespace Algebra.FiniteFibre

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra A B]
  [Algebra K A] [Algebra K B] [IsScalarTower K A B]

private theorem scalar_quotient (q : A →ₐ[K] K) (a : A) :
    Ideal.Quotient.mkₐ K ((RingHom.ker q.toRingHom).map (algebraMap A B)) (algebraMap A B a) =
      algebraMap K (B ⧸ (RingHom.ker q.toRingHom).map (algebraMap A B)) (q a) := by
  have ha : a - algebraMap K A (q a) ∈ RingHom.ker q.toRingHom := by
    change q (a - algebraMap K A (q a)) = 0
    rw [map_sub, q.commutes, Algebra.algebraMap_self_apply, sub_self]
  have he := Ideal.mem_map_of_mem (algebraMap A B) ha
  rw [map_sub, ← IsScalarTower.algebraMap_apply] at he
  exact Ideal.Quotient.eq.mpr he

variable [IsDomain A] [Module.Finite A B] [Module.IsTorsionFree A B] [Algebra.FiniteType K B]
  [IsAlgClosed K]

/-- The special fibre is finite étale by the tangent-space test. Nakayama's lemma
then bounds the generic degree by the number of distinct points. -/
theorem rank_le_of_subsingleton (q : A →ₐ[K] K) [Finite (Points B q K)]
    (ht : ∀ x : Points B q K, Subsingleton (Lifts x)) :
    Module.finrank A B ≤ Nat.card (Points B q K) := by
  let I := (RingHom.ker q.toRingHom).map (algebraMap A B)
  let π := Ideal.Quotient.mkₐ K I
  have hs : Function.Surjective π := Ideal.Quotient.mkₐ_surjective _ _
  have : Algebra.FiniteType K (B ⧸ I) := Algebra.FiniteType.of_surjective π hs
  have hπ : ∀ a, π (algebraMap A B a) = algebraMap K (B ⧸ I) (q a) := scalar_quotient q
  have : Module.Finite K (B ⧸ I) := (etale_of_subsingleton π hs hπ ht).1
  exact (rank_le_quotient (K := K) (B := B) (RingHom.ker_ne_top q.toRingHom)).trans
    (rank_le_card π hs hπ ht)

variable (L E : Type*) [Field L] [Field E] [Algebra A L] [IsFractionRing A L]
  [Algebra A E] [Algebra B E] [Algebra L E] [IsScalarTower A L E] [IsScalarTower A B E]
  [IsFractionRing B E] [IsIntegrallyClosed A] [IsDomain B] [Module.Finite L E]

/-- Over a normal base a fibre has the generic number of points if and only if its
tangent spaces vanish. This is insensitive to the characteristic of the field. -/
theorem card_eq_iff (q : A →ₐ[K] K) [Finite (Points B q K)] :
    Nat.card (Points B q K) = Module.finrank L E ↔
      ∀ x : Points B q K, Subsingleton (Lifts x) := by
  constructor
  · intro h
    exact subsingleton_lifts_of_le_card L E (q := q) (fun x : Points B q K => x)
      Function.injective_id h.ge
  · intro ht
    refine (card_le L E (q := q) (fun x : Points B q K => x)
      Function.injective_id).antisymm ?_
    rw [IsFractionRing.finrank_eq A L B E]
    exact rank_le_of_subsingleton q ht

end Algebra.FiniteFibre
