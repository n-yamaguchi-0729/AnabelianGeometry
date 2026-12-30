/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.Ring.Basic
public import StacksFrontier.RingTheory.Depth.Defs.Defs
import Mathlib.RingTheory.Nakayama
import StacksFrontier.RingTheory.Depth.RingEquiv

/-! # Topological generation and depth at the closed point

We index the depth bound by lists so that for finite nonzero modules the
comparison with Stacks reduces to equality of two indexing sets. The
zero module admits arbitrarily long weakly regular lists.
-/

@[expose] public section

open IsLocalRing RingTheory

/-- Compatibility with the maximal ideal topology. -/
class IsLocalRing.IsAdicTopology (R : Type*) [CommRing R] [IsLocalRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : Prop where
  /-- The ideal of definition is the closed point. -/
  isAdic : IsAdic (IsLocalRing.maximalIdeal R)

/-- Topological generators over the coefficient ring. -/
class Algebra.TopologicallyFG (R S : Type*) [CommRing R] [Ring S] [Algebra R S]
    [TopologicalSpace S] [IsTopologicalRing S] : Prop where
  /-- The subalgebra on a finite set has dense image. -/
  out : ∃ generators : Finset S, Dense (Algebra.adjoin R (↑generators : Set S) : Set S)

instance (priority := 100) instTopologicallyFGOfFiniteType
    {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    [TopologicalSpace S] [IsTopologicalRing S] [Algebra.FiniteType R S] :
    Algebra.TopologicallyFG R S := by
  obtain ⟨generators, full⟩ := Algebra.FiniteType.out (R := R) (A := S)
  refine ⟨generators, ?_⟩
  rw [full]
  exact dense_univ

namespace Module

variable (R M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- Depth measured by weak regularity, without a finiteness hypothesis. -/
noncomputable def localDepth : ℕ∞ :=
  ⨆ xs ∈ {xs : List R | (∀ x ∈ xs, x ∈ maximalIdeal R) ∧ Sequence.IsWeaklyRegular M xs},
    (xs.length : ℕ∞)

/-- The lengths description for changing scalars and lifting regular pairs. -/
theorem localDepth_eq_sSup :
    localDepth R M = sSup {n : ℕ∞ | ∃ xs : List R, Sequence.IsWeaklyRegular M xs ∧
      (∀ x ∈ xs, x ∈ maximalIdeal R) ∧ (xs.length : ℕ∞) = n} := by
  unfold localDepth
  refine le_antisymm (iSup₂_le fun xs hx => le_sSup ⟨xs, hx.2, hx.1, rfl⟩) (sSup_le ?_)
  rintro _ ⟨xs, reg, mem, rfl⟩
  exact le_iSup₂_of_le xs ⟨mem, reg⟩ le_rfl

theorem localDepth_eq_top_of_subsingleton [Subsingleton M] : localDepth R M = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
  unfold localDepth
  refine le_iSup₂_of_le (List.replicate n (0 : R)) ⟨?_, ?_⟩ ?_
  · intro x hx
    exact (List.eq_of_mem_replicate hx).symm ▸ (zero_mem (maximalIdeal R))
  · constructor
    intro i hi
    have : Subsingleton
        (M ⧸ (Ideal.ofList ((List.replicate n (0 : R)).take i) • ⊤ : Submodule R M)) :=
      Function.Surjective.subsingleton (Submodule.mkQ_surjective _)
    intro a b _
    exact Subsingleton.elim a b
  · rw [List.length_replicate]

/-- On a finite module Stacks depth computes the weak-sequence invariant. -/
theorem localDepth_eq_depth [Module.Finite R M] :
    localDepth R M = depth R (maximalIdeal R) M := by
  rcases subsingleton_or_nontrivial M with h | h
  · exact (localDepth_eq_top_of_subsingleton R M).trans
      (depth_eq_top_of_subsingleton (M := M) (maximalIdeal R)).symm
  have proper : maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (maximalIdeal_le_jacobson _)).symm
  have same : {xs : List R | (∀ x ∈ xs, x ∈ maximalIdeal R) ∧ Sequence.IsWeaklyRegular M xs} =
      {xs : List R | (∀ x ∈ xs, x ∈ maximalIdeal R) ∧ Sequence.IsRegular M xs} := by
    ext xs
    exact ⟨fun p => ⟨p.1, Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal M p.1 p.2⟩,
      fun p => ⟨p.1, p.2.toIsWeaklyRegular⟩⟩
  rw [localDepth, same, depth, ite_eq_right proper]

/-- The depth at the closed point depends only on the local ring. -/
theorem localDepth_self_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    localDepth R R = localDepth S S :=
  (localDepth_eq_depth R R).trans
    ((depth_self_eq_of_ringEquiv e).trans (localDepth_eq_depth S S).symm)

end Module
