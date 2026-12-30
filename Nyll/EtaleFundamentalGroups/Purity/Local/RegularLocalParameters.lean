/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.RegularLocal.RegularLocalDomain
public import Nyll.EtaleFundamentalGroups.Purity.Local.RegularLocalGeneral
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.Module.SpanRank
import StacksFrontier.RingTheory.RegularLocalRing.Basic

/-!
# Existence of regular systems of parameters

A minimal generating list of the maximal ideal of a regular local ring is
a regular sequence by Stacks Tag 00NQ. Its length is the Krull dimension.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing RingTheory.Sequence

universe u

/-- A regular local ring of dimension `n` has a regular system of exactly `n` parameters. -/
theorem exists_regularSystem_of_ringKrullDim_eq :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
      ringKrullDim R = (n : WithBot ℕ∞) →
      ∃ ps : List R, IsRegular R ps ∧
        Ideal.ofList ps = maximalIdeal R ∧ ps.length = n := by
  intro n R _ _ hdim
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  have hgen : Ideal.ofList s.toList = maximalIdeal R := by
    rw [Ideal.ofList, show {x | x ∈ s.toList} = (s : Set R) from
      Set.ext fun _ => Finset.mem_toList]
    exact hspan
  have hlen : s.toList.length = (maximalIdeal R).spanFinrank :=
    (Finset.length_toList s).trans hcard
  have hfinrank : (maximalIdeal R).spanFinrank = n := by
    have h := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hdim
    exact_mod_cast h
  have hreg :=
    ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      R).1 s.toList hgen hlen).1
  exact ⟨s.toList, hreg, hgen, hlen.trans hfinrank⟩

/-- In dimension two the minimal regular system is a pair. -/
theorem exists_regular_pair_of_ringKrullDim_eq_two
    {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = ((2 : ℕ∞) : WithBot ℕ∞)) :
    ∃ x y : R, IsRegular R [x, y] ∧ Ideal.ofList [x, y] = maximalIdeal R := by
  obtain ⟨ps, hreg, hgen, hlen⟩ := exists_regularSystem_of_ringKrullDim_eq 2 R hdim
  rcases ps with _ | ⟨x, ps⟩
  · simp only [List.length_nil] at hlen
    omega
  rcases ps with _ | ⟨y, ps⟩
  · simp only [List.length_cons, List.length_nil] at hlen
    omega
  rcases ps with _ | ⟨z, ps⟩
  · exact ⟨x, y, hreg, hgen⟩
  · simp only [List.length_cons] at hlen
    omega

/-- The regular-local-ring predicate supplies an actual generating regular sequence. -/
theorem exists_regularSystem_of_isRegularLocalRing
    (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    ∃ ps : List R, IsRegular R ps ∧ Ideal.ofList ps = maximalIdeal R := by
  obtain ⟨ps, hreg, hgen, _⟩ := exists_regularSystem_of_ringKrullDim_eq
    (maximalIdeal R).spanFinrank R
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  exact ⟨ps, hreg, hgen⟩

end EtaleFundamentalGroups
