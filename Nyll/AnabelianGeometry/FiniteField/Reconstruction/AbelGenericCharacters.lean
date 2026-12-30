/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Filter.Curry
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelConstructibleFamily

/-! # Generic values of constructible conditions -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter Polynomial

variable {K A I : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Every equation which fails somewhere fails eventually along this filter. -/
def Generic (x : I → A →ₐ[K] K) (l : Filter I) : Prop :=
  ∀ (a : A) (i : I), x i a ≠ 0 → ∀ᶠ j in l, x j a ≠ 0

/-- Standard character family for one affine coordinate. -/
noncomputable def line (K : Type*) [Field K] : K → K[X] →ₐ[K] K :=
  fun t => aeval t

theorem line_surjective (K : Type*) [Field K] : Function.Surjective (line K) := by
  intro z
  exact ⟨z X, Polynomial.algHom_ext (aeval_X _)⟩

theorem line_generic (K : Type*) [Field K] : Generic (line K) cofinite := by
  intro a i hi
  exact eventually_eval_ne_zero_cofinite (p := a) (fun ha => hi (by rw [ha, map_zero]))

variable {x : I → A →ₐ[K] K} {p : I → Prop} {l : Filter I}

/-- The same truth value works for every generic filter on these characters. -/
theorem Family.generic_value (h : Family x p) :
    ∃ b : Prop, ∀ l, Generic x l → ∀ᶠ i in l, p i ↔ b := by
  induction h with
  | zero a =>
    by_cases h : ∀ i, x i a = 0
    · exact ⟨True, fun _ _ => Eventually.of_forall fun i => iff_of_true (h i) trivial⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact ⟨False, fun _ hg => (hg a i hi).mono fun _ hj => iff_of_false hj id⟩
  | compl _ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨¬b, fun l hl => (hb l hl).mono fun _ hi => hi.not⟩
  | inter _ _ ih ih' =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := ih'
    exact ⟨b ∧ c, fun l hl =>
      ((hb l hl).and (hc l hl)).mono fun _ hi => and_congr hi.1 hi.2⟩
  | union _ _ ih ih' =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := ih'
    exact ⟨b ∨ c, fun l hl =>
      ((hb l hl).and (hc l hl)).mono fun _ hi => or_congr hi.1 hi.2⟩

theorem Family.dichotomy (h : Family x p) (hl : Generic x l) :
    (∀ᶠ i in l, p i) ∨ ∀ᶠ i in l, ¬p i := by
  obtain ⟨b, hb⟩ := h.generic_value
  by_cases ht : b
  · exact Or.inl ((hb l hl).mono fun _ hi => hi.mpr ht)
  · exact Or.inr ((hb l hl).mono fun _ hi hp => ht (hi.mp hp))

theorem Family.finite_or_cofinite (h : Family x p) (hl : Generic x cofinite) :
    {i | p i}.Finite ∨ ∀ᶠ i in cofinite, p i := by
  rcases h.dichotomy hl with h' | h'
  · exact Or.inr h'
  · change {i | ¬p i} ∈ cofinite at h'
    refine Or.inl ((mem_cofinite.mp h').subset ?_)
    exact fun _ hp hn => hn hp

end AlgebraicCurve.Constructible
