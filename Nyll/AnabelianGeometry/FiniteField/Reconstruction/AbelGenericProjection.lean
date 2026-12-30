/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenericFubini

/-! # Projecting a generic quantifier -/

public section

namespace AlgebraicCurve.Constructible.Family

open Filter

variable {K A B I J : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]
  {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K} {p : I × J → Prop}

theorem restrict_left (i : I) (h : Family (box x y) p) :
    Family y (fun j => p (i, j)) :=
  h.pullback y (evalLeft (x i)) (fun j => (i, j)) (fun j => pair_evalLeft (x i) (y j))

theorem restrict_right (j : J) (h : Family (box x y) p) :
    Family x (fun i => p (i, j)) :=
  h.pullback x (evalRight (y j)) (fun i => (i, j)) (fun i => pair_evalRight (x i) (y j))

variable [IsAlgClosed K] [Algebra.FiniteType K B] {m : Filter J}

theorem generic_right (hy : Generic y m) (hs : Function.Surjective y)
    (h : Family (box x y) p) :
    ∃ q : I → Prop, Family x q ∧ ∀ i, ∀ᶠ j in m, p (i, j) ↔ q i := by
  induction h with
  | zero a =>
    refine ⟨_, (zero (x := box x y) a).forall_right hs, ?_⟩
    intro i
    by_cases hh : ∀ j, box x y (i, j) a = 0
    · exact Eventually.of_forall fun j => iff_of_true (hh j) hh
    obtain ⟨j, hj⟩ := not_forall.mp hh
    exact (hy.row a i j hj).mono fun _ hk => iff_of_false hk hh
  | compl _ ih =>
    obtain ⟨q, hq, he⟩ := ih
    exact ⟨_, hq.compl, fun i => (he i).mono fun _ hj => hj.not⟩
  | inter _ _ ih ih' =>
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨q', hq', he'⟩ := ih'
    exact ⟨_, hq.inter hq', fun i =>
      ((he i).and (he' i)).mono fun _ hj => and_congr hj.1 hj.2⟩
  | union _ _ ih ih' =>
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨q', hq', he'⟩ := ih'
    exact ⟨_, hq.union hq', fun i =>
      ((he i).and (he' i)).mono fun _ hj => or_congr hj.1 hj.2⟩

theorem eventually_right [m.NeBot] (hy : Generic y m) (hs : Function.Surjective y)
    (h : Family (box x y) p) : Family x (fun i => ∀ᶠ j in m, p (i, j)) := by
  obtain ⟨q, hq, he⟩ := h.generic_right hy hs
  exact hq.congr fun i => ((eventually_congr (he i)).trans eventually_const).symm

end AlgebraicCurve.Constructible.Family
