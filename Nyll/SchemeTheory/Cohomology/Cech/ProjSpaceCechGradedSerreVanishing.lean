/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModule
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleHEquivFD
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleHEquivPi
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModulePresentationKerIsFG
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedPresentationShift
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModulePresentationFiniteH
public import Nyll.SchemeTheory.Cohomology.Cech.ProjSpaceCechTwistFiniteCohomology
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.Linarith

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Serre vanishing for finitely generated graded modules

For the actual projective Čech complex of a finitely generated graded
module over a Noetherian ring, all positive cohomology groups vanish
after a sufficiently large degree shift. A fixed finite presentation
gives a bound for the free source. Descending induction on cohomological
degree, using finite generation of the actual presentation kernel,
constructs a bound for each positive degree. A common finite upper bound gives one
bound valid in every positive degree.

The existence of the bound is proved here. It is not supplied as a
regularity or vanishing hypothesis. The theorem concerns the graded
module Čech model; applying it to arbitrary coherent formal sheaves also
requires their geometric presentation and compatibility constructions.
-/

@[expose] public section

noncomputable section

namespace ProjSpaceCech.GradedModule

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The finitely many generator degrees in one presentation give a
uniform vanishing bound for all positive cohomology of its free source. -/
theorem Presentation.exists_twist_bound_subsingleton_H_F
    {D : GradedModule R n} (σ : Presentation D) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e → ∀ i : ℕ,
      Subsingleton (H (σ.shift e).F (i + 1)) := by
  let b : ℤ := ∑ k : σ.J, |σ.d₀ k|
  refine ⟨b, ?_⟩
  intro e he i
  have hdegree : ∀ k : σ.J, 0 ≤ e + σ.d₀ k := by
    intro k
    have hbound : |σ.d₀ k| ≤ b :=
      Finset.single_le_sum (fun j _ => abs_nonneg (σ.d₀ j)) (Finset.mem_univ k)
    have hneg : -σ.d₀ k ≤ |σ.d₀ k| := neg_le_abs (σ.d₀ k)
    linarith
  have hcomponent : ∀ k : σ.J, Subsingleton (H (FD R n (e + σ.d₀ k)) (i + 1)) := by
    intro k
    obtain ⟨E⟩ := nonempty_HEquiv_FD R n (e + σ.d₀ k) (i + 1)
    have htwist : Subsingleton (Twist.H R n (e + σ.d₀ k) (i + 1)) :=
      Twist.subsingleton_cohomology_succ_of_nonneg R n (e + σ.d₀ k) (hdegree k) i
    exact ⟨fun x y => E.symm.injective (htwist.elim (E.symm x) (E.symm y))⟩
  obtain ⟨E⟩ := nonempty_HEquiv_pi (fun k : σ.J => FD R n (e + σ.d₀ k)) (i + 1)
  refine ⟨fun x y => E.injective ?_⟩
  funext k
  exact (hcomponent k).elim (E x k) (E y k)

/-- Descending through the actual presentation kernels gives a twist
bound in any prescribed positive cohomological degree. -/
theorem exists_twist_bound_subsingleton_H_succ [IsNoetherianRing R]
    (D : GradedModule R n) (hD : IsFG D) (i : ℕ) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e → Subsingleton (H (D.shift e) (i + 1)) := by
  suffices h : ∀ j : ℕ, ∀ E : GradedModule R n, IsFG E →
      ∃ b : ℤ, ∀ e : ℤ, b ≤ e → Subsingleton (H (E.shift e) (j + 1)) from h i D hD
  intro j
  induction j using Nat.strong_decreasing_induction with
  | base =>
      refine ⟨n, ?_⟩
      intro j hj E _hE
      refine ⟨0, ?_⟩
      intro e _he
      exact subsingleton_cohomology_of_lt (E.shift e)
        (Nat.lt_trans hj (Nat.lt_succ_self j))
  | step j ih =>
      intro E hE
      obtain ⟨σ⟩ := hE
      obtain ⟨bK, hK⟩ := ih (j + 1) (Nat.lt_succ_self j) σ.ker
        (Presentation.ker_isFG σ)
      obtain ⟨bF, hF⟩ := Presentation.exists_twist_bound_subsingleton_H_F σ
      refine ⟨max bF bK, ?_⟩
      intro e he
      have hfree : Subsingleton (H (σ.shift e).F (j + 1)) :=
        hF e ((le_max_left bF bK).trans he) j
      have hkernel : Subsingleton (H (σ.shift e).ker (j + 1 + 1)) := by
        rw [Presentation.shift_ker]
        exact hK e ((le_max_right bF bK).trans he)
      exact Presentation.subsingleton_H_succ_of_subsingleton (σ.shift e) j hfree hkernel

/-- Intersect the eventual vanishing statements for degrees one through n.
All higher terms vanish for every twist. -/
theorem subsingleton_cohomology_shift_of_isFG [IsNoetherianRing R]
    (M : GradedModule R n) (hM : IsFG M) :
    ∃ d₀ : ℤ, ∀ d, d₀ ≤ d → ∀ i, 1 ≤ i → Subsingleton (H (M.shift d) i) := by
  have low : Filter.Eventually
      (fun d => ∀ j : Fin n, Subsingleton (H (M.shift d) (j.val + 1))) Filter.atTop :=
    Filter.eventually_all.mpr fun j => Filter.eventually_atTop.mpr
      (exists_twist_bound_subsingleton_H_succ M hM j.val)
  apply Filter.eventually_atTop.mp
  refine low.mono fun d hd i hi => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  by_cases hk : k < n
  · exact hd ⟨k, hk⟩
  · exact subsingleton_cohomology_of_lt (M.shift d) (Nat.lt_succ_of_le (Nat.le_of_not_lt hk))

theorem exists_twist_bound_subsingleton_cohomology_succ [IsNoetherianRing R]
    (D : GradedModule R n) (hD : IsFG D) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e → ∀ i : ℕ,
      Subsingleton (H (D.shift e) (i + 1)) := by
  obtain ⟨b, hb⟩ := subsingleton_cohomology_shift_of_isFG D hD
  exact ⟨b, fun e he i => hb e he (i + 1) (Nat.succ_le_succ (Nat.zero_le i))⟩

end ProjSpaceCech.GradedModule
