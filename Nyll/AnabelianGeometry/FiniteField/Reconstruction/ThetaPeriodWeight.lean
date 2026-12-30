/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-! # Prime-to-characteristic orbits in a weighted finite set -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] {p : ℕ}

private theorem orbit_weight (g : G) (w : X → ℤ) (hw : ∀ y, w (g • y) = w y)
    (x : X) (hx : 0 < period g x) (s : Finset X) (hs : ∀ y ∈ s, g • y ∈ s)
    (h : x ∈ s) :
    ∃ t : Finset X, t ⊆ s ∧ x ∈ t ∧ (∀ y, g • y ∈ t → y ∈ t) ∧
      ∑ y ∈ t, w y = (period g x : ℤ) * w x := by
  classical
  let u (n : ℕ) := g ^ n • x
  let t := (Finset.range (period g x)).image u
  have ho (n) : u n ∈ t := by
    refine Finset.mem_image.mpr ⟨n % period g x, Finset.mem_range.mpr (Nat.mod_lt _ hx), ?_⟩
    exact pow_mod_period_smul n
  have hu (n) : u n ∈ s ∧ w (u n) = w x := by
    induction n with
    | zero => simpa only [u, pow_zero, one_smul] using And.intro h (rfl : w x = w x)
    | succ n ih =>
      rw [show u (n + 1) = g • u n by simp only [u, pow_succ', mul_smul]]
      exact ⟨hs _ ih.1, (hw _).trans ih.2⟩
  refine ⟨t, ?_, by simpa only [u, pow_zero, one_smul] using ho 0, ?_, ?_⟩
  · intro y hy
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hy
    exact (hu n).1
  · intro y hy
    obtain ⟨n, -, he⟩ := Finset.mem_image.mp hy
    have he' : u (n + period g x - 1) = y := by
      apply MulAction.injective g
      change g • (g ^ (n + period g x - 1) • x) = _
      rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel (by omega), pow_add_period_smul]
      exact he
    exact he' ▸ ho (n + period g x - 1)
  · have hi : Set.InjOn u (↑(Finset.range (period g x)) : Set ℕ) := by
      intro i hi j hj he
      apply Function.iterate_injOn_Iio_minimalPeriod (f := (g • ·)) (x := x)
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      change (g • ·)^[i] x = (g • ·)^[j] x
      rw [smul_iterate_apply, smul_iterate_apply]
      exact he
    rw [show t = (Finset.range (period g x)).image u from rfl, Finset.sum_image hi]
    exact (Finset.sum_congr rfl (fun i _ => (hu i).2)).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

/-- If the total weight is prime to p, at least one orbit has length
prime to p, without any assumption on the individual multiplicities. -/
theorem exists_coprime_period_of_weight (hp : p.Prime) (g : G)
    (hperiod : ∀ x : X, 0 < period g x) (w : X → ℤ) (hw : ∀ y, w (g • y) = w y)
    (s : Finset X) (hs : ∀ y ∈ s, g • y ∈ s) (hd : ¬ (p : ℤ) ∣ ∑ y ∈ s, w y) :
    ∃ x ∈ s, p.Coprime (period g x) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (show s ≠ ∅ from by
      intro h
      rw [h, Finset.sum_empty] at hd
      exact hd (dvd_zero _))
    by_cases he : p ∣ period g x
    · obtain ⟨t, ht, hxt, hpre, hsum⟩ := orbit_weight g w hw x (hperiod x) s hs hx
      have ht' : (p : ℤ) ∣ ∑ y ∈ t, w y := by
        rw [hsum]
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr he) _
      have hsd : ∀ y ∈ s \ t, g • y ∈ s \ t := by
        intro y hy
        obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hy
        exact Finset.mem_sdiff.mpr ⟨hs _ h₁, fun h => h₂ (hpre _ h)⟩
      have hne : ¬ (p : ℤ) ∣ ∑ y ∈ s \ t, w y := by
        intro h
        rw [← Finset.sum_sdiff ht] at hd
        exact hd (dvd_add h ht')
      obtain ⟨y, hy, hy'⟩ := ih _ (Finset.sdiff_ssubset ht ⟨x, hxt⟩) hsd hne
      exact ⟨y, (Finset.mem_sdiff.mp hy).1, hy'⟩
    · exact ⟨x, hx, hp.coprime_iff_not_dvd.mpr he⟩

end AlgebraicCurve.Divisor.ThetaCycle
