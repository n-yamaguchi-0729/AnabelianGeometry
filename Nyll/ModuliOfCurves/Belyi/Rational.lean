/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.CriticalValues
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Reducing a rational branch locus

Given three rational numbers a < b < c, choose positive multiplicities
at a and c so that the only other possible critical point is b. The
polynomial identifies a and c, strictly reducing the number of values.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

private theorem multiplicities {a b c : ℚ} (ha : a < b) (hc : b < c) :
    ∃ m n : ℕ, (m + 1 : ℚ) * (b - c) + (n + 1 : ℚ) * (b - a) = 0 := by
  let r := (b - a) / (c - a)
  have hd := sub_pos.mpr (ha.trans hc)
  have hpos : 0 < r := div_pos (sub_pos.mpr ha) hd
  have hlt : r < 1 := (div_lt_one₀ hd).mpr (sub_lt_sub_right hc a)
  have hn := Rat.num_pos.mpr hpos
  have hm := Rat.num_lt_denom_iff.mpr hlt
  obtain ⟨m, h₁⟩ : ∃ m : ℕ, r.num = (m : ℤ) + 1 := ⟨r.num.toNat - 1, by omega⟩
  obtain ⟨n, h₂⟩ : ∃ n : ℕ, r.den = m + 1 + (n + 1) :=
    ⟨r.den - r.num.toNat - 1, by omega⟩
  have h : ((m : ℚ) + 1) / (m + 1 + (n + 1) : ℚ) = (b - a) / (c - a) := by
    have h := r.num_div_den
    rw [h₁, h₂] at h
    push_cast at h
    exact h
  have he := (div_eq_div_iff (by positivity) hd.ne').mp h
  refine ⟨m, n, ?_⟩
  linarith only [he]

private def foldAt (a c : ℚ) (m n : ℕ) : ℚ[X] :=
  (X - C a) ^ (m + 1) * (X - C c) ^ (n + 1)

private theorem foldAt_degree (a c : ℚ) (m n : ℕ) :
    (foldAt a c m n).natDegree ≠ 0 := by
  unfold foldAt
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
    (pow_ne_zero _ (X_sub_C_ne_zero _)), natDegree_pow, natDegree_pow,
    natDegree_X_sub_C, natDegree_X_sub_C]
  omega

private theorem foldAt_derivative (a c : ℚ) (m n : ℕ) :
    (foldAt a c m n).derivative =
      (X - C a) ^ m * (X - C c) ^ n *
        (C (m + 1 : ℚ) * (X - C c) + C (n + 1 : ℚ) * (X - C a)) := by
  unfold foldAt
  rw [derivative_mul, derivative_pow_succ, derivative_pow_succ, derivative_sub,
    derivative_sub, derivative_X, derivative_C, derivative_C, pow_succ, pow_succ]
  ring

variable {K : Type*} [Field K] [CharZero K]

private theorem foldAt_critical {a b c : ℚ} {m n : ℕ}
    (h : (m + 1 : ℚ) * (b - c) + (n + 1 : ℚ) * (b - a) = 0)
    {x : K} (hx : aeval x (foldAt a c m n).derivative = 0) :
    x = algebraMap ℚ K a ∨ x = algebraMap ℚ K b ∨ x = algebraMap ℚ K c := by
  let i := algebraMap ℚ K
  rw [foldAt_derivative] at hx
  simp only [map_mul, map_pow, map_add, map_sub, aeval_X, aeval_C, mul_eq_zero] at hx
  rcases hx with (ha | hc) | hz
  · exact .inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ha))
  · exact .inr (.inr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hc)))
  right
  left
  have he := congrArg i h
  rw [map_add, map_mul, map_mul, map_sub, map_sub, map_zero] at he
  have hn : i (m + 1 : ℚ) + i (n + 1 : ℚ) ≠ 0 := by
    rw [← map_add, _root_.map_ne_zero]
    positivity
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp ?_).resolve_left hn
  rw [← map_add, ← map_add] at hz
  linear_combination hz - he

private theorem smaller_image {s : Finset ℚ} (h : 2 < s.card) :
    ∃ p : ℚ[X], p.natDegree ≠ 0 ∧ (s.image fun x => p.eval x).card < s.card ∧
      ∀ x : K, aeval x p.derivative = 0 → x ∈ algebraMap ℚ K '' (s : Set ℚ) := by
  have hs := Finset.card_pos.mp (lt_trans (by decide : 0 < 2) h)
  let a := s.min' hs
  let c := s.max' hs
  have ha : a ∈ s := s.min'_mem hs
  have hc : c ∈ s := s.max'_mem hs
  obtain ⟨b, hb, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.card_le_two (a := a) (b := c)).trans_lt h)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  have hab : a < b := lt_of_le_of_ne (s.min'_le b hb) (Ne.symm hn.1)
  have hbc : b < c := lt_of_le_of_ne (s.le_max' b hb) hn.2
  obtain ⟨m, n, he⟩ := multiplicities hab hbc
  refine ⟨foldAt a c m n, foldAt_degree a c m n, ?_, fun x hx => ?_⟩
  · refine lt_of_le_of_ne Finset.card_image_le ?_
    intro hcard
    apply (hab.trans hbc).ne
    apply Finset.card_image_iff.mp hcard ha hc
    simp only [foldAt, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero]
  · rcases foldAt_critical he hx with rfl | rfl | rfl
    · exact ⟨a, ha, rfl⟩
    · exact ⟨b, hb, rfl⟩
    · exact ⟨c, hc, rfl⟩

private theorem enclosing_pair {s : Finset ℚ} (h : s.card ≤ 2) :
    ∃ a b : ℚ, a ≠ b ∧ ∀ x ∈ s, x = a ∨ x = b := by
  rcases h.eq_or_lt with h | h
  · obtain ⟨a, b, hn, rfl⟩ := Finset.card_eq_two.mp h
    exact ⟨a, b, hn, fun x hx => Finset.mem_insert.mp hx |>.imp_right Finset.mem_singleton.mp⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, 1, zero_ne_one, fun x hx => (Finset.notMem_empty x hx).elim⟩
  exact ⟨a, a + 1, (lt_add_one a).ne, fun _ hx =>
    .inl (Finset.card_le_one_iff.mp (Nat.le_of_lt_succ h) hx ha)⟩

/-- Reduce a finite set of rational points to zero and one, with the critical
values controlled over the entire extension field. -/
theorem reduceRational (K : Type*) [Field K] [CharZero K] (s : Finset ℚ) :
    ∃ p : ℚ[X], MapsWithCriticalValues (p.map (algebraMap ℚ K))
      (algebraMap ℚ K '' (s : Set ℚ)) {0, 1} := by
  by_cases h : s.card ≤ 2
  · obtain ⟨a, b, hn, hmem⟩ := enclosing_pair h
    have hb : (b - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hn.symm)
    refine ⟨C (b - a)⁻¹ * (X - C a), ?_, ?_⟩
    · rw [natDegree_map, natDegree_mul (C_ne_zero.mpr hb) (X_sub_C_ne_zero _),
        natDegree_C, natDegree_X_sub_C]
      exact one_ne_zero
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩ | hx
    · rw [eval_map, eval₂_at_apply, eval_mul, eval_sub, eval_C, eval_X, eval_C]
      rcases hmem x hx with rfl | rfl
      · left
        rw [sub_self, mul_zero, map_zero]
      · right
        rw [inv_mul_cancel₀ (sub_ne_zero.mpr hn.symm), map_one]
        rfl
    · rw [derivative_map, derivative_mul, derivative_C, derivative_sub, derivative_X,
        derivative_C, zero_mul, sub_zero, mul_one, zero_add, map_C, eval_C, map_eq_zero] at hx
      exact (hb hx).elim
  obtain ⟨p, hp, hlt, hd⟩ := smaller_image (K := K) (lt_of_not_ge h)
  obtain ⟨r, hr⟩ := reduceRational K (s.image fun x => p.eval x)
  refine ⟨r.comp p, ?_⟩
  rw [map_comp]
  refine hr.comp ⟨by rw [natDegree_map]; exact hp, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx.elim id (fun hz => hd x (by
    rwa [derivative_map, eval_map_algebraMap] at hz))
  exact ⟨p.eval y, Finset.mem_image_of_mem _ hy, by rw [eval_map, eval₂_at_apply]⟩
termination_by s.card

end Nyll.ModuliOfCurves.Belyi
