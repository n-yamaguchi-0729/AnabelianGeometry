/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Algebraically independent lifts of specified prime-field coordinates -/

public section

noncomputable section

open scoped BigOperators
open Function

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

private def binaryTruncation (s : Set ℕ) [DecidablePred (· ∈ s)] (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, if k ∈ s then (p : ℤ) ^ k else 0

omit [Fact p.Prime] in
private theorem pow_dvd_binaryTruncation_sub (s : Set ℕ) [DecidablePred (· ∈ s)] (n : ℕ) :
    (p : ℤ) ^ n ∣ binaryTruncation p s (n + 1) - binaryTruncation p s n := by
  unfold binaryTruncation
  rw [Finset.sum_range_succ, add_sub_cancel_left]
  split_ifs
  · exact dvd_refl _
  · exact dvd_zero _

/-- Distinct binary sequences give distinct p-adic integers. -/
theorem uncountable : Uncountable ℤ_[p] := by
  classical
  let _ : Uncountable (Set ℕ) := uncountable_iff_forall_not_surjective.mpr (by
    intro g hg
    obtain ⟨n, hn⟩ := hg {n | n ∉ g n}
    have h : n ∈ g n ↔ n ∉ g n := by
      nth_rw 1 [hn]
      rfl
    exact (fun h' => (h.mp h') h') (h.mpr (fun h' => (h.mp h') h')))
  let hp : p.Prime := Fact.out
  let f (s : Set ℕ) := ofIntSeq (binaryTruncation p s)
    (isCauSeq_padicNorm_of_pow_dvd_sub _ p (pow_dvd_binaryTruncation_sub p s))
  refine (show Function.Injective f from ?_).uncountable
  intro s t hst
  ext n
  have hEq (n : ℕ) :
      (binaryTruncation p s n : ZMod (p ^ n)) = binaryTruncation p t n := by
    rw [← toZModPow_ofIntSeq_of_pow_dvd_sub _ p (pow_dvd_binaryTruncation_sub p s),
      ← toZModPow_ofIntSeq_of_pow_dvd_sub _ p (pow_dvd_binaryTruncation_sub p t)]
    exact congrArg (toZModPow (p := p) n) hst
  change (n ∈ s) ↔ (n ∈ t)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsum : binaryTruncation p s n = binaryTruncation p t n := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [if_congr (ih k (Finset.mem_range.mp hk)) rfl rfl]
    have h := hEq (n + 1)
    simp only [binaryTruncation, Finset.sum_range_succ, Int.cast_add] at h
    change ((binaryTruncation p s n : ZMod (p ^ (n + 1))) + _) =
      ((binaryTruncation p t n : ZMod (p ^ (n + 1))) + _) at h
    rw [hsum] at h
    have hpow : (((p : ℤ) ^ n : ℤ) : ZMod (p ^ (n + 1))) ≠ 0 := by
      intro hz
      have hd : (p : ℤ) ^ (n + 1) ∣ (p : ℤ) ^ n := by
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      have hn : p ^ (n + 1) ∣ p ^ n := by exact_mod_cast hd
      exact (Nat.not_succ_le_self n) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hn)
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t
    · exact iff_of_true hs ht
    · have hh := add_left_cancel h
      rw [ite_eq_left hs, ite_eq_right ht, Int.cast_zero] at hh
      exact (hpow hh).elim
    · have hh := add_left_cancel h
      rw [ite_eq_right hs, ite_eq_left ht, Int.cast_zero] at hh
      exact (hpow hh.symm).elim
    · exact iff_of_false hs ht

/-- Every specified residue class contains uncountably many p-adic integers. -/
theorem uncountable_residueFiber (a : ZMod p) : Uncountable {x : ℤ_[p] // toZMod x = a} := by
  let _ : Uncountable ℤ_[p] := uncountable p
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  let f (x : ℤ_[p]) : {x : ℤ_[p] // toZMod x = (n : ZMod p)} :=
    ⟨(p : ℤ_[p]) * x + (n : ℤ_[p]), by
      rw [map_add, map_mul, map_natCast, map_intCast,
        CharP.cast_eq_zero (ZMod p) p, zero_mul, zero_add]⟩
  refine (show Function.Injective f from ?_).uncountable
  intro x y h
  have h' : (p : ℤ_[p]) * x + (n : ℤ_[p]) = (p : ℤ_[p]) * y + (n : ℤ_[p]) :=
    congrArg Subtype.val h
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast ((Fact.out : p.Prime).ne_zero)
  exact mul_left_cancel₀ hp (add_right_cancel h')

/-- Choose a lift of each prescribed coordinate with no algebraic relations
over the rational numbers. -/
theorem exists_algebraicIndependent_lifts (n : ℕ) (a : Fin n → ZMod p) :
    ∃ x : Fin n → ℤ_[p], (∀ i, toZMod (x i) = a i) ∧
      AlgebraicIndependent ℚ (fun i => (x i : ℚ_[p])) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0,
      (algebraicIndependent_empty_type_iff).mpr (algebraMap ℚ ℚ_[p]).injective⟩
  | succ n ih =>
    obtain ⟨x, hx, hi⟩ := ih (fun i => a i.succ)
    let y (i : Fin n) : ℚ_[p] := x i
    let B := Algebra.adjoin ℚ (Set.range y)
    let _ : Countable B := by
      let e := hi.aevalEquiv
      let c (P : MvPolynomial (Fin n) ℚ) : (Fin n →₀ ℕ) →₀ ℚ := AddMonoidAlgebra.coeff P
      let _ : Countable (MvPolynomial (Fin n) ℚ) :=
        (show Function.Injective c from AddMonoidAlgebra.coeff_injective).countable
      exact e.surjective.countable
    let _ : Countable {w : ℚ_[p] // IsAlgebraic B w} := Algebraic.countable B ℚ_[p]
    have ht : ∃ t : {z : ℤ_[p] // toZMod z = a 0}, Transcendental B (t.val : ℚ_[p]) := by
      by_contra! hh
      let _ : Uncountable {z : ℤ_[p] // toZMod z = a 0} := uncountable_residueFiber p (a 0)
      let f (z : {z : ℤ_[p] // toZMod z = a 0}) :
          {w : ℚ_[p] // IsAlgebraic B w} :=
        ⟨z.val, by simpa only [Transcendental, not_not] using hh z⟩
      exact not_injective_uncountable_countable f
        (fun _ _ e => Subtype.ext (Subtype.ext
          (congrArg (fun a : {w : ℚ_[p] // IsAlgebraic B w} => a.val) e)))
    obtain ⟨t, ht⟩ := ht
    let e := finSuccEquiv' (0 : Fin (n + 1))
    refine ⟨fun i => (e i).elim t.val x, ?_, ?_⟩
    · intro i
      obtain ⟨j, rfl⟩ := e.symm.surjective i
      change toZMod ((e (e.symm j)).elim t.val x) = a (e.symm j)
      rw [e.apply_symm_apply]
      cases j with
      | none =>
        rw [finSuccEquiv'_symm_none]
        exact t.property
      | some j =>
        rw [finSuccEquiv'_symm_some, Fin.succAbove_zero]
        exact hx j
    · have he := ((hi.option_iff_transcendental (t.val : ℚ_[p])).mpr ht).comp e e.injective
      convert he using 1
      funext i
      change (((e i).elim t.val x : ℤ_[p]) : ℚ_[p]) = (e i).elim (t.val : ℚ_[p]) y
      cases e i <;> rfl

end PadicInt
