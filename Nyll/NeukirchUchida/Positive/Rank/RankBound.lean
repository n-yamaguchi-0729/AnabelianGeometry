/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FlagValues
public import Nyll.NeukirchUchida.Horizontal.IndependentValues
import Mathlib.FieldTheory.Finite.Basic

/-! # Value independence modulo any power bounds the transcendence degree -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal

variable {L : Type*} [Field L] {V : ValuationSubring L} {n d : ℕ} {x : Fin d → Lˣ}

/-- Repeated divisibility tests modulo a subgroup closed under roots
test integral independence in the quotient. -/
theorem independent_mod_of_power_test (hn : 1 < n) {S : Subgroup Lˣ}
    (hs : ∀ a : Lˣ, ∀ k : ℕ, a ^ n ^ k ∈ S → a ∈ S)
    (h : ∀ e : Fin d → ℤ, (∏ i, x i ^ e i) ∈ S → ∀ i, (n : ℤ) ∣ e i)
    (e : Fin d → ℤ) (he : (∏ i, x i ^ e i) ∈ S) : ∀ i, e i = 0 := by
  have hd (k : ℕ) : ∀ i, (n : ℤ) ^ k ∣ e i := by
    induction k with
    | zero => simp only [pow_zero, isUnit_one, IsUnit.dvd, implies_true]
    | succ k ih =>
      choose b hb using ih
      have hu : (∏ i, x i ^ b i) ^ n ^ k ∈ S := by
        rw [← Finset.prod_pow]
        simpa only [hb, ← zpow_natCast, ← zpow_mul, Nat.cast_pow,
          mul_comm ((n : ℤ) ^ k)] using he
      intro i
      rw [hb i, pow_succ]
      exact mul_dvd_mul_left _ (h b (hs _ _ hu) i)
  intro i
  by_contra hi
  apply (Nat.lt_pow_self (n := (e i).natAbs) hn).not_ge
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using
    Int.natAbs_le_of_dvd_ne_zero (hd (e i).natAbs i) hi

/-- Independence modulo `n` implies integral independence by dividing
a purported relation repeatedly by `n`. -/
theorem IndependentValuesMod.independent (h : IndependentValuesMod V n x) (hn : 1 < n) :
    ValueIndependent V x := by
  apply independent_mod_of_power_test (S := V.unitGroup) (x := x) hn
  · intro a k ha
    rwa [V.mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow,
      pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero k (Nat.ne_zero_of_lt hn))] at ha
  intro e he
  exact h e 1 (by rw [one_pow, mul_one]; exact he)

/-- A finite field in the ground field is trivially valued. -/
theorem trivial_on_finite (l : Type*) [Field l] [Finite l] [Algebra l L]
    (W : ValuationSubring L) : W.valuation.IsTrivialOn l := by
  let := Fintype.ofFinite l
  constructor
  intro a ha
  have hn : Fintype.card l - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  apply (pow_eq_one_iff_of_nonneg zero_le hn).mp
  rw [← map_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one _ ha, map_one, map_one]

/-- The dimension of independent values modulo powers is bounded by
the transcendence degree over any finite coefficient field. -/
theorem IndependentValuesMod.le_trdeg (l : Type*) [Field l] [Finite l] [Algebra l L]
    (h : IndependentValuesMod V n x) (hn : 1 < n) : d ≤ Algebra.trdeg l L := by
  have := trivial_on_finite l V
  rw [← Cardinal.lift_le.{0}]
  simpa only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast] using
    ((h.independent hn).algebraicIndependent l).lift_cardinalMk_le_trdeg

end Nyll.NeukirchUchida.Positive
