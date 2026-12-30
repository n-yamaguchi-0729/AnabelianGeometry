/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.RankBound
public import Nyll.NeukirchUchida.Positive.Rank.UnitSup

/-! # A full-rank family determines the valuation from a unit test -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal

variable {L : Type*} [Field L] (l : Type*) [Field l] [Finite l] [Algebra l L]
    {V W : ValuationSubring L} {S : Subgroup Lˣ}
    {d n : ℕ} {x : Fin d → Lˣ}

private theorem units_eq_of_rank (hle : V.unitGroup ≤ S)
    (hu : ∀ e : Fin d → ℤ, (∏ i, x i ^ e i) ∈ S → ∀ i, e i = 0)
    (hd : Algebra.trdeg l L ≤ d) : V.unitGroup = S := by
  apply le_antisymm hle
  intro z hz
  by_contra hn
  suffices hi : ValueIndependent V (Fin.cons z x : Fin (d + 1) → Lˣ) by
    have := trivial_on_finite l V
    have ht : ((d + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg l L := by
      rw [← Cardinal.lift_le.{0}]
      simpa only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast] using
        (hi.algebraicIndependent l).lift_cardinalMk_le_trdeg
    exact (Nat.not_succ_le_self d) (Nat.cast_le.mp (ht.trans hd))
  intro e he
  rw [Fin.prod_univ_succ] at he
  simp only [Fin.cons_zero, Fin.cons_succ] at he
  have ht : ∀ i : Fin d, e i.succ = 0 :=
    hu _ ((S.mul_mem_cancel_left (S.zpow_mem hz (e 0))).mp (hle he))
  refine Fin.cases ?_ ht
  simp only [ht, zpow_zero, Finset.prod_const_one, mul_one, V.mem_unitGroup_iff,
    Units.val_zpow_eq_zpow_val, map_zpow₀] at he
  exact (zpow_eq_one_iff_right₀ zero_le (show V.valuation z ≠ 1 from hn)).mp he

/-- If independent values of full rank survive modulo the product
of two valuation unit groups, the two valuations coincide. -/
theorem valuation_eq_of_unit_sup (hn : 1 < n) (hd : Algebra.trdeg l L ≤ d)
    (h : ∀ e : Fin d → ℤ, (∏ i, x i ^ e i) ∈ V.unitGroup ⊔ W.unitGroup →
      ∀ i, (n : ℤ) ∣ e i) : V = W := by
  have hi := independent_mod_of_power_test (x := x) hn
    (S := V.unitGroup ⊔ W.unitGroup)
    (fun _ k ↦ unit_sup_of_pow (pow_ne_zero k (Nat.ne_zero_of_lt hn))) h
  exact ValuationSubring.unitGroup_injective
    ((units_eq_of_rank (V := V) l le_sup_left hi hd).trans
      (units_eq_of_rank (V := W) l le_sup_right hi hd).symm)

end Nyll.NeukirchUchida.Positive
