/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.AvoidFlags
public import Nyll.NeukirchUchida.Positive.Rank.StableLevels

/-! # Moving full-rank valuations away from specified poles -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal (ValueIndependent)
open IntermediateField

variable {F : Type*} [Field F] {V : ValuationSubring F} {d e : ℕ}

private theorem first_values (h : e ≤ d) {y : Fin d → Fˣ} (hy : ValueIndependent V y) :
    ∃ x : Fin e → Fˣ, ValueIndependent V x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨fun i ↦ y (Fin.castAdd r i), fun m hm i ↦ ?_⟩
  let n := Fin.append m (fun _ : Fin r ↦ (0 : ℤ))
  have ht : (∏ j, y j ^ n j) ∈ V.unitGroup := by
    rw [Fin.prod_univ_add]
    simpa only [n, Fin.append_left, Fin.append_right, zpow_zero, Finset.prod_const_one,
      mul_one] using hm
  simpa only [n, Fin.append_left] using hy n ht (Fin.castAdd r i)

variable (k : Type*) [Field k] [Finite k] [Algebra k F]

include k in
/-- A field carrying a valuation with `d` independent values
also admits such a valuation with any two prescribed elements
integral. Only a finitely generated subfield is used. -/
theorem integral_values {x : Fin d → Fˣ} (h : ValueIndependent V x) (z w : F) :
    ∃ R : ValuationSubring F, z ∈ R ∧ w ∈ R ∧ ∃ y : Fin d → Fˣ, ValueIndependent R y := by
  let s := insert z (insert w (Set.range (fun i ↦ (x i : F))))
  let C := adjoin k s
  have hs : s.Finite := ((Set.finite_range _).insert w).insert z
  have : Algebra.EssFiniteType k C := essFiniteType_iff.mpr (fg_adjoin_of_finite hs)
  let a : C := ⟨z, subset_adjoin _ _ (Or.inl rfl)⟩
  let b : C := ⟨w, subset_adjoin _ _ (Or.inr (Or.inl rfl))⟩
  let y (i : Fin d) : C :=
    ⟨x i, subset_adjoin _ _ (Or.inr (Or.inr (Set.mem_range_self i)))⟩
  have := trivial_on_finite k V
  have hi : AlgebraicIndependent k y :=
    AlgebraicIndependent.of_comp C.val (h.algebraicIndependent k)
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k C)
  have hdr : d ≤ r := by
    have hd : d ≤ Algebra.trdeg k C := by
      rw [← Cardinal.lift_le.{0}]
      simpa only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]
        using hi.lift_cardinalMk_le_trdeg
    exact Nat.cast_le.mp (hd.trans_eq hr)
  obtain ⟨T, ⟨t, ht⟩, hu⟩ := integral_flag hr ({a, b} : Set C) ((Set.finite_singleton b).insert a)
  obtain ⟨R, rfl⟩ := Horizontal.prolong (A := F) T
  obtain ⟨_, ht'⟩ := first_values hdr (ht.independent (by decide))
  exact ⟨R, hu (Or.inl rfl), hu (Or.inr rfl), _, independent_comap ht'⟩

end Nyll.NeukirchUchida.Positive
