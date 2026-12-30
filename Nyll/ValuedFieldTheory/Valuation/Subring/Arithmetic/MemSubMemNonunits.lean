/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.GCongr.Core
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith.Frontend

import Mathlib.Data.Nat.Prime.Infinite
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-! # Approximation in a finite family of valuation subrings -/

@[expose] public section

namespace ValuationSubring

open IsLocalRing

private theorem exists_nonzero_geometric_sums {ι : Type*} [Finite ι]
    {κ : ι → Type*} [∀ i, Field (κ i)] (a : ∀ i, κ i) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ i, (∑ k ∈ Finset.range n, a i ^ k) ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let d (i : ι) := if a i = 1 then ringChar (κ i) else orderOf (a i)
  obtain ⟨n, hn, hp⟩ := Nat.exists_infinite_primes (max 2 (Finset.univ.sup d + 1))
  refine ⟨n, (le_max_left _ _).trans hn, fun i hs => ?_⟩
  have hi : d i < n := by
    have hsup : d i ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ i)
    exact (Nat.lt_succ_of_le hsup).trans_le ((le_max_right _ _).trans hn)
  have hdvd : d i ∣ n := by
    dsimp only [d]
    split_ifs with h
    · rw [h] at hs
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
      exact (ringChar.spec (κ i) n).mp hs
    · have hgeom := geom_sum_mul (a i) n
      rw [hs, zero_mul, eq_comm, sub_eq_zero] at hgeom
      exact orderOf_dvd_of_pow_eq_one hgeom
  have hne : d i ≠ 1 := by
    dsimp only [d]
    split_ifs with h
    · intro hchar
      have hcast := ringChar.Nat.cast_ringChar (R := κ i)
      rw [hchar, Nat.cast_one] at hcast
      exact one_ne_zero hcast
    · rwa [Ne, orderOf_eq_one_iff]
  exact (ne_of_lt hi) ((hp.dvd_iff_eq hne).mp hdvd).symm

/-- A single scalar clears the denominator of `z` at every valuation in the family,
is a unit wherever `z` already belongs to the ring, and has residue one wherever
`z` belongs to its maximal ideal. -/
private theorem simultaneous_scale {F ι : Type*} [Field F] [Finite ι]
    (W : ι → ValuationSubring F) (z : F) :
    ∃ (s : F) (hs : ∀ i, s ∈ W i), (∀ i, z * s ∈ W i) ∧
      (∀ i, z ∈ W i → (W i).valuation s = 1) ∧
      ∀ i, z ∈ (W i).nonunits → residue (W i) ⟨s, hs i⟩ = 1 := by
  classical
  let a (i : ι) : ResidueField (W i) := if h : z ∈ W i then residue (W i) ⟨z, h⟩ else 0
  obtain ⟨n, hn, hsum⟩ := exists_nonzero_geometric_sums a
  let g : F := ∑ k ∈ Finset.range n, z ^ k
  let q (i : ι) (hz : z ∈ W i) : W i := ∑ k ∈ Finset.range n, (⟨z, hz⟩ : W i) ^ k
  have hq (i : ι) (hz : z ∈ W i) : (q i hz : F) = g := by
    simp only [q, g, AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_pow]
  have hqres (i : ι) (hz : z ∈ W i) : residue (W i) (q i hz) =
      ∑ k ∈ Finset.range n, (residue (W i) ⟨z, hz⟩) ^ k := by
    simp only [q, map_sum, map_pow]
  have hunit (i : ι) (hz : z ∈ W i) : (W i).valuation g = 1 := by
    have hqne : residue (W i) (q i hz) ≠ 0 := by
      rw [hqres]
      simpa only [a, dite_eq_left hz] using hsum i
    rw [← hq i hz]
    exact ((W i).valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp hqne)
  have hbound (i : ι) : 1 ≤ (W i).valuation g ∧ (W i).valuation z ≤ (W i).valuation g := by
    by_cases hz : z ∈ W i
    · rw [hunit i hz]
      exact ⟨le_rfl, ((W i).valuation_le_one_iff z).mpr hz⟩
    · have hz' : 1 < (W i).valuation z :=
        lt_of_not_ge fun h => hz (((W i).valuation_le_one_iff z).mp h)
      have hg : (W i).valuation g = (W i).valuation (z ^ (n - 1)) := by
        change (W i).valuation (∑ k ∈ Finset.range n, z ^ k) = (W i).valuation (z ^ (n - 1))
        apply (W i).valuation.map_sum_eq_of_lt (j := n - 1)
        · exact Finset.mem_range.mpr (by omega)
        · intro k hk
          obtain ⟨hkn, hkne⟩ := Finset.mem_sdiff.mp hk
          rw [map_pow, map_pow]
          apply pow_lt_pow_right₀ hz'
          have hlt := Finset.mem_range.mp hkn
          have hne : k ≠ n - 1 := fun h => hkne (Finset.mem_singleton.mpr h)
          omega
      rw [hg, map_pow]
      refine ⟨one_le_pow₀ hz'.le, ?_⟩
      simpa only [pow_one] using
        pow_le_pow_right₀ hz'.le (show 1 ≤ n - 1 by omega)
  have hs (i : ι) : g⁻¹ ∈ W i := by
    rw [← (W i).valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (hbound i).1
  refine ⟨g⁻¹, hs, ?_, ?_, ?_⟩
  · intro i
    rw [← (W i).valuation_le_one_iff, map_mul, map_inv₀]
    calc (W i).valuation z * ((W i).valuation g)⁻¹
        ≤ (W i).valuation g * ((W i).valuation g)⁻¹ :=
          mul_le_mul_of_nonneg_right (hbound i).2 zero_le
      _ = 1 := mul_inv_cancel₀ (ne_zero_of_lt (zero_lt_one.trans_le (hbound i).1))
  · intro i hi
    rw [map_inv₀, hunit i hi, inv_one]
  · intro i hi
    have hz := (W i).nonunits_subset hi
    have ha : residue (W i) ⟨z, hz⟩ = 0 :=
      (residue_eq_zero_iff _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hi)
    have hqone : residue (W i) (q i hz) = 1 := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hqres, ha, hm, Finset.sum_range_succ', pow_zero]
      simp only [zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, zero_add]
    have hg : g ≠ 0 := by
      intro h
      have hv := (hbound i).1
      rw [h, map_zero] at hv
      exact (not_le_of_gt zero_lt_one) hv
    have hmul : q i hz * (⟨g⁻¹, hs i⟩ : W i) = 1 := by
      apply Subtype.ext
      change (q i hz : F) * g⁻¹ = 1
      rw [hq, mul_inv_cancel₀ hg]
    simpa only [map_mul, hqone, one_mul, map_one] using congrArg (residue (W i)) hmul

/-- Lift a residue in one coordinate while making all the other residues zero. -/
private theorem exists_lift {F ι : Type*} [Field F] [Finite ι]
    (W : ι → ValuationSubring F) (hinc : ∀ i l, i ≠ l → ¬ W i ≤ W l)
    (j : ι) {y : F} (hy : y ∈ W j) :
    ∃ (r : F) (hr : ∀ i, r ∈ W i), residue (W j) ⟨r, hr j⟩ = residue (W j) ⟨y, hy⟩ ∧
      ∀ i, i ≠ j → residue (W i) ⟨r, hr i⟩ = 0 := by
  classical
  let := Fintype.ofFinite ι
  have factor (i : ι) : ∃ (a : F) (ha : ∀ l, a ∈ W l), residue (W j) ⟨a, ha j⟩ = 1 ∧
      (i ≠ j → y * a ∈ (W i).nonunits) := by
    by_cases h : i = j
    · exact ⟨1, fun l => one_mem (W l), map_one (residue (W j)), fun hne => (hne h).elim⟩
    obtain ⟨a, haj, hai⟩ := not_le_iff_exists_mem_notMem.mp (hinc j i (Ne.symm h))
    obtain ⟨b, hbi, hbj⟩ := not_le_iff_exists_mem_notMem.mp (hinc i j h)
    have hbj' : 1 < (W j).valuation b :=
      lt_of_not_ge fun hv => hbj (((W j).valuation_le_one_iff b).mp hv)
    have hai' : 1 < (W i).valuation a :=
      lt_of_not_ge fun hv => hai (((W i).valuation_le_one_iff a).mp hv)
    have hb : b ≠ 0 := by
      rintro rfl
      exact hbj (zero_mem _)
    let z := a / b
    have hzj : z ∈ (W j).nonunits := by
      rw [(W j).mem_nonunits_iff]
      change (W j).valuation (a / b) < 1
      rw [map_div₀]
      exact (div_lt_one₀ (zero_lt_one.trans hbj')).mpr
        ((((W j).valuation_le_one_iff a).mpr haj).trans_lt hbj')
    have hzi : 1 < (W i).valuation z := by
      change 1 < (W i).valuation (a / b)
      rw [map_div₀]
      have hvb : (W i).valuation b ≠ 0 := (map_ne_zero _).mpr hb
      exact (one_lt_div₀ (lt_of_le_of_ne zero_le hvb.symm)).mpr
        ((((W i).valuation_le_one_iff b).mpr hbi).trans_lt hai')
    obtain ⟨s, hs, hzys, -, hsone⟩ := simultaneous_scale W (z * y)
    refine ⟨s, hs, hsone j ((W j).mul_mem_nonunits hzj hy), fun _ => ?_⟩
    rw [(W i).mem_nonunits_iff]
    apply lt_of_not_ge
    intro hv
    have hprod := ((W i).valuation_le_one_iff _).mpr (hzys i)
    rw [mul_assoc, map_mul] at hprod
    exact (not_le_of_gt (one_lt_mul_of_lt_of_le hzi hv)) hprod
  choose a ha hred hvanish using factor
  let r := y * ∏ i, a i
  have hzero (i : ι) (hi : i ≠ j) : r ∈ (W i).nonunits := by
    change y * (∏ l, a l) ∈ (W i).nonunits
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i), ← mul_assoc]
    exact (W i).mul_mem_nonunits (hvanish i hi) (prod_mem fun l _ => ha l i)
  have hr (i : ι) : r ∈ W i := by
    by_cases h : i = j
    · subst i
      exact (W j).mul_mem _ _ hy (prod_mem fun l _ => ha l j)
    · exact (W i).nonunits_subset (hzero i h)
  refine ⟨r, hr, ?_, fun i hi => ?_⟩
  · have heq : (⟨r, hr j⟩ : W j) = (⟨y, hy⟩ : W j) * ∏ i, (⟨a i, ha i j⟩ : W j) := by
      apply Subtype.ext
      simp only [r, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd]
    rw [heq, map_mul, map_prod]
    simp only [hred, Finset.prod_const_one, mul_one]
  · exact (residue_eq_zero_iff _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp (hzero i hi))

/-- A denominator can be cleared in the entire family by a factor that is a unit in each
valuation subring already containing the element. -/
theorem exists_mul_mem_forall {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (R : ι → ValuationSubring K) (x : K) :
    ∃ t : K, (∀ j, t ∈ R j) ∧ (∀ j, t * x ∈ R j) ∧
      (∀ j, x ∈ R j → (R j).valuation t = 1) := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨t, ht, htx, hunit, -⟩ := simultaneous_scale R x
  refine ⟨t, ht, ?_, hunit⟩
  intro j
  rw [mul_comm]
  exact htx j

/-- Any tuple of residues of a finite family of incomparable valuation subrings has a
simultaneous lift in their intersection. -/
theorem exists_forall_residue_eq {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (R : ι → ValuationSubring K) (hR : ∀ i j, R i ≤ R j → i = j)
    (a : ∀ i, ResidueField (R i)) :
    ∃ (z : K) (hz : ∀ i, z ∈ R i), ∀ i, residue (R i) ⟨z, hz i⟩ = a i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let T : Subring K := ⨅ i, (R i).toSubring
  let red (i : ι) : T →+* ResidueField (R i) :=
    (residue (R i)).comp (Subring.inclusion (iInf_le (fun j => (R j).toSubring) i))
  have hinc (i j : ι) (hne : i ≠ j) : ¬ R i ≤ R j := fun hle => hne (hR i j hle)
  have hlift (j : ι) : ∃ r : T, red j r = a j ∧ ∀ i, i ≠ j → red i r = 0 := by
    obtain ⟨y, hy⟩ := residue_surjective (a j)
    obtain ⟨r, hr, hrj, hri⟩ := exists_lift R hinc j y.property
    exact ⟨⟨r, Subring.mem_iInf.mpr hr⟩, hrj.trans hy, hri⟩
  choose r hr hvanish using hlift
  let z : T := ∑ j, r j
  have hz (i : ι) : (z : K) ∈ R i := Subring.mem_iInf.mp z.property i
  refine ⟨z, hz, fun i => ?_⟩
  change red i (∑ j, r j) = a i
  rw [map_sum, Finset.sum_eq_single i]
  · exact hr i
  · exact fun j _ hji => hvanish j i hji.symm
  · exact fun hi => (hi (Finset.mem_univ i)).elim

/-- Approximate an element in each member of a finite family of incomparable valuation
subrings modulo the corresponding maximal ideal. -/
theorem exists_forall_mem_and_sub_mem_nonunits
    {K : Type*} [Field K] {ι : Type*} [Finite ι] (R : ι → ValuationSubring K)
    (hR : ∀ i j, R i ≤ R j → i = j) (a : ι → K) (ha : ∀ i, a i ∈ R i) :
    ∃ z : K, ∀ i, z ∈ R i ∧ z - a i ∈ (R i).nonunits := by
  obtain ⟨z, hz, hres⟩ := exists_forall_residue_eq R hR (fun i => residue (R i) ⟨a i, ha i⟩)
  refine ⟨z, fun i => ⟨hz i, ?_⟩⟩
  let b : R i := ⟨z, hz i⟩ - ⟨a i, ha i⟩
  have hb : residue (R i) b = 0 := by
    change residue (R i) (⟨z, hz i⟩ - ⟨a i, ha i⟩) = 0
    rw [map_sub, hres i, sub_self]
  exact ValuationSubring.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff b).mp hb)

end ValuationSubring
