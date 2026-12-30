/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.ProP
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Nyll.NeukirchUchida.Rigid.RankOne

/-!
# Pro-2 elements acting on a field

A nonidentity pro-2 Galois element has a power that negates a nonzero
element of the field. An orbit product yields invariant valuation parameters.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ : Gal(A/K)}
    {U : ValuationSubring A}

/-- An element preserving the valuation ring preserves its nonunits. -/
theorem maps_nonunits (h : σ ∈ U.decompositionSubgroup K) {x : A}
    (hx : x ∈ U.nonunits) : σ x ∈ U.nonunits := by
  rw [U.mem_nonunits_iff_or] at hx ⊢
  rcases hx with e | hi
  · exact Or.inl (by rw [e, map_zero])
  refine Or.inr fun he ↦ hi ?_
  rw [← map_inv₀] at he
  apply (ValuationSubring.smul_mem_pointwise_smul_iff (g := σ)).mp
  rw [MulAction.mem_stabilizer_iff.mp h]
  exact he

variable [Algebra.IsIntegral K A]

private theorem period_two (hp : IsPElement 2 σ) (x : A) :
    ∃ n : ℕ, (σ ^ (2 ^ n)) x = x :=
  hp ⟨MulAction.stabilizer Gal(A/K) x, stabilizer_isOpen_of_isIntegral x⟩

/-- Some power negates a nonzero field element. -/
theorem exists_negated (hp : IsPElement 2 σ) (hne : σ ≠ 1) :
    ∃ (n : ℕ) (x : A), x ≠ 0 ∧ (σ ^ (2 ^ n)) x = -x := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.mp (show (⇑σ : A → A) ≠ id from
    fun he ↦ hne (AlgEquiv.ext (congrFun he)))
  have h := period_two hp z
  have hm := Nat.find_spec h
  have hn : Nat.find h ≠ 0 := by
    intro e
    rw [e, pow_zero, pow_one] at hm
    exact hz hm
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hn' : (σ ^ (2 ^ n)) z ≠ z := Nat.find_min h (by rw [he]; exact Nat.lt_succ_self _)
  rw [he, pow_succ, pow_mul, sq, AlgEquiv.mul_apply] at hm
  exact ⟨n, z - (σ ^ (2 ^ n)) z, sub_ne_zero.mpr hn'.symm,
    by rw [map_sub, hm, neg_sub]⟩

/-- Multiplying over a finite orbit preserves smallness at all stable valuations. -/
theorem exists_fixed_parameter (hp : IsPElement 2 σ) {x : A} (hx : x ≠ 0) :
    ∃ t : A, t ≠ 0 ∧ σ t = t ∧ ∀ U : ValuationSubring A, σ ∈ U.decompositionSubgroup K →
      (x ∈ U.nonunits → t ∈ U.nonunits) ∧ (x⁻¹ ∈ U.nonunits → t⁻¹ ∈ U.nonunits) := by
  obtain ⟨n, he⟩ := period_two hp x
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show (2 : ℕ) ^ n ≠ 0 from
    pow_ne_zero _ two_ne_zero)
  rw [hm] at he
  let u (i : ℕ) := (σ ^ i) x
  let t := ∏ i ∈ Finset.range (m + 1), u i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (map_ne_zero _).mpr hx
  have ht' : σ t = t := by
    unfold t
    have hu (i : ℕ) : σ (u i) = u (i + 1) := by simp only [u, pow_succ', AlgEquiv.mul_apply]
    have e := Finset.prod_range_succ' u (m + 1)
    rw [Finset.prod_range_succ u (m + 1), show u (m + 1) = x from he,
      show u 0 = x by simp only [AlgEquiv.coe_pow, Function.iterate_zero, id_eq, u]] at e
    rw [map_prod]
    simp_rw [hu]
    exact mul_right_cancel₀ hx e.symm
  refine ⟨t, ht, ht', fun U hU ↦ ?_⟩
  have hsmall {y : A} (hy : y ∈ U.nonunits) :
      (∏ i ∈ Finset.range (m + 1), (σ ^ i) y) ∈ U.nonunits := by
    rw [Finset.prod_range_succ', pow_zero, AlgEquiv.one_apply, mul_comm]
    apply U.mul_mem_nonunits hy
    exact prod_mem fun i _ ↦ U.nonunits_subset (maps_nonunits
      ((U.decompositionSubgroup K).pow_mem hU _) hy)
  refine ⟨fun hx ↦ hsmall hx, fun hi ↦ ?_⟩
  simpa only [map_inv₀, Finset.prod_inv_distrib] using hsmall hi

end Nyll.NeukirchUchida.Rigid
