/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.GroupTheory.IndexNormal

public import Nyll.NeukirchUchida.Rigid.Generators
public import Nyll.NeukirchUchida.Rigid.Commuting

/-!
# The rigid sum criterion from a conjugacy between powers

The action on nested square roots has exponent dividing four. Thus a power
conjugacy with exponent one modulo four suffices for the rigid sum criterion.
Independence can be checked solely by the absence of a single generator.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Nyll.NeukirchUchida.Cyclotomic IntermediateField

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ τ : Gal(A/K)}

private theorem sq_fix (σ : Gal(A/K)) {u : A} (he : σ (u ^ 2) = u ^ 2) :
    (σ ^ 2) u = u := by
  rw [map_pow] at he
  rw [sq, AlgEquiv.mul_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

/-- The relevant quadratic towers have exponent dividing four. -/
theorem commuteRadicals_power [Algebra.IsIntegral K A] (h : PowerCongruence σ τ 1 4) :
    CommuteRadicals σ τ := by
  intro w x hw
  have he : τ ((σ w ^ 2 - 1) ^ 2) = (σ w ^ 2 - 1) ^ 2 := by
    rw [← map_pow, ← map_one σ, ← map_sub, ← map_pow, hw, σ.commutes, τ.commutes]
  have h₄ : (τ ^ 4) (σ w) = σ w := by
    have h₂ := sq_fix τ he
    rw [map_sub, map_one, sub_left_inj] at h₂
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact sq_fix _ h₂
  obtain ⟨i, hi, e⟩ := h.exists_apply (σ w)
  change σ (τ (σ.symm (σ w))) = (τ ^ i) (σ w) at e
  rw [σ.symm_apply_apply] at e
  cases i with
  | zero => exact False.elim (by revert hi; decide)
  | succ i =>
    have hd : 4 ∣ i := hi.symm.dvd'
    have hdiv : MulAction.period τ (σ w) ∣ 4 := MulAction.pow_smul_eq_iff_period_dvd.mp h₄
    have he' : (τ ^ i) (σ w) = σ w := by
      change τ ^ i • σ w = σ w
      exact MulAction.pow_smul_eq_iff_period_dvd.mpr (hdiv.trans hd)
    rw [pow_succ', AlgEquiv.mul_apply, he'] at e
    exact e

private theorem Generate.fix [IsGalois K A] (h : Generate σ τ) {z : A}
    (hs : σ z = z) (ht : τ z = z) : ∃ x : K, algebraMap K A x = z := by
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) z).mpr (fun g ↦ ?_)
  let J : OpenSubgroup Gal(A/K) :=
    ⟨MulAction.stabilizer Gal(A/K) z, stabilizer_isOpen_of_isIntegral z⟩
  change g ∈ J.toSubgroup
  rw [h J hs ht]
  exact Subgroup.mem_top _

variable [CharZero K] [IsAlgClosure K A]

/-- An index-two subgroup separates the two characters. -/
theorem Generate.exists_sign (h : Generate σ τ) (hp : ∀ g : Gal(A/K), IsPElement 2 g)
    {U : OpenSubgroup Gal(A/K)} (hs : σ ∉ U) (ht : τ ∈ U) :
    ∃ x : K, squareCharacter σ x ≠ 0 ∧ squareCharacter τ x = 0 := by
  obtain ⟨J, hj, hi⟩ := exists_index_prime hp U.isClosed (show U.toSubgroup ≠ ⊤ from
    fun e ↦ hs (show σ ∈ U.toSubgroup by rw [e]; exact Subgroup.mem_top _))
  have hσ : σ ∉ J.toSubgroup := by
    intro hm
    rw [h J hm (hj ht), Subgroup.index_top] at hi
    exact (by decide : (1 : ℕ) ≠ 2) hi
  have hn : (fixedField J.toSubgroup).fixingSubgroup = J.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨J.toSubgroup, J.isClosed⟩
  rw [← hn, IntermediateField.mem_fixingSubgroup_iff] at hσ
  push Not at hσ
  obtain ⟨v, hv, hne⟩ := hσ
  let u := v - σ v
  have hu : σ u = -u := by
    have he := (mem_fixedField_iff _ _).mp hv _ (Subgroup.mul_self_mem_of_index_two hi σ)
    change σ (σ v) = v at he
    unfold u
    rw [map_sub, he, neg_sub]
  have hu' : τ u = u := by
    have hh := (Subgroup.normal_of_index_eq_two hi).conj_mem _ (hj ht) σ⁻¹
    rw [inv_inv] at hh
    have he := (mem_fixedField_iff _ _).mp hv _ hh
    change σ.symm (τ (σ v)) = v at he
    unfold u
    rw [map_sub, (mem_fixedField_iff _ _).mp hv _ (hj ht), σ.symm_apply_eq.mp he]
  obtain ⟨x, hx⟩ := h.fix (z := u ^ 2) (by rw [map_pow, hu, neg_sq]) (by rw [map_pow, hu'])
  refine ⟨x, ?_, (squareCharacter_zero_iff τ hx.symm).mpr hu'⟩
  intro he
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  exact units_ne_neg_self (Units.mk0 u (sub_ne_zero.mpr hne.symm))
    (Units.ext (((squareCharacter_zero_iff σ hx.symm).mp he).symm.trans hu))

end Nyll.NeukirchUchida.Rigid
