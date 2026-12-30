/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ValueComparison
public import Nyll.NeukirchUchida.Positive.Rank.DivisorEquivalence
public import Nyll.NeukirchUchida.Positive.Aperiodic

/-! # Point stabilizers detected by finite-level integral functions -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    {D : Type*} [Field D] [Algebra L D] [Algebra.IsAlgebraic L D]
    (i : D →+* A) (j : D →+* B)
    (hj : ∀ a, j (algebraMap L D a) = algebraMap L B a)
    (hb : ∀ a (g : Gal(A/K)), g (i (algebraMap L D a)) = i (algebraMap L D a))

local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}

include hj hb in
/-- At a finite level, an embedding taking the base into the
perfection and preserving integrality on the matched divisors
automatically carries point stabilizers by inclusion. -/
theorem stabilizers_of_divisor_integrality
    (hu : ∀ (u : Divs k K A) (x : D), j x ∈ (divisorialEquiv k l φ u).val → i x ∈ u.val)
    (x : D) (g : Gal(A/K)) (hx : φ g (j x) = j x) : g (i x) = i x := by
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hr (y : D) (hy : φ g (j y) = j y) : g (i y) / i y ∈ algebraicClosure k A := by
    apply mem_algebraicClosure_iff.mpr
    apply (algebraic_iff_divisors (K := K) k _).mpr
    intro U hU
    by_cases he : i y = 0
    · rw [he, div_zero]
      exact U.zero_mem
    let u : Divs k K A := ⟨U, hU⟩
    let v : Divs k K A := ⟨g⁻¹ • U, by rw [Horizontal.restrict_smul]; exact hU⟩
    let W := (divisorialEquiv k l φ u).val
    have hv (z : D) (hz : φ g (j z) ∈ W) : g (i z) ∈ U := by
      refine (ValuationSubring.mem_inv_pointwise_smul_iff (g := g) (x := i z) (S := U)).mp ?_
      apply hu v z
      rw [divisorialEquiv_smul k l φ u v g⁻¹ rfl, map_inv,
        ValuationSubring.mem_inv_pointwise_smul_iff]
      exact hz
    have hval := fixed_value_of_integral U W i j g (φ g) hj (fun a ↦ hb a g) (hu u) hv y hy
    apply (U.valuation_le_one_iff _).mp
    rw [map_div₀, hval, div_self (U.valuation.ne_zero_iff.mpr he)]
  have hf (y : D) (hy : φ g (j y) = j y) (ht : Transcendental k (i y)) : g (i y) = i y := by
    apply fixed_of_algebraic_ratios k g ht (hr y hy)
    have h' := hr (y + 1) (by rw [map_add, map_add, hy, map_one, map_one])
    rwa [map_add i, map_one] at h'
  by_cases h : IsAlgebraic k (i x)
  · obtain ⟨t, ht⟩ := Aperiodic.exists_of_infinite l L 2
    have ht' : Aperiodic 2 (i (algebraMap L D t)) := by
      intro m n hmn
      apply ht
      apply (algebraMap L D).injective
      apply i.injective
      rw [map_pow, map_pow, map_pow, map_pow]
      exact hmn
    have hs : Transcendental k (i (algebraMap L D t + x)) := by
      rw [map_add]
      intro ha
      apply ht'.transcendental k
      simpa only [add_sub_cancel_right] using ha.sub h
    have he := hf (algebraMap L D t + x) (by rw [map_add, map_add, hx, hj, AlgEquiv.commutes]) hs
    rw [map_add, map_add, hb] at he
    exact add_left_cancel he
  exact hf x hx h

end Nyll.NeukirchUchida.Positive
