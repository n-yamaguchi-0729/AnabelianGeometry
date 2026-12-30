/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorPoles

/-! # Faithfulness of the action on prolonged divisors -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [Algebra.IsAlgebraic K A]

/-- Over an algebraic extension a decomposition element fixes all
values. Each nonzero value has a positive power in the base. -/
theorem decomposition_value {U : ValuationSubring A} (g : U.decompositionSubgroup K) (x : A) :
    U.valuation (g.val x) = U.valuation x := by
  have hl {a b : A} (h : U.valuation a ≤ U.valuation b) :
      U.valuation (g.val a) ≤ U.valuation (g.val b) := by
    obtain ⟨c, hc⟩ := (U.valuation_le_iff _ _).mp h
    refine (U.valuation_le_iff _ _).mpr ⟨g • c, ?_⟩
    change g.val (c : A) * g.val b = g.val a
    rw [← map_mul, hc]
  obtain ⟨n, a, hn, _, ha⟩ := U.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
  rw [← map_pow] at ha
  rw [← map_pow, ← map_pow, ← map_pow, ha]
  have h := (hl ha.le).antisymm (hl ha.ge)
  rwa [AlgEquiv.commutes] at h

omit [Algebra.IsAlgebraic K A] in
/-- Algebraicity of the two conjugate ratios at a transcendental
element and its translate by one forces that element to be fixed. -/
theorem fixed_of_algebraic_ratios (k : Type*) [Field k] [Algebra k A]
    (g : Gal(A/K)) {x : A} (hx : Transcendental k x)
    (h : g x / x ∈ algebraicClosure k A)
    (h' : g (x + 1) / (x + 1) ∈ algebraicClosure k A) : g x = x := by
  by_cases he : x + 1 = 0
  · have h' := congrArg g he
    rw [map_add, map_one, map_zero] at h'
    exact add_right_cancel (h'.trans he.symm)
  let a := g x / x
  let b := g (x + 1) / (x + 1)
  have ha : a * x = g x := div_mul_cancel₀ _ hx.ne_zero
  have hb : b * x + b = g x + 1 := by
    have h' : b * (x + 1) = g (x + 1) := div_mul_cancel₀ _ he
    rwa [mul_add, mul_one, map_add, map_one] at h'
  have hd : (a - b) * x = b - 1 := by
    rw [sub_mul, ha, sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using hb.symm
  have hab : a = b := by
    by_contra hn
    apply hx
    apply mem_algebraicClosure_iff.mp
    have hm : (b - 1) / (a - b) ∈ algebraicClosure k A :=
      div_mem (sub_mem h' (one_mem _)) (sub_mem h h')
    rwa [← hd, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)] at hm
  rw [hab, sub_self, zero_mul] at hd
  have hb' := sub_eq_zero.mp hd.symm
  rw [← ha, hab, hb', one_mul]

variable (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    [Infinite K]

/-- An absolute automorphism fixing all prolongations of divisors
is trivial. The quotient of a function by its conjugate has no
poles and the same holds after translation by one. -/
theorem eq_one_of_fixes_divisors (g : Gal(A/K))
    (h : ∀ U : ValuationSubring A, IsDivisorial k (U.comap (algebraMap K A)) →
      g ∈ U.decompositionSubgroup K) : g = 1 := by
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hr (x : A) : g x / x ∈ algebraicClosure k A := by
    apply mem_algebraicClosure_iff.mpr
    apply (algebraic_iff_divisors (K := K) k _).mpr
    intro U hU
    by_cases hx : x = 0
    · rw [hx, div_zero]
      exact U.zero_mem
    apply (U.valuation_le_one_iff _).mp
    rw [map_div₀, decomposition_value (⟨g, h U hU⟩ : U.decompositionSubgroup K) x,
      div_self (U.valuation.ne_zero_iff.mpr hx)]
  have hf (x : A) (hx : Transcendental k x) := fixed_of_algebraic_ratios k g hx (hr x) (hr _)
  obtain ⟨t, ht⟩ : ∃ t : K, Transcendental k t := by
    by_contra! ht
    have : Algebra.IsAlgebraic k K := ⟨ht⟩
    have : Module.Finite k K := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : Finite K := Module.finite_of_finite k
    exact not_finite K
  apply AlgEquiv.ext
  intro x
  by_cases hx : IsAlgebraic k x
  · have ht' := (transcendental_algebraMap_iff (algebraMap K A).injective).mpr ht
    have he := hf (algebraMap K A t + x) fun hh ↦ ht'
      (by simpa only [add_sub_cancel_right] using hh.sub hx)
    rw [map_add, g.commutes] at he
    exact add_left_cancel he
  exact hf x hx

end Nyll.NeukirchUchida.Positive
