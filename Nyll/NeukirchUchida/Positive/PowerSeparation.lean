/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Transcendental
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-! # Prime-to-characteristic powers separate the multiplicative group -/

public section

namespace Nyll.NeukirchUchida.Positive

open Module WithZero

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]

/-- A transcendental coordinate is detected by an integer-valued order.
Use the norm to the rational function field and the order at the origin. -/
theorem exists_order {x : F} (hx : Transcendental k x) :
    ∃ v : F →* ℤᵐ⁰, log (v x) ≠ 0 := by
  obtain ⟨C, alg, fin, hX⟩ := exists_ratFunc_algebra hx
  let v := (Polynomial.idealX C).valuation (RatFunc C)
  refine ⟨v.toMonoidWithZeroHom.toMonoidHom.comp (Algebra.norm (RatFunc C)), ?_⟩
  change log (v (Algebra.norm (RatFunc C) x)) ≠ 0
  rw [← hX, Algebra.norm_algebraMap, map_pow, log_pow, Polynomial.valuation_X_eq_neg_one,
    log_exp, nsmul_eq_mul]
  exact mul_ne_zero (Int.natCast_ne_zero.mpr finrank_pos.ne') (neg_ne_zero.mpr one_ne_zero)

variable {p : ℕ} [Fact p.Prime]

/-- A natural number divisible by every prime-to-`p` integer vanishes. -/
theorem eq_zero_of_coprime_dvd {d : ℕ} (h : ∀ n : ℕ, p.Coprime n → n ∣ d) : d = 0 := by
  have hp := Fact.out (p := p.Prime)
  have hn : p.Coprime (p * d + 1) := by
    rw [add_comm]
    exact (Nat.coprime_add_mul_left_right p 1 d).mpr (Nat.coprime_one_right _)
  exact Nat.eq_zero_of_dvd_of_lt (h _ hn)
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos))

/-- The constant field is finite, so even its units are separated by
prime-to-characteristic powers. -/
theorem eq_one_of_primeTo_p_powers [Finite k] [CharP k p] {x : F} (hx : x ≠ 0)
    (h : ∀ n : ℕ, p.Coprime n → ∃ y : F, y ^ n = x) : x = 1 := by
  have ha : IsAlgebraic k x := by
    by_contra ht
    obtain ⟨v, hv⟩ := exists_order ht
    apply hv
    apply Int.natAbs_eq_zero.mp
    apply eq_zero_of_coprime_dvd (p := p)
    intro n hn
    obtain ⟨y, he⟩ := h n hn
    rw [← Int.natCast_dvd, ← he, map_pow, log_pow, nsmul_eq_mul]
    exact dvd_mul_right _ _
  let C := algebraicClosure k F
  have : Finite C := FieldTheory.finite_algebraicClosure_of_finite_base k F
  let := Fintype.ofFinite C
  have : CharP C p := charP_of_injective_ringHom (algebraMap k C).injective p
  let n := Fintype.card C - 1
  have hn : p.Coprime n := by
    have hp := Fact.out (p := p.Prime)
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hc : p ∣ Fintype.card C := by
      obtain ⟨r, _, hcard⟩ := FiniteField.card C p
      rw [hcard]
      exact dvd_pow_self p r.ne_zero
    apply hp.not_dvd_one
    exact (show Fintype.card C - n = 1 by
      have := Fintype.one_lt_card (α := C)
      unfold n
      omega) ▸ Nat.dvd_sub hc hd
  obtain ⟨y, rfl⟩ := h n hn
  have hn' : 0 < n := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hy : y ≠ 0 := fun e ↦ hx (by rw [e, zero_pow hn'.ne'])
  let z : C := ⟨y, mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hn' ha)⟩
  exact congrArg (algebraMap C F) (FiniteField.pow_card_sub_one_eq_one z
    (fun e ↦ hy (congrArg Subtype.val e))) |>.trans (map_one _)

end Nyll.NeukirchUchida.Positive
