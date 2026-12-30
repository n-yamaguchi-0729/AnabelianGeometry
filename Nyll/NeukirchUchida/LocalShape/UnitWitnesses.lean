/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.UnitClasses
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.Ring

/-!
# Three independent classes detected at finite order

A primitive root of unity and a nonzero element of the last ideal layer
detect two independent unit classes. A uniformizer supplies a third class
by its valuation. This works also at residue characteristic two.
-/

public section

open Ideal

namespace Nyll.NeukirchUchida.LocalShape

variable {R : Type*} [CommRing R] {p : ℕ}

private theorem one_add_pow {x : R} (hx : x ^ 2 = 0) (n : ℕ) :
    (1 + x) ^ n = 1 + (n : R) * x := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, add_zero]
  | succ i hi =>
    rw [pow_succ, hi, Nat.cast_succ]
    calc
      _ = 1 + ((i : R) + 1) * x + (i : R) * x ^ 2 := by ring
      _ = _ := by rw [hx, mul_zero, add_zero]

variable {P : Ideal R}

private theorem last_layer {n : ℕ} (hn : n ≠ 0) (hp : (p : R) ∈ P)
    {t : R} (ht : t ∈ P ^ n) :
    (1 + Ideal.Quotient.mk (P ^ (n + 1)) t) ^ p = 1 := by
  let q := Ideal.Quotient.mk (P ^ (n + 1))
  have hs : q t ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul ht (Ideal.pow_le_self hn ht)
  have h : (p : R ⧸ P ^ (n + 1)) * q t = 0 := by
    rw [← map_natCast q, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    exact Ideal.mul_mem_mul ht hp
  rw [one_add_pow hs, h, add_zero]

variable [P.IsPrime]

private theorem notMem_of_unit {n : ℕ} {u : R} (h : IsUnit (Ideal.Quotient.mk (P ^ (n + 1)) u)) :
    u ∉ P := by
  have h' := h.map (Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero n)))
  exact fun he ↦ h'.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr he)

variable [IsDedekindDomain R]

/-- Find two independent unit classes using a single finite residue ring. -/
theorem two_unit_classes [Ring.HasFiniteQuotients R] [Fact p.Prime]
    (hP : P ≠ ⊥) (hp : (p : R) ∈ P) {ζ : R} (hζ : ζ ^ p = 1) (hζ' : ζ ≠ 1) :
    ∃ (n : ℕ) (u v : R), u ∉ P ∧ v ∉ P ∧ (∀ a : R, u - a ^ p ∉ P ^ n) ∧
      ∀ (i : ℕ) (a : R), v * u ^ i - a ^ p ∉ P ^ n := by
  have hex : ∃ n : ℕ, ζ - 1 ∉ P ^ n := by
    by_contra! h
    exact hζ' (sub_eq_zero.mp (by
      rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain P Ideal.IsPrime.ne_top',
        Submodule.mem_iInf]
      exact h))
  obtain ⟨n, hn⟩ := hex
  have hn' : n ≠ 0 := by
    rintro rfl
    exact hn (by simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top])
  obtain ⟨t, ht, ht'⟩ := P.exists_mem_pow_notMem_pow_succ hP Ideal.IsPrime.ne_top' n
  let q := Ideal.Quotient.mk (P ^ (n + 1))
  let ρ := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := P) n.le_succ)
  have hz : q ζ ^ p = 1 := by rw [← map_pow, hζ, map_one]
  have hz' : ρ (q ζ) ≠ 1 := by
    change Ideal.Quotient.mk (P ^ n) ζ ≠ 1
    rwa [← map_one (Ideal.Quotient.mk (P ^ n)), ne_eq, Ideal.Quotient.eq]
  have hw : ρ (1 + q t) = 1 := by
    rw [map_add, map_one, add_eq_left]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hw' : 1 + q t ≠ 1 := by rwa [ne_eq, add_eq_left, Ideal.Quotient.eq_zero_iff_mem]
  have : Finite (R ⧸ P ^ (n + 1)) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero _ hP)
  obtain ⟨a, b, ha, hb⟩ := units_of_two_roots ρ hz (last_layer hn' hp ht) hz' hw hw'
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (a : R ⧸ P ^ (n + 1))
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (b : R ⧸ P ^ (n + 1))
  refine ⟨n + 1, u, v, notMem_of_unit (by rw [hu]; exact a.isUnit),
    notMem_of_unit (by rw [hv]; exact b.isUnit), fun x h ↦ ha (q x) ?_,
    fun i x h ↦ hb i (q x) ?_⟩
  · rw [← hu, ← map_pow]
    exact Ideal.Quotient.eq.mpr h
  · rw [← hu, ← hv, ← map_pow, ← map_mul, ← map_pow]
    exact Ideal.Quotient.eq.mpr h

/-- A uniformizer times a unit cannot be a p-th power even modulo the square. -/
theorem uniformizer_not_pow [Fact p.Prime] (hP : P ≠ ⊥) {π u : R}
    (hπ : π ∈ P) (hπ' : π ∉ P ^ 2) (hu : u ∉ P) (x : R) :
    π * u - x ^ p ∉ P ^ 2 := by
  intro h
  have hx : x ^ p ∈ P := (P.sub_mem_iff_right (P.mul_mem_right _ hπ)).mp
    (Ideal.pow_le_self (by decide : 2 ≠ 0) h)
  have hxp := Ideal.pow_mem_pow (Ideal.IsPrime.mem_of_pow_mem inferInstance p hx) p
  have he : π * u ∈ P ^ 2 := by
    simpa using (P ^ 2).add_mem h (Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le hxp)
  exact hu (Ideal.mem_prime_of_mul_mem_pow (i := 1) hP hπ' he)

end Nyll.NeukirchUchida.LocalShape
