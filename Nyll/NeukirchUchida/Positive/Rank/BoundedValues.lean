/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FullResidue
public import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.FieldTheory.Minpoly.Finite

/-! # Bounded denominators in the value group over finite fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal IntermediateField

variable {K : Type*} [Field K] {d : ℕ} {V : ValuationSubring K} {x : Fin d → Kˣ}

private theorem value_adjoin {k : Type*} [Field k] [Algebra k K] [V.valuation.IsTrivialOn k]
    (h : ValueIndependent V x) {z : K} (hz : z ≠ 0)
    (hz' : z ∈ adjoin k (Set.range fun i ↦ (x i : K))) :
    ∃ e : Fin d → ℤ, V.valuation z = V.valuation (↑(∏ i, x i ^ e i) : K) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff k _ _).mp hz'
  have hp : p ≠ 0 := fun h ↦ hz (by rw [h, map_zero, zero_div])
  have hq : q ≠ 0 := fun h ↦ hz (by rw [h, map_zero, div_zero])
  obtain ⟨m, _, hm⟩ := leading_monomial h hp
  obtain ⟨n, _, hn⟩ := leading_monomial h hq
  refine ⟨fun i ↦ (m i : ℤ) - n i, ?_⟩
  simp only [zpow_sub, zpow_natCast, ← div_eq_mul_inv, Finset.prod_div_distrib]
  rw [Units.val_div_eq_div_val, map_div₀, map_div₀, hm, hn]

/-- A single positive exponent expresses every value as a product of the
given independent values. -/
theorem bounded_values (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    (h : ValueIndependent V x) (hd : Algebra.trdeg k K ≤ d) :
    ∃ N : ℕ, 0 < N ∧ ∀ a : Kˣ, ∃ e : Fin d → ℤ, a ^ N / (∏ i, x i ^ e i) ∈ V.unitGroup := by
  let E := adjoin k (Set.range fun i ↦ (x i : K))
  have := trivial_on_finite k V
  have : FiniteDimensional E K := finite_of_full_values k h hd
  refine ⟨(Module.finrank E K).factorial, Nat.factorial_pos _, fun a ↦ ?_⟩
  obtain ⟨n, r, hn, hle, hr⟩ :=
    V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := E) (a : K))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hn (hle.trans (minpoly.natDegree_le _))
  have hr₀ : (r : K) ≠ 0 := by
    apply V.valuation.ne_zero_iff.mp
    exact hr.symm.trans_ne (pow_ne_zero _ (V.valuation.ne_zero_iff.mpr a.ne_zero))
  obtain ⟨e, he⟩ := value_adjoin h hr₀ r.property
  let b := ∏ i, x i ^ e i
  refine ⟨fun i ↦ e i * k, ?_⟩
  have hprod : (∏ i, x i ^ (e i * k)) = b ^ k := by
    simp only [b, zpow_mul, zpow_natCast, Finset.prod_pow]
  rw [hprod, V.mem_unitGroup_iff, Units.val_div_eq_div_val, map_div₀]
  apply (div_eq_one_iff_eq (V.valuation.ne_zero_iff.mpr (b ^ k).ne_zero)).mpr
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, map_pow, hk, pow_mul, hr]
  exact congrArg (· ^ k) he

end Nyll.NeukirchUchida.Positive
