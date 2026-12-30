/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Slices
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# The arithmetic and value conditions on a full flag

A discrete coarsening on a finite extension ensures that the restricted
value group is not divisible by any prime.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing WithZero IntermediateField

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} {d : ℕ}

/-- The rank witness is available at an open Galois level. -/
theorem FullFlag.level [IsGalois K A] (h : FullFlag K U d) :
    ∃ H : OpenSubgroup Gal(A/K), ∃ x : Fin d → (fixedField H.toSubgroup)ˣ,
      SquareIndependent (U.comap (algebraMap (fixedField H.toSubgroup) A)) x := by
  obtain ⟨_, E, hE, hx, _⟩ := h
  let H : OpenSubgroup Gal(A/K) :=
    ⟨E.fixingSubgroup, (InfiniteGalois.isOpen_iff_finite E).mpr hE⟩
  refine ⟨H, ?_⟩
  rw [show fixedField H.toSubgroup = E from InfiniteGalois.fixedField_fixingSubgroup E]
  exact hx

private theorem trivial_of_divisible (v : Valuation K ℤᵐ⁰) {p : ℕ} (hp : p.Prime)
    (h : ∀ x : Kˣ, ∃ a : Kˣ, x * a ^ p ∈ v.valuationSubring.unitGroup) :
    ∀ x : K, x ≠ 0 → v x = 1 := by
  have hd (n : ℕ) : ∀ x : Kˣ, (p : ℤ) ^ n ∣ log (v x) := by
    induction n with
    | zero => simp only [pow_zero, isUnit_one, IsUnit.dvd, implies_true]
    | succ n ih =>
      intro x
      obtain ⟨a, ha⟩ := h x
      rw [Valuation.mem_unitGroup_iff, Units.val_mul, Units.val_pow_eq_pow_val] at ha
      have he := congrArg log ha
      rw [map_mul, log_mul (v.ne_zero_iff.mpr x.ne_zero)
        (v.ne_zero_iff.mpr (pow_ne_zero _ a.ne_zero)), map_pow, log_pow, nsmul_eq_mul,
        log_one] at he
      rw [pow_succ', eq_neg_of_add_eq_zero_left he, dvd_neg]
      exact mul_dvd_mul_left _ (ih a)
  intro x hx
  have he : log (v x) = 0 := by
    by_contra hn
    have hpw : (log (v x)).natAbs < p ^ (log (v x)).natAbs := Nat.lt_pow_self hp.one_lt
    apply hpw.not_ge
    simpa only [Int.natAbs_pow, Int.natAbs_natCast, Units.val_mk0] using
      Int.natAbs_le_of_dvd_ne_zero (hd (log (v x)).natAbs (Units.mk0 x hx)) hn
  rw [← exp_log (v.ne_zero_iff.mpr hx), he, exp_zero]

/-- Nondivisibility holds at the base even when the discrete coarsening
was obtained over a finite extension. -/
theorem FullFlag.indivisible (h : FullFlag K U d) (p : ℕ) (hp : p.Prime) :
    ∃ x : Kˣ, ¬ ∃ a : Kˣ, x * a ^ p ∈ (U.comap (algebraMap K A)).unitGroup := by
  obtain ⟨_, E, hE, _, v, hv, hle⟩ := h
  by_contra! h
  have ht : v.IsTrivialOn K := by
    constructor
    apply trivial_of_divisible (v.comap (algebraMap K E)) hp
    intro x
    obtain ⟨a, ha⟩ := h x
    have hle' : U.comap (algebraMap K A) ≤ (v.comap (algebraMap K E)).valuationSubring := by
      rw [IsScalarTower.algebraMap_eq K E A, ← ValuationSubring.comap_comap]
      exact fun _ ht ↦ hle ht
    exact ⟨a, ValuationSubring.unitGroup_le_unitGroup.mpr hle' ha⟩
  obtain ⟨z, hz⟩ := hv (exp 1)
  have hz₀ := v.ne_zero_iff.mp (hz.trans_ne exp_ne_zero)
  have hz₁ : v z ≠ 1 := fun he ↦ by
    have hh := congrArg log (hz.symm.trans he)
    simp only [log_exp, log_one, one_ne_zero] at hh
  exact Valuation.transcendental_of_ne_one K _ hz₀ hz₁ (Algebra.IsAlgebraic.isAlgebraic z)

end Nyll.NeukirchUchida.Horizontal
