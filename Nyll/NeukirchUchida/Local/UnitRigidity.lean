/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Powers

/-! # Discrete valuations and the underlying group of local units -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField WithZero
open scoped ValuativeRel

private theorem geometric (k n : ℕ) : ∃ r : ℕ, (k + 1) ^ n = r * k + 1 := by
  induction n with
  | zero => exact ⟨0, by rw [zero_mul, zero_add, pow_zero]⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(k + 1) ^ n + r, ?_⟩
    rw [pow_succ, mul_add, mul_one, add_mul, add_assoc]
    exact congrArg (_ + ·) hr

/-- Each coset modulo k-th powers in a profinite group contains an element
divisible by all powers of k + 1. No continuity is required of a subsequent
map out of the group. -/
theorem coset_powers (G : ProfiniteGrp) (x : G) (k : ℕ) :
    ∃ y : G, ∀ n : ℕ, ∃ z : G, z ^ ((k + 1) ^ n) = y ^ k * x := by
  let T (n : ℕ) : Set G :=
    (fun y : G ↦ y ^ k * x) ⁻¹' Set.range (fun z : G ↦ z ^ ((k + 1) ^ n))
  have hclosed (n : ℕ) : IsClosed (T n) :=
    (isCompact_range (continuous_pow _)).isClosed.preimage ((continuous_pow _).mul continuous_const)
  have hmono (n : ℕ) : T (n + 1) ⊆ T n := by
    rintro y ⟨z, hz⟩
    exact ⟨z ^ (k + 1), by dsimp only; rw [← pow_mul, ← pow_succ']; exact hz⟩
  have hne (n : ℕ) : (T n).Nonempty := by
    obtain ⟨r, hr⟩ := geometric k n
    exact ⟨x ^ r, x, by dsimp only; rw [hr, pow_succ, pow_mul]⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hmono hne (hclosed 0).isCompact hclosed
  exact ⟨y, Set.mem_iInter.mp hy⟩

/-- The image of a profinite group under an abstract homomorphism to the
multiplicative integers is trivial. This includes discontinuous candidates. -/
theorem profinite_log_zero (G : ProfiniteGrp) (f : G →* ℤᵐ⁰) (x : G) : log (f x) = 0 := by
  let k := (log (f x)).natAbs + 1
  obtain ⟨y, hy⟩ := coset_powers G x k
  let n := (log (f (y ^ k * x))).natAbs
  have hlt : n < (k + 1) ^ n := Nat.lt_pow_self (by unfold k; omega)
  obtain ⟨z, hz⟩ := hy n
  have hd : (k + 1) ^ n ∣ (log (f (y ^ k * x))).natAbs := by
    rw [← Int.natCast_dvd, ← hz, map_pow, log_pow, nsmul_eq_mul]
    exact dvd_mul_right _ _
  have h := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd hlt)
  have hn (g : G) : f g ≠ 0 := (Group.isUnit g).map f |>.ne_zero
  rw [map_mul, log_mul (hn _) (hn _), map_pow, log_pow, nsmul_eq_mul] at h
  have hd' : k ∣ (log (f x)).natAbs := by
    rw [← Int.natCast_dvd]
    exact ⟨-log (f y), by rw [mul_neg]; omega⟩
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd' (Nat.lt_succ_self _))

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

/-- Every integer-valued valuation on the field, even with no assumed
connection to its topology, is trivial on local units. -/
theorem unit_of_integer_valuation (w : Valuation K ℤᵐ⁰) {x : K}
    (hx : localIntegerValuation K x = 1) : w x = 1 := by
  have hx₀ := (localIntegerValuation K).ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  obtain ⟨a, ha⟩ := lift_unit hx₀ hx
  let f : localUnits_profinite K →* ℤᵐ⁰ :=
    w.toMonoidWithZeroHom.toMonoidHom.comp ((Units.coeHom K).comp (integerUnitsToFieldUnits K))
  have h := profinite_log_zero _ f a
  change log (w ((integerUnitsToFieldUnits K a : Kˣ) : K)) = 0 at h
  rw [ha, Units.val_mk0] at h
  rw [← exp_log (w.ne_zero_iff.mpr hx₀), h, exp_zero]

end Nyll.NeukirchUchida.Local
