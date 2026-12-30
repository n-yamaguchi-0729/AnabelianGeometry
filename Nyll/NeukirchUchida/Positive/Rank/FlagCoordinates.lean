/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.FiniteFlags

/-! # Two independent values at a valuation with finite residue -/

public section

namespace Nyll.NeukirchUchida.Positive

open ValuationSubring IsLocalRing

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {n d : ℕ}

private theorem pair_independent {V : ValuationSubring K}
    {x : Fin (d + 2) → Kˣ} (hx : IndependentValuesMod V n x)
    {i j : ℤ} (h : ¬ (n : ℤ) ∣ i ∨ ¬ (n : ℤ) ∣ j) (y : Kˣ) :
    x 0 ^ i * x (Fin.succ 0) ^ j * y ^ n ∉ V.unitGroup := by
  intro hy
  let e : Fin (d + 2) → ℤ := Fin.cons i (Fin.cons j fun _ ↦ 0)
  have hp : (∏ a, x a ^ e a) = x 0 ^ i * x (Fin.succ 0) ^ j := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [e, Fin.cons_zero, Fin.cons_succ, zpow_zero, Finset.prod_const_one, mul_one]
  have hd := hx e y (by rw [hp]; exact hy)
  exact h.elim (fun hi ↦ hi (hd 0)) (fun hj ↦ hj (hd (Fin.succ 0)))

variable {k : Type*} [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]

/-- At transcendence degree at least two, a single valuation with finite
residue field supports two independent Kummer coordinates. The valuation
is already prolonged to the specified overfield. -/
theorem exists_flag_coordinates (hn : n ≠ 0) (hd : Algebra.trdeg k K = ↑(d + 2 : ℕ)) :
    ∃ U : ValuationSubring A, Finite (ResidueField (U.comap (algebraMap K A))) ∧
      ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ ∀ i j : ℤ, (¬ (n : ℤ) ∣ i ∨ ¬ (n : ℤ) ∣ j) →
        ∀ c : K, U.valuation (algebraMap K A (c ^ n)) ≠
          U.valuation (algebraMap K A (a ^ i * b ^ j)) := by
  obtain ⟨V, hv, x, hx⟩ := exists_finite_flag hn hd
  obtain ⟨U, rfl⟩ := Horizontal.prolong (A := A) V
  refine ⟨U, hv, x 0, x (Fin.succ 0), (x _).ne_zero, (x _).ne_zero, fun i j h c hc ↦ ?_⟩
  let a := x 0 ^ i * x (Fin.succ 0) ^ j
  have he : U.valuation (algebraMap K A (c ^ n)) = U.valuation (algebraMap K A a) := by
    rw [show a = x 0 ^ i * x (Fin.succ 0) ^ j from rfl, Units.val_mul,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
    exact hc
  have hc₀ : c ≠ 0 := by
    intro e
    rw [e, zero_pow hn, map_zero, map_zero] at he
    exact U.valuation.ne_zero_iff.mpr ((map_ne_zero _).mpr a.ne_zero) he.symm
  apply pair_independent hx h (Units.mk0 c hc₀)⁻¹
  rw [mem_unitGroup_iff]
  apply (U.valuation_comap_isEquiv (algebraMap K A)).eq_one_iff_eq_one.mp
  change U.valuation (algebraMap K A (↑(a * (Units.mk0 c hc₀)⁻¹ ^ n) : K)) = 1
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    inv_pow, ← div_eq_mul_inv, map_div₀, map_div₀, he]
  exact div_self (U.valuation.ne_zero_iff.mpr ((map_ne_zero _).mpr a.ne_zero))

end Nyll.NeukirchUchida.Positive
