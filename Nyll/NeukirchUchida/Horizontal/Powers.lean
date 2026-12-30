/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.NumberField
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Separation by power classes

In a number field, the powers up to the exponent of a radical have bounded
height. A collision forces the radical to have small finite order. Horizontal
specialization transfers the conclusion to finitely generated fields.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Height IsLocalRing

variable {K : Type*} [Field K]

/-- Every nonzero element of a number field distinct from one fails to be
an `n`-th power for some `n`, bounded in terms of its height. -/
theorem eq_one_of_powers_numberField [NumberField K] {x : K} (hx : x ≠ 0)
    (h : ∀ n : ℕ, n ≠ 0 → ∃ z : K, z ^ n = x) : x = 1 := by
  let S := {y : K | mulHeight₁ y ≤ mulHeight₁ x}
  let : Fintype S := (NumberField.finite_setOfPred_mulHeight₁_le K _).fintype
  let m := Fintype.card S
  obtain ⟨z, hz⟩ := h m.factorial (Nat.factorial_pos _).ne'
  have hz₀ : z ≠ 0 := fun he ↦ hx (by rw [← hz, he, zero_pow (Nat.factorial_pos _).ne'])
  let f (i : Fin (m + 1)) : S := ⟨z ^ (i : ℕ), by
    change mulHeight₁ _ ≤ mulHeight₁ _
    rw [← hz, mulHeight₁_pow, mulHeight₁_pow]
    exact pow_le_pow_right₀ (one_le_mulHeight₁ _)
      ((Nat.le_of_lt_succ i.isLt).trans (Nat.self_le_factorial _))⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self m)
  wlog hlt : j < i generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij)
  have hpow : z ^ ((i : ℕ) - j) = 1 := by
    rw [pow_sub₀ _ hz₀ (Fin.le_def.mp hlt.le), show z ^ (i : ℕ) = z ^ (j : ℕ) from
      congrArg Subtype.val he, mul_inv_cancel₀ (pow_ne_zero _ hz₀)]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt (Fin.lt_def.mp hlt))
    (show (i : ℕ) - j ≤ m by omega)
  rw [← hz, hd, pow_mul, hpow, one_pow]

/-- A power relation between integral elements with integral quotient reduces
to the residue field, even when the radical is initially in the fraction field. -/
theorem residue_pow {V : ValuationSubring K} {a : V} {n : ℕ} (hn : n ≠ 0)
    {z : K} (hz : z ^ n = (a : K)) : ∃ w : ResidueField V, w ^ n = residue V a := by
  have h : z ∈ V := by
    rw [← V.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le hn,
      ← map_pow, hz, V.valuation_le_one_iff]
    exact a.property
  refine ⟨residue V ⟨z, h⟩, ?_⟩
  rw [← map_pow]
  exact congrArg (residue V) (Subtype.ext hz)

/-- Inverting a nonzero integral element in the valuation ring preserves
its nonvanishing after reduction. -/
theorem residue_ne_zero {V : ValuationSubring K} (a : V) (ha : (a : K) ≠ 0)
    (h : (a : K)⁻¹ ∈ V) : residue V a ≠ 0 := by
  apply (residue_ne_zero_iff_isUnit _).mpr
  exact IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ ha))

/-- A finitely generated field of characteristic zero has no nontrivial
element divisible by all positive integers in its multiplicative group. -/
theorem eq_one_of_powers [CharZero K] [Algebra.EssFiniteType ℚ K] {x : K} (hx : x ≠ 0)
    (h : ∀ n : ℕ, n ≠ 0 → ∃ z : K, z ^ n = x) : x = 1 := by
  by_contra hne
  obtain ⟨V, hV, hs⟩ := exists_integral_numberField {x, x⁻¹, (x - 1)⁻¹}
    (by simp only [Set.finite_insert, Set.finite_singleton])
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hs
  let a : V := ⟨x, hs.1⟩
  have ha := residue_ne_zero a hx hs.2.1
  have h₁ := residue_ne_zero (a - 1) (sub_ne_zero.mpr hne) hs.2.2
  apply h₁
  rw [map_sub, map_one, sub_eq_zero]
  exact eq_one_of_powers_numberField ha fun n hn ↦ (h n hn).elim fun _ hz ↦ residue_pow hn hz

end Nyll.NeukirchUchida.Horizontal
