/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidueConstants
public import Mathlib.Algebra.Algebra.ZMod

/-! # Removing variable powers in the comparison of residue products -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField IsLocalRing

variable {A J : Type*} [Field A] [IsAlgClosed A]
    {p : ℕ} [hp : Fact p.Prime] [Algebra (ZMod p) A]
    (U : ValuationSubring A) [Algebra (ZMod p) (ResidueField U)]

local notation "C" => algebraicClosure (ZMod p) A

/-- The scalar in a mixed product can always be lifted to a true
constant, even when only the ratio of two powers is algebraic. -/
theorem constant_of_power_ratio {a b : ResidueField U} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n)
    (h : IsAlgebraic (ZMod p) (a ^ n / b ^ n)) :
    ∃ c : C, b = a * constantReduction (ZMod p) U c := by
  let _ := (constantReduction (ZMod p) U).toAlgebra
  have tower := IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := ↥C) (A := ResidueField U)
    (RingHom.ext_zmod _ _)
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed (ZMod p)
  have ht : IsAlgebraic (ZMod p) (a / b) := IsAlgebraic.of_pow hn (by rwa [div_pow])
  have hb : b / a ∈ algebraicClosure C (ResidueField U) := by
    rw [← inv_div]
    exact mem_algebraicClosure_iff.mpr (ht.inv.tower_top C)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C (ResidueField U))] at hb
  obtain ⟨c, hc⟩ := mem_bot.mp hb
  refine ⟨c, ?_⟩
  change b = a * algebraMap C (ResidueField U) c
  rw [hc, mul_comm, div_mul_cancel₀ _ ha]

/-- Normalize each conjugate to a common Frobenius level.
Only the outer exponent of the product needs to remain fixed
when the place varies. -/
theorem normalize_product_ratio (s : Finset J) (y z : J → ResidueField U)
    (r : J → ℕ) (m d : ℕ) (hz : ∀ q ∈ s, z q ^ p ^ m = y q ^ p ^ r q)
    {a : ResidueField U} (ha : a ≠ 0)
    (h : IsAlgebraic (ZMod p) (a ^ p ^ m / (∏ q ∈ s, y q ^ p ^ r q) ^ d)) :
    ∃ c : C, (∏ q ∈ s, z q) ^ d = a * constantReduction (ZMod p) U c := by
  apply constant_of_power_ratio U ha (pow_pos hp.out.pos m)
  rw [pow_right_comm _ d, ← Finset.prod_pow, Finset.prod_congr rfl hz]
  exact h

end Nyll.NeukirchUchida.Positive
