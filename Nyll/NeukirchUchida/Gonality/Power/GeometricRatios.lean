/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Power.PerfectRatios

/-! # Power ratio bounds on the perfected geometric field -/

public section

universe u

open AlgebraicCurve IntermediateField Module

namespace Nyll.NeukirchUchida.Gonality

variable {k : Type u} {ι R Ω : Type*} [Fintype ι] [Field k] [Field R] [Field Ω]
    [Algebra k R] [Algebra k Ω] [Algebra R Ω] [IsScalarTower k R Ω]

local notation "C" => algebraicClosure k Ω
local notation "T" => perfectClosure (adjoin C (Set.range (algebraMap R Ω))) Ω

/-- The coordinate degree over the original constants bounds the
number of ratios even if the coefficients range over all algebraic
constants and the solutions lie in the perfected compositum. -/
theorem power_ratios_geometric (n : ℕ) (hn : 1 < n) (hc : (n : k) ≠ 0)
    {z : R} (hz : Transcendental k z) [FiniteDimensional k⟮z⟯ R]
    {t : Ω} (ht : t ∈ T) (hs : Transcendental C t)
    {a : ι → C} (ha : Function.Injective a) {b : C} (hb : ∀ i, a i ≠ b)
    (h : ∀ i, ∃ c : C, c ≠ 0 ∧ ∃ y ∈ T,
      y ^ n = (c : Ω) / ((t - (a i : Ω)) / (t - (b : Ω)))) :
    Fintype.card ι ≤ 3 * n * finrank k⟮z⟯ R := by
  have hc' : (n : C) ≠ 0 := by
    rw [← map_natCast (algebraMap k C)]
    exact (map_ne_zero _).mpr hc
  obtain ⟨w, hw, hd, he⟩ := gonality_base_change (IsScalarTower.toAlgHom k R Ω) C
    (m := finrank k⟮z⟯ R) ⟨z, hz, inferInstance, le_rfl⟩
  let V := adjoin C (Set.range (IsScalarTower.toAlgHom k R Ω))
  have hbound : Fintype.card ι ≤ 3 * n * finrank C⟮w⟯ V :=
    @power_ratios_perfection C ι V Ω _ _ _ _ _ _ _
      (IsScalarTower.of_algebraMap_eq fun _ ↦ rfl) n hn hc' w hw hd t ht hs a ha b hb h
  exact hbound.trans (Nat.mul_le_mul_left _ he)

end Nyll.NeukirchUchida.Gonality
