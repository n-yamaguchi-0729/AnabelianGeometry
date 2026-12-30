/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Powers
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PrincipalUnitValuation

/-! # Distances on units from the principal-unit filtration -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField WithZero
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

private theorem normalized_compatible (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    (localIntegerValuation K).Compatible := by
  constructor
  intro x y
  rw [Valuation.vle_iff_le (ValuativeRel.valuation K), localIntegerValuation_apply,
    localIntegerValuation_apply, map_le_map_iff]

/-- The normalized value of a unit in the valuation ring is one. -/
theorem unit_value (x : 𝒪[K]ˣ) :
    localIntegerValuation K ((x : 𝒪[K]) : K) = 1 := by
  have hv := (mem_localBaseUnitSubgroup_iff_valuation_eq_one K (integerUnitsToFieldUnits K x)).mp
    ⟨x, rfl⟩
  rw [localIntegerValuation_apply, ← integerUnitsToFieldUnits_apply, hv, map_one]

/-- The displacement from one is in the closed unit ball. -/
theorem unit_displacement (x : 𝒪[K]ˣ) :
    localIntegerValuation K (((x : 𝒪[K]) : K) - 1) ≤ 1 := by
  exact ((localIntegerValuation K).map_sub _ _).trans
    (max_le (unit_value x).le (map_one _).le)

private theorem value_le_of_steps {u v : ℤᵐ⁰} (hu : u ≤ 1)
    (h : ∀ n : ℕ, u ≤ exp (-(n : ℤ)) → v ≤ exp (-(n : ℤ))) : v ≤ u := by
  by_contra! hlt
  have hv := (zero_le.trans_lt hlt).ne'
  by_cases hz : u = 0
  · have hh := h ((log v).natAbs + 1) (by rw [hz]; exact zero_le)
    rw [← log_le_log hv exp_ne_zero, log_exp] at hh
    omega
  have hn : (0 : ℤ) ≤ -log u := by
    rw [← log_le_log hz one_ne_zero, log_one] at hu
    omega
  have hh := h (-log u).toNat (by
    rw [Int.toNat_of_nonneg hn, neg_neg, exp_log hz])
  rw [Int.toNat_of_nonneg hn, neg_neg, exp_log hz] at hh
  exact hlt.not_ge hh

/-- A filtered isomorphism between unit groups preserves the full normalized
value of the difference from one, even when the difference vanishes. -/
theorem displacement_eq (f : 𝒪[K]ˣ ≃* 𝒪[L]ˣ)
    (hf : ∀ (n : ℕ) (x : 𝒪[K]ˣ), x ∈ principalUnits K n ↔ f x ∈ principalUnits L n)
    (x : 𝒪[K]ˣ) :
    localIntegerValuation L (((f x : 𝒪[L]) : L) - 1) =
      localIntegerValuation K (((x : 𝒪[K]) : K) - 1) := by
  have := normalized_compatible K
  have := normalized_compatible L
  have h (n : ℕ) := hf n x
  simp only [mem_principalUnits_iff_valuation_sub_one_le K _ (localIntegerValuation_surjective K),
    mem_principalUnits_iff_valuation_sub_one_le L _ (localIntegerValuation_surjective L)] at h
  exact le_antisymm (value_le_of_steps (unit_displacement x) (fun n ↦ (h n).mp))
    (value_le_of_steps (unit_displacement (f x)) (fun n ↦ (h n).mpr))

end Nyll.NeukirchUchida.Local
