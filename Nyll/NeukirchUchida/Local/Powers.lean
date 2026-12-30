/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormalizedIntegerValuation
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ProfiniteUnits
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.UnitTopology

/-! # Separation by powers in a nonarchimedean local field -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField WithZero
open scoped ValuativeRel

private theorem profinite_all_powers (G : ProfiniteGrp) (x : G)
    (hx : ∀ n : ℕ, n ≠ 0 → ∃ y : G, y ^ n = x) : x = 1 := by
  by_contra hne
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := x)).isOpen_compl (show (1 : G) ∈ ({x} : Set G)ᶜ from Ne.symm hne)
  let N := H.toOpenSubgroup.toSubgroup
  have : Finite (G ⧸ N) := inferInstanceAs (Finite (G ⧸ H.toOpenSubgroup.toSubgroup))
  obtain ⟨y, hy⟩ := hx (Nat.card (G ⧸ N)) Nat.card_pos.ne'
  have hx' : x ∈ N := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' N) x = 1
    rw [← hy, map_pow]
    exact pow_card_eq_one'
  exact hH hx' rfl

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

/-- A nonzero element of normalized valuation one comes from a unit in the
valuation ring. -/
theorem lift_unit {x : K} (hx : x ≠ 0) (hv : localIntegerValuation K x = 1) :
    ∃ a : 𝒪[K]ˣ, integerUnitsToFieldUnits K a = Units.mk0 x hx := by
  apply (mem_localBaseUnitSubgroup_iff_valuation_eq_one K (Units.mk0 x hx)).mpr
  apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
  rw [Units.val_mk0, map_one]
  exact hv

/-- In any nonarchimedean local field, an element admitting roots of every
positive order is zero or one. The valuation takes care of the discrete
quotient, then finite quotients of the compact unit group separate points. -/
theorem eq_one_of_all_powers {x : K} (hx : x ≠ 0)
    (h : ∀ n : ℕ, n ≠ 0 → ∃ y : K, y ^ n = x) : x = 1 := by
  let v := localIntegerValuation K
  have hv : v x = 1 := by
    let n := (log (v x)).natAbs + 1
    obtain ⟨y, hy⟩ := h n (Nat.succ_ne_zero _)
    have hd : n ∣ (log (v x)).natAbs := by
      rw [← Int.natCast_dvd, ← hy, map_pow, log_pow, nsmul_eq_mul]
      exact dvd_mul_right _ _
    rw [← exp_log (v.ne_zero_iff.mpr hx),
      Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd (Nat.lt_succ_self _)), exp_zero]
  obtain ⟨a, ha⟩ := lift_unit hx hv
  have ha' : a = 1 := by
    apply profinite_all_powers (localUnits_profinite K) a
    intro n hn
    obtain ⟨y, hy⟩ := h n hn
    have hy₀ : y ≠ 0 := fun e ↦ hx (by rw [← hy, e, zero_pow hn])
    have hyv : v y = 1 := (pow_eq_one_iff_of_nonneg zero_le hn).mp (by rw [← map_pow, hy, hv])
    obtain ⟨b, hb⟩ := lift_unit hy₀ hyv
    refine ⟨b, integerUnitsToFieldUnits_injective K ?_⟩
    change integerUnitsToFieldUnits K (b ^ n) = integerUnitsToFieldUnits K a
    rw [map_pow, hb, ha]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, hy])
  rw [ha', map_one] at ha
  exact congrArg Units.val ha.symm

end Nyll.NeukirchUchida.Local
