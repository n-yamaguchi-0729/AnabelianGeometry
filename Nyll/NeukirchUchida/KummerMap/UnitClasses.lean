/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Classes
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Unit classes and divisibility in the value group -/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

variable {F : Type*} [Field F] (U : ValuationSubring F) (n : ℕ)

/-- Classes admitting a representative in the unit group of the valuation ring. -/
noncomputable def unitClasses : Subgroup (Classes n F) := U.unitGroup.map (classOf n)

/-- Dividing a representative by a power does not change its class. -/
theorem classOf_mem_unitClasses_iff (x : Fˣ) :
    classOf n x ∈ unitClasses U n ↔ ∃ a : Fˣ, x / a ^ n ∈ U.unitGroup := by
  constructor
  · rintro ⟨y, hy, he⟩
    have h : x / y ∈ (powMonoidHom n : Fˣ →* Fˣ).range :=
      QuotientGroup.eq_iff_div_mem.mp he.symm
    obtain ⟨a, ha⟩ := h
    change a ^ n = x / y at ha
    exact ⟨a, by rw [ha, div_div_cancel]; exact hy⟩
  · rintro ⟨a, ha⟩
    refine ⟨x / a ^ n, ha, Eq.symm ?_⟩
    change (x : Classes n F) = (↑(x / a ^ n) : Classes n F)
    rw [QuotientGroup.eq_iff_div_mem, div_div_cancel]
    exact ⟨a, rfl⟩

/-- Unit classes are exactly those with an `n`-divisible value in the actual
value group. The valuation can have arbitrary rank. -/
theorem classOf_mem_unitClasses_iff_value [NeZero n] (x : Fˣ) :
    classOf n x ∈ unitClasses U n ↔
      ∃ γ : U.ValueGroup, γ ^ n = U.valuation (x : F) := by
  rw [classOf_mem_unitClasses_iff]
  constructor
  · rintro ⟨a, ha⟩
    rw [U.mem_unitGroup_iff, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, map_div₀,
      map_pow, div_eq_one_iff_eq (pow_ne_zero n (U.valuation.ne_zero_iff.mpr a.ne_zero))] at ha
    exact ⟨_, ha.symm⟩
  · rintro ⟨γ, hγ⟩
    obtain ⟨a, rfl⟩ := U.valuation_surjective γ
    have hx := U.valuation.ne_zero_iff.mpr x.ne_zero
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow (NeZero.ne n)] at hγ
      exact hx hγ.symm
    refine ⟨Units.mk0 a ha, ?_⟩
    rw [U.mem_unitGroup_iff, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0,
      map_div₀, map_pow, hγ, div_self hx]

end Nyll.NeukirchUchida.KummerMap
