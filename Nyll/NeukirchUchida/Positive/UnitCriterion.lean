/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.RadicalValue
public import Nyll.NeukirchUchida.KummerMap.UnitClasses

/-! # Inertia detects positive-characteristic Kummer unit classes -/

public section

universe u

namespace Nyll.NeukirchUchida.Positive

open KummerMap

variable {K A : Type u} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    (U : ValuationSubring A) {n p : ℕ} [NeZero n] [Fact p.Prime] [CharP A p]

local notation "V" => U.comap (algebraMap K A)

include p in
/-- The class of a unit of the field has a representative in the valuation
ring's unit group precisely when inertia fixes its specified radical. The
exponent can be divisible by the characteristic. -/
theorem inertia_iff_unitClass (x : Kˣ) {u : A} (hu : u ^ n = algebraMap K A x) :
    (∀ g ∈ U.inertiaSubgroupIn K, g u = u) ↔ classOf n x ∈ unitClasses V n := by
  have hu₀ : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hu
    exact (map_ne_zero _).mpr x.ne_zero hu.symm
  rw [classOf_mem_unitClasses_iff]
  constructor
  · intro hi
    have hp (g : Gal(A/K)) : (g u) ^ n = u ^ n := by rw [← map_pow, hu, g.commutes]
    obtain ⟨a, ha⟩ := radical_value_descent (p := p) hu₀ hp hi
    have ha₀ : a ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div, map_zero] at ha
      exact zero_ne_one ha
    refine ⟨Units.mk0 a ha₀, ((V).mem_unitGroup_iff _).mpr ?_⟩
    apply (U.valuation_comap_isEquiv (algebraMap K A)).eq_one_iff_eq_one.mp
    change U.valuation (algebraMap K A (↑(x / Units.mk0 a ha₀ ^ n) : K)) = 1
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0,
      map_div₀, map_pow, ← hu, ← div_pow, ← inv_div, map_pow, map_inv₀, ha, inv_one, one_pow]
  · rintro ⟨a, ha⟩ g hg
    obtain ⟨t, ht, rfl⟩ := (U.mem_inertiaSubgroupIn_iff K).mp hg
    have hv : U.valuation (u / algebraMap K A a) = 1 := by
      rw [← pow_eq_one_iff_of_nonneg zero_le (NeZero.ne n), ← map_pow, div_pow, hu]
      rw [(V).mem_unitGroup_iff, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val] at ha
      have he := (U.valuation_comap_isEquiv (algebraMap K A)).eq_one_iff_eq_one.mpr ha
      change U.valuation (algebraMap K A ((x : K) / (a : K) ^ n)) = 1 at he
      rwa [map_div₀, map_pow] at he
    have he := inertia_fixed_unit (p := p) (ℓ := n) hv t ht
      (by rw [div_pow, hu, map_div₀, map_pow, t.val.commutes, t.val.commutes])
    rw [map_div₀, t.val.commutes] at he
    exact (div_left_inj₀ ((map_ne_zero _).mpr a.ne_zero)).mp he

end Nyll.NeukirchUchida.Positive
