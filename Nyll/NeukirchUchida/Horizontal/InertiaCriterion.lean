/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.InertiaValue
public import Nyll.NeukirchUchida.Horizontal.Refinement
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Unramified radicals in residue characteristic zero

An arbitrary positive power class has a unit representative at a valuation
if and only if inertia fixes a radical in the Galois extension.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing ValuationSubring

variable (K : Type*) {A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]
    (U : ValuationSubring A) [CharZero (ResidueField U)] {n : ℕ} [NeZero n]

local notation "V" => U.comap (algebraMap K A)

/-- Recover a unit representative at a place from the inertia action
alone, without a hypothesis on the value group. -/
theorem unit_rep_of_inertia (x : Kˣ) {u : A} (hu : u ^ n = algebraMap K A x)
    (h : ∀ g ∈ U.inertiaSubgroup K, g.val u = u) :
    ∃ a : Kˣ, x * a ^ n ∈ (V).unitGroup := by
  have hu₀ : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hu
    exact (map_ne_zero _).mpr x.ne_zero hu.symm
  have hp (g : Gal(A/K)) : (g u) ^ n = u ^ n := by rw [← map_pow, hu, g.commutes]
  obtain ⟨a, ha⟩ := exists_base_value_of_inertia K U hu₀ hp h
  have ha₀ : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div, map_zero] at ha
    exact zero_ne_one ha
  refine ⟨(Units.mk0 a ha₀)⁻¹, (V).mem_unitGroup_iff _ |>.mpr ?_⟩
  apply (U.valuation_comap_isEquiv (algebraMap K A)).eq_one_iff_eq_one.mp
  change U.valuation (algebraMap K A (↑(x * (Units.mk0 a ha₀)⁻¹ ^ n) : K)) = 1
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    map_mul, map_pow, map_inv₀, ← hu, ← mul_pow, ← div_eq_mul_inv, ← inv_div,
    map_pow, map_inv₀, ha, inv_one, one_pow]

variable [CharZero A]

private theorem algebraic_reduction_injective (a : U)
    (ha : IsAlgebraic ℚ (a : A)) (h : residue U a = 1) : (a : A) = 1 := by
  have := isTrivialOn_rat U
  by_contra hne
  have hm : (a : A) - 1 ∈ U.nonunits := by
    change U.subtype a - 1 ∈ U.nonunits
    rw [← map_one U.subtype, ← map_sub]
    exact (coe_mem_nonunits_iff (A := U) (a := a - 1)).mpr (by
      rw [← residue_eq_zero_iff, map_sub, h, map_one, sub_self])
  exact Valuation.transcendental_of_ne_one ℚ _ (sub_ne_zero.mpr hne)
    (U.mem_nonunits_iff.mp hm).ne (ha.sub isAlgebraic_one)

omit [IsGalois K A] in
/-- Reduction distinguishes two roots of the same unit. -/
theorem fixed_radical_of_residue {u : A} (hu : U.valuation u = 1)
    (g : U.decompositionSubgroup K) (hp : (g.val u) ^ n = u ^ n)
    (h : ∀ a : U, (a : A) = u → residue U (g • a) = residue U a) :
    g.val u = u := by
  have hu₀ : u ≠ 0 := U.valuation.ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hz : (g.val u / u) ^ n = 1 := by rw [div_pow, hp, div_self (pow_ne_zero n hu₀)]
  let z : U := ⟨g.val u / u, mem_of_pow_mem U (n := n) (by rw [hz]; exact U.one_mem)⟩
  let a : U := ⟨u, (U.valuation_le_one_iff _).mp hu.le⟩
  have he : g • a = z * a := Subtype.ext (div_mul_cancel₀ _ hu₀).symm
  have hf := h a rfl
  rw [he, map_mul] at hf
  have ha₀ := (residue_ne_zero_iff_isUnit _).mpr ((U.valuation_eq_one_iff a).mpr hu)
  apply (div_eq_one_iff_eq hu₀).mp
  exact algebraic_reduction_injective U z
    (IsAlgebraic.of_pow (NeZero.pos n) (hz.symm ▸ isAlgebraic_one))
    ((mul_right_cancel₀ ha₀) (hf.trans (one_mul _).symm))

omit [IsGalois K A] in
/-- In residue characteristic zero inertia fixes every radical of a unit. -/
theorem inertia_fixes_unit_radical {u : A} (hu : U.valuation u = 1)
    (hp : ∀ g : Gal(A/K), (g u) ^ n = u ^ n) :
    ∀ g ∈ U.inertiaSubgroup K, g.val u = u := by
  intro g hg
  exact fixed_radical_of_residue K U hu g (hp g.val) fun a _ ↦ by
    rw [← residueAction_ker, MonoidHom.mem_ker] at hg
    exact DFunLike.congr_fun hg (residue U a)

/-- Kummer ramification at a valuation is detected by inertia. -/
theorem inertia_fixes_iff_unit_rep (x : Kˣ) {u : A} (hu : u ^ n = algebraMap K A x) :
    (∀ g ∈ U.inertiaSubgroup K, g.val u = u) ↔ ∃ a : Kˣ, x * a ^ n ∈ (V).unitGroup := by
  refine ⟨unit_rep_of_inertia K U x hu, ?_⟩
  rintro ⟨a, ha⟩ g hg
  have hv : U.valuation (u * algebraMap K A a) = 1 := by
    rw [← pow_eq_one_iff_of_nonneg zero_le (NeZero.ne n), ← map_pow, mul_pow, hu,
      ← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    exact (U.valuation_comap_isEquiv (algebraMap K A)).eq_one_iff_eq_one.mpr ha
  have hp (t : Gal(A/K)) : (t (u * algebraMap K A a)) ^ n = (u * algebraMap K A a) ^ n := by
    rw [← map_pow, mul_pow, hu, ← map_pow, ← map_mul, t.commutes]
  have he := inertia_fixes_unit_radical K U hv hp g hg
  rw [map_mul, g.val.commutes] at he
  exact mul_right_cancel₀ ((map_ne_zero _).mpr a.ne_zero) he

end Nyll.NeukirchUchida.Horizontal
