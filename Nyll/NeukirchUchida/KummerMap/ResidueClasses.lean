/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.UnitClasses
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Reduction of unit classes and its kernel -/

public section

noncomputable section

namespace Nyll.NeukirchUchida.KummerMap

open IsLocalRing

variable {F : Type*} [Field F] (U : ValuationSubring F) (n : ℕ)

/-- Power classes admitting a representative in the principal unit group. -/
@[expose] def principalClasses : Subgroup (Classes n F) :=
  U.principalUnitGroup.map (classOf n)

theorem principalClasses_le_unitClasses : principalClasses U n ≤ unitClasses U n :=
  Subgroup.map_mono U.principal_units_le_units

/-- The projection of the valuation unit group onto the subgroup of unit classes. -/
@[expose] def unitClassOf : U.unitGroup →* unitClasses U n :=
  ((classOf n).comp U.unitGroup.subtype).codRestrict _ fun x ↦ ⟨x.val, x.property, rfl⟩

theorem unitClassOf_surjective : Function.Surjective (unitClassOf U n) := by
  rintro ⟨a, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

variable [NeZero n]

private theorem ker_unitClassOf_le :
    (unitClassOf U n).ker ≤ ((classOf n).comp U.unitGroupToResidueFieldUnits).ker := by
  intro x hx
  change unitClassOf U n x = 1 at hx
  have h : classOf n x.val = 1 := congrArg (fun z : unitClasses U n ↦ z.val) hx
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).mp h
  change a ^ n = x.val at ha
  have hu : a ∈ U.unitGroup := by
    rw [U.mem_unitGroup_iff, ← pow_eq_one_iff_of_nonneg zero_le (NeZero.ne n), ← map_pow,
      ← Units.val_pow_eq_pow_val, ha]
    exact x.property
  let b : U.unitGroup := ⟨a, hu⟩
  change classOf n (U.unitGroupToResidueFieldUnits x) = 1
  exact (QuotientGroup.eq_one_iff _).mpr ⟨U.unitGroupToResidueFieldUnits b,
    (map_pow U.unitGroupToResidueFieldUnits b n).symm.trans
      (congrArg U.unitGroupToResidueFieldUnits (show b ^ n = x from Subtype.ext ha))⟩

/-- Reduction on unit classes is independent of the choice of a unit representative. -/
def residueClass : unitClasses U n →* Classes n (ResidueField U) :=
  (unitClassOf U n).liftOfRightInverseAux _
    (Function.rightInverse_surjInv (unitClassOf_surjective U n))
    ((classOf n).comp U.unitGroupToResidueFieldUnits) (ker_unitClassOf_le U n)

@[simp]
theorem residueClass_apply (x : U.unitGroup) :
    residueClass U n (unitClassOf U n x) = classOf n (U.unitGroupToResidueFieldUnits x) :=
  MonoidHom.liftOfRightInverseAux_comp_apply (unitClassOf U n) _
    (Function.rightInverse_surjInv (unitClassOf_surjective U n))
    ((classOf n).comp U.unitGroupToResidueFieldUnits) (ker_unitClassOf_le U n) x

theorem residueClass_surjective : Function.Surjective (residueClass U n) := by
  intro z
  obtain ⟨a, rfl⟩ := classOf_surjective n z
  obtain ⟨x, rfl⟩ := U.surjective_unitGroupToResidueFieldUnits a
  exact ⟨_, residueClass_apply U n x⟩

/-- The kernel of reduction consists precisely of the principal unit classes. -/
theorem residueClass_eq_one_iff (z : unitClasses U n) :
    residueClass U n z = 1 ↔ z.val ∈ principalClasses U n := by
  constructor
  · obtain ⟨x, rfl⟩ := unitClassOf_surjective U n z
    rw [residueClass_apply]
    intro h
    obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff _).mp h
    obtain ⟨a, rfl⟩ := U.surjective_unitGroupToResidueFieldUnits b
    change U.unitGroupToResidueFieldUnits a ^ n = U.unitGroupToResidueFieldUnits x at hb
    have hx : x / a ^ n ∈ U.unitGroupToResidueFieldUnits.ker := by
      rw [MonoidHom.mem_ker, map_div, map_pow, hb, div_self']
    rw [U.ker_unitGroupToResidueFieldUnits] at hx
    refine ⟨(x / a ^ n).val, hx, ?_⟩
    have ha : classOf n (a.val ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a.val, rfl⟩
    change classOf n (x.val / a.val ^ n) = classOf n x.val
    rw [map_div, ha, div_one]
  · rintro ⟨a, ha, hz⟩
    let x : U.unitGroup := ⟨a, U.principal_units_le_units ha⟩
    have hx : x ∈ U.unitGroupToResidueFieldUnits.ker := by
      rw [U.ker_unitGroupToResidueFieldUnits]
      exact ha
    rw [show z = unitClassOf U n x from Subtype.ext hz.symm, residueClass_apply,
      MonoidHom.mem_ker.mp hx, map_one]

end Nyll.NeukirchUchida.KummerMap
