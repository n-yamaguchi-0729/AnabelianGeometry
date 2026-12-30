/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.Powers
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Kummer power classes at a finite level

The relation is the graph of a bijection on power classes. Equality of these
classes is expressed by a single power witness in the appropriate fixed field.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.KummerMap

open IntermediateField

/-- Multiplicative classes modulo `n`-th powers. -/
abbrev Classes (n : ℕ) (F : Type*) [Field F] :=
  Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range

/-- The power class of a unit. -/
def classOf (n : ℕ) {F : Type*} [Field F] : Fˣ →* Classes n F :=
  QuotientGroup.mk' _

theorem classOf_surjective (n : ℕ) {F : Type*} [Field F] :
    Function.Surjective (classOf n (F := F)) :=
  QuotientGroup.mk'_surjective _

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {n : ℕ} [NeZero n]

theorem coe_unit_ne_zero {E : IntermediateField K A} (x : Eˣ) : ((x : E) : A) ≠ 0 :=
  fun h ↦ x.ne_zero (Subtype.ext h)

/-- Equality of classes can be tested in the ambient field, with the witness
in the intermediate field. -/
theorem class_eq_iff {E : IntermediateField K A} {x y : Eˣ} :
    classOf n x = classOf n y ↔ ∃ w : E, (w : A) ^ n = ((x : E) : A) / ((y : E) : A) := by
  change (x : Classes n E) = y ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨w, hw⟩
    change w ^ n = x / y at hw
    refine ⟨w, ?_⟩
    simpa only [Units.val_pow_eq_pow_val, IntermediateField.coe_pow, Units.val_div_eq_div_val,
      IntermediateField.coe_div] using congrArg (fun a : Eˣ ↦ ((a : E) : A)) hw
  · rintro ⟨w, hw⟩
    have hw₀ : w ≠ 0 := by
      rintro rfl
      rw [IntermediateField.coe_zero, zero_pow (NeZero.ne n)] at hw
      exact div_ne_zero (coe_unit_ne_zero x) (coe_unit_ne_zero y) hw.symm
    refine ⟨Units.mk0 w hw₀, ?_⟩
    change (Units.mk0 w hw₀) ^ n = x / y
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_div_eq_div_val]
    exact Subtype.ext (by rw [IntermediateField.coe_pow, IntermediateField.coe_div]; exact hw)

variable {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {H : OpenSubgroup Gal(A/K)}
    {χ : rootsOfUnity n B ≃* rootsOfUnity n A}

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup

/-- Uniqueness modulo powers, in both directions. -/
theorem Rel.class_iff {x x' : Dˣ} {y y' : Fˣ}
    (h : Rel φ H χ (x : D) (y : F)) (h' : Rel φ H χ (x' : D) (y' : F))
    (hχ : Equivariant φ H χ) :
    classOf n x = classOf n x' ↔ classOf n y = classOf n y' := by
  rw [class_eq_iff, class_eq_iff]
  exact (h.div h').pow_iff hχ (div_ne_zero (coe_unit_ne_zero x) (coe_unit_ne_zero x'))
    (div_ne_zero (coe_unit_ne_zero y) (coe_unit_ne_zero y'))

/-- All representatives of the target power class give the same correspondence. -/
theorem Rel.replace_right {x : B} {y y' : Fˣ} (h : Rel φ H χ x (y : F))
    (he : classOf n y' = classOf n y) : Rel φ H χ x (y' : F) := by
  obtain ⟨w, hw⟩ := class_eq_iff.mp he
  have h' : Rel φ H χ 1 ((w : A) ^ n) := by
    refine ⟨1, w, one_pow _, rfl, fun g hg ↦ ⟨1, ?_, ?_⟩⟩
    · simp only [map_one, OneMemClass.coe_one, Units.val_one, mul_one]
    · rw [map_one, (mem_fixedField_iff _ _).mp w.property g hg]
      exact (one_mul _).symm
  simpa only [hw, one_mul, div_mul_cancel₀ _ (coe_unit_ne_zero y)] using h'.mul h

/-- A unit-valued representative exists for every source unit. -/
theorem Equivariant.exists_unit [IsGalois K A] [IsGalois L B] [IsAlgClosure L B]
    (hχ : Equivariant φ H χ) (x : Dˣ) : ∃ y : Fˣ, Rel φ H χ (x : D) (y : F) := by
  obtain ⟨y, hy, hy₀, h⟩ := hχ.exists_rel (x : D).property (coe_unit_ne_zero x)
  exact ⟨Units.mk0 ⟨y, hy⟩ (fun e ↦ hy₀ (congrArg Subtype.val e)), h⟩

/-- The same construction on the inverse isomorphism provides a preimage. -/
theorem Equivariant.exists_preimage [IsGalois K A] [IsGalois L B] [IsAlgClosure K A]
    (hχ : Equivariant φ H χ) (y : Fˣ) : ∃ x : Dˣ, Rel φ H χ (x : D) (y : F) := by
  obtain ⟨x, hx, hx₀, h⟩ := hχ.exists_rel_symm (y : F).property (coe_unit_ne_zero y)
  exact ⟨Units.mk0 ⟨x, hx⟩ (fun e ↦ hx₀ (congrArg Subtype.val e)), h⟩

end Nyll.NeukirchUchida.KummerMap
