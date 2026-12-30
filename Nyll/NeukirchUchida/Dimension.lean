/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Induction on transcendence degree in characteristic zero

For fields finitely generated over the rationals the base case is precisely
the number fields. Passing to a finite extension leaves the degree unchanged.
-/

public section

namespace Nyll.NeukirchUchida

universe u v

variable {K : Type u} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

/-- At transcendence degree zero the number field theorem applies. -/
theorem numberField_of_trdeg_zero (hK : Algebra.trdeg ℚ K = 0) : NumberField K where
  to_finiteDimensional := by
    have := trdeg_eq_zero_iff.mp hK
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- Finiteness rules out the infinite-cardinal branch of `Cardinal.toNat`. -/
theorem numberField_iff_trdeg_toNat_eq_zero :
    NumberField K ↔ (Algebra.trdeg ℚ K).toNat = 0 := by
  rw [Cardinal.toNat_eq_zero, or_iff_left (trdeg_lt_aleph0 ℚ K).not_ge]
  exact ⟨fun _ ↦ trdeg_eq_zero, numberField_of_trdeg_zero⟩

/-- A finite extension stays in the same induction case, even when the fields
belong to different universes. -/
theorem finiteExtension_trdeg (K : Type u) (E : Type v) [Field K] [Field E]
    [CharZero K] [Algebra.EssFiniteType ℚ K] [Algebra K E] [FiniteDimensional K E] :
    ∃ _h : CharZero E, Algebra.EssFiniteType ℚ E ∧
      Cardinal.lift.{u} (Algebra.trdeg ℚ E) = Cardinal.lift.{v} (Algebra.trdeg ℚ K) := by
  have hE := charZero_of_injective_algebraMap (algebraMap K E).injective
  refine ⟨hE, Algebra.EssFiniteType.comp ℚ K E, ?_⟩
  rw [← lift_trdeg_add_eq ℚ K E, trdeg_eq_zero (R := K), Cardinal.lift_zero, add_zero]

end Nyll.NeukirchUchida
