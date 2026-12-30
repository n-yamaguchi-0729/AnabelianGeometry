/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.RadicalKernel
public import Nyll.NeukirchUchida.Horizontal.RankResidue

/-!
# Full rank after transporting inertia

When the source place has full square rank, a single inclusion on the
dyadic part of inertia detects all units in the target. The target place
has algebraic residue and its field has at least the source rank.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField KummerMap

universe u v

variable {K A : Type*} {L : Type u} {B : Type v} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [IsAlgClosure K A] [IsAlgClosure L B]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {U : ValuationSubring A} {W : ValuationSubring B}
    [CharZero (ResidueField U)] [CharZero (ResidueField W)]
    (H : OpenSubgroup Gal(A/K)) (h : SendsDyadic φ U W) {d : ℕ}

local notation "F" => fixedField H.toSubgroup
local notation "D" => imageFixedField φ H
local notation "V" => U.comap (algebraMap F A)
local notation "T" => W.comap (algebraMap D B)

omit [CharZero K] [IsAlgClosure K A] in
private theorem trdeg_level :
    Cardinal.lift.{u} (Algebra.trdeg ℚ D) = Cardinal.lift.{v} (Algebra.trdeg ℚ L) := by
  have : FiniteDimensional L D := finiteDimensional_fixedField_of_isOpen _ (target φ H).isOpen
  rw [← lift_trdeg_add_eq ℚ L D, trdeg_eq_zero (R := L), Cardinal.lift_zero, add_zero]

include h in
/-- The target field must have at least the indicated rank. At equality, the
target residue is algebraic and the unit group is exactly the radical kernel. -/
theorem SendsDyadic.full_rank {x : Fin d → Fˣ} (hx : SquareIndependent V x) :
    d ≤ Algebra.trdeg ℚ L ∧ (Algebra.trdeg ℚ L ≤ d →
      Algebra.IsAlgebraic ℚ (ResidueField W) ∧ (T).unitGroup = radicalKernel H h) := by
  obtain ⟨y, hy⟩ := h.independent H hx
  have hk := independent_mod_of_square_test (mem_radicalKernel_of_pow H h) hy
  have hle : (T).unitGroup ≤ radicalKernel H h := fun _ hu ↦ h.fixedRadicals H hu
  have hi : ValueIndependent T y := fun e he ↦ hk e (hle he)
  let f := algebraMap (ResidueField T) (ResidueField W)
  have : CharZero (ResidueField T) := ⟨fun _ _ he ↦ Nat.cast_injective (R := ResidueField W)
    (by rw [← map_natCast f, ← map_natCast f, he])⟩
  have he := trdeg_level (φ := φ) H
  constructor
  · have hd := Cardinal.lift_le.mpr hi.le_trdeg
    rw [he] at hd
    simpa only [Cardinal.lift_natCast, Cardinal.natCast_le_lift_iff] using hd
  intro hd
  have hd' : Algebra.trdeg ℚ D ≤ d := by
    have ht := Cardinal.lift_le.mpr hd
    rw [← he] at ht
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] using ht
  have := hi.algebraicResidue hd'
  have := normal_residueField D W
  exact ⟨Algebra.IsAlgebraic.trans ℚ (ResidueField T) _, unitGroup_eq_of_rank hle hk hd'⟩

include h in
/-- At maximal rank, inertia at the base detects units in the second base field.
The full-rank witness may live at any finite level. -/
theorem SendsDyadic.detects {x : Fin d → Fˣ} (hx : SquareIndependent V x)
    (hd : Algebra.trdeg ℚ L ≤ d) :
    Algebra.IsAlgebraic ℚ (ResidueField W) ∧
      ∀ z : Lˣ, FixedRadicals φ U ⊤ (algebraMap L B z) → algebraMap L B z ∈ W := by
  obtain ⟨ha, he⟩ := (h.full_rank H hx).2 hd
  refine ⟨ha, fun z hz ↦ ?_⟩
  let y := Units.map (algebraMap L D).toMonoidHom z
  have hy : y ∈ (T).unitGroup := by
    rw [he]
    exact fun n u hu g hg _ ↦ hz n u hu g hg trivial
  exact ((T).valuation_le_one_iff _).mp (((T).mem_unitGroup_iff _).mp hy).le

end Nyll.NeukirchUchida.Horizontal
