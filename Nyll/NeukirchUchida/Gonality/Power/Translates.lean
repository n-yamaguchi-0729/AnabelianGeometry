/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Power.ClosedTranslates
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.GonalityBaseChange
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # A uniform bound on power translates in arbitrary characteristic -/

public section

universe u

open AlgebraicCurve IntermediateField Module

namespace Nyll.NeukirchUchida.Gonality

variable {k : Type u} {ι R : Type*} [Field k] [Field R] [Algebra k R]
    [Fintype ι]

/-- A family of distinct translates with simultaneous radical lifts
over a curve is bounded by the degree of any coordinate. This holds
over arbitrary coefficient fields, including imperfect ones. -/
theorem power_translates (n : ℕ) (hn : 1 < n) (hc : (n : k) ≠ 0)
    {z s : R} (hz : Transcendental k z) [FiniteDimensional k⟮z⟯ R]
    (hs : Transcendental k s) {a : ι → k} (ha : Function.Injective a)
    (h : ∀ i, ∃ c : k, c ≠ 0 ∧ ∃ y : R,
      y ^ n = algebraMap k R c * (s - algebraMap k R (a i))) :
    Fintype.card ι ≤ 3 * n * finrank k⟮z⟯ R := by
  let A := AlgebraicClosure R
  let C := algebraicClosure k A
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  let T := adjoin C (Set.range (algebraMap R A))
  let f : R →ₐ[k] T := (IsScalarTower.toAlgHom k R A).codRestrict
    (T.restrictScalars k).toSubalgebra (fun x ↦ subset_adjoin C _ (Set.mem_range_self x))
  have hg : adjoin C (Set.range f) = ⊤ := by
    apply map_injective T.val
    rw [adjoin_map, ← Set.range_comp, IntermediateField.map_top, fieldRange_val]
    rfl
  obtain ⟨ht, hd, he⟩ := coordinate_of_algebraic_base_change f hg hz le_rfl
  have hs' : Transcendental C (f s) :=
    (show Transcendental k (f s) from
      fun h ↦ hs ((isAlgebraic_algHom_iff f f.injective).mp h)).extendScalars C
  have hc' : (n : C) ≠ 0 := by
    rw [← map_natCast (algebraMap k C)]
    exact (map_ne_zero _).mpr hc
  refine le_trans (power_translates_of_isAlgClosed n hn hc' ht hs'
    ((algebraMap k C).injective.comp ha) ?_) (Nat.mul_le_mul_left _ he)
  intro i
  obtain ⟨c, hn, y, hy⟩ := h i
  refine ⟨algebraMap k C c, (map_ne_zero _).mpr hn, f y, ?_⟩
  rw [← map_pow, hy, map_mul, map_sub, f.commutes, f.commutes, Function.comp_apply,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

end Nyll.NeukirchUchida.Gonality
