/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CoordinateBaseChange
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Gonality over algebraic extensions of constants -/

public section

universe u

open IntermediateField Module

namespace AlgebraicCurve

variable {k : Type u} {C R T : Type*} [Field k] [Field C] [Field R] [Field T]
    [Algebra k C] [Algebra k R] [Algebra k T] [Algebra C T] [IsScalarTower k C T]
    [Algebra.IsAlgebraic k C]

/-- A prescribed coordinate of degree at most m remains one after any
algebraic extension of constants, even if the compositum is formed in
an overfield with unexpected constant-field intersections. -/
theorem coordinate_of_algebraic_base_change (f : R →ₐ[k] T)
    (hg : adjoin C (Set.range f) = ⊤) {z : R} (hz : Transcendental k z)
    [FiniteDimensional k⟮z⟯ R] {m : ℕ} (hm : finrank k⟮z⟯ R ≤ m) :
    Transcendental C (f z) ∧ FiniteDimensional C⟮f z⟯ T ∧ finrank C⟮f z⟯ T ≤ m := by
  have ht : Transcendental k (f z) := fun h ↦ hz ((isAlgebraic_algHom_iff f f.injective).mp h)
  obtain ⟨hd, he⟩ := coordinate_degree_base_change f hg z
  exact ⟨ht.extendScalars C, hd, he.trans hm⟩

/-- A concrete compositum with an algebraic extension of constants
retains the original upper bound for gonality. -/
theorem gonality_base_change (f : R →ₐ[k] T) (C : Type*) [Field C] [Algebra k C]
    [Algebra C T] [IsScalarTower k C T] [Algebra.IsAlgebraic k C] {m : ℕ}
    (h : ∃ z : R, Transcendental k z ∧ FiniteDimensional k⟮z⟯ R ∧ finrank k⟮z⟯ R ≤ m) :
    let M := adjoin C (Set.range f)
    ∃ z : M, Transcendental C z ∧ FiniteDimensional C⟮z⟯ M ∧ finrank C⟮z⟯ M ≤ m := by
  let M := adjoin C (Set.range f)
  let g : R →ₐ[k] M := f.codRestrict (M.restrictScalars k).toSubalgebra
    (fun x ↦ subset_adjoin C _ (Set.mem_range_self x))
  have ht : adjoin C (Set.range g) = ⊤ := by
    apply map_injective M.val
    rw [adjoin_map, ← Set.range_comp, IntermediateField.map_top, fieldRange_val]
    rfl
  obtain ⟨z, hz, hd, he⟩ := h
  exact ⟨g z, coordinate_of_algebraic_base_change g ht hz he⟩

end AlgebraicCurve
