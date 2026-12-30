/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! # Degree of a coordinate under extension of constants -/

public section

universe u

open IntermediateField Module

namespace AlgebraicCurve

variable {k : Type u} {C R T : Type*} [Field k] [Field C] [Field R] [Field T]
    [Algebra k C] [Algebra k R] [Algebra k T] [Algebra C T] [IsScalarTower k C T]

/-- A finite coordinate degree cannot increase on adjoining constants.
The compositum is described by a generation property, and the original
extension need not be linearly disjoint from the enlarged constants. -/
theorem coordinate_degree_base_change (f : R →ₐ[k] T)
    (hg : adjoin C (Set.range f) = ⊤) (z : R) [FiniteDimensional k⟮z⟯ R] :
    FiniteDimensional C⟮f z⟯ T ∧ finrank C⟮f z⟯ T ≤ finrank k⟮z⟯ R := by
  let P := k⟮z⟯
  let Q := C⟮f z⟯
  have h : P ≤ (Q.restrictScalars k).comap f :=
    adjoin_simple_le_iff.mpr (show f z ∈ Q from mem_adjoin_simple_self _ _)
  let i := (f.comp P.val).codRestrict (Q.restrictScalars k).toSubalgebra
    (fun x ↦ h x.property)
  let _ : Algebra P Q := i.toRingHom.toAlgebra
  let _ : Algebra P T := (f.toRingHom.comp (algebraMap P R)).toAlgebra
  have : IsScalarTower P Q T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : R →ₐ[P] T := { f.toRingHom with commutes' := fun _ ↦ rfl }
  have hi : FiniteDimensional P g.fieldRange := g.equivFieldRange.toLinearEquiv.finiteDimensional
  have he : adjoin Q (g.fieldRange : Set T) = ⊤ :=
    adjoin_eq_top_of_adjoin_eq_top C (E := Q) hg
  have hr := adjoin_rank_le_of_isAlgebraic_right Q g.fieldRange
  rw [he, IntermediateField.rank_top'] at hr
  have hq : FiniteDimensional Q T :=
    Module.rank_lt_aleph0_iff.mp (hr.trans_lt (Module.rank_lt_aleph0 _ _))
  refine ⟨hq, ?_⟩
  have hb : finrank Q T ≤ finrank P g.fieldRange :=
    Cardinal.toNat_le_toNat hr (Module.rank_lt_aleph0 _ _)
  exact hb.trans_eq g.equivFieldRange.toLinearEquiv.finrank_eq.symm

end AlgebraicCurve
