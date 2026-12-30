/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Algebraic.Basic

/-! # Relative algebraic closedness on affine models -/

public section

universe u v

open IntermediateField

namespace IsFractionRing

variable {F : Type v} {E : Type*} [Field F] [Field E] [Algebra F E]

/-- If the smaller function field is relatively algebraically closed in the larger,
then its image in the canonical fraction field is relatively algebraically closed.
No choice of generators of either model enters the criterion. -/
theorem mem_adjoin_range_of_isAlgebraic (k : Type u) (R C : Type*) [Field k]
    [CommRing R] [CommRing C] [IsDomain C] [Algebra k R] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra k F] [Algebra k E] [Algebra R F] [Algebra C E]
    [IsFractionRing R F] [IsFractionRing C E] [IsScalarTower k F E] [IsScalarTower k C E]
    (hmap : ∀ r, algebraMap F E (algebraMap R F r) = algebraMap C E (algebraMap R C r))
    (hc : ∀ x : E, IsAlgebraic F x → x ∈ Set.range (algebraMap F E)) (x : FractionRing C)
    (hx : IsAlgebraic (adjoin k (Set.range (algebraMap R (FractionRing C)))) x) :
    x ∈ adjoin k (Set.range (algebraMap R (FractionRing C))) := by
  let D := FractionRing C
  let e := FractionRing.algEquiv C E
  let j : F →ₐ[k] D := (e.symm.restrictScalars k).toAlgHom.comp (IsScalarTower.toAlgHom k F E)
  have : IsScalarTower k R D := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k C D, IsScalarTower.algebraMap_apply k R C,
      IsScalarTower.algebraMap_apply R C D]
  have hj : j.fieldRange = adjoin k (Set.range (algebraMap R D)) := by
    refine algHom_fieldRange_eq_of_comp_eq (g := IsScalarTower.toAlgHom k R D) ?_
    refine RingHom.ext fun r ↦ ?_
    change e.symm (algebraMap F E (algebraMap R F r)) = algebraMap R D r
    rw [hmap, IsScalarTower.algebraMap_apply R C D, e.symm.commutes]
  rw [← hj] at hx ⊢
  let f := AlgEquiv.ofInjectiveField j
  have h : (algebraMap F E).comp f.symm.toRingHom =
      e.toRingHom.comp (algebraMap j.fieldRange D) := by
    refine RingHom.ext fun a ↦ ?_
    obtain ⟨r, rfl⟩ := f.surjective a
    change algebraMap F E (f.symm (f r)) = e (e.symm (algebraMap F E r))
    rw [f.symm_apply_apply, e.apply_symm_apply]
  obtain ⟨y, hy⟩ := hc (e x)
    (IsIntegral.map_of_comp_eq f.symm.toRingHom e.toRingHom h hx.isIntegral).isAlgebraic
  refine ⟨y, ?_⟩
  change e.symm (algebraMap F E y) = x
  rw [hy, e.symm_apply_apply]

end IsFractionRing
