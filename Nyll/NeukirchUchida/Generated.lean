/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Nyll.NeukirchUchida.FixedField

/-!
# The image of an equivariant embedding

The image together with the base field generates the whole algebraic closure.
Thus finite generation of the base gives finite generation over the image.
-/

public section

namespace Nyll.NeukirchUchida

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [CharZero K] [Algebra K A] [IsAlgClosure K A] [Algebra L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B →+* A)
    (h : ∀ (g : Gal(A/K)) (x : B), e (φ g x) = g (e x))

include h

/-- The compositum of the base and the equivariant image has trivial fixing subgroup. -/
theorem adjoin_eq_top_of_equivariant : adjoin K (Set.range e) = ⊤ := by
  let J := adjoin K (Set.range e)
  have hbot : J.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    rw [Subgroup.mem_bot, ← φ.injective.eq_iff, map_one]
    apply AlgEquiv.ext
    intro x
    apply e.injective
    rw [h, AlgEquiv.one_apply]
    exact (J.mem_fixingSubgroup_iff g).mp hg _ (subset_adjoin _ _ ⟨x, rfl⟩)
  change J = ⊤
  rw [← InfiniteGalois.fixedField_fixingSubgroup J, hbot, fixedField_bot]

/-- The images of a finite set of rational generators of `K` generate `A` over `e(B)`. -/
theorem essFiniteType_of_equivariant [Algebra.EssFiniteType ℚ K] :
    Algebra.EssFiniteType e.fieldRange A := by
  classical
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  obtain ⟨s, hs⟩ := fg_top ℚ K
  let f := IsScalarTower.toAlgHom ℚ K A
  have hr : (adjoin ℚ (f '' (s : Set K)) : Set A) = Set.range (algebraMap K A) := by
    rw [← adjoin_map, hs, coe_map, coe_top, Set.image_univ]
    rfl
  apply fg_top_iff.mp
  refine ⟨s.image f, ?_⟩
  rw [Finset.coe_image, ← adjoin_adjoin_right (K := ℚ) (F := ↥e.fieldRange) (S := f '' ↑s), hr]
  have hle : (adjoin K (Set.range e) : Set A) ⊆
      adjoin e.fieldRange (Set.range (algebraMap K A)) := by
    rw [adjoin_subset_adjoin_iff]
    exact ⟨subset_adjoin _ _, adjoin_contains_field_as_subfield _ e.fieldRange⟩
  rw [adjoin_eq_top_of_equivariant φ e h] at hle
  exact top_le_iff.mp hle

end Nyll.NeukirchUchida
