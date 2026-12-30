/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Point

/-!
# Testing relative separable closedness after an embedding

We may embed an ultrapower in a larger ambient field, check independence
there and test only separable elements coming from the given ultrapower.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField

variable {K U E ι : Type*} [Field K] [Field U] [Field E] [Algebra K U] [Algebra K E]

/-- Separability over an intermediate field is carried to the image field. -/
theorem isSeparable_map_intermediateField (A : IntermediateField K U)
    (f : U →ₐ[K] E) {b : U} (hb : IsSeparable A b) : IsSeparable (A.map f) (f b) := by
  let : Algebra A E := (f.comp A.val).toAlgebra
  let g : U →ₐ[A] E := { f.toRingHom with commutes' := fun _ => rfl }
  have hm : IsSeparable A (f b) := hb.map g g.injective
  exact IsSeparable.of_equiv_equiv (A.equivMap f).toRingEquiv (RingEquiv.refl E) rfl hm

/-- The Hilbert point criterion can be checked in any ambient extension
by testing elements in the image of the embedding. -/
theorem isHilbertPoint_of_embedding (f : U →ₐ[K] E) {x : ι → U}
    (hi : AlgebraicIndependent K (f ∘ x))
    (h : ∀ b : U, IsSeparable (adjoin K (Set.range (f ∘ x))) (f b) →
      f b ∈ adjoin K (Set.range (f ∘ x))) :
    IsHilbertPoint K x := by
  refine ⟨AlgebraicIndependent.of_comp f hi, ?_⟩
  intro b hb
  specialize h b
  rw [Set.range_comp, ← adjoin_map] at h
  exact ((adjoin K (Set.range x)).map_mem_map f).mp (h (isSeparable_map_intermediateField _ f hb))

/-- Transitivity of separability for an element above a separable tower. -/
theorem isSeparable_over_base (F L : Type*) [Field F] [Field L] [Algebra F L]
    [Algebra F E] [Algebra L E] [IsScalarTower F L E] [Algebra.IsSeparable F L]
    {b : E} (h : IsSeparable L b) : IsSeparable F b := by
  rw [← mem_separableClosure_iff, separableClosure.eq_restrictScalars_of_isSeparable F L E]
  exact mem_separableClosure_iff.mpr h

/-- Transitivity when the smaller field is enlarged by elements separable
over it. -/
theorem isSeparable_over_adjoin_of_le {A B : IntermediateField K E}
    (hB : B ≤ (separableClosure A E).restrictScalars K) {b : E}
    (hb : IsSeparable B b) : IsSeparable A b := by
  let L := separableClosure A E
  let : Algebra B L := (inclusion hB).toAlgebra
  have : IsScalarTower B L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isSeparable_over_base A L (hb.tower_top L)

end HilbertianFields
